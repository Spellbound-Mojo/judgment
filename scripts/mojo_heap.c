/* Profiling-only Linux interposer for Mojo's requested live heap.
 * Build: cc -shared -fPIC -O2 -Wall -Wextra -Werror scripts/mojo_heap.c
 *        -o build/mojo_heap.so -ldl -pthread
 * Run separately from timings: LD_PRELOAD=/absolute/path/mojo_heap.so binary ...
 * Counts requested KGEN bytes, not allocator overhead or native-library heap.
 * Bench fixtures open /proc/self/status once, before output validation. That
 * existing RSS boundary also snapshots the heap peak; no fixture hook needed.
 * Bookkeeping uses libc malloc, outside this metric. Fail closed on bad traces.
 */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void *(*allocate)(size_t, size_t);
static void (*release)(void *);
static pthread_once_t initialized = PTHREAD_ONCE_INIT;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
struct entry { void *ptr; size_t size; struct entry *next; };
#define BUCKETS 65536
static struct entry *table[BUCKETS];
static size_t live, peak, calls, frees;
static size_t requested;
static int phase_active;
static size_t phase_live, phase_peak, phase_calls, phase_frees, phase_requested;
static size_t peak_before_validation, rss_snapshots;
static int (*open_file)(const char *, int, ...);
static pthread_once_t open_initialized = PTHREAD_ONCE_INIT;

static void fail(const char *message) {
    fprintf(stderr, "mojo_heap: %s\n", message);
    abort();
}
static void initialize(void) {
    allocate = dlsym(RTLD_NEXT, "KGEN_CompilerRT_AlignedAlloc");
    release = dlsym(RTLD_NEXT, "KGEN_CompilerRT_AlignedFree");
    if (!allocate || !release) fail("Mojo allocator symbols unavailable");
}
static size_t bucket(void *ptr) {
    return (((uintptr_t)ptr >> 4) * UINT64_C(11400714819323198485)) >> 48;
}
static void initialize_open(void) {
    open_file = dlsym(RTLD_NEXT, "open");
    if (!open_file) fail("libc open unavailable");
}
/* Explicit operation boundaries. The timing executable links no-op definitions
 * from bench/heap_marker.c; LD_PRELOAD replaces them only in profiling runs.
 * Peak includes allocations present at entry. Its excess over entry is not
 * the size of all scratch: pre-existing allocations can be freed in the phase.
 */
void judgment_heap_begin(void) {
    pthread_mutex_lock(&lock);
    if (phase_active) fail("nested phase");
    phase_active = 1;
    phase_live = phase_peak = live;
    phase_calls = calls; phase_frees = frees; phase_requested = requested;
    pthread_mutex_unlock(&lock);
}
void judgment_heap_end(void) {
    pthread_mutex_lock(&lock);
    if (!phase_active) fail("phase end without begin");
    phase_active = 0;
    fprintf(stderr, "mojo_heap_phase {\"live_before\":%zu,\"live_after\":%zu,"
            "\"peak_live\":%zu,\"allocation_calls\":%zu,\"free_calls\":%zu,"
            "\"requested_bytes\":%zu}\n", phase_live, live, phase_peak,
            calls-phase_calls, frees-phase_frees, requested-phase_requested);
    pthread_mutex_unlock(&lock);
}
int open(const char *path, int flags, ...) {
    mode_t mode = 0;
    int has_mode = (flags & O_CREAT) || (flags & O_TMPFILE) == O_TMPFILE;
    if (has_mode) {
        va_list args;
        va_start(args, flags);
        mode = va_arg(args, mode_t);
        va_end(args);
    }
    pthread_once(&open_initialized, initialize_open);
    if (strcmp(path, "/proc/self/status") == 0) {
        pthread_mutex_lock(&lock);
        if (rss_snapshots == 0) peak_before_validation = peak;
        rss_snapshots++;
        pthread_mutex_unlock(&lock);
    }
    return has_mode ? open_file(path, flags, mode) : open_file(path, flags);
}
void *KGEN_CompilerRT_AlignedAlloc(size_t alignment, size_t size) {
    pthread_once(&initialized, initialize);
    void *ptr = allocate(alignment, size);
    if (!ptr) fail("allocation returned null");
    struct entry *e = malloc(sizeof(*e));
    if (!e) fail("bookkeeping allocation failed");
    e->ptr = ptr; e->size = size;
    pthread_mutex_lock(&lock);
    size_t b = bucket(ptr);
    for (struct entry *old = table[b]; old; old = old->next)
        if (old->ptr == ptr) fail("duplicate live pointer");
    e->next = table[b]; table[b] = e;
    if (SIZE_MAX - live < size || SIZE_MAX - requested < size || calls == SIZE_MAX)
        fail("counter overflow");
    live += size; if (live > peak) peak = live;
    requested += size;
    if (phase_active && live > phase_peak) phase_peak = live;
    calls++;
    pthread_mutex_unlock(&lock);
    return ptr;
}
void KGEN_CompilerRT_AlignedFree(void *ptr) {
    pthread_once(&initialized, initialize);
    if (ptr) {
        pthread_mutex_lock(&lock);
        struct entry **at = &table[bucket(ptr)];
        while (*at && (*at)->ptr != ptr) at = &(*at)->next;
        if (!*at) fail("free without a tracked allocation");
        struct entry *e = *at;
        live -= e->size; *at = e->next; frees++;
        pthread_mutex_unlock(&lock);
        free(e);
    }
    release(ptr);
}
__attribute__((destructor)) static void report(void) {
    if (phase_active) fail("unterminated phase");
    fprintf(stderr, "mojo_heap {\"peak_requested_bytes\":%zu,\"live_at_exit\":%zu,"
            "\"allocation_calls\":%zu,\"free_calls\":%zu,"
            "\"peak_before_validation\":%zu,\"rss_snapshots\":%zu}\n",
            peak, live, calls, frees, peak_before_validation, rss_snapshots);
}
