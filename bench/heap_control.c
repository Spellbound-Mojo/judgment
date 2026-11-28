/* Exact accounting control for scripts/mojo_heap.c: peak1456, three allocations
 * and frees, zero live bytes, snapshot579. Libc allocations are excluded. */
#include <fcntl.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
extern void *KGEN_CompilerRT_AlignedAlloc(size_t alignment, size_t size);
extern void KGEN_CompilerRT_AlignedFree(void *ptr);
int main(void) {
    void *a=KGEN_CompilerRT_AlignedAlloc(64,123);
    void *b=KGEN_CompilerRT_AlignedAlloc(16,456);
    if (!a || !b || (uintptr_t)a%64 || (uintptr_t)b%16) return 2;
    memset(a,1,123); memset(b,2,456);
    int fd = open("/proc/self/status", O_RDONLY);
    if (fd < 0) return 5;
    close(fd);
    KGEN_CompilerRT_AlignedFree(a);
    void *c=KGEN_CompilerRT_AlignedAlloc(256,1000);
    if (!c || (uintptr_t)c%256) return 3;
    memset(c,3,1000);
    /* Volatile access keeps the libc allocation present at -O2. */
    volatile unsigned char *native=malloc(65536);
    if (!native) return 4;
    native[0]=9; native[65535]=10;
    printf("control %u %u %u %u\n", ((unsigned char*)b)[455],((unsigned char*)c)[999],native[0],native[65535]);
    free((void*)native);
    KGEN_CompilerRT_AlignedFree(b);
    KGEN_CompilerRT_AlignedFree(c);
    KGEN_CompilerRT_AlignedFree(NULL);
    return 0;
}
