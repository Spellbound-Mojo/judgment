/* Exact phase control: setup 100 bytes; inside phase allocate 123 and 456,
 * free setup and 123; end with 456. Peak 679, requests 579, calls/frees 2/2.
 * Libc allocation and a no-allocation second phase are separate controls. */
#include <stddef.h>
#include <stdlib.h>
extern void *KGEN_CompilerRT_AlignedAlloc(size_t, size_t);
extern void KGEN_CompilerRT_AlignedFree(void *);
extern void judgment_heap_begin(void);
extern void judgment_heap_end(void);
int main(void) {
    void *setup = KGEN_CompilerRT_AlignedAlloc(16, 100);
    judgment_heap_begin();
    void *a = KGEN_CompilerRT_AlignedAlloc(16, 123);
    void *b = KGEN_CompilerRT_AlignedAlloc(16, 456);
    volatile unsigned char *native = malloc(65536);
    if (!native) return 1;
    native[0] = 7;
    KGEN_CompilerRT_AlignedFree(setup);
    KGEN_CompilerRT_AlignedFree(a);
    judgment_heap_end();
    judgment_heap_begin();
    if (native[0] != 7) return 2;
    judgment_heap_end();
    free((void *)native);
    KGEN_CompilerRT_AlignedFree(b);
    return 0;
}
