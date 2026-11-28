/* Native timing links these no-ops; the KGEN profiler interposes them only in
 * separate allocation runs. Never place a marker inside a timed interval. */
void judgment_heap_begin(void) {}
void judgment_heap_end(void) {}
