unsigned long rd(unsigned long *p) { return *(typeof(*p) __seg_gs *)p; }
void wr(unsigned long *p, unsigned long v) { *(typeof(*p) __seg_gs *)p = v; }
unsigned long mem(unsigned long *p) { unsigned long v; asm volatile("movq %1,%0":"=r"(v):"m"(*(typeof(*p) __seg_gs *)p)); return v; }
