#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))

__attribute__((noinline)) static unsigned long combine(unsigned long a, unsigned long b) {
  unsigned long out;
  __asm__ volatile(
    "movq %[a], %%rdi\n\t"
    "movq %[b], %%rsi\n\t"
    "movq %%rdi, %[out]\n\t"
    "addq %%rsi, %[out]\n\t"
    : [out] "=r"(out)
    : [a] "r"(a), [b] "r"(b)
    : "cc", "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "memory");
  return out;
}

void _start(void){
  CHECK(combine(20, 22) == 42);
  CHECK(combine(1000, 2345) == 3345);
  CHECK(combine(0x12345678UL, 0x11111111UL) == 0x23456789UL);
  ex(fails);
}
