#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))

typedef struct cpumask { unsigned long bits[1]; } cpumask_t;
typedef struct cpumask cpumask_var_t[1];
struct attrs { int nice; cpumask_var_t cpumask; };

static struct attrs ga;

__attribute__((noinline)) static unsigned long *bits_ptr(struct attrs *a) {
    return (a->cpumask)->bits;
}
__attribute__((noinline)) static void set_first(struct attrs *a, unsigned long v) {
    (a->cpumask)->bits[0] = v;
}
__attribute__((noinline)) static unsigned long get_first(struct attrs *a) {
    return (a->cpumask)->bits[0];
}

void _start(void){
  ga.nice = 7;
  ga.cpumask[0].bits[0] = 0x12345678UL;
  CHECK(bits_ptr(&ga) == &ga.cpumask[0].bits[0]);
  CHECK(*bits_ptr(&ga) == 0x12345678UL);
  CHECK(get_first(&ga) == 0x12345678UL);
  set_first(&ga, 0xabcdef01UL);
  CHECK(ga.cpumask[0].bits[0] == 0xabcdef01UL);
  CHECK(ga.nice == 7);
  ex(fails);
}
