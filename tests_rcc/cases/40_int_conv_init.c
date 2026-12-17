#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))

static int arr[4] = {10, 20, 30, 40};
static int *p_arr2 = arr + 2;
static unsigned long addr_elem2 = (unsigned long)&arr[2];
static unsigned long addr_plus = (unsigned long)&arr[1] + 8;
struct Pair { int *p; unsigned long a; };
static struct Pair gp = { &arr[3], (unsigned long)&arr[1] + 4 };

__attribute__((noinline)) static unsigned uext(unsigned char x){ return (unsigned)x; }
__attribute__((noinline)) static int sext(signed char x){ return (int)x; }
__attribute__((noinline)) static unsigned long uext64(unsigned char x){ return (unsigned long)x; }
__attribute__((noinline)) static long sext64(signed char x){ return (long)x; }

void _start(void){
  CHECK(p_arr2 == &arr[2]);
  CHECK(*p_arr2 == 30);
  CHECK(addr_elem2 == (unsigned long)&arr[2]);
  CHECK(addr_plus == (unsigned long)&arr[3]);
  CHECK(gp.p == &arr[3]);
  CHECK(*gp.p == 40);
  CHECK(gp.a == (unsigned long)&arr[2]);
  CHECK(uext(0x80) == 0x80u);
  CHECK(uext(0xff) == 0xffu);
  CHECK(sext(0x80) == -128);
  CHECK(sext(0x7f) == 127);
  CHECK(uext64(0x80) == 0x80ul);
  CHECK(sext64(0x80) == -128l);
  ex(fails);
}
