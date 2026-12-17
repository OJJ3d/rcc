#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))

void _start(void){
  volatile long double a = 10.0L;
  volatile long double b = 3.0L;
  volatile long double na = -10.0L;
  long double q = a / b;
  long double qr = b / a;
  long double nq = na / b;
  long double d = a - b;
  long double dr = b - a;
  long double s = a + b;
  long double p = a * b;
  CHECK((int)q == 3);
  CHECK((int)qr == 0);
  CHECK((int)nq == -3);
  CHECK((int)d == 7);
  CHECK((int)dr == -7);
  CHECK((int)s == 13);
  CHECK((int)p == 30);
  CHECK(q > 3.0L && q < 4.0L);
  CHECK(dr < 0.0L && d > 0.0L);
  CHECK((q / 2.0L) > 1.6L && (q / 2.0L) < 1.7L);
  ex(fails);
}
