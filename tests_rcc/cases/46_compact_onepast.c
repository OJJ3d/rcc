#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))

__attribute__((noinline)) static int tail_byte(int k) {
  unsigned char key[32];
  for (int i = 0; i < 32; ++i) key[i] = (unsigned char)(i + 7);
  unsigned char *p = key + 32 - k;
  return *p == (unsigned char)(32 - k + 7);
}

__attribute__((noinline)) static int sub_tail(int k) {
  unsigned char key[32];
  unsigned char buf[32];
  for (int i = 0; i < 32; ++i) { key[i] = (unsigned char)(i + 1); buf[i] = 0; }
  unsigned char *p = key + 32 - k;
  buf[k - 1] = *p;
  return buf[k - 1] == (unsigned char)(32 - k + 1);
}

void _start(void){
  for (int k = 1; k <= 32; ++k) CHECK(tail_byte(k));
  for (int k = 1; k <= 32; ++k) CHECK(sub_tail(k));
  ex(fails);
}
