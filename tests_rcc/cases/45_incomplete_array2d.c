#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))

static const unsigned char a[][4] = {
  {1,2,3},
  {4,5},
  {6,7,8,9},
};
static const int flat[][2] = { 10, 20, 30, 40, 50 };
static const char names[][4] = { "abc", "de" };

void _start(void){
  CHECK(sizeof(a) == 12);
  CHECK(sizeof(a) / sizeof(a[0]) == 3);
  CHECK(a[0][0] == 1 && a[0][2] == 3 && a[0][3] == 0);
  CHECK(a[1][0] == 4 && a[1][1] == 5 && a[1][2] == 0);
  CHECK(a[2][0] == 6 && a[2][3] == 9);
  CHECK(sizeof(flat) == 6 * sizeof(int));
  CHECK(flat[0][0] == 10 && flat[0][1] == 20);
  CHECK(flat[1][0] == 30 && flat[1][1] == 40);
  CHECK(flat[2][0] == 50 && flat[2][1] == 0);
  CHECK(sizeof(names) == 8);
  CHECK(names[0][0] == 'a' && names[0][2] == 'c' && names[0][3] == 0);
  CHECK(names[1][0] == 'd' && names[1][1] == 'e' && names[1][2] == 0);
  ex(fails);
}
