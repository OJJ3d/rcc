#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
void _start(void){
  int i, j = -1, count = 0;
  for (i = 0; i < 3 && ((j = i + 1), 1); i = j) {
    CHECK(j == i + 1);
    count++;
    if (count > 4) break;
  }
  CHECK(count == 3);
  CHECK(i == 3);
  CHECK(j == 3);
  int x = 0;
  int y = (x = 5, 7);
  CHECK(y == 7 && x == 5);
  int z = 1;
  int w = z ? ((x = 9), 2) : 3;
  CHECK(w == 2 && x == 9);
  ex(fails);
}
