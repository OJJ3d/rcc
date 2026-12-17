#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))

typedef struct Parse { int x; } Parse;
typedef union { Parse *p; long l; } YYMINORTYPE;

static int sw_int(int x, int rule){
  switch(rule){
    int y;
    case 1: y = x + 3; return y;
    case 2: y = x * 2; return y;
  }
  return -1;
}

static int sw_union(Parse *p, int rule){
  switch(rule){
    YYMINORTYPE yylhsminor;
    case 1:
      yylhsminor.p = p;
      if(yylhsminor.p) return yylhsminor.p->x;
      break;
  }
  return -1;
}

static int goto_decl(int x, int flag){
  if(flag) goto inside;
  {
    int y;
  inside:
    y = x + 7;
    return y;
  }
}

void _start(void){
  CHECK(sw_int(10, 1) == 13);
  CHECK(sw_int(10, 2) == 20);
  CHECK(sw_int(10, 3) == -1);
  Parse p; p.x = 42;
  CHECK(sw_union(&p, 1) == 42);
  CHECK(sw_union(&p, 0) == -1);
  CHECK(goto_decl(5, 1) == 12);
  CHECK(goto_decl(5, 0) == 12);
  ex(fails);
}
