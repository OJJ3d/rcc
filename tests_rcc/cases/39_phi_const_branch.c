#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))

__attribute__((noinline)) static int sink(int op, int val){ return op + val; }

static int merge_const(int c, int x){
  int op;
  int y;
  if(c){
    op = 94;
    y = x + 1;
  }else{
    y = x + 2;
    op = 94;
  }
  return sink(op, y);
}

static int merge_zero_const(int c){
  int z;
  if(c) z = 0;
  else z = 0;
  return z;
}

static int merge_float_sign(int c){
  double d;
  if(c) d = -0.0;
  else d = 0.0;
  union { double d; unsigned long u; } u;
  u.d = d;
  return (int)(u.u >> 63);
}

static int loop_const_phi(int n){
  int op = 7;
  for(int i=0;i<n;i++) op = 7;
  return op;
}

void _start(void){
  CHECK(merge_const(1, 10) == 105);
  CHECK(merge_const(0, 10) == 106);
  CHECK(merge_zero_const(1) == 0);
  CHECK(merge_zero_const(0) == 0);
  CHECK(merge_float_sign(1) == 1);
  CHECK(merge_float_sign(0) == 0);
  CHECK(loop_const_phi(5) == 7);
  ex(fails);
}
