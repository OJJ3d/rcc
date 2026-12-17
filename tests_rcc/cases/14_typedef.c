#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
typedef int myint;
typedef struct {int x; int y;} Point;
typedef int *intptr;
typedef unsigned long myulong;
typedef int (*opfn)(int,int);
static int addi(int a,int b){ return a+b; }
typedef int T;
void _start(void){
 myint v=5;
 Point p={3,4};
 intptr ip=&v;
 *ip=6;
 CHECK(v==6);
 CHECK(p.x+p.y==7);
 myulong u=7;
 CHECK(u==7);
 opfn f=addi;
 CHECK(f(2,3)==5);
 {
  int T=9;
  CHECK(T==9);
 }
 T after=3;
 CHECK(after==3);
 {
  typedef char myint;
  CHECK(sizeof(myint)==1);
 }
 CHECK(sizeof(myint)==sizeof(int));
 typedef int *intptr2;
 intptr2 q=&v;
 CHECK(*q==6);
 ex(fails);
}
