#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
#define MAX(a,b) ({ int _a=(a); int _b=(b); _a>_b?_a:_b; })
#define INCR(x) ({ int _v=(x); _v+1; })
void _start(void){
 int x=3;
 int y=({int t=x+4; t*2;});
 CHECK(y==14);
 CHECK(MAX(3,7)==7);
 CHECK(MAX(9,2)==9);
 int i=5;
 CHECK(MAX(i,3)==5);
 CHECK(i==5);
 CHECK(INCR(10)==11);
 int r=({int a=1; int b=2; a+b;});
 CHECK(r==3);
 CHECK((({5;}))+1==6);
 int calls=0;
 int m=MAX(calls++, 10);
 CHECK(m==10);
 CHECK(calls==1);
 ex(fails);
}
