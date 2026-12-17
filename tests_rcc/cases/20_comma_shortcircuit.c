#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
static int calls;
static int side(int v){ calls++; return v; }
void _start(void){
 int a=0;
 int r=(a=5,a+1);
 CHECK(r==6 && a==5);
 CHECK((1,2,3)==3);
 calls=0;
 CHECK((0 && side(1))==0);
 CHECK(calls==0);
 CHECK((1 || side(1))==1);
 CHECK(calls==0);
 CHECK((1 && side(7))==1);
 CHECK(calls==1);
 CHECK((0 || side(0))==0);
 CHECK(calls==2);
 CHECK((5 && 3)==1);
 CHECK((5 || 0)==1);
 CHECK((0 || 0)==0);
 CHECK((2 && 0)==0);
 int i=0;
 int s=(i=1, i+=2, i*10);
 CHECK(s==30 && i==3);
 ex(fails);
}
