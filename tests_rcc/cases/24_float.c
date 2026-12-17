#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
void _start(void){
 float f=1.5f+2.25f;
 CHECK(f==3.75f);
 double d=0.25*4.0;
 CHECK(d==1.0);
 CHECK(2.5f>2.25f);
 CHECK(1.0==1.0f);
 CHECK((int)3.99f==3);
 CHECK((int)-3.99==-3);
 CHECK((int)3.99==3);
 CHECK((float)16777217==16777216.0f);
 double dd=(double)3;
 CHECK(dd==3.0);
 CHECK(1e2==100.0);
 CHECK(0x1p-2==0.25);
 float prod=1.5f*2.0f;
 CHECK(prod==3.0f);
 CHECK((double)(1.0f/2.0f)==0.5);
 volatile double zero=0.0;
 double inf=1.0/zero;
 CHECK(inf>1e308);
 double nan=zero/zero;
 CHECK(nan!=nan);
 CHECK(!(nan==nan));
 double neg=-0.5;
 CHECK(neg<0.0);
 CHECK((int)(neg*4)==-2);
 float f2=(float)0.1;
 CHECK(f2>0.09f && f2<0.11f);
 CHECK((int)-0.9==0);
 CHECK(0.5+0.25==0.75);
 float half=1.0f/2.0f;
 CHECK(half==0.5f);
 ex(fails);
}
