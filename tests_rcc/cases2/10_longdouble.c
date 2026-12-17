static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
void _start(void){
 CHECK(sizeof(float)==4);
 CHECK(sizeof(double)==8);
 CHECK(sizeof(long double)==16);
 CHECK(_Alignof(long double)==16);
 CHECK(_Alignof(double)==8);
 long double a=1.5L+2.25L;
 CHECK((int)(a*2)==7);
 CHECK(a==3.75L);
 CHECK(a>3.0L && a<4.0L);
 long double b=10.0L/3.0L;
 CHECK((int)b==3);
 CHECK((int)(b*3)==10);
 long double c=100.0L/7.0L;
 CHECK((int)c==14);
 CHECK((int)(-3.75L)==-3);
 CHECK((int)(2.5L*4.0L)==10);
 long double d=(long double)2.5;
 CHECK((int)(d*2)==5);
 CHECK(d==2.5L);
 float f=1.25f;
 long double e=(long double)f;
 CHECK((int)(e*4)==5);
 CHECK(e==1.25L);
 long double g=2;
 CHECK(g==2.0L);
 CHECK((int)g==2);
 long double h=-0.5L;
 CHECK(h<0.0L);
 CHECK((int)(h*8)==-4);
 long double i=0.1L;
 CHECK(i>0.09L && i<0.11L);
 CHECK((long double)0==0.0L);
 double dd=3.99;
 CHECK((int)(long double)dd==3);
 long double big=123456789.0L;
 CHECK((long long)big==123456789LL);
 long double small=1.0L/3.0L;
 CHECK((int)(small*300)==100);
 CHECK((double)2.5L==2.5);
 CHECK((float)1.5L==1.5f);
 long double sq=1.5L*1.5L;
 CHECK((int)(sq*4)==9);
 ex(fails);
}
