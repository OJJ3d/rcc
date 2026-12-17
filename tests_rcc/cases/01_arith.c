#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
void _start(void){
 CHECK(7+3==10); CHECK(7-10==-3); CHECK(7*6==42);
 CHECK(7/2==3); CHECK(-7/2==-3); CHECK(7/-2==-3); CHECK(-7/-2==3);
 CHECK(7%2==1); CHECK(-7%2==-1); CHECK(7%-2==1); CHECK(-7%-2==-1);
 int a=-17; int b=5; CHECK((a/b)*b + a%b == a);
 CHECK(2+3*4==14); CHECK((2+3)*4==20);
 CHECK((unsigned char)300==44);
 CHECK((signed char)200==-56);
 CHECK((unsigned)-1==4294967295U);
 CHECK(0U-1U==4294967295U);
 unsigned u=0U; u-=1U; CHECK(u==4294967295U);
 CHECK((1<<10)==1024);
 CHECK((-8)>>1==-4);
 CHECK(((unsigned)0x80000000U)>>31==1U);
 CHECK((256>>4)==16);
 CHECK((8<<2)==32);
 int x=12; x<<=2; CHECK(x==48); x>>=3; CHECK(x==6);
 CHECK((12&10)==8); CHECK((12|10)==14); CHECK((12^10)==6); CHECK((~0)==-1);
 CHECK((char)127+1==128);
 short s=32767; s++; CHECK(s==-32768);
 CHECK(1000000LL*1000000LL==1000000000000LL);
 CHECK((long long)2147483647+1==2147483648LL);
 CHECK((unsigned char)0xFF+1==256);
 CHECK((unsigned char)(0-1)==255);
 ex(fails);
}
