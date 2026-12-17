#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
void _start(void){
 int a=-5; int b=3;
 CHECK(a<b); CHECK(b>a); CHECK(a<=b); CHECK(b>=a); CHECK(a!=b); CHECK(!(a==b));
 CHECK(a==-5); CHECK(a<=-5); CHECK(a>=-5); CHECK(a==a);
 CHECK((a<b)==1); CHECK((a>b)==0);
 CHECK(-1<1);
 CHECK((-1<1U)==0);
 CHECK(((unsigned)-1)>1U);
 CHECK(5U>3); CHECK(3<5U);
 CHECK((unsigned char)200>127);
 CHECK((signed char)-100<0);
 CHECK((char)200<0);
 CHECK(-3000000000LL < (long long)a);
 CHECK(3000000000LL > 0);
 char c1='a'; char c2='b';
 CHECK(c1<c2); CHECK(c1!=c2); CHECK(c2>c1);
 CHECK(0==0); CHECK(1!=0); CHECK(!(1==0));
 int eq1=5; int eq2=5;
 CHECK(eq1==eq2); CHECK(eq1<=eq2); CHECK(eq1>=eq2);
 ex(fails);
}
