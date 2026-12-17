#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
void _start(void){
 unsigned __int128 u=(unsigned __int128)1<<120;
 CHECK((u>>120)==1);
 u*=3;
 CHECK((u>>120)==3);
 __int128 s=-((__int128)1<<60);
 s-=5;
 CHECK(s+5==-((__int128)1<<60));
 CHECK((long long)s==-1152921504606846981LL);
 __int128 m=(__int128)1000000007*1000000009;
 CHECK(m==1000000016000000063LL);
 unsigned __int128 ubig=(unsigned __int128)1<<64;
 CHECK(ubig*ubig==0);
 CHECK((ubig*3>>64)==3);
 __int128 n=-6;
 n*=7;
 CHECK(n==-42);
 CHECK(-7LL/2==-3);
 CHECK(-7LL%2==-1);
 CHECK(9223372036854775807LL>0);
 __int128 llmin=-9223372036854775807LL-1;
 CHECK(llmin<0);
 unsigned __int128 um=(unsigned __int128)-1;
 CHECK(um>0);
 CHECK((um>>127)==1);
 __int128 q=-100;
 q-=30;
 CHECK(q==-130);
 q+=30;
 CHECK(q==-100);
 __int128 big2=((__int128)1<<70)+12345;
 CHECK((long long)big2==12345);
 __int128 prod=0;
 prod=(__int128)2147483647*3;
 CHECK(prod==6442450941LL);
 ex(fails);
}
