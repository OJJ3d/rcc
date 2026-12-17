#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
#define SQ(x) ((x)*(x))
#define STR_(x) #x
#define STR(x) STR_(x)
#define CAT(a,b) a##b
#define VAL 1
#if 2+3==5
#define COND_OK 77
#else
#define COND_OK 0
#endif
#ifdef BBB_UNDEFINED
#define HAS_BBB 1
#else
#define HAS_BBB 0
#endif
#ifndef CCC_UNDEFINED
#define NO_CCC 3
#else
#define NO_CCC 0
#endif
static int add3(int a,int b,int c){ return a+b+c; }
#define SUM3(...) add3(__VA_ARGS__)
#define FIRST(a,...) a
void _start(void){
 CHECK(SQ(5)==25);
 CHECK(SQ(1+2)==9);
 const char *s=STR(hello);
 CHECK(s[0]=='h' && s[4]=='o' && s[5]==0);
 int xy=42;
 CHECK(CAT(x,y)==42);
 int CAT(v,ar)=5;
 CHECK(var==5);
 CHECK(COND_OK==77);
 CHECK(HAS_BBB==0);
 CHECK(NO_CCC==3);
 CHECK(SUM3(1,2,3)==6);
 CHECK(FIRST(9,8,7)==9);
 CHECK(VAL==1);
#undef VAL
#define VAL 2
 CHECK(VAL==2);
#define TWO 2
 CHECK(SQ(TWO+3)==25);
 CHECK(SUM3(SQ(2),SQ(3),SQ(4))==4+9+16);
 ex(fails);
}
