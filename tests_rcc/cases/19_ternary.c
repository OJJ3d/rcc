#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
void _start(void){
 CHECK((1?10:20)==10);
 CHECK((0?10:20)==20);
 int x=0;
 CHECK((1?x:x)==0);
 int a=1; int b=2;
 CHECK((0?a:b)==2);
 CHECK((1?a:b)==1);
 CHECK(((1?-1:1U)>0U));
 CHECK((0?-1:1U)==1U);
 int v=-5;
 const char *sign = v<0?"neg":(v==0?"zero":"pos");
 CHECK(sign[0]=='n' && sign[1]=='e');
 int score=85;
 int grade = score>=90?1:(score>=80?2:(score>=70?3:4));
 CHECK(grade==2);
 CHECK((0?1:0)==0);
 ex(fails);
}
