#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
void _start(void){
 int i=5;
 CHECK(i++==5); CHECK(i==6);
 CHECK(++i==7);
 CHECK(i--==7); CHECK(i==6);
 CHECK(--i==5);
 int a[4]={10,20,30,40};
 int *p=a+1;
 CHECK(*p++==20);
 CHECK(p==a+2);
 CHECK(*p==30);
 CHECK(*++p==40);
 CHECK(*p--==40);
 CHECK(p==a+2);
 int *q=a;
 (*q)++;
 CHECK(a[0]==11);
 ++*q;
 CHECK(a[0]==12);
 char str[]="abc";
 char *cp=str;
 CHECK(*cp++=='a');
 CHECK(*cp=='b');
 CHECK(cp-str==1);
 int *r=a;
 CHECK(*r++==12);
 CHECK(r-a==1);
 ex(fails);
}
