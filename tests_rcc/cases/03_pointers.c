#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
void _start(void){
 int x=42; int *p=&x;
 CHECK(*p==42);
 *p=7; CHECK(x==7);
 int a[4]={10,20,30,40};
 int *q=a+1;
 CHECK(*q==20);
 CHECK(q-a==1);
 CHECK((a+3)-a==3);
 CHECK(a<a+3); CHECK(a+3>a); CHECK(a==&a[0]);
 int **pp=&p;
 CHECK(**pp==7);
 **pp=9; CHECK(x==9);
 int *np=0;
 CHECK(np==0); CHECK(!(np!=0));
 union U{int i; unsigned char b[4];};
 union U u; u.i=0x01020304;
 CHECK(u.b[0]==0x04); CHECK(u.b[1]==0x03); CHECK(u.b[3]==0x01);
 const int ci=5; const int *cp=&ci; CHECK(*cp==5);
 int * const pc=&x; *pc=11; CHECK(x==11);
 void *vp=&x; CHECK(*(int*)vp==11);
 CHECK((char*)&a[1]-(char*)&a[0]==(int)sizeof(int));
 ex(fails);
}
