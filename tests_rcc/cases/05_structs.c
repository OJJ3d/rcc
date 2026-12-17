#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
struct Inner{int v;};
struct Outer{struct Inner in; int w;};
struct Bits{unsigned a:3; unsigned b:5; int c:4; unsigned :4; unsigned d:7;};
struct __attribute__((packed)) Packed{char c; int i;};
struct Flex{int n; int data[];};
void _start(void){
 struct Outer o; o.in.v=3; o.w=4;
 CHECK(o.in.v+o.w==7);
 struct Outer o2={{9},8};
 CHECK(o2.in.v==9 && o2.w==8);
 struct Outer o3={.in.v=11,.w=12};
 CHECK(o3.in.v==11 && o3.w==12);
 struct Anon{struct{int a;}; union{int b; float f;}; int c;};
 struct Anon an; an.a=1; an.c=3;
 an.b=2; CHECK(an.b==2);
 an.f=2.0f; CHECK(an.f==2.0f);
 CHECK(an.a==1 && an.c==3);
 struct Bits bt;
 bt.a=7; CHECK(bt.a==7);
 bt.a=8; CHECK(bt.a==0);
 bt.b=31; CHECK(bt.b==31);
 bt.b=32; CHECK(bt.b==0);
 bt.c=-1; CHECK(bt.c==-1);
 bt.c=7; CHECK(bt.c==7);
 bt.c=8; CHECK(bt.c==-8);
 bt.d=100; CHECK(bt.d==100);
 CHECK(sizeof(struct Packed)==5);
 CHECK(__builtin_offsetof(struct Packed,i)==1);
 struct Packed pk; pk.c=1; pk.i=0x01020304;
 CHECK(pk.i==0x01020304); CHECK(pk.c==1);
 CHECK(sizeof(struct Flex)==4);
 char buf[64];
 struct Flex *fl=(struct Flex*)buf;
 fl->n=3; fl->data[0]=10; fl->data[1]=20; fl->data[2]=30;
 CHECK(fl->n==3 && fl->data[0]==10 && fl->data[2]==30);
 ex(fails);
}
