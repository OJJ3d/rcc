static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
struct S16{int a; int b; int c; int d;};
struct S24{int a[6];};
struct S17{char c[17];};
struct FD{double d; int i;};
struct DF16{int i; double d;};
struct FF{float a; float b;};
struct IF{int i; float f;};
struct FI{float f; int i;};
struct Inner{int v;};
struct OuterD{struct Inner in; double d;};
struct Triple{double a; double b; double c;};
static int sum16(struct S16 s){ return s.a+s.b+s.c+s.d; }
static int sum24(struct S24 s){ int t=0; for(int i=0;i<6;i++) t+=s.a[i]; return t; }
static int sum17(struct S17 s){ int t=0; for(int i=0;i<17;i++) t+=(unsigned char)s.c[i]; return t; }
static int fd_val(struct FD s){ return (int)(s.d*10)+s.i; }
static int df_val(struct DF16 s){ return s.i+(int)s.d; }
static int ff_val(struct FF s){ return (int)((s.a+s.b)*2); }
static int if_val(struct IF s){ return s.i*100+(int)s.f; }
static int fi_val(struct FI s){ return s.i*100+(int)(s.f*2); }
static int outer_val(struct OuterD s){ return s.in.v*1000+(int)s.d; }
static int triple_val(struct Triple s){ return (int)(s.a+s.b+s.c); }
static struct S16 mk16(int x){ struct S16 s; s.a=x; s.b=x+1; s.c=x+2; s.d=x+3; return s; }
void _start(void){
 struct S16 s16={1,2,3,4};
 CHECK(sum16(s16)==10);
 CHECK(sum16(mk16(10))==46);
 struct S24 s24={{10,20,30,40,50,60}};
 CHECK(sum24(s24)==210);
 struct S17 s17;
 for(int i=0;i<17;i++) s17.c[i]=(char)(i+1);
 CHECK(sum17(s17)==153);
 struct S17 z17={{0}};
 CHECK(sum17(z17)==0);
 struct FD fd={2.5,7};
 CHECK(fd_val(fd)==32);
 struct DF16 df={9,1.5};
 CHECK(df_val(df)==10);
 struct FF ff={1.5f,2.5f};
 CHECK(ff_val(ff)==8);
 struct IF is={3,4.9f};
 CHECK(if_val(is)==304);
 struct FI fi={2.5f,5};
 CHECK(fi_val(fi)==505);
 struct OuterD od={{4},6.0};
 CHECK(outer_val(od)==4006);
 struct Triple tr={1.5,2.5,3.0};
 CHECK(triple_val(tr)==7);
 struct S16 copy=s16;
 copy.a=100;
 CHECK(s16.a==1 && sum16(copy)==109);
 ex(fails);
}
