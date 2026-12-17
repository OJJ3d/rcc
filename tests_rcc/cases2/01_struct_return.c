static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
struct S1{char c;};
struct S2{short s;};
struct S3{char a; char b; char c;};
struct S4{int i;};
struct S4f{float f;};
struct S8{int a; int b;};
struct S8ll{long long v;};
struct S16{int a; int b; int c; int d;};
struct S24{int a[6];};
struct MF{int i; float f;};
struct FM{float f; int i;};
struct DF{double d; int i;};
struct FF{float a; float b;};
struct Inner{int v;};
struct Outer{struct Inner in; int w;};
static struct S1 mk1(int x){ struct S1 s; s.c=(char)x; return s; }
static struct S2 mk2(int x){ struct S2 s; s.s=(short)x; return s; }
static struct S3 mk3(int a,int b,int c){ struct S3 s; s.a=(char)a; s.b=(char)b; s.c=(char)c; return s; }
static struct S4 mk4(int x){ struct S4 s; s.i=x; return s; }
static struct S4f mk4f(float x){ struct S4f s; s.f=x; return s; }
static struct S8 mk8(int x){ struct S8 s; s.a=x; s.b=x+1; return s; }
static struct S8ll mk8ll(long long x){ struct S8ll s; s.v=x; return s; }
static struct S16 mk16(int x){ struct S16 s; s.a=x; s.b=x+1; s.c=x+2; s.d=x+3; return s; }
static struct S24 mk24(int x){ struct S24 s; for(int i=0;i<6;i++) s.a[i]=x+i; return s; }
static struct MF mkmf(int i,float f){ struct MF s; s.i=i; s.f=f; return s; }
static struct FM mkfm(float f,int i){ struct FM s; s.f=f; s.i=i; return s; }
static struct DF mkdf(double d,int i){ struct DF s; s.d=d; s.i=i; return s; }
static struct FF mkff(float a,float b){ struct FF s; s.a=a; s.b=b; return s; }
static int sum_outer(struct Outer o){ return o.in.v+o.w; }
static struct Outer mkouter(int x){ struct Outer o; o.in.v=x; o.w=x*2; return o; }
void _start(void){
 CHECK(sizeof(struct S1)==1);
 CHECK(sizeof(struct S2)==2);
 CHECK(sizeof(struct S3)==3);
 CHECK(sizeof(struct S4)==4);
 CHECK(sizeof(struct S4f)==4);
 CHECK(sizeof(struct S8)==8);
 CHECK(sizeof(struct S8ll)==8);
 CHECK(sizeof(struct S16)==16);
 CHECK(sizeof(struct S24)==24);
 CHECK(sizeof(struct MF)==8);
 CHECK(sizeof(struct FM)==8);
 CHECK(sizeof(struct DF)==16);
 CHECK(sizeof(struct FF)==8);
 CHECK(sizeof(struct Outer)==8);
 CHECK(mk1('A').c=='A');
 CHECK(mk2(-12345).s==-12345);
 struct S3 s3=mk3(1,2,3);
 CHECK(s3.a==1 && s3.b==2 && s3.c==3);
 CHECK(mk4(-77).i==-77);
 CHECK(mk4f(2.5f).f==2.5f);
 struct S8 s8=mk8(10);
 CHECK(s8.a==10 && s8.b==11);
 CHECK(mk8ll(5000000000LL).v==5000000000LL);
 struct S16 s16=mk16(20);
 CHECK(s16.a+s16.b+s16.c+s16.d==86);
 struct S24 s24=mk24(100);
 CHECK(s24.a[0]==100 && s24.a[5]==105);
 struct MF mf=mkmf(7,1.5f);
 CHECK(mf.i==7 && mf.f==1.5f);
 struct FM fm=mkfm(3.25f,-9);
 CHECK(fm.f==3.25f && fm.i==-9);
 struct DF df=mkdf(4.5,11);
 CHECK(df.d==4.5 && df.i==11);
 struct FF ff=mkff(1.25f,2.75f);
 CHECK(ff.a==1.25f && ff.b==2.75f);
 CHECK(sum_outer(mkouter(6))==18);
 struct Outer o=mkouter(21);
 CHECK(o.in.v==21 && o.w==42);
 struct S8 chain=mk8(1);
 chain.b+=100;
 CHECK(chain.a==1 && chain.b==102);
 ex(fails);
}
