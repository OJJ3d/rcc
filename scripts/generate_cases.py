#!/usr/bin/env python3
"""Generate the freestanding differential test cases under tests_rcc/cases/.

Each case is self-contained: it defines _start, exits via the inline-asm
exit syscall, and exits with the number of failed checks (0 = pass).
Run with: python3 scripts/generate_cases.py  (from the rcc directory)
"""
import pathlib

PROLOG = r'''#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
'''

CASES = {}

CASES["01_arith.c"] = r'''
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
'''

CASES["02_compare.c"] = r'''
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
'''

CASES["03_pointers.c"] = r'''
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
'''

CASES["04_arrays.c"] = r'''
static int sum_arr(int *a,int n){ int s=0; for(int i=0;i<n;i++) s+=a[i]; return s; }
void _start(void){
 int a[5]={1,2,3};
 CHECK(a[3]==0 && a[4]==0);
 CHECK(sum_arr(a,5)==6);
 CHECK(sizeof(a)==20);
 int *q=a; CHECK(sizeof(q)==sizeof(void*));
 int m[2][3]={{1,2,3},{4,5,6}};
 CHECK(m[1][2]==6);
 int total=0; for(int i=0;i<2;i++) for(int j=0;j<3;j++) total+=m[i][j];
 CHECK(total==21);
 int e[2][3]={1,2,3,4,5,6};
 CHECK(e[0][2]==3 && e[1][0]==4 && e[1][2]==6);
 int t[2][2][2]={{{1,2},{3,4}},{{5,6},{7,8}}};
 CHECK(t[1][0][1]==6);
 int tsum=0; for(int i=0;i<2;i++) for(int j=0;j<2;j++) for(int k=0;k<2;k++) tsum+=t[i][j][k];
 CHECK(tsum==36);
 CHECK(*(a+2)==3);
 CHECK(2[a]==3);
 char s[]="abc";
 CHECK(s[0]=='a' && s[2]=='c' && s[3]==0);
 int partial[3][2]={{1},{2}};
 CHECK(partial[0][1]==0 && partial[1][1]==0 && partial[2][0]==0);
 CHECK(a[1]==2);
 ex(fails);
}
'''

CASES["05_structs.c"] = r'''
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
'''

CASES["06_unions.c"] = r'''
union U{int i; float f; unsigned char b[4]; short s[2];};
struct HasU{int tag; union U u;};
void _start(void){
 union U u; u.i=0x01020304;
 CHECK(u.b[0]==0x04 && u.b[1]==0x03 && u.b[3]==0x01);
 CHECK(u.s[0]==0x0304);
 u.f=1.0f;
 CHECK(u.f==1.0f);
 CHECK(u.i==0x3f800000);
 union U arr[2];
 arr[0].i=5; arr[1].i=7;
 CHECK(arr[0].i+arr[1].i==12);
 struct HasU h; h.tag=2; h.u.i=33;
 CHECK(h.tag==2 && h.u.i==33);
 h.u.b[0]=0x2A;
 CHECK(sizeof(union U)==4);
 union U z; z.i=0; z.b[3]=0x7F;
 CHECK(z.i==0x7f000000);
 ex(fails);
}
'''

CASES["07_enum.c"] = r'''
enum Color{RED,GREEN=5,BLUE,NEG=-3,BIG=100};
enum Small{A1=1,A2=2};
void _start(void){
 CHECK(RED==0); CHECK(GREEN==5); CHECK(BLUE==6); CHECK(NEG==-3); CHECK(BIG==100);
 CHECK(NEG<RED); CHECK(BLUE>GREEN); CHECK(BIG>BLUE);
 CHECK(A1==1 && A2==2);
 enum Color c=BLUE; CHECK(c==6);
 c=GREEN; CHECK(c==5);
 int arr[]={[GREEN]=20,[RED]=10};
 CHECK(arr[5]==20); CHECK(arr[0]==10); CHECK(arr[1]==0);
 CHECK(sizeof(arr)==6*sizeof(int));
 int sum=RED+GREEN+BLUE+NEG+BIG;
 CHECK(sum==108);
 ex(fails);
}
'''

CASES["08_funcptr.c"] = r'''
static int cmp_asc(const void *a,const void *b){ int x=*(const int*)a; int y=*(const int*)b; return (x>y)-(x<y); }
static int cmp_desc(const void *a,const void *b){ int x=*(const int*)a; int y=*(const int*)b; return (y>x)-(y<x); }
static void isort(int *a,int n,int (*cmp)(const void*,const void*)){
 for(int i=0;i<n;i++) for(int j=0;j+1<n-i;j++) if(cmp(&a[j],&a[j+1])>0){ int t=a[j]; a[j]=a[j+1]; a[j+1]=t; }
}
static int fib(int n){ if(n<2) return n; return fib(n-1)+fib(n-2); }
static int is_even(int n);
static int is_odd(int n){ return n==0?0:is_even(n-1); }
static int is_even(int n){ return n==0?1:is_odd(n-1); }
static int add2(int a,int b){ return a+b; }
static int sub2(int a,int b){ return a-b; }
static int mul2(int a,int b){ return a*b; }
void _start(void){
 int a[4]={5,2,9,1};
 isort(a,4,cmp_asc);
 CHECK(a[0]==1 && a[1]==2 && a[2]==5 && a[3]==9);
 int b[4]={5,2,9,1};
 isort(b,4,cmp_desc);
 CHECK(b[0]==9 && b[1]==5 && b[2]==2 && b[3]==1);
 CHECK(fib(15)==610);
 CHECK(is_even(10)==1 && is_odd(10)==0 && is_odd(7)==1 && is_even(7)==0);
 int (*ops[3])(int,int)={add2,sub2,mul2};
 CHECK(ops[0](7,3)==10 && ops[1](7,3)==4 && ops[2](7,3)==21);
 int (*fp)(int,int)=add2;
 CHECK(fp(2,3)==5);
 CHECK(add2(40,2)==42);
 ex(fails);
}
'''

CASES["09_switch.c"] = r'''
static int classify(int x){
 int r=0;
 switch(x){
  case 1: r+=1;
  case 2: r+=10; break;
  case 3: r=20; break;
  case 4 ... 6: r=40; break;
  default: r=99; break;
 }
 return r;
}
void _start(void){
 CHECK(classify(1)==11);
 CHECK(classify(2)==10);
 CHECK(classify(3)==20);
 CHECK(classify(4)==40);
 CHECK(classify(5)==40);
 CHECK(classify(6)==40);
 CHECK(classify(99)==99);
 int total=0;
 for(int i=0;i<4;i++){
  switch(i){
   case 0: total+=1; break;
   case 1: total+=2;
   case 2: total+=4; break;
   default: total+=8; break;
  }
 }
 CHECK(total==19);
 int v=5; int r=0;
 switch(v){
  case 10 ... 12: r=1; break;
  case 5: r=2; break;
  default: r=3; break;
 }
 CHECK(r==2);
 ex(fails);
}
'''

CASES["10_goto.c"] = r'''
void _start(void){
 int hits=0;
 goto skip;
 hits=100;
skip:
 hits+=1;
 CHECK(hits==1);
 int i=0;
loop:
 if(i>=5) goto done;
 i++;
 goto loop;
done:
 CHECK(i==5);
 int state=0;
 goto mid;
 state=1;
mid:
 state+=2;
 CHECK(state==2);
 int ok=0;
 {
  int tmp=1;
  if(tmp) goto out;
  ok=99;
 out:
  ok=tmp;
 }
 CHECK(ok==1);
 goto finish;
finish:
 CHECK(i==5);
 ex(fails);
}
'''

CASES["11_strings.c"] = r'''
static int slen(const char *s){ int n=0; while(s[n]) n++; return n; }
static int seq(const char *a,const char *b){ int i=0; while(a[i] && a[i]==b[i]) i++; return a[i]==b[i]; }
void _start(void){
 CHECK('a'==97);
 CHECK('\n'==10);
 CHECK('\0'==0);
 CHECK('\x41'==65);
 CHECK('\101'==65);
 CHECK('ab'==24930);
 CHECK(L'a'==97);
 CHECK(L'\n'==10);
 const char *s="hel" "lo";
 CHECK(seq(s,"hello"));
 CHECK(slen(s)==5);
 const char *e="a\tb\n";
 CHECK(slen(e)==4);
 CHECK(e[1]==9);
 CHECK(e[3]==10);
 CHECK(slen("")==0);
 CHECK(L"ab"[0]==97 && L"ab"[1]==98 && L"ab"[2]==0);
 CHECK(seq("abc","abc"));
 CHECK(!seq("abc","abd"));
 CHECK(!seq("abc","abcd"));
 char buf[]="xyz";
 CHECK(buf[3]==0);
 buf[0]='X';
 CHECK(seq(buf,"Xyz"));
 CHECK(slen("a" "b" "c")==3);
 ex(fails);
}
'''

CASES["12_globalinit.c"] = r'''
struct Pt{int x; int y;};
struct Nest{struct Pt p; int z;};
int g1=42;
int garr[3]={1,2,3};
int gpart[4]={9};
struct Pt gp={.x=3,.y=4};
struct Nest gn={{5,6},7};
struct Nest gn2={.p={.x=8,.y=9},.z=10};
char gstr[]="hello";
const char *gptr="world";
char gmat[2][4]={"ab","cd"};
int gflat[2][3]={1,2,3,4,5,6};
static int zg;
const int table[3]={30,20,10};
int gneg=-17;
void _start(void){
 CHECK(g1==42);
 CHECK(garr[0]==1 && garr[2]==3);
 CHECK(gpart[0]==9 && gpart[1]==0 && gpart[3]==0);
 CHECK(gp.x==3 && gp.y==4);
 CHECK(gn.p.x==5 && gn.p.y==6 && gn.z==7);
 CHECK(gn2.p.x==8 && gn2.p.y==9 && gn2.z==10);
 CHECK(gstr[0]=='h' && gstr[4]=='o' && gstr[5]==0);
 CHECK(gptr[0]=='w' && gptr[4]=='d');
 CHECK(gmat[1][0]=='c' && gmat[0][1]=='b');
 CHECK(gflat[1][2]==6 && gflat[0][1]==2);
 CHECK(zg==0);
 CHECK(table[1]==20);
 CHECK(gneg==-17);
 ex(fails);
}
'''

CASES["13_staticlocal.c"] = r'''
static int counter(void){ static int c; c++; return c; }
static int arrfn(void){ static int a[3]={1,2,3}; a[0]++; return a[0]; }
static int hidden(void){ static int v=40; v+=2; return v; }
void _start(void){
 CHECK(counter()==1);
 CHECK(counter()==2);
 CHECK(arrfn()==2);
 CHECK(counter()==3);
 CHECK(arrfn()==3);
 CHECK(hidden()==42);
 CHECK(hidden()==44);
 CHECK(counter()==4);
 ex(fails);
}
'''

CASES["14_typedef.c"] = r'''
typedef int myint;
typedef struct {int x; int y;} Point;
typedef int *intptr;
typedef unsigned long myulong;
typedef int (*opfn)(int,int);
static int addi(int a,int b){ return a+b; }
typedef int T;
void _start(void){
 myint v=5;
 Point p={3,4};
 intptr ip=&v;
 *ip=6;
 CHECK(v==6);
 CHECK(p.x+p.y==7);
 myulong u=7;
 CHECK(u==7);
 opfn f=addi;
 CHECK(f(2,3)==5);
 {
  int T=9;
  CHECK(T==9);
 }
 T after=3;
 CHECK(after==3);
 {
  typedef char myint;
  CHECK(sizeof(myint)==1);
 }
 CHECK(sizeof(myint)==sizeof(int));
 typedef int *intptr2;
 intptr2 q=&v;
 CHECK(*q==6);
 ex(fails);
}
'''

CASES["15_sizeof.c"] = r'''
#include <stddef.h>
#include <stdalign.h>
struct S{char c; int i; double d;};
struct Pad{char c; int i;};
struct MPad{char c; double d;};
union UU{char c; double d;};
void _start(void){
 CHECK(sizeof(char)==1);
 CHECK(sizeof(short)==2);
 CHECK(sizeof(int)==4);
 CHECK(sizeof(long long)==8);
 CHECK(sizeof(float)==4);
 CHECK(sizeof(double)==8);
 CHECK(sizeof(long)==sizeof(void*));
 CHECK(sizeof(int[5])==20);
 int a[7];
 CHECK(sizeof(a)==28);
 CHECK(sizeof("abc")==4);
 CHECK(_Alignof(char)==1);
 CHECK(_Alignof(int)==4);
 CHECK(_Alignof(double)==(sizeof(void*)==8?8:4));
 CHECK(alignof(int)==4);
 CHECK(alignof(double)==_Alignof(double));
 CHECK(offsetof(struct S,i)==4);
 CHECK(offsetof(struct S,d)==8);
 CHECK(offsetof(struct Pad,i)==4);
 CHECK(sizeof(struct Pad)==8);
 if(sizeof(void*)==8) CHECK(sizeof(struct MPad)==16); else CHECK(sizeof(struct MPad)==12);
 CHECK(sizeof(union UU)==_Alignof(union UU));
 CHECK(_Alignof(struct S)==_Alignof(double));
 CHECK(sizeof(struct S)==(sizeof(void*)==8?16:12));
 ex(fails);
}
'''

CASES["16_typeof.c"] = r'''
void _start(void){
 int ix=5;
 typeof(ix) a=42;
 CHECK(a==42);
 typeof(ix+1) b=7;
 CHECK(b==7);
 double dx=0.0;
 typeof(dx) d=2.5;
 CHECK(d==2.5);
 int arr[5];
 typeof(arr) arr2;
 CHECK(sizeof(arr2)==sizeof(arr));
 arr2[0]=9;
 CHECK(arr2[0]==9);
 int *p=&ix;
 typeof(p) q=p;
 CHECK(*q==5);
 int i=3;
 typeof(i++) t=10;
 CHECK(i==3);
 CHECK(t==10);
 const int ci=1;
 typeof(ci) ci2=2;
 CHECK(ci2==2);
 CHECK(sizeof(typeof(1LL))==8);
 CHECK(sizeof(typeof('a'))==sizeof(int));
 ex(fails);
}
'''

CASES["17_stmt_expr.c"] = r'''
#define MAX(a,b) ({ int _a=(a); int _b=(b); _a>_b?_a:_b; })
#define INCR(x) ({ int _v=(x); _v+1; })
void _start(void){
 int x=3;
 int y=({int t=x+4; t*2;});
 CHECK(y==14);
 CHECK(MAX(3,7)==7);
 CHECK(MAX(9,2)==9);
 int i=5;
 CHECK(MAX(i,3)==5);
 CHECK(i==5);
 CHECK(INCR(10)==11);
 int r=({int a=1; int b=2; a+b;});
 CHECK(r==3);
 CHECK((({5;}))+1==6);
 int calls=0;
 int m=MAX(calls++, 10);
 CHECK(m==10);
 CHECK(calls==1);
 ex(fails);
}
'''

CASES["18_compoundlit.c"] = r'''
struct P{int x; int y;};
static int sum3(int *a){ return a[0]+a[1]+a[2]; }
void _start(void){
 int v=(int[]){10,20,30}[1];
 CHECK(v==20);
 struct P p=(struct P){3,4};
 CHECK(p.x==3 && p.y==4);
 int *q=(int[]){7,8,9};
 CHECK(q[2]==9);
 q[0]=70;
 CHECK(q[0]==70);
 struct P *pp=&(struct P){1,2};
 CHECK(pp->y==2);
 struct P *mp=&(struct P){5,6};
 mp->x=9;
 CHECK(mp->x==9);
 double d=(double[]){0.5,1.5}[1];
 CHECK(d==1.5);
 char *cp=(char[]){'h','i',0};
 CHECK(cp[0]=='h' && cp[1]=='i');
 CHECK(sum3((int[]){1,2,3})==6);
 CHECK(((int[]){42})[0]==42);
 ex(fails);
}
'''

CASES["19_ternary.c"] = r'''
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
'''

CASES["20_comma_shortcircuit.c"] = r'''
static int calls;
static int side(int v){ calls++; return v; }
void _start(void){
 int a=0;
 int r=(a=5,a+1);
 CHECK(r==6 && a==5);
 CHECK((1,2,3)==3);
 calls=0;
 CHECK((0 && side(1))==0);
 CHECK(calls==0);
 CHECK((1 || side(1))==1);
 CHECK(calls==0);
 CHECK((1 && side(7))==1);
 CHECK(calls==1);
 CHECK((0 || side(0))==0);
 CHECK(calls==2);
 CHECK((5 && 3)==1);
 CHECK((5 || 0)==1);
 CHECK((0 || 0)==0);
 CHECK((2 && 0)==0);
 int i=0;
 int s=(i=1, i+=2, i*10);
 CHECK(s==30 && i==3);
 ex(fails);
}
'''

CASES["21_incdec.c"] = r'''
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
'''

CASES["22_struct_assign.c"] = r'''
struct Small{int a; int b;};
struct Med{int a; int b; int c;};
static struct Small make_small(int x){ struct Small s; s.a=x; s.b=x+1; return s; }
static struct Med make_med(int x){ struct Med s; s.a=x; s.b=x+1; s.c=x+2; return s; }
static int sum_small(struct Small s){ return s.a+s.b; }
static void fill_small(struct Small *s,int x){ s->a=x; s->b=x+10; }
void _start(void){
 struct Small s1={3,4};
 struct Small s2=s1;
 s2.a=99;
 CHECK(s1.a==3 && s2.a==99);
 struct Small s3=make_small(10);
 CHECK(s3.a==10 && s3.b==11);
 CHECK(sum_small(s3)==21);
 struct Med m=make_med(5);
 CHECK(m.a+m.b+m.c==18);
 struct Small t;
 fill_small(&t,1);
 CHECK(t.a==1 && t.b==11);
 struct Small arr[2]={{1,2},{3,4}};
 struct Small tmp=arr[0];
 arr[0]=arr[1];
 arr[1]=tmp;
 CHECK(arr[0].a==3 && arr[1].a==1);
 struct Med m1={1,2,3};
 struct Med m2=m1;
 m2.c=30;
 CHECK(m1.c==3 && m2.c==30);
 ex(fails);
}
'''

CASES["23_varargs.c"] = r'''
#include <stdarg.h>
#include <stddef.h>
static int vsum(int n,...){
 va_list ap; va_start(ap,n);
 int s=0;
 for(int i=0;i<n;i++) s+=va_arg(ap,int);
 va_end(ap);
 return s;
}
static long vsum_long(int n,...){
 va_list ap; va_start(ap,n);
 long s=0;
 for(int i=0;i<n;i++) s+=va_arg(ap,long);
 va_end(ap);
 return s;
}
static int vdouble(int n,...){
 va_list ap; va_start(ap,n);
 double s=0.0;
 for(int i=0;i<n;i++) s+=va_arg(ap,double);
 va_end(ap);
 return (int)(s*2);
}
static int vcount_str(const char *first,...){
 va_list ap; va_start(ap,first);
 int n=1;
 const char *s=first;
 while(s){
  s=va_arg(ap,const char*);
  if(s) n++;
 }
 va_end(ap);
 return n;
}
static int vcopy_sum(int n,...){
 va_list ap; va_start(ap,n);
 va_list aq; va_copy(aq,ap);
 int s1=0; int s2=0;
 for(int i=0;i<n;i++) s1+=va_arg(ap,int);
 for(int i=0;i<n;i++) s2+=va_arg(aq,int);
 va_end(ap); va_end(aq);
 return s1==s2?s1:-1;
}
void _start(void){
 CHECK(vsum(4,1,2,3,4)==10);
 CHECK(vsum(0)==0);
 CHECK(vsum_long(3,1000000L,2000000L,-500000L)==2500000L);
 CHECK(vsum(3,(short)5,(char)2,10)==17);
 CHECK(vdouble(3,0.5,1.5,2.0)==8);
 CHECK(vcount_str("a","bb","ccc",(const char*)0)==3);
 CHECK(vcount_str("only",(const char*)0)==1);
 CHECK(vcopy_sum(3,5,6,7)==18);
 ex(fails);
}
'''

CASES["24_float.c"] = r'''
void _start(void){
 float f=1.5f+2.25f;
 CHECK(f==3.75f);
 double d=0.25*4.0;
 CHECK(d==1.0);
 CHECK(2.5f>2.25f);
 CHECK(1.0==1.0f);
 CHECK((int)3.99f==3);
 CHECK((int)-3.99==-3);
 CHECK((int)3.99==3);
 CHECK((float)16777217==16777216.0f);
 double dd=(double)3;
 CHECK(dd==3.0);
 CHECK(1e2==100.0);
 CHECK(0x1p-2==0.25);
 float prod=1.5f*2.0f;
 CHECK(prod==3.0f);
 CHECK((double)(1.0f/2.0f)==0.5);
 volatile double zero=0.0;
 double inf=1.0/zero;
 CHECK(inf>1e308);
 double nan=zero/zero;
 CHECK(nan!=nan);
 CHECK(!(nan==nan));
 double neg=-0.5;
 CHECK(neg<0.0);
 CHECK((int)(neg*4)==-2);
 float f2=(float)0.1;
 CHECK(f2>0.09f && f2<0.11f);
 CHECK((int)-0.9==0);
 CHECK(0.5+0.25==0.75);
 float half=1.0f/2.0f;
 CHECK(half==0.5f);
 ex(fails);
}
'''

CASES["25_bool.c"] = r'''
#include <stdbool.h>
void _start(void){
 _Bool b=5; CHECK(b==1);
 b=0; CHECK(b==0);
 b=2; CHECK(b==1);
 bool t=true; bool f=false;
 CHECK(t==1 && f==0);
 bool c=(3>2);
 CHECK(c);
 _Bool arr[3];
 arr[0]=9; arr[1]=0; arr[2]=-3;
 CHECK(arr[0]==1 && arr[1]==0 && arr[2]==1);
 CHECK(sizeof(_Bool)==1);
 _Bool inc=1; inc++;
 CHECK(inc==1);
 bool nb=!true;
 CHECK(nb==0);
 bool from_int=42;
 CHECK(from_int==1);
 ex(fails);
}
'''

CASES["26_int128.c"] = r'''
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
'''

CASES["27_designated.c"] = r'''
struct Pt{int x; int y; int z;};
struct Wrap{struct Pt p; int tag;};
void _start(void){
 struct Pt p={.z=3,.x=1};
 CHECK(p.x==1 && p.y==0 && p.z==3);
 int a[10]={[3]=99,[7]=77};
 CHECK(a[3]==99 && a[7]==77 && a[0]==0 && a[9]==0);
 char s[6]={[5]='x',[0]='a'};
 CHECK(s[0]=='a' && s[5]=='x' && s[1]==0);
 struct Wrap w={.tag=9,.p={.y=2,.x=1}};
 CHECK(w.tag==9 && w.p.x==1 && w.p.y==2 && w.p.z==0);
 int m[3][3]={[1][1]=55};
 CHECK(m[1][1]==55 && m[0][0]==0);
 struct Pt arr[3]={[2]={3,4,5}};
 CHECK(arr[2].x==3 && arr[2].z==5 && arr[0].x==0);
 int b[]={[2]=5,[0]=1};
 CHECK(b[0]==1 && b[1]==0 && b[2]==5);
 ex(fails);
}
'''

CASES["28_vla.c"] = r'''
static int sumv(int n,int a[n]){ int s=0; for(int i=0;i<n;i++) s+=a[i]; return s; }
void _start(void){
 int n=5;
 int a[n];
 for(int i=0;i<n;i++) a[i]=i;
 CHECK(sumv(n,a)==10);
 CHECK(sizeof(a)==5*sizeof(int));
 int rows=2; int cols=3;
 int m[rows][cols];
 for(int i=0;i<rows;i++) for(int j=0;j<cols;j++) m[i][j]=i*10+j;
 CHECK(m[1][2]==12);
 {
  int n2=3;
  int b[n2];
  b[0]=7; b[1]=8; b[2]=9;
  CHECK(sumv(n2,b)==24);
 }
 int c[4];
 c[3]=44;
 CHECK(c[3]==44 && sizeof(c)==16);
 int dyn=2;
 int e[dyn+2];
 e[3]=33;
 CHECK(e[3]==33 && sizeof(e)==16);
 ex(fails);
}
'''

CASES["29_asm.c"] = r'''
void _start(void){
 int out=0;
 int a=20; int b=22;
 __asm__ volatile("addl %2, %0":"=r"(out):"0"(a),"r"(b));
 CHECK(out==42);
 int x=5;
 __asm__ volatile("incl %0":"+m"(x));
 CHECK(x==6);
 int y=0;
 __asm__ volatile("movl $7, %0":"+m"(y));
 CHECK(y==7);
 int z=10;
 __asm__ volatile("subl %2, %0":"=r"(z):"0"(z),"r"(3));
 CHECK(z==7);
 int w=0;
 __asm__ volatile("xorl %2, %0":"=r"(w):"r"(w),"r"(255));
 CHECK(w==255);
 int mvar=1;
 __asm__ volatile("":::"memory");
 mvar=2;
 CHECK(mvar==2);
 int q=100;
 __asm__ volatile("addl $5, %0":"+r"(q));
 CHECK(q==105);
 ex(fails);
}
'''

CASES["30_mem.c"] = r'''
static void *t_memcpy(void *d,const void *s,int n){
 unsigned char *dd=(unsigned char*)d;
 const unsigned char *ss=(const unsigned char*)s;
 for(int i=0;i<n;i++) dd[i]=ss[i];
 return d;
}
static void *t_memmove(void *d,const void *s,int n){
 unsigned char *dd=(unsigned char*)d;
 const unsigned char *ss=(const unsigned char*)s;
 if(dd==ss) return d;
 if(dd<ss){ for(int i=0;i<n;i++) dd[i]=ss[i]; }
 else { for(int i=n-1;i>=0;i--) dd[i]=ss[i]; }
 return d;
}
static void *t_memset(void *d,int v,int n){
 unsigned char *dd=(unsigned char*)d;
 for(int i=0;i<n;i++) dd[i]=(unsigned char)v;
 return d;
}
static int t_strlen(const char *s){ int n=0; while(s[n]) n++; return n; }
void _start(void){
 char dst[16];
 const char *src="hello";
 void *rc=t_memcpy(dst,src,6);
 CHECK(rc==(void*)dst);
 CHECK(dst[0]=='h' && dst[4]=='o' && dst[5]==0);
 CHECK(t_strlen(dst)==5);
 t_memset(dst,'A',5);
 dst[5]=0;
 CHECK(dst[0]=='A' && dst[4]=='A');
 char mv[8]="abcdef";
 t_memmove(mv+2,mv,4);
 CHECK(mv[2]=='a' && mv[3]=='b' && mv[4]=='c' && mv[5]=='d');
 char mv2[8]="abcdef";
 t_memmove(mv2,mv2+2,4);
 CHECK(mv2[0]=='c' && mv2[1]=='d' && mv2[3]=='f');
 char mb[4];
 t_memset(mb,0x1FF,2);
 CHECK((unsigned char)mb[0]==255 && (unsigned char)mb[1]==255);
 CHECK(t_strlen("")==0);
 CHECK(t_strlen("a\tb")==3);
 char exact[6];
 t_memcpy(exact,"xyzzy",6);
 CHECK(exact[0]=='x' && exact[5]==0);
 t_memset(dst,0,16);
 CHECK(dst[0]==0 && dst[15]==0);
 ex(fails);
}
'''

CASES["31_preproc.c"] = r'''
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
'''

CASES["32_static_assert.c"] = r'''
_Static_assert(sizeof(int)==4,"int size");
_Static_assert(sizeof(char)==1,"char size");
struct SA{char c; int i;};
_Static_assert(sizeof(struct SA)==8,"sa size");
_Static_assert(sizeof(long long)==8,"ll size");
void _start(void){
 _Static_assert(1,"ok");
 _Static_assert(sizeof(long long)==8,"ll in fn");
 CHECK(sizeof(struct SA)==8);
 CHECK(1);
 ex(fails);
}
'''

CASES["33_generic.c"] = r'''
void _start(void){
 int i=5; unsigned u=5; double d=5.0; char c=5; int *p=&i;
 CHECK(_Generic(i,int:1,default:0)==1);
 CHECK(_Generic(u,unsigned int:2,default:0)==2);
 CHECK(_Generic(d,double:3,default:0)==3);
 CHECK(_Generic(p,int*:4,void*:5,default:0)==4);
 CHECK(_Generic(c,char:6,default:0)==6);
 CHECK(_Generic(1.0f,float:7,default:0)==7);
 int j=0;
 int g=_Generic(j++,int:10,default:20);
 CHECK(g==10 && j==0);
 CHECK(_Generic(5L,long:8,int:9,default:0)==8);
 CHECK(_Generic(i,long:11,int:12,default:0)==12);
 ex(fails);
}
'''

CASES["34_goto_computed.c"] = r'''
void _start(void){
 int hits=0;
 void *tab[]={&&la,&&lb};
 goto *tab[1];
la:
 hits+=1;
 goto done;
lb:
 hits+=10;
 goto done;
done:
 CHECK(hits==10);
 int total=0;
 int idx=0;
 void *tab2[]={&&bump1,&&bump10};
dispatch:
 goto *tab2[idx];
bump1:
 total+=1;
 goto after;
bump10:
 total+=10;
 goto after;
after:
 idx++;
 if(idx<2) goto dispatch;
 CHECK(total==11);
 ex(fails);
}
'''

CASES["35_control.c"] = r'''
void _start(void){
 int s=0;
 for(int i=1;i<=10;i++) s+=i;
 CHECK(s==55);
 int j=0;
 while(j<3) j++;
 CHECK(j==3);
 int k=0;
 do { k++; } while(0);
 CHECK(k==1);
 int t=0;
 for(int i=0;i<10;i++){
  if(i==3) continue;
  if(i==6) break;
  t+=i;
 }
 CHECK(t==12);
 int n=0;
 for(;;){ n++; if(n>=4) break; }
 CHECK(n==4);
 int e=0;
 for(int i=0;;i++){ if(i>=3) break; e+=2; }
 CHECK(e==6);
 int pairs=0;
 for(int i=0;i<3;i++) for(int j=0;j<3;j++) pairs++;
 CHECK(pairs==9);
 int m=0;
 while(1){ m++; if(m>=7) break; }
 CHECK(m==7);
 ex(fails);
}
'''


def main():
    out = pathlib.Path(__file__).resolve().parent.parent / "tests_rcc" / "cases"
    out.mkdir(parents=True, exist_ok=True)
    for name in sorted(CASES):
        text = CASES[name].lstrip("\n")
        path = out / name
        with open(path, "w", newline="\n") as f:
            f.write(PROLOG)
            f.write(text)
            if not text.endswith("\n"):
                f.write("\n")
    print("wrote %d cases to %s" % (len(CASES), out))


if __name__ == "__main__":
    main()
