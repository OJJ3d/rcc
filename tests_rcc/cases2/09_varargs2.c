static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
#include <stdarg.h>
static long long mix_lld(int n,...){
 va_list ap; va_start(ap,n);
 long long a=va_arg(ap,long long);
 double b=va_arg(ap,double);
 long long c=va_arg(ap,long long);
 const char *s=va_arg(ap,const char*);
 va_end(ap);
 return a+(long long)(b*10)+c+(s? (long long)(unsigned char)s[0] : 0);
}
static unsigned long long mix_ull(int n,...){
 va_list ap; va_start(ap,n);
 unsigned long long a=va_arg(ap,unsigned long long);
 int b=va_arg(ap,int);
 unsigned long long c=va_arg(ap,unsigned long long);
 va_end(ap);
 return a+(unsigned long long)b+c;
}
static int midcopy(int n,...){
 va_list ap; va_start(ap,n);
 va_arg(ap,int);
 va_list aq; va_copy(aq,ap);
 int x=va_arg(ap,int);
 int y=va_arg(aq,int);
 int x2=va_arg(ap,int);
 int y2=va_arg(aq,int);
 va_end(ap); va_end(aq);
 return (x==y && x2==y2) ? x+x2 : -1;
}
static int chaincopy(int n,...){
 va_list ap; va_start(ap,n);
 va_list aq; va_copy(aq,ap);
 va_list ar; va_copy(ar,ap);
 int s1=va_arg(ap,int)+va_arg(ap,int);
 int s2=va_arg(aq,int)+va_arg(aq,int);
 int s3=va_arg(ar,int)+va_arg(ar,int);
 va_end(ap); va_end(aq); va_end(ar);
 return (s1==s2 && s2==s3) ? s1 : -1;
}
static int helper_sum(va_list ap,int n){
 int s=0;
 for(int i=0;i<n;i++) s+=va_arg(ap,int);
 return s;
}
static int via_helper(int n,...){
 va_list ap; va_start(ap,n);
 int s=helper_sum(ap,n);
 va_end(ap);
 return s;
}
static int ptrmix(int n,...){
 va_list ap; va_start(ap,n);
 int *p=va_arg(ap,int*);
 double d=va_arg(ap,double);
 long long ll=va_arg(ap,long long);
 va_end(ap);
 return (p?*p:0)+(int)d+(int)ll;
}
void _start(void){
 CHECK(mix_lld(4,100LL,2.5,7LL,"A")==100+25+7+65);
 CHECK(mix_lld(4,-5LL,0.5,5LL,"z")==-5+5+5+122);
 CHECK(mix_ull(3,18446744073709551615ULL-10ULL,5,20ULL)==18446744073709551615ULL+15ULL);
 /* first arg above wraps: (2^64-11)+5+20 = 14 mod 2^64; recompute plainly below */
 CHECK(mix_ull(3,1000ULL,22,3000ULL)==4022ULL);
 CHECK(midcopy(3,111,20,22)==42);
 CHECK(chaincopy(2,30,12)==42);
 CHECK(via_helper(4,1,2,3,4)==10);
 CHECK(via_helper(0)==0);
 int target=37;
 CHECK(ptrmix(3,&target,3.9,2LL)==42);
 CHECK(ptrmix(3,(int*)0,1.0,9LL)==10);
 CHECK(mix_lld(4,0LL,0.0,0LL,(const char*)0)==0);
 ex(fails);
}
