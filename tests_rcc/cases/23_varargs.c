#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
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
