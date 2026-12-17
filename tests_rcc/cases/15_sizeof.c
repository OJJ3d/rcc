#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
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
