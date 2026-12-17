#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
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
