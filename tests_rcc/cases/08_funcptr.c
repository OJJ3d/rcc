#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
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
