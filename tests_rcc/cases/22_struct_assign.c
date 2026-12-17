#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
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
