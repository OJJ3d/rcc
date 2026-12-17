#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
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
