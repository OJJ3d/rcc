static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
static int add2(int a,int b){ return a+b; }
static int sub2(int a,int b){ return a-b; }
static int mul2(int a,int b){ return a*b; }
static int sq1(int a){ return a*a; }
static int inc1(int a){ return a+1; }
static int dec1(int a){ return a-1; }
struct Op{int id; int (*fn)(int,int);};
struct Machine{int state; int (*step)(struct Machine*);};
static int step_inc(struct Machine *m){ m->state+=10; return m->state; }
static int step_dec(struct Machine *m){ m->state-=3; return m->state; }
static int step_dbl(struct Machine *m){ m->state*=2; return m->state; }
static int apply_op(struct Op *op,int a,int b){ return op->fn(a,b); }
static int (*chooser(int which))(int){ return which==0 ? sq1 : (which==1 ? inc1 : dec1); }
void _start(void){
 struct Op ops[3]={{1,add2},{2,sub2},{3,mul2}};
 CHECK(ops[0].fn(7,3)==10);
 CHECK(ops[1].fn(7,3)==4);
 CHECK(ops[2].fn(7,3)==21);
 CHECK(apply_op(&ops[2],6,7)==42);
 int total=0;
 for(int i=0;i<3;i++) total+=ops[i].fn(10,5);
 CHECK(total==70);
 struct Machine ma[3]={{5,step_inc},{5,step_dec},{7,step_dbl}};
 CHECK(ma[0].step(&ma[0])==15 && ma[0].state==15);
 CHECK(ma[1].step(&ma[1])==2 && ma[1].state==2);
 CHECK(ma[2].step(&ma[2])==14 && ma[2].state==14);
 ma[2].step(&ma[2]);
 CHECK(ma[2].state==28);
 int (*table[3])(int)={sq1,inc1,dec1};
 CHECK(table[0](9)==81);
 CHECK(table[1](41)==42);
 CHECK(table[2](42)==41);
 int s=0;
 for(int i=0;i<3;i++) s+=table[i](10);
 CHECK(s==120);
 int (*fp)(int)=table[0];
 CHECK(fp(12)==144);
 CHECK(chooser(0)(9)==81);
 CHECK(chooser(1)(9)==10);
 CHECK(chooser(2)(9)==8);
 struct Op *opp=&ops[1];
 CHECK(opp->fn(100,58)==42);
 ops[1].fn=mul2;
 CHECK(ops[1].fn(6,7)==42 && ops[1].id==2);
 int idx=2;
 CHECK(ops[idx].fn(3,11)==33);
 ex(fails);
}
