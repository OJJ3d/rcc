static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
static int streq(const char *a,const char *b){
 int i=0;
 while(a[i] && b[i]){ if(a[i]!=b[i]) return 0; i++; }
 return a[i]==b[i];
}
#define CAT_(a,b) a##b
#define CAT(a,b) CAT_(a,b)
#define STR_(x) #x
#define STR(x) STR_(x)
#define COLORS(X) X(RED,100) X(GREEN,200) X(BLUE,300) X(GOLD,400)
#define ENUM_ENTRY(name,val) COLOR_##name=val,
enum Color{ COLORS(ENUM_ENTRY) COLOR_COUNT };
#define NAME_ENTRY(name,val) #name,
static const char *color_names[]={ COLORS(NAME_ENTRY) };
#define VAL_ENTRY(name,val) val,
static const int color_vals[]={ COLORS(VAL_ENTRY) };
#define OPS(X) X(add_,2) X(mul_,3) X(sq_,0)
#define DEF_FN(prefix,op) static int CAT(fn_,prefix)(int a){ return a*3+op; }
OPS(DEF_FN)
#define FNPTR(prefix,op) CAT(fn_,prefix),
static int (*op_fns[])(int)={ OPS(FNPTR) };
#define FIELDS(X) X(int,alpha) X(double,beta) X(char,gamma)
#define FIELD(type,name) type name;
struct Gen{ FIELDS(FIELD) };
#define CASE_ENTRY(name,val) case COLOR_##name: return val;
static int color_score(int c){
 switch(c){ COLORS(CASE_ENTRY) default: return -1; }
}
void _start(void){
 CHECK(COLOR_RED==100 && COLOR_GREEN==200 && COLOR_BLUE==300 && COLOR_GOLD==400);
 CHECK(COLOR_COUNT>400);
 CHECK(streq(color_names[0],"RED"));
 CHECK(streq(color_names[1],"GREEN"));
 CHECK(streq(color_names[2],"BLUE"));
 CHECK(streq(color_names[3],"GOLD"));
 CHECK(color_vals[0]==100 && color_vals[1]==200 && color_vals[2]==300 && color_vals[3]==400);
 int sum=0;
 for(int i=0;i<4;i++) sum+=color_vals[i];
 CHECK(sum==1000);
 CHECK(color_score(COLOR_RED)==100);
 CHECK(color_score(COLOR_GOLD)==400);
 CHECK(color_score(999)==-1);
 CHECK(op_fns[0](10)==32);
 CHECK(op_fns[1](10)==33);
 CHECK(op_fns[2](10)==30);
 CHECK(CAT(fn_,add_)(2)==8);
 int CAT(var_,1)=111;
 int CAT(var_,2)=222;
 CHECK(CAT(var_,1)==111 && CAT(var_,2)==222);
 CAT(var_,1)+=1;
 CHECK(CAT(var_,1)==112);
 CHECK(streq(STR(hello),"hello"));
 CHECK(streq(STR(hello   world),"hello world"));
 CHECK(streq(STR(  spaced  out  ),"spaced out"));
 struct Gen g;
 g.alpha=7; g.beta=2.5; g.gamma='k';
 CHECK(g.alpha==7 && g.beta==2.5 && g.gamma=='k');
 CHECK(sizeof(struct Gen)>=13);
 int idx=2;
 CHECK(streq(color_names[idx],"BLUE"));
 ex(fails);
}
