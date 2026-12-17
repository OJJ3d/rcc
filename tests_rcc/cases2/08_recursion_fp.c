static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
struct Parser{const char *p;};
struct Ops{
 int (*expr)(struct Parser*);
 int (*term)(struct Parser*);
 int (*factor)(struct Parser*);
};
static struct Ops ops;
static void skip(struct Parser *ps){ while(*ps->p==' '||*ps->p=='\t') ps->p++; }
static int parse_expr(struct Parser *ps);
static int parse_term(struct Parser *ps){
 int v=ops.factor(ps);
 for(;;){
  skip(ps);
  if(*ps->p=='*'){ ps->p++; v*=ops.factor(ps); }
  else if(*ps->p=='/'){ ps->p++; int d=ops.factor(ps); v/=d; }
  else break;
 }
 return v;
}
static int parse_factor(struct Parser *ps){
 skip(ps);
 if(*ps->p=='('){ ps->p++; int v=ops.expr(ps); skip(ps); if(*ps->p==')') ps->p++; return v; }
 if(*ps->p=='-'){ ps->p++; return -ops.factor(ps); }
 if(*ps->p=='+'){ ps->p++; return ops.factor(ps); }
 int v=0;
 while(*ps->p>='0' && *ps->p<='9'){ v=v*10+(*ps->p-'0'); ps->p++; }
 return v;
}
static int parse_expr(struct Parser *ps){
 int v=ops.term(ps);
 for(;;){
  skip(ps);
  if(*ps->p=='+'){ ps->p++; v+=ops.term(ps); }
  else if(*ps->p=='-'){ ps->p++; v-=ops.term(ps); }
  else break;
 }
 return v;
}
static int eval(const char *s){ struct Parser ps; ps.p=s; return ops.expr(&ps); }
static void byte_copy(void *dst,const void *src,int n){
 unsigned char *d=(unsigned char*)dst; const unsigned char *s=(const unsigned char*)src;
 for(int i=0;i<n;i++) d[i]=s[i];
}
static void myqsort(void *base,int n,int sz,int (*cmp)(const void*,const void*)){
 unsigned char tmp[32];
 for(int i=0;i<n;i++){
  for(int j=0;j+1<n-i;j++){
   unsigned char *a=(unsigned char*)base+j*sz;
   unsigned char *b=a+sz;
   if(cmp(a,b)>0){ byte_copy(tmp,a,sz); byte_copy(a,b,sz); byte_copy(b,tmp,sz); }
  }
 }
}
static int cmp_int_asc(const void *a,const void *b){
 int x=*(const int*)a; int y=*(const int*)b; return (x>y)-(x<y);
}
static int cmp_int_desc(const void *a,const void *b){
 int x=*(const int*)a; int y=*(const int*)b; return (y>x)-(y<x);
}
static int cmp_double_asc(const void *a,const void *b){
 double x=*(const double*)a; double y=*(const double*)b; return (x>y)-(x<y);
}
struct Item{int key; int val;};
static int cmp_item_key(const void *a,const void *b){
 const struct Item *x=(const struct Item*)a; const struct Item *y=(const struct Item*)b;
 return (x->key>y->key)-(x->key<y->key);
}
void _start(void){
 ops.expr=parse_expr; ops.term=parse_term; ops.factor=parse_factor;
 CHECK(eval("2+3*4")==14);
 CHECK(eval("(2+3)*4")==20);
 CHECK(eval("18/3+2*5")==16);
 CHECK(eval("-5+3")==-2);
 CHECK(eval("100-20-5")==75);
 CHECK(eval(" 7 + 8 ")==15);
 CHECK(eval("2*(3+4)-1")==13);
 CHECK(eval("-(2+3)*2")==-10);
 CHECK(eval("42")==42);
 CHECK(eval("9/3/3")==1);
 int a[6]={42,7,13,7,99,1};
 myqsort(a,6,sizeof(int),cmp_int_asc);
 CHECK(a[0]==1 && a[1]==7 && a[2]==7 && a[3]==13 && a[4]==42 && a[5]==99);
 myqsort(a,6,sizeof(int),cmp_int_desc);
 CHECK(a[0]==99 && a[1]==42 && a[2]==13 && a[5]==1);
 double d[4]={3.5,-1.25,2.0,0.5};
 myqsort(d,4,sizeof(double),cmp_double_asc);
 CHECK(d[0]==-1.25 && d[1]==0.5 && d[2]==2.0 && d[3]==3.5);
 struct Item items[4]={{30,3},{10,1},{20,2},{10,9}};
 myqsort(items,4,sizeof(struct Item),cmp_item_key);
 CHECK(items[0].key==10 && items[1].key==10 && items[3].key==30);
 CHECK(items[3].val==3);
 int one[1]={77};
 myqsort(one,1,sizeof(int),cmp_int_asc);
 CHECK(one[0]==77);
 int zero[1]={5};
 myqsort(zero,0,sizeof(int),cmp_int_asc);
 CHECK(zero[0]==5);
 ex(fails);
}
