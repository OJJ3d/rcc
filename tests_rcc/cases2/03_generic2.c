static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
struct Pt{int x; int y;};
typedef int myint;
typedef struct Pt PtAlias;
static int myfn(int x){ return x+1; }
#define KIND(x) _Generic((x), int:1, unsigned int:2, long:3, unsigned long:4, long long:5, unsigned long long:6, short:7, char:8, float:9, double:10, _Bool:11, default:99)
void _start(void){
 int i=0; unsigned u=0; long l=0; unsigned long ul=0;
 long long ll=0; unsigned long long ull=0; short sh=0; char ch=0;
 float f=0; double d=0; _Bool b=0;
 int *ip=&i; const int *cip=&i; char *cp=&ch; void *vp=&i; double *dp=&d;
 struct Pt pt; struct Pt *ptp=&pt;
 int (*fp)(int)=myfn;
 int arr[4];
 const int ci=3;
 myint mi=0;
 PtAlias pa;
 int *parr[2];
 CHECK(KIND(i)==1);
 CHECK(KIND(u)==2);
 CHECK(KIND(l)==3);
 CHECK(KIND(ul)==4);
 CHECK(KIND(ll)==5);
 CHECK(KIND(ull)==6);
 CHECK(KIND(sh)==7);
 CHECK(KIND(ch)==8);
 CHECK(KIND(f)==9);
 CHECK(KIND(d)==10);
 CHECK(KIND(b)==11);
 CHECK(_Generic(ip,int*:1,char*:2,double*:3,default:9)==1);
 CHECK(_Generic(cip,const int*:1,int*:2,default:9)==1);
 CHECK(_Generic(cp,int*:1,char*:2,default:9)==2);
 CHECK(_Generic(vp,void*:7,int*:8,default:9)==7);
 CHECK(_Generic(dp,double*:6,float*:7,default:9)==6);
 CHECK(_Generic(ptp,struct Pt*:42,int*:1,default:9)==42);
 CHECK(_Generic(pt,struct Pt:43,struct Pt*:44,default:9)==43);
 CHECK(_Generic(pa,PtAlias:45,struct Pt*:46,default:9)==45);
 CHECK(_Generic(fp,int(*)(int):50,void*:51,default:9)==50);
 CHECK(_Generic(arr,int[4]:60,int*:61,default:9)==61);
 CHECK(_Generic(parr,int*[2]:62,int**:63,default:9)==63);
 CHECK(_Generic(ci,const int:70,int:71,default:9)==71);
 CHECK(_Generic(mi,myint:80,default:9)==80);
 CHECK(_Generic(ip+1,int*:81,default:9)==81);
 CHECK(_Generic((void*)0,void*:82,default:9)==82);
 CHECK(_Generic(1.0L,long double:90,double:91,default:9)==90);
 CHECK(_Generic('a',int:95,char:96,default:9)==95);
 int j=5;
 int g=_Generic(j++,int:100,default:200);
 CHECK(g==100 && j==5);
 CHECK(fp(41)==42 && pt.x==0);
 ex(fails);
}
