static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
static int calls;
static int bump(int v){ calls++; return v; }
#define ORDEF(x,d) ((x) ?: (d))
#define MAX2(a,b) ({ int _a=(a); int _b=(b); _a>_b?_a:_b; })
#define MAX3(a,b,c) ({ int _m3=(a); MAX2(MAX2(_m3,(b)),(c)); })
void _start(void){
 CHECK((({1+2;})+({3*4;}))==15);
 CHECK(({ int t=({2*3;}); t+({t+1;}); })==13);
 int inner=({ int a=5; int b=({a*2;}); b+1; });
 CHECK(inner==11);
 CHECK(MAX3(3,9,4)==9);
 CHECK(MAX3(20,1,2)==20);
 CHECK(MAX3(1,2,30)==30);
 int c3=0;
 CHECK(MAX3(c3++,5,3)==5);
 CHECK(c3==1);
 calls=0;
 int five=5;
 CHECK((five ?: 99)==5);
 CHECK(calls==0);
 int zero=0;
 CHECK((zero ?: 99)==99);
 CHECK((bump(0) ?: 77)==77);
 CHECK(calls==1);
 CHECK((bump(8) ?: 77)==8);
 CHECK(calls==2);
 int def=123;
 int *p=0;
 CHECK(*(p ?: &def)==123);
 int val=55;
 int *q=&val;
 CHECK(*(q ?: &def)==55);
 CHECK(ORDEF(0,42)==42);
 CHECK(ORDEF(7,42)==7);
 calls=0;
 CHECK(ORDEF(bump(0),9)==9);
 CHECK(calls==1);
 calls=0;
 CHECK(ORDEF(bump(3),9)==3);
 CHECK(calls==1);
 int arr[({2+2;})];
 CHECK(sizeof(arr)==16);
 int sz=({ int n=3; n*2; });
 CHECK(sz==6);
 int r=({ int a=0; int b=4; (a ?: b)+1; });
 CHECK(r==5);
 double dv=({ double t=0.5; t*4; });
 CHECK(dv==2.0);
 long lv=({ long t=1000000L; t*3; });
 CHECK(lv==3000000L);
 ex(fails);
}
