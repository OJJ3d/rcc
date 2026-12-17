static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
void _start(void){
 int x=10;
 CHECK(__atomic_load_n(&x,5)==10);
 __atomic_store_n(&x,42,5);
 CHECK(__atomic_load_n(&x,5)==42);
 CHECK(x==42);
 int old_add=__atomic_fetch_add(&x,8,5);
 CHECK(old_add==42 && x==50);
 int old_sub=__atomic_fetch_sub(&x,20,5);
 CHECK(old_sub==50 && x==30);
 int old_or=__atomic_fetch_or(&x,7,5);
 CHECK(old_or==30 && x==31);
 int old_and=__atomic_fetch_and(&x,12,5);
 CHECK(old_and==31 && x==12);
 int old_xor=__atomic_fetch_xor(&x,15,5);
 CHECK(old_xor==12 && x==3);
 int old_ex=__atomic_exchange_n(&x,77,5);
 CHECK(old_ex==3 && x==77);
 int expected=77;
 _Bool ok1=__atomic_compare_exchange_n(&x,&expected,99,0,5,5);
 CHECK(ok1==1 && x==99);
 int expected2=1;
 _Bool ok2=__atomic_compare_exchange_n(&x,&expected2,7,0,5,5);
 CHECK(ok2==0 && x==99 && expected2==99);
 CHECK(__atomic_add_fetch(&x,1,5)==100);
 CHECK(__atomic_sub_fetch(&x,40,5)==60);
 CHECK(__atomic_or_fetch(&x,3,5)==63);
 CHECK(__atomic_and_fetch(&x,50,5)==50);
 CHECK(__atomic_xor_fetch(&x,50,5)==0);
 __atomic_store_n(&x,-5,0);
 CHECK(__atomic_load_n(&x,0)==-5);
 long lg=5;
 CHECK(__atomic_fetch_add(&lg,37,5)==5 && lg==42);
 unsigned un=250;
 CHECK(__atomic_fetch_sub(&un,300,5)==250U);
 _Atomic int ai=13;
 __atomic_store_n(&ai,21,5);
 CHECK(__atomic_load_n(&ai,5)==21);
 CHECK(__atomic_fetch_add(&ai,21,5)==21 && __atomic_load_n(&ai,5)==42);
 ex(fails);
}
