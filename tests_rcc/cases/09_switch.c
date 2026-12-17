#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
static int classify(int x){
 int r=0;
 switch(x){
  case 1: r+=1;
  case 2: r+=10; break;
  case 3: r=20; break;
  case 4 ... 6: r=40; break;
  default: r=99; break;
 }
 return r;
}
void _start(void){
 CHECK(classify(1)==11);
 CHECK(classify(2)==10);
 CHECK(classify(3)==20);
 CHECK(classify(4)==40);
 CHECK(classify(5)==40);
 CHECK(classify(6)==40);
 CHECK(classify(99)==99);
 int total=0;
 for(int i=0;i<4;i++){
  switch(i){
   case 0: total+=1; break;
   case 1: total+=2;
   case 2: total+=4; break;
   default: total+=8; break;
  }
 }
 CHECK(total==19);
 int v=5; int r=0;
 switch(v){
  case 10 ... 12: r=1; break;
  case 5: r=2; break;
  default: r=3; break;
 }
 CHECK(r==2);
 ex(fails);
}
