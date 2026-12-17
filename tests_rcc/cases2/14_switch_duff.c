static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
static int classify(int x){
 int r=0;
 switch(x){
  case -10 ... -6: r=1; break;
  case -5 ... -1: r=2; break;
  case 0: r=3; break;
  case 1 ... 9: r=4; break;
  case 10 ... 99: r=5; break;
  case 100: r=6; break;
  default: r=99; break;
 }
 return r;
}
static int classify2(int x){
 int r=0;
 switch(x){
  case -3 ... 3: r+=10;
  case 4 ... 6: r+=1; break;
  default: r+=100; break;
 }
 return r;
}
void _start(void){
 CHECK(classify(-10)==1 && classify(-6)==1);
 CHECK(classify(-5)==2 && classify(-1)==2);
 CHECK(classify(0)==3);
 CHECK(classify(1)==4 && classify(9)==4);
 CHECK(classify(10)==5 && classify(99)==5);
 CHECK(classify(100)==6);
 CHECK(classify(101)==99 && classify(-11)==99);
 CHECK(classify2(-3)==11 && classify2(3)==11);
 CHECK(classify2(4)==1 && classify2(6)==1);
 CHECK(classify2(7)==100);
 /* Classic Duff device: case labels inside the loop body. */
 {
  char src[13]={'a','b','c','d','e','f','g','h','i','j','k','l','m'};
  char dst[13]={0};
  int n=13;
  int i=0;
  switch(n%4){
   case 3: dst[i]=src[i]; i++;
   case 2: dst[i]=src[i]; i++;
   case 1: dst[i]=src[i]; i++;
   case 0:
    while(i<n){
     dst[i]=src[i]; i++;
     switch(n%4){
      case 3: dst[i]=src[i]; i++;
      case 2: dst[i]=src[i]; i++;
      case 1: dst[i]=src[i]; i++;
      case 0: break;
     }
    }
    break;
   default: break;
  }
  CHECK(dst[0]=='a' && dst[5]=='f' && dst[12]=='m');
  CHECK(i==13);
 }
 /* Duff-like copy of length 11 (remainder 3): entry copies 3, then
    each loop iteration copies 1 + 3. */
 {
  int src[11]={0,1,2,3,4,5,6,7,8,9,10};
  int dst[11]={0};
  int n=11; int i=0;
  switch(n%4){
   case 3: dst[i]=src[i]; i++;
   case 2: dst[i]=src[i]; i++;
   case 1: dst[i]=src[i]; i++;
   case 0:
    while(i<n){
     dst[i]=src[i]; i++;
     switch(n%4){
      case 3: dst[i]=src[i]; i++;
      case 2: dst[i]=src[i]; i++;
      case 1: dst[i]=src[i]; i++;
      case 0: break;
     }
    }
    break;
   default: break;
  }
  int ok=1;
  for(int k=0;k<11;k++) if(dst[k]!=src[k]) ok=0;
  CHECK(ok==1 && i==11);
 }
 /* switch inside loop with case fallthrough into loop-carried code */
 {
  int total=0;
  for(int i=0;i<6;i++){
   switch(i){
    case 0 ... 1: total+=1; break;
    case 2 ... 3: total+=10; break;
    default: total+=100; break;
   }
  }
  CHECK(total==1+1+10+10+100+100);
 }
 ex(fails);
}
