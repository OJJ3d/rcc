#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
void _start(void){
 int s=0;
 for(int i=1;i<=10;i++) s+=i;
 CHECK(s==55);
 int j=0;
 while(j<3) j++;
 CHECK(j==3);
 int k=0;
 do { k++; } while(0);
 CHECK(k==1);
 int t=0;
 for(int i=0;i<10;i++){
  if(i==3) continue;
  if(i==6) break;
  t+=i;
 }
 CHECK(t==12);
 int n=0;
 for(;;){ n++; if(n>=4) break; }
 CHECK(n==4);
 int e=0;
 for(int i=0;;i++){ if(i>=3) break; e+=2; }
 CHECK(e==6);
 int pairs=0;
 for(int i=0;i<3;i++) for(int j=0;j<3;j++) pairs++;
 CHECK(pairs==9);
 int m=0;
 while(1){ m++; if(m>=7) break; }
 CHECK(m==7);
 ex(fails);
}
