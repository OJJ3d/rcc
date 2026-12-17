#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
void _start(void){
 int i=5; unsigned u=5; double d=5.0; char c=5; int *p=&i;
 CHECK(_Generic(i,int:1,default:0)==1);
 CHECK(_Generic(u,unsigned int:2,default:0)==2);
 CHECK(_Generic(d,double:3,default:0)==3);
 CHECK(_Generic(p,int*:4,void*:5,default:0)==4);
 CHECK(_Generic(c,char:6,default:0)==6);
 CHECK(_Generic(1.0f,float:7,default:0)==7);
 int j=0;
 int g=_Generic(j++,int:10,default:20);
 CHECK(g==10 && j==0);
 CHECK(_Generic(5L,long:8,int:9,default:0)==8);
 CHECK(_Generic(i,long:11,int:12,default:0)==12);
 ex(fails);
}
