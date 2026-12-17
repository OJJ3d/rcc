#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
static void *t_memcpy(void *d,const void *s,int n){
 unsigned char *dd=(unsigned char*)d;
 const unsigned char *ss=(const unsigned char*)s;
 for(int i=0;i<n;i++) dd[i]=ss[i];
 return d;
}
static void *t_memmove(void *d,const void *s,int n){
 unsigned char *dd=(unsigned char*)d;
 const unsigned char *ss=(const unsigned char*)s;
 if(dd==ss) return d;
 if(dd<ss){ for(int i=0;i<n;i++) dd[i]=ss[i]; }
 else { for(int i=n-1;i>=0;i--) dd[i]=ss[i]; }
 return d;
}
static void *t_memset(void *d,int v,int n){
 unsigned char *dd=(unsigned char*)d;
 for(int i=0;i<n;i++) dd[i]=(unsigned char)v;
 return d;
}
static int t_strlen(const char *s){ int n=0; while(s[n]) n++; return n; }
void _start(void){
 char dst[16];
 const char *src="hello";
 void *rc=t_memcpy(dst,src,6);
 CHECK(rc==(void*)dst);
 CHECK(dst[0]=='h' && dst[4]=='o' && dst[5]==0);
 CHECK(t_strlen(dst)==5);
 t_memset(dst,'A',5);
 dst[5]=0;
 CHECK(dst[0]=='A' && dst[4]=='A');
 char mv[8]="abcdef";
 t_memmove(mv+2,mv,4);
 CHECK(mv[2]=='a' && mv[3]=='b' && mv[4]=='c' && mv[5]=='d');
 char mv2[8]="abcdef";
 t_memmove(mv2,mv2+2,4);
 CHECK(mv2[0]=='c' && mv2[1]=='d' && mv2[3]=='f');
 char mb[4];
 t_memset(mb,0x1FF,2);
 CHECK((unsigned char)mb[0]==255 && (unsigned char)mb[1]==255);
 CHECK(t_strlen("")==0);
 CHECK(t_strlen("a\tb")==3);
 char exact[6];
 t_memcpy(exact,"xyzzy",6);
 CHECK(exact[0]=='x' && exact[5]==0);
 t_memset(dst,0,16);
 CHECK(dst[0]==0 && dst[15]==0);
 ex(fails);
}
