/* Exhaustive Schroeppel-Shamir style 4-row MITM for Goethals-Seidel W(4m,k)
 * with all four rows invariant under H=<g> <= Z_m^* (each row its own +-1 character).
 * Finds rows a,b,c,d with sum of PAF = 0 at every nonzero shift and weight k in K.
 * Linear hash h(PAF) mod M splits the pair space; residue r pairs AB(r) with CD(-r).
 * mitm5: rows are the union over several subgroups (comma list g1,g2,...), key = PAF at all shifts 1..m/2,
 * so each of the four rows may have its own multiplier symmetry.
 * usage: mitm5 m g1,g2,... M minroww nthreads k1 k2 ...
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <omp.h>
#define MM 64
static int m, g, Hn, H[MM], D, rep[MM]; static int NG, G[16];
static int NK, K[256]; static volatile int kfound[256];
typedef struct { int8_t p[24]; int w; int hv; int8_t a[MM]; } Row;
static Row *R; static long N = 0, cap = 0;
static long M; static int64_t coef[24];
static int *bstart, *bidx;

static void addrow(int *a){
  int w=0; for(int i=0;i<m;i++) w+=a[i]*a[i];
  if(N==cap){ cap=cap?cap*2:1<<16; R=realloc(R,cap*sizeof(Row)); }
  Row *r=&R[N++]; r->w=w; int64_t h=0;
  for(int d=0;d<D;d++){ int t=rep[d], s=0; for(int i=0;i<m;i++) s+=a[i]*a[(i+t)%m]; r->p[d]=(int8_t)s; h+=coef[d]*s; }
  h%=M; if(h<0) h+=M; r->hv=(int)h; for(int i=0;i<m;i++) r->a[i]=(int8_t)a[i];
}
static int no, osz[MM], opos[MM][MM], osg[MM], minw;
static int val[MM];
static void rec(int o, int w, int first){
  if(o==no){ if(w<minw) return; int a[MM]={0};
    for(int q=0;q<no;q++) for(int i=0;i<osz[q];i++) a[opos[q][i]]=val[q]*((osg[q]>>i)&1?-1:1);
    addrow(a); return; }
  int rem=0; for(int q=o;q<no;q++) rem+=osz[q]; if(w+rem<minw) return;
  val[o]=0; rec(o+1,w,first);
  val[o]=1; rec(o+1,w+osz[o],0);
  if(!first){ val[o]=-1; rec(o+1,w+osz[o],0); }
}
static void build(int ch){
  int seen[MM]={0}; no=0;
  for(int x=0;x<m;x++){ if(seen[x]) continue; int v[MM]={0}, pos[MM], sg=0, cnt=0, bad=0;
    for(int j=0;j<Hn;j++){ int y=(int)((long)x*H[j]%m); int s=(ch&&(j&1))?-1:1;
      if(!v[y]){ v[y]=s; if(s<0) sg|=1<<cnt; pos[cnt++]=y; seen[y]=1; } else if(v[y]!=s) bad=1; }
    if(bad) continue; osz[no]=cnt; osg[no]=sg; memcpy(opos[no],pos,sizeof(int)*cnt); no++; }
  rec(0,0,1);
}
static inline void pk(const int8_t *x, const int8_t *y, int neg, uint64_t *k0, uint64_t *k1, uint64_t *k2){
  uint64_t a=0,b=0,c=0;
  for(int d=0;d<D;d++){ int s=x[d]+y[d]; if(neg) s=-s; uint64_t u=(uint64_t)(uint8_t)(s+128);
    if(d<8) a|=u<<(8*d); else if(d<16) b|=u<<(8*(d-8)); else c|=u<<(8*(d-16)); }
  *k0=a; *k1=b; *k2=c;
}
typedef struct { uint64_t k0,k1,k2; uint64_t mk[3]; } Ent;
int main(int argc,char**argv){
  if(argc<7){ fprintf(stderr,"usage: mitm4 m g M minroww nthreads k...\n"); return 1; }
  m=atoi(argv[1]); { char *s=argv[2]; while(*s){ G[NG++]=atoi(s); while(*s&&*s!=',') s++; if(*s) s++; } } M=atol(argv[3]); minw=atoi(argv[4]); int nt=atoi(argv[5]);
  for(int i=6;i<argc;i++) K[NK++]=atoi(argv[i]);
  int hasneg=0; D=m/2; for(int d=0;d<D;d++) rep[d]=d+1;
  if(D>24){ fprintf(stderr,"D=%d too big\n",D); return 1; }
  srand(12345); for(int d=0;d<D;d++) coef[d]=((int64_t)rand()<<16 ^ rand())%M;
  for(int q=0;q<NG;q++){ g=G[q]; Hn=0; { long x=1; do{ H[Hn++]=(int)x; x=x*g%m; }while(x!=1); }
    long n0=N; build(0); if(Hn%2==0) build(1); fprintf(stderr,"group g=%d |H|=%d rows %ld\n",g,Hn,N-n0); }
  fprintf(stderr,"m=%d D=%d rows=%ld M=%ld hasneg=%d\n",m,D,N,M,hasneg);
  bstart=calloc(M+1,sizeof(int)); bidx=malloc(N*sizeof(int));
  for(long i=0;i<N;i++) bstart[R[i].hv+1]++;
  for(long r=0;r<M;r++) bstart[r+1]+=bstart[r];
  { int *fill=calloc(M,sizeof(int)); for(long i=0;i<N;i++){ int h=R[i].hv; bidx[bstart[h]+fill[h]++]=(int)i; } free(fill); }
  double est=(double)N*N/2/M; long tsz=1; while(tsz<3*est+1024) tsz<<=1;
  fprintf(stderr,"est pairs/residue %.0f table %ld\n",est,tsz);
  long found=0, done=0;
  #pragma omp parallel num_threads(nt)
  {
    Ent *T=malloc(tsz*sizeof(Ent)); uint8_t *used=malloc(tsz);
    #pragma omp for schedule(dynamic,1)
    for(long r=0;r<=M/2;r++){
      memset(used,0,tsz); long cnt=0;
      for(long a=0;a<N;a++){ int hb=(int)((r-R[a].hv+M)%M);
        for(int j=bstart[hb];j<bstart[hb+1];j++){ int b=bidx[j]; if(b<a) continue;
          uint64_t k0,k1,k2; pk(R[a].p,R[b].p,0,&k0,&k1,&k2); int w=R[a].w+R[b].w;
          uint64_t h=(k0*0x9E3779B97F4A7C15ULL ^ k1*0xC2B2AE3D27D4EB4FULL ^ k2*0x165667B19E3779F9ULL); h^=h>>29; long s=(long)(h&(tsz-1));
          while(used[s] && (T[s].k0!=k0||T[s].k1!=k1||T[s].k2!=k2)) s=(s+1)&(tsz-1);
          if(!used[s]){ used[s]=1; T[s].k0=k0; T[s].k1=k1; T[s].k2=k2; T[s].mk[0]=T[s].mk[1]=T[s].mk[2]=0; cnt++;
            if(cnt*2>tsz){ fprintf(stderr,"table overflow\n"); exit(2);} }
          T[s].mk[w>>6]|=1ULL<<(w&63); } }
      long rr=(M-r)%M;
      for(long c=0;c<N;c++){ int hd=(int)((rr-R[c].hv+M)%M);
        for(int j=bstart[hd];j<bstart[hd+1];j++){ int d=bidx[j]; if(d<c) continue;
          uint64_t k0,k1,k2; pk(R[c].p,R[d].p,1,&k0,&k1,&k2); int w=R[c].w+R[d].w;
          uint64_t h=(k0*0x9E3779B97F4A7C15ULL ^ k1*0xC2B2AE3D27D4EB4FULL ^ k2*0x165667B19E3779F9ULL); h^=h>>29; long s=(long)(h&(tsz-1));
          while(used[s] && (T[s].k0!=k0||T[s].k1!=k1||T[s].k2!=k2)) s=(s+1)&(tsz-1);
          if(!used[s]) continue;
          for(int q=0;q<NK;q++){ if(kfound[q]) continue; int wa=K[q]-w; if(wa<0||wa>=192) continue; if(!((T[s].mk[wa>>6]>>(wa&63))&1)) continue;
            /* recover a,b */
            for(long a=0;a<N;a++){ int hb=(int)((r-R[a].hv+M)%M);
              for(int jj=bstart[hb];jj<bstart[hb+1];jj++){ int b=bidx[jj]; if(b<a) continue;
                if(R[a].w+R[b].w!=wa) continue; uint64_t x0,x1,x2; pk(R[a].p,R[b].p,0,&x0,&x1,&x2);
                if(x0!=k0||x1!=k1||x2!=k2) continue;
                #pragma omp critical
                { if(!kfound[q]){ kfound[q]=1; found++; fprintf(stderr,"k=%d FOUND\n",K[q]); printf("%d %d\n",m,K[q]);
                  long ids[4]={a,b,c,d}; for(int z=0;z<4;z++){ for(int i=0;i<m;i++) printf("%d%c",R[ids[z]].a[i],i==m-1?'\n':' '); }
                  fflush(stdout); } }
                goto nextk; } }
            nextk:; } } }
      #pragma omp atomic
      done++;
      if(done%64==0){
        #pragma omp critical
        fprintf(stderr,"residues done %ld/%ld found %ld\n",done,M/2+1,found); }
    }
    free(T); free(used);
  }
  fprintf(stderr,"DONE m=%d groups=%s found=%ld\n",m,argv[2],found);
  return 0;
}
