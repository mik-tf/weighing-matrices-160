/* Orbit/character-reduced Goethals-Seidel tabu search.
 * Each of the 4 sequences of length m is invariant under a cyclic multiplier
 * group H=<g> <= Z_m^*, twisted by a per-sequence character chi_q in {trivial, sign}
 * (a_{h i} = chi_q(h) a_i).  H={1,-1} with chars gives symmetric/skew-symmetric
 * blocks; larger H gives cyclotomic-coset blocks.  PAF sum is H-invariant.
 * Moves: sign flip of an orbit; zero swap (zero orbit <-> nonzero orbit, same size).
 * usage: gs_orbit_tabu m k g chars(e.g. 0000|0101|r) seed secs outdir
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define MM 64
#define MO 256
static int m, k, Hn, H[MM], Hexp[MM];
static int no[4], osz[4][MO], opos[4][MO][MM], osg[4][MO][MM], forcedz[4];
static int v[4][MO], a[4][MM], P[MM];
static unsigned long long rs;
static inline unsigned rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return (unsigned)(rs>>11); }
static double now(void){ struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return t.tv_sec+1e-9*t.tv_nsec; }

static void build(int q, int ch){
  int seen[MM]={0}; no[q]=0; forcedz[q]=0;
  for(int x=0;x<m;x++){ if(seen[x]) continue;
    int pos[MM], sg[MM], cnt=0, bad=0, val[MM]; for(int i=0;i<m;i++) val[i]=0;
    for(int j=0;j<Hn;j++){ int y=(int)((long)x*H[j]%m); int s=(ch && (Hexp[j]&1))?-1:1;
      if(val[y]==0){ val[y]=s; pos[cnt]=y; sg[cnt]=s; cnt++; seen[y]=1; } else if(val[y]!=s) bad=1; }
    if(bad){ forcedz[q]+=cnt; continue; }
    osz[q][no[q]]=cnt; for(int i=0;i<cnt;i++){ opos[q][no[q]][i]=pos[i]; osg[q][no[q]][i]=sg[i]; } no[q]++; }
}
static void expand(void){
  for(int q=0;q<4;q++){ for(int i=0;i<m;i++) a[q][i]=0;
    for(int o=0;o<no[q];o++) for(int i=0;i<osz[q][o];i++) a[q][opos[q][o][i]]=v[q][o]*osg[q][o][i]; }
  for(int t=0;t<m;t++){ int s=0; for(int q=0;q<4;q++) for(int i=0;i<m;i++) s+=a[q][i]*a[q][(i+t)%m]; P[t]=s; }
}
static long energy_of(const int *PP){ long e=0; for(int t=1;t<m;t++) e+=(long)PP[t]*PP[t]; return e; }
/* change set: list of (q,pos,d) ; compute dP into out */
static int cq[2*MM], cp[2*MM], cd[2*MM], nc;
static void addorbit(int q,int o,int newv){ for(int i=0;i<osz[q][o];i++){ int p=opos[q][o][i]; int nv=newv*osg[q][o][i]; int d=nv-a[q][p]; if(d){cq[nc]=q;cp[nc]=p;cd[nc]=d;nc++;} } }
static long trial(int *dP){
  for(int t=0;t<m;t++) dP[t]=0;
  for(int c=0;c<nc;c++){ int q=cq[c], i=cp[c], d=cd[c];
    for(int t=1;t<m;t++){ int ip=i+t; if(ip>=m) ip-=m; int im=i-t; if(im<0) im+=m; dP[t]+=d*(a[q][ip]+a[q][im]); } }
  for(int c=0;c<nc;c++) for(int e=0;e<nc;e++) if(c!=e && cq[c]==cq[e]){ int t=((cp[e]-cp[c])%m+m)%m; if(t) dP[t]+=cd[c]*cd[e]; }
  long en=0; for(int t=1;t<m;t++){ long x=P[t]+dP[t]; en+=x*x; } return en;
}
int main(int argc,char**argv){
  if(argc<8){ fprintf(stderr,"usage\n"); return 1; }
  m=atoi(argv[1]); k=atoi(argv[2]); int g=atoi(argv[3]); const char*chs=argv[4]; rs=strtoull(argv[5],0,10)*2654435761ULL+88172645463325252ULL; double secs=atof(argv[6]); const char*od=argv[7];
  Hn=0; { long x=1; do{ H[Hn]=(int)x; Hexp[Hn]=Hn; Hn++; x=x*g%m; }while(x!=1 && Hn<MM); }
  int Z=4*m-k; double t0=now(); long iters=0; int restarts=0; long globbest=1L<<60;
  int dP[MM], bestdP[MM];
  static int tabu[4][MO];
  while(now()-t0<secs){
    int chv[4]; for(int q=0;q<4;q++){ chv[q]= (chs[0]=='r') ? (Hn%2==0 ? (int)(rnd()&1):0) : (chs[q]-'0'); build(q,chv[q]); }
    int fz=forcedz[0]+forcedz[1]+forcedz[2]+forcedz[3]; if(fz>Z){ restarts++; continue; }
    /* random zero profile */
    int ok=0; for(int tries=0;tries<200 && !ok;tries++){ int z=fz; for(int q=0;q<4;q++) for(int o=0;o<no[q];o++) v[q][o]=(rnd()&1)?1:-1;
      int guard=0; while(z<Z && guard<1000){ guard++; int q=rnd()%4; if(!no[q]) continue; int o=rnd()%no[q]; if(v[q][o]==0||z+osz[q][o]>Z) continue; v[q][o]=0; z+=osz[q][o]; }
      ok=(z==Z); }
    if(!ok){ restarts++; continue; }
    expand(); long E=energy_of(P), best=E; memset(tabu,0,sizeof tabu); long it=0, lastimp=0;
    while(E>0 && it-lastimp<20000 && ((it&255)||now()-t0<secs)){
      it++; long bE=1L<<60; int bt=0,bq1=-1,bo1=-1,bv1=0,bq2=-1,bo2=-1,cntb=0;
      for(int q=0;q<4;q++) for(int o=0;o<no[q];o++){ if(v[q][o]==0) continue;
        nc=0; addorbit(q,o,-v[q][o]); long e=trial(dP); int tb=tabu[q][o]>it;
        if(tb && e>=best) continue;
        if(e<bE || (e==bE && rnd()%(++cntb)==0)){ if(e<bE) cntb=1; bE=e; bq1=q;bo1=o;bv1=-v[q][o];bq2=-1; memcpy(bestdP,dP,sizeof dP); } }
      for(int q=0;q<4;q++) for(int o=0;o<no[q];o++){ if(v[q][o]!=0) continue;
        for(int q2=0;q2<4;q2++) for(int o2=0;o2<no[q2];o2++){ if(v[q2][o2]==0||osz[q2][o2]!=osz[q][o]) continue;
          for(int s=-1;s<=1;s+=2){ nc=0; addorbit(q,o,s); addorbit(q2,o2,0); long e=trial(dP); int tb=(tabu[q][o]>it)||(tabu[q2][o2]>it);
            if(tb && e>=best) continue;
            if(e<bE || (e==bE && rnd()%(++cntb)==0)){ if(e<bE) cntb=1; bE=e; bq1=q;bo1=o;bv1=s;bq2=q2;bo2=o2; memcpy(bestdP,dP,sizeof dP);} } } }
      if(bq1<0) break;
      nc=0; addorbit(bq1,bo1,bv1); if(bq2>=0) addorbit(bq2,bo2,0);
      for(int c=0;c<nc;c++) a[cq[c]][cp[c]]+=cd[c];
      for(int t=0;t<m;t++) P[t]+=bestdP[t];
      v[bq1][bo1]=bv1; tabu[bq1][bo1]=it+3+rnd()%10; if(bq2>=0){ v[bq2][bo2]=0; tabu[bq2][bo2]=it+3+rnd()%10; }
      E=bE; (void)bt; if(E<best){ best=E; lastimp=it; }
    }
    iters+=it; restarts++; if(best<globbest){ globbest=best; fprintf(stderr,"[%.0fs] restart %d best %ld (chars %d%d%d%d)\n",now()-t0,restarts,best,chv[0],chv[1],chv[2],chv[3]); }
    if(E==0){
      expand(); long e2=energy_of(P); int w=0; for(int q=0;q<4;q++) for(int i=0;i<m;i++) w+=a[q][i]*a[q][i];
      if(e2==0 && w==k){ char fn[512]; snprintf(fn,sizeof fn,"%s/GS%d_%d.txt",od,m,k); FILE*f=fopen(fn,"w");
        fprintf(f,"%d %d\n",m,k); for(int q=0;q<4;q++){ for(int i=0;i<m;i++) fprintf(f,"%d%c",a[q][i],i==m-1?'\n':' '); } fclose(f);
        printf("FOUND m=%d k=%d g=%d |H|=%d chars=%d%d%d%d after %.1fs %ld iters -> %s\n",m,k,g,Hn,chv[0],chv[1],chv[2],chv[3],now()-t0,iters,fn); return 0; }
    }
  }
  printf("NOTFOUND m=%d k=%d g=%d |H|=%d best=%ld restarts=%d iters=%ld\n",m,k,g,Hn,globbest,restarts,iters); return 3;
}
