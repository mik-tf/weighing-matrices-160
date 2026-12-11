// Multi-row SA: R rows of length t, row q has fixed zero positions Z_q and row sum S_q.
// Target: sum_q PAF_q(s) = LAM for all s != 0. Moves: swap a +1 and -1 inside one row.
// Usage: rows_sa t LAM seconds seed T row1 row2 ...   where row = "S:z1,z2,.." or "S:" (no zeros)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define TM 128
#define RM 4
static int t,LAM,R; static int a[RM][TM]; static int P[TM]; static int fz[RM][TM]; static int S[RM];
static unsigned long long rs;
static inline unsigned long long rng(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static inline double urand(){ return (rng()>>11)*(1.0/9007199254740992.0); }
static void calcP(){ for(int s=0;s<t;s++){int v=0; for(int r=0;r<R;r++) for(int i=0;i<t;i++) v+=a[r][i]*a[r][(i+s)%t]; P[s]=v;} }
static long energy(){ long e=0; for(int s=1;s<=t/2;s++){ long d=P[s]-LAM; e+=d*d;} return e; }
static void init(int q){ int w=0; for(int i=0;i<t;i++) if(!fz[q][i]) w++; int np=(w+S[q])/2,k=0;
  for(int i=0;i<t;i++){ if(fz[q][i]) a[q][i]=0; else a[q][i]=(k++<np)?1:-1; }
  for(int i=t-1;i>0;i--){ if(fz[q][i]) continue; int j; do j=rng()%(i+1); while(fz[q][j]); int x=a[q][i];a[q][i]=a[q][j];a[q][j]=x; } }
int main(int argc,char**argv){
  t=atoi(argv[1]); LAM=atoi(argv[2]); double secs=atof(argv[3]); rs=0x9E3779B97F4A7C15ULL*(atoll(argv[4])+13); double T=atof(argv[5]);
  R=argc-6; for(int q=0;q<R;q++){ char buf[512]; strcpy(buf,argv[6+q]); char*c=strchr(buf,':'); *c=0; S[q]=atoi(buf);
    memset(fz[q],0,sizeof fz[q]); char*p=c+1; while(*p){ fz[q][atoi(p)]=1; while(*p&&*p!=',')p++; if(*p)p++; } }
  for(int q=0;q<R;q++) init(q);
  calcP(); long E=energy(),best=E; time_t t0=time(0); long it=0,since=0; int dP[TM]; int H=t/2;
  while(1){
    if((++it&0xFFFFF)==0 && difftime(time(0),t0)>secs) break;
    int q=rng()%R, i=rng()%t, j=rng()%t; if(fz[q][i]||fz[q][j]||a[q][i]==a[q][j]) continue;
    int *x=a[q]; int xi=x[i], xj=x[j]; long nE=0;
    // swapping x_i and x_j (xi = -xj): delta PAF(s) = sum over pairs; compute by direct formula
    // delta for s: PAF changes only via terms involving i or j. d = -2xi at i, -2xj at j (new = old + d).
    int di=-2*xi, dj=-2*xj;
    for(int s=1;s<=H;s++){
      int ip=(i+s)%t, im=(i-s+t)%t, jp=(j+s)%t, jm=(j-s+t)%t;
      int d = di*(x[ip]+x[im]) + dj*(x[jp]+x[jm]);
      if(ip==j||im==j) d += di*dj*((ip==j)+(im==j));
      if(2*s==t) d/=2; // shift t/2 counted once in each direction? PAF(t/2) terms pair up
      dP[s]=d; long e=P[s]+d-LAM; nE+=e*e;
    }
    long dE=nE-E;
    if(dE<=0||urand()<exp(-dE/T)){ x[i]=xj;x[j]=xi; for(int s=1;s<=H;s++)P[s]+=dP[s]; E=nE; if(E<best){best=E;since=0;} if(E==0)break; }
    if(++since>4000000){ for(int r=0;r<R;r++) init(r); calcP();E=energy();since=0; }
  }
  calcP(); long Ec=energy(); printf("DONE E=%ld best=%ld it=%ld check=%ld\n",E,best,it,Ec);
  if(Ec==0) for(int q=0;q<R;q++){ for(int i=0;i<t;i++) printf("%d ",a[q][i]); printf("\n"); }
  fflush(stdout); return 0;
}
