// Pair search: A (length t, zeros at 0 and t/2, sum 0), B (length t, +-1, sum rB),
// PAF_A + PAF_B = LAM at all s != 0. Swap moves inside a row, zeros of A fixed.
// Usage: pair_sa t LAM zA rA rB seconds seed T
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <time.h>
#define TM 128
static int t,LAM; static int a[2][TM]; static int P[TM]; static int fixedz[2][TM];
static unsigned long long rs;
static inline unsigned long long rng(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static inline double urand(){ return (rng()>>11)*(1.0/9007199254740992.0); }
static void calcP(){ for(int s=0;s<t;s++){int v=0; for(int r=0;r<2;r++) for(int i=0;i<t;i++) v+=a[r][i]*a[r][(i+s)%t]; P[s]=v;} }
static long energy(){ long e=0; for(int s=1;s<t;s++){ long d=P[s]-LAM; e+=d*d;} return e; }
static void shuffle(int q){ for(int i=t-1;i>0;i--){ if(fixedz[q][i]) continue; int j; do j=rng()%(i+1); while(fixedz[q][j]); int x=a[q][i];a[q][i]=a[q][j];a[q][j]=x; } }
int main(int argc,char**argv){
  t=atoi(argv[1]); LAM=atoi(argv[2]); int zA=atoi(argv[3]); int rA=atoi(argv[4]), rB=atoi(argv[5]);
  double secs=atof(argv[6]); rs=0x9E3779B97F4A7C15ULL*(atoll(argv[7])+7); double T=atof(argv[8]);
  // zA zeros of A: placed at 0 and t/2 if zA==2 (antipodal), else 0..zA-1 spread? only 0 or 2 supported
  for(int i=0;i<t;i++){fixedz[0][i]=fixedz[1][i]=0;}
  if(zA==2){fixedz[0][0]=fixedz[0][t/2]=1;}
  int w=t-zA, np=(w+rA)/2; int k=0;
  for(int i=0;i<t;i++){ if(fixedz[0][i]) a[0][i]=0; else a[0][i]=(k++<np)?1:-1; }
  np=(t+rB)/2; for(int i=0;i<t;i++) a[1][i]=(i<np)?1:-1;
  shuffle(0); shuffle(1);
  calcP(); long E=energy(),best=E; time_t t0=time(0); long it=0,since=0; int dP[TM];
  while(1){
    if((++it&0xFFFFF)==0 && difftime(time(0),t0)>secs) break;
    int q=rng()&1, i=rng()%t, j=rng()%t; if(fixedz[q][i]||fixedz[q][j]||a[q][i]==a[q][j]) continue;
    int *x=a[q]; int xi=x[i], xj=x[j]; long nE=0;
    for(int s=1;s<t;s++){
      int ip=(i+s)%t, im=(i-s+t)%t, jp=(j+s)%t, jm=(j-s+t)%t;
      int old=xi*x[ip]+x[im]*xi+xj*x[jp]+x[jm]*xj;
      int yip=x[ip], yim=x[im], yjp=x[jp], yjm=x[jm];
      if(ip==j) yip=xi; if(im==j) yim=xi; if(jp==i) yjp=xj; if(jm==i) yjm=xj;
      int nw=xj*yip+yim*xj+xi*yjp+yjm*xi;
      if(ip==j){old-=xi*xj; nw-=xj*xi;} if(im==j){old-=xi*xj; nw-=xj*xi;}
      dP[s]=nw-old; long d=P[s]+dP[s]-LAM; nE+=d*d;
    }
    long dE=nE-E;
    if(dE<=0||urand()<exp(-dE/T)){ x[i]=xj;x[j]=xi; for(int s=1;s<t;s++)P[s]+=dP[s]; E=nE; if(E<best){best=E;since=0;} if(E==0)break; }
    if(++since>3000000){ shuffle(0);shuffle(1);calcP();E=energy();since=0; }
  }
  calcP(); long Ec=energy(); printf("DONE E=%ld best=%ld it=%ld check=%ld\n",E,best,it,Ec);
  if(Ec==0) for(int q=0;q<2;q++){ for(int i=0;i<t;i++) printf("%d ",a[q][i]); printf("\n"); }
  return 0;
}
