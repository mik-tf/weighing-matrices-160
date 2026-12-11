// Bordered Goethals-Seidel search: 4 sequences of length t over {-1,0,1}
// with prescribed zero counts and row sums, sum of PAFs = LAM at every shift s != 0.
// Usage: bgs_sa t LAM z1,z2,z3,z4 r1,r2,r3,r4 seconds seed [T]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define TM 128
static int t, LAM; static int a[4][TM]; static int P[TM];
static unsigned long long rs;
static inline unsigned long long rng(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static inline double urand(){ return (rng()>>11)*(1.0/9007199254740992.0); }
static void calcP(){ for(int s=0;s<t;s++){int v=0; for(int r=0;r<4;r++) for(int i=0;i<t;i++) v+=a[r][i]*a[r][(i+s)%t]; P[s]=v;} }
static long energy(){ long e=0; for(int s=1;s<t;s++){ long d=P[s]-LAM; e+=d*d;} return e; }
int main(int argc,char**argv){
  t=atoi(argv[1]); LAM=atoi(argv[2]); int z[4],r[4];
  sscanf(argv[3],"%d,%d,%d,%d",&z[0],&z[1],&z[2],&z[3]);
  sscanf(argv[4],"%d,%d,%d,%d",&r[0],&r[1],&r[2],&r[3]);
  double secs=atof(argv[5]); rs=0x9E3779B97F4A7C15ULL*(atoll(argv[6])+1); double T=argc>7?atof(argv[7]):2.0;
  for(int q=0;q<4;q++){ int w=t-z[q]; int np=(w+r[q])/2, nm=(w-r[q])/2; if(np<0||nm<0||np+nm!=w){fprintf(stderr,"bad row %d\n",q);return 2;}
    int i=0; for(;i<np;i++)a[q][i]=1; for(;i<np+nm;i++)a[q][i]=-1; for(;i<t;i++)a[q][i]=0;
    for(i=t-1;i>0;i--){int j=rng()%(i+1); int x=a[q][i];a[q][i]=a[q][j];a[q][j]=x;} }
  calcP(); long E=energy(), best=E; time_t t0=time(0); long it=0; int dP[TM];
  long since=0;
  while(1){
    if((++it & 0xFFFFF)==0){ if(difftime(time(0),t0)>secs) break; }
    int q=rng()&3, i=rng()%t, j=rng()%t; if(a[q][i]==a[q][j]) continue;
    // delta PAF for swapping positions i,j in row q
    int *x=a[q]; int xi=x[i], xj=x[j];
    long nE=0;
    for(int s=1;s<t;s++){
      // terms involving i or j: x[i]x[i+s], x[i-s]x[i], same for j
      int ip=(i+s)%t, im=(i-s+t)%t, jp=(j+s)%t, jm=(j-s+t)%t;
      int old=xi*x[ip]+x[im]*xi+xj*x[jp]+x[jm]*xj;
      // new values
      int yip=x[ip], yim=x[im], yjp=x[jp], yjm=x[jm];
      if(ip==j) yip=xi; if(im==j) yim=xi; if(jp==i) yjp=xj; if(jm==i) yjm=xj;
      int nw=xj*yip+yim*xj+xi*yjp+yjm*xi;
      if(ip==j) old-=xi*xj, nw-=xj*xi; // pair (i,j) counted twice (as i+s=j and j-s=i)
      if(im==j) old-=xi*xj, nw-=xj*xi;
      dP[s]=nw-old; long d=P[s]+dP[s]-LAM; nE+=d*d;
    }
    long dE=nE-E;
    if(dE<=0 || urand()<exp(-dE/T)){
      x[i]=xj; x[j]=xi; for(int s=1;s<t;s++)P[s]+=dP[s]; E=nE;
      if(E<best){best=E; since=0;}
      if(E==0) break;
    }
    if(++since>4000000){ // restart
      for(int qq=0;qq<4;qq++) for(int k=t-1;k>0;k--){int jj=rng()%(k+1); int y=a[qq][k];a[qq][k]=a[qq][jj];a[qq][jj]=y;}
      calcP(); E=energy(); since=0; }
  }
  calcP(); long Ec=energy();
  printf("DONE E=%ld best=%ld it=%ld check=%ld\n",E,best,it,Ec);
  if(Ec==0){ for(int q=0;q<4;q++){ for(int i=0;i<t;i++) printf("%d ",a[q][i]); printf("\n"); } }
  return 0;
}
