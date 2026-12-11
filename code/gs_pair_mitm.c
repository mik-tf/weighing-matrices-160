// Meet in the middle for a pair (A,B) of length-m sequences over {0,+1,-1}:
// PAF_A(s) + PAF_B(s) = LAM for s = 1..m-1. A has zA zeros and sum sA; B has zB zeros, sum sB.
// Generate N random A and N random B (filtered by PSD bound), match PAF vectors exactly.
// Usage: mitm m LAM sA zA sB zB log2N seed
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
#define MM 64
#define KH 32
typedef struct { int8_t k[KH]; uint64_t seed; } rec;
static int m,LAM,H;
static inline uint64_t sm(uint64_t *x){ uint64_t z=(*x+=0x9E3779B97F4A7C15ULL); z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31); }
static void gen(uint64_t seed,int s,int z,int *a){ uint64_t st=seed; int w=m-z, np=(w+s)/2;
  for(int i=0;i<m;i++) a[i]= i<z?0:(i-z<np?1:-1);
  for(int i=m-1;i>0;i--){ int j=sm(&st)%(i+1); int t=a[i];a[i]=a[j];a[j]=t; } }
static double cs[MM][MM];
static int build(rec *R,long N,int s,int z,uint64_t base,int neg,double F){
  long cnt=0;
  #pragma omp parallel
  { int a[MM]; int P[MM]; uint64_t st=base^(0x1234567ULL*(omp_get_thread_num()+1));
    while(1){ long c; 
      #pragma omp atomic read
      c=cnt;
      if(c>=N) break;
      uint64_t sd=sm(&st); gen(sd,s,z,a);
      for(int t=1;t<=H;t++){int v=0; for(int i=0;i<m;i++) v+=a[i]*a[(i+t)%m]; P[t]=v;}
      int P0=m-z; int ok=1;
      for(int f=1;f<=H&&ok;f++){ double v=P0; for(int t=1;t<=H;t++) v+=2*P[t]*cs[f][t]; if(m%2==0) {} if(v>F+1e-6) ok=0; }
      if(!ok) continue;
      long idx;
      #pragma omp atomic capture
      idx=cnt++;
      if(idx>=N) break;
      rec r; memset(&r,0,sizeof r); for(int t=1;t<=H;t++) r.k[t-1]= neg? (int8_t)(LAM-P[t]) : (int8_t)P[t]; r.seed=sd; R[idx]=r;
    } }
  return 0; }
static int cmp(const void*x,const void*y){ return memcmp(x,y,KH); }
int main(int argc,char**argv){
  m=atoi(argv[1]); LAM=atoi(argv[2]); int sA=atoi(argv[3]),zA=atoi(argv[4]),sB=atoi(argv[5]),zB=atoi(argv[6]); int lg=atoi(argv[7]); uint64_t seed=atoll(argv[8]);
  if(m%2==0){fprintf(stderr,"odd m only\n");return 1;}
  H=(m-1)/2; long N=1L<<lg;
  for(int f=0;f<MM;f++) for(int t=0;t<MM;t++) cs[f][t]=cos(2*M_PI*f*t/m);
  double F=(m-zA)+(m-zB)-LAM;
  rec *RA=malloc(N*sizeof(rec)), *RB=malloc(N*sizeof(rec));
  double t0=omp_get_wtime();
  build(RA,N,sA,zA,seed*7+1,0,F); build(RB,N,sB,zB,seed*7+3,1,F);
  fprintf(stderr,"built %.1fs\n",omp_get_wtime()-t0);
  qsort(RA,N,sizeof(rec),cmp); qsort(RB,N,sizeof(rec),cmp);
  fprintf(stderr,"sorted %.1fs\n",omp_get_wtime()-t0);
  long i=0,j=0,hits=0;
  while(i<N&&j<N){ int c=memcmp(RA[i].k,RB[j].k,KH); if(c<0)i++; else if(c>0)j++; else {
      int a[MM],b[MM]; gen(RA[i].seed,sA,zA,a); gen(RB[j].seed,sB,zB,b);
      int ok=1; for(int t=1;t<m;t++){int v=0; for(int q=0;q<m;q++) v+=a[q]*a[(q+t)%m]+b[q]*b[(q+t)%m]; if(v!=LAM) ok=0;}
      if(ok){ hits++; printf("HIT\n"); for(int q=0;q<m;q++)printf("%d ",a[q]); printf("\n"); for(int q=0;q<m;q++)printf("%d ",b[q]); printf("\n"); fflush(stdout); if(hits>=3) break; }
      j++; } }
  printf("DONE hits=%ld N=2^%d t=%.1fs\n",hits,lg,omp_get_wtime()-t0); return 0; }
