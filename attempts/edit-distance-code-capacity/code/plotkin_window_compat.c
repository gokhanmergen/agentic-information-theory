#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
/* bit-parallel LCS (Hyyro) for binary strings of length n<=62 */
static int lcs(uint64_t a, uint64_t b, int n){
  uint64_t M[2]; uint64_t mask=(n==64)?~0ULL:((1ULL<<n)-1);
  M[1]=b&mask; M[0]=(~b)&mask;
  uint64_t V=mask;
  for(int i=0;i<n;i++){ int c=(a>>i)&1; uint64_t U=V&M[c]; V=((V+U)|(V-U))&mask; }
  return n-__builtin_popcountll(V);
}
int main(int argc,char**argv){
  int n=atoi(argv[1]); int t=atoi(argv[2]);
  uint64_t N=1ULL<<n; long edges=0;
  for(uint64_t i=0;i<N;i++) for(uint64_t j=i+1;j<N;j++){
    if(lcs(i,j,n)<n-t){ printf("%llu %llu\n",(unsigned long long)i,(unsigned long long)j); edges++; }
  }
  fprintf(stderr,"edges %ld\n",edges);
  return 0;
}
