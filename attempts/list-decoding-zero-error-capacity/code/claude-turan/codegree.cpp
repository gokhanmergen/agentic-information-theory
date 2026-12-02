// Co-degree audit kernel for H_{3,n}[B] (Kill-Switch Test 2).
// stdin: n v, then v base-3 integers (coordinate i = i-th base-3 digit, least significant first).
// stdout: v e Delta1 Delta2 sumdeg2 (all exact integers). e = #3-subsets {x,y,z} of B with no
// rainbow coordinate; Delta1 = max vertex degree; Delta2 = max over pairs of #z completing an edge.
#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
int main(){
  int n; long v; if(scanf("%d %ld",&n,&v)!=2) return 1;
  std::vector<uint32_t> a0(v),a1(v),a2(v);
  for(long k=0;k<v;k++){ long w; scanf("%ld",&w); uint32_t m0=0,m1=0,m2=0;
    for(int i=0;i<n;i++){int d=w%3; w/=3; if(d==0)m0|=1u<<i; else if(d==1)m1|=1u<<i; else m2|=1u<<i;}
    a0[k]=m0;a1[k]=m1;a2[k]=m2;}
  std::vector<long long> deg(v,0); long long D2=0; unsigned long long twice3e=0; // sum over pairs of codeg = 3e
  for(long x=0;x<v;x++) for(long y=x+1;y<v;y++){
    // rainbow at i needs z_i = third symbol where x_i != y_i
    uint32_t diff = ~((a0[x]&a0[y])|(a1[x]&a1[y])|(a2[x]&a2[y])) & ((n==32)?0xffffffffu:((1u<<n)-1));
    // third-symbol masks: z must avoid being the third symbol at every diff coordinate
    uint32_t t0 = diff & ~a0[x] & ~a0[y]; uint32_t t1 = diff & ~a1[x] & ~a1[y]; uint32_t t2 = diff & ~a2[x] & ~a2[y];
    long long c=0;
    for(long z=0;z<v;z++){ if(z==x||z==y) continue;
      if(((a0[z]&t0)|(a1[z]&t1)|(a2[z]&t2))==0) c++; }
    deg[x]+=c; deg[y]+=c; twice3e+=c; if(c>D2) D2=c; }
  // deg[x] currently = sum_y codeg(x,y) = 2*deg(x)
  long long D1=0; for(long k=0;k<v;k++) D1=std::max(D1,deg[k]/2);
  printf("%ld %llu %lld %lld\n", v, twice3e/3, D1, D2);
}
