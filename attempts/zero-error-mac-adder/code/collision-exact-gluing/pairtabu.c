/* Pair tabu search for UD code pairs (A,B) in {0,1}^n with |A|=k, |B|=K
 * (Mattas-Ostergard style). cost = sum_{delta != 0} cA(delta) cB(delta), where
 * cX(delta) = #{(x,x') in X^2 : t(x)-t(x') = delta}, t(x)=sum 3^i x_i.
 * cost == 0  <=>  (A,B) uniquely decodable.
 * usage: pairtabu n k K maxiters seed [tenure] [nsol]
 * Prints each UD pair found (then perturbs and continues until nsol found or iters exhausted).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int n,N,OFF; static int tern[1<<12];
static int *cA,*cB;
static uint64_t rs;
static inline uint64_t rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static void addw(int *cnt,int *X,int sz,int skip,int x,int s){
    for(int i=0;i<sz;i++){ if(i==skip) continue; int d=tern[x]-tern[X[i]]; cnt[OFF+d]+=s; cnt[OFF-d]+=s; }
}
static long cost_full(void){ long c=0; for(int i=0;i<2*OFF+1;i++) if(i!=OFF) c+=(long)cA[i]*cB[i]; return c; }
int main(int argc,char**argv){
    n=atoi(argv[1]); int k=atoi(argv[2]), K=atoi(argv[3]); long iters=atol(argv[4]); rs=atoll(argv[5])*0x9E3779B97F4A7C15ULL+7;
    int tenure=argc>6?atoi(argv[6]):10; int nsol=argc>7?atoi(argv[7]):1; int grow=argc>8?atoi(argv[8]):0; long lastfound=0;
    N=1<<n; int p3=1; for(int i=0;i<n;i++) p3*=3; OFF=p3;
    cA=calloc(2*OFF+1,sizeof(int)); cB=calloc(2*OFF+1,sizeof(int));
    for(int x=0;x<N;x++){ int t=0,p=1; for(int i=0;i<n;i++){ if(x>>i&1) t+=p; p*=3; } tern[x]=t; }
    int *A=malloc(N*sizeof(int)),*B=malloc(N*sizeof(int)),*inA=calloc(N,sizeof(int)),*inB=calloc(N,sizeof(int));
    long *tabA=calloc(N,sizeof(long)),*tabB=calloc(N,sizeof(long));
    for(int i=0;i<k;i++){ int x; do x=rnd()%N; while(inA[x]); A[i]=x; inA[x]=1; }
    for(int i=0;i<K;i++){ int x; do x=rnd()%N; while(inB[x]); B[i]=x; inB[x]=1; }
    for(int i=0;i<k;i++) addw(cA,A,i,-1,A[i],0), 0;
    for(int i=0;i<k;i++) for(int j=i+1;j<k;j++){ int d=tern[A[i]]-tern[A[j]]; cA[OFF+d]++; cA[OFF-d]++; }
    for(int i=0;i<K;i++) for(int j=i+1;j<K;j++){ int d=tern[B[i]]-tern[B[j]]; cB[OFF+d]++; cB[OFF-d]++; }
    long cost=cost_full(), bestcost=cost; int found=0;
    for(long it=0; it<iters; it++){
        long bd=1L<<60; int side=-1,bi=-1,bx=-1,nt=0;
        /* moves in A */
        for(int i=0;i<k;i++){
            int a=A[i]; long base=0;
            for(int j=0;j<k;j++) if(j!=i) base+=cB[OFF+tern[a]-tern[A[j]]];
            for(int x=0;x<N;x++){
                if(inA[x]) continue;
                long s=0; for(int j=0;j<k;j++) if(j!=i) s+=cB[OFF+tern[x]-tern[A[j]]];
                long dl=2*(s-base);
                if(tabA[x]>it && cost+dl>=bestcost) continue;
                if(dl<bd){ bd=dl; side=0; bi=i; bx=x; nt=1; } else if(dl==bd){ nt++; if(rnd()%nt==0){ side=0; bi=i; bx=x; } }
            }
        }
        for(int i=0;i<K;i++){
            int b=B[i]; long base=0;
            for(int j=0;j<K;j++) if(j!=i) base+=cA[OFF+tern[b]-tern[B[j]]];
            for(int x=0;x<N;x++){
                if(inB[x]) continue;
                long s=0; for(int j=0;j<K;j++) if(j!=i) s+=cA[OFF+tern[x]-tern[B[j]]];
                long dl=2*(s-base);
                if(tabB[x]>it && cost+dl>=bestcost) continue;
                if(dl<bd){ bd=dl; side=1; bi=i; bx=x; nt=1; } else if(dl==bd){ nt++; if(rnd()%nt==0){ side=1; bi=i; bx=x; } }
            }
        }
        if(side<0) continue;
        if(side==0){ int a=A[bi]; addw(cA,A,k,bi,a,-1); inA[a]=0; tabA[a]=it+tenure+rnd()%(tenure+1); A[bi]=bx; inA[bx]=1; addw(cA,A,k,bi,bx,+1); }
        else { int b=B[bi]; addw(cB,B,K,bi,b,-1); inB[b]=0; tabB[b]=it+tenure+rnd()%(tenure+1); B[bi]=bx; inB[bx]=1; addw(cB,B,K,bi,bx,+1); }
        cost+=bd;
        if(cost<bestcost) bestcost=cost;
        if(cost==0){
            if(cost_full()!=0){ fprintf(stderr,"BUG\n"); return 2; }
            printf("FOUND n=%d k=%d K=%d prod=%d it=%ld A=",n,k,K,k*K,it);
            for(int i=0;i<k;i++) printf("%d%c",A[i],i<k-1?',':' ');
            printf("B="); for(int i=0;i<K;i++) printf("%d%c",B[i],i<K-1?',':'\n'); fflush(stdout);
            ++found; lastfound=it;
            if(grow){ int x; do x=rnd()%N; while(inB[x]); B[K]=x; inB[x]=1; for(int j=0;j<K;j++){ int d=tern[x]-tern[B[j]]; cB[OFF+d]++; cB[OFF-d]++; } K++;
                      cost=cost_full(); bestcost=cost; continue; }
            if(found>=nsol) break;
            /* perturb: replace 3 random words of each code */
            for(int r=0;r<3;r++){ int i=rnd()%k,x; do x=rnd()%N; while(inA[x]); addw(cA,A,k,i,A[i],-1); inA[A[i]]=0; A[i]=x; inA[x]=1; addw(cA,A,k,i,x,+1);
                                   i=rnd()%K; do x=rnd()%N; while(inB[x]); addw(cB,B,K,i,B[i],-1); inB[B[i]]=0; B[i]=x; inB[x]=1; addw(cB,B,K,i,x,+1); }
            cost=cost_full(); bestcost=cost;
        }
    }
    printf("DONE n=%d k=%d K=%d found=%d bestcost=%ld\n",n,k,K,found,bestcost==0?0:bestcost);
    return 0;
}
