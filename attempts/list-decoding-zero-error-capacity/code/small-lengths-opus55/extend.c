/* Extend a given trifferent code C by as many words as possible.
 * Usage: extend n timelimit < words.txt      (words as 0/1/2 strings)
 * 1. cnt[w] = #pairs of C whose Bad set contains w; candidates K = {w notin C: cnt[w]==0}.
 * 2. Build compatibility graph on K: w1~w2 iff all triples (c,w1,w2), c in C, are trifferent.
 * 3. DFS for max subset X of K, pairwise compatible, all triples in X trifferent.
 * Prints the best extension.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

static int n, N3, pw[32];
static int *cnt;
static inline int D(int w,int i){ return (w/pw[i])%3; }
static void apply_pair(int x, int y, int delta){
    int opts[32][3], no[32], idx[32];
    for(int i=0;i<n;i++){
        int a=D(x,i), b=D(y,i);
        if(a==b){ no[i]=3; opts[i][0]=0; opts[i][1]=pw[i]; opts[i][2]=2*pw[i]; }
        else { no[i]=2; opts[i][0]=a*pw[i]; opts[i][1]=b*pw[i]; }
        idx[i]=0;
    }
    int cur=0; for(int i=0;i<n;i++) cur+=opts[i][0];
    while(1){
        cnt[cur]+=delta;
        int i=0;
        while(i<n){ cur-=opts[i][idx[i]]; idx[i]++;
            if(idx[i]<no[i]){ cur+=opts[i][idx[i]]; break; }
            idx[i]=0; cur+=opts[i][0]; i++; }
        if(i==n) break;
    }
}
static int rainbow(int x,int y,int z){
    for(int i=0;i<n;i++){ int a=D(x,i),b=D(y,i),c=D(z,i);
        if(a!=b&&b!=c&&a!=c) return 1; }
    return 0;
}
static int K, *cand; static unsigned char *adj; static int best=0, bestset[4096], cur[4096];
static time_t t0; static int tlim; static long long nodes=0;
static void dfs(int depth, int *pool, int np){
    nodes++;
    if(depth>best){ best=depth; memcpy(bestset,cur,sizeof(int)*depth);
        fprintf(stderr,"  extension size %d (t=%lds)\n",best,(long)(time(0)-t0)); }
    if(time(0)-t0>tlim) return;
    if(depth+np<=best) return;
    int *np2 = malloc(sizeof(int)*(np+1));
    for(int i=0;i<np;i++){
        if(depth+np-i<=best) break;
        int v=pool[i]; int m=0;
        for(int j=i+1;j<np;j++){ int u=pool[j];
            if(!adj[(size_t)v*K+u]) continue;
            int ok=1;
            for(int t=0;t<depth;t++) if(!rainbow(cand[cur[t]],cand[v],cand[u])){ok=0;break;}
            if(ok) np2[m++]=u; }
        cur[depth]=v;
        dfs(depth+1,np2,m);
        if(time(0)-t0>tlim) break;
    }
    free(np2);
}
int main(int argc,char**argv){
    n=atoi(argv[1]); tlim=argc>2?atoi(argv[2]):60;
    N3=1; for(int i=0;i<n;i++){pw[i]=N3; N3*=3;}
    cnt=calloc(N3,sizeof(int));
    char buf[64]; int *C=malloc(sizeof(int)*100000); int M=0;
    while(scanf("%63s",buf)==1){ if((int)strlen(buf)!=n){fprintf(stderr,"bad len %s\n",buf); return 1;}
        int w=0; for(int i=0;i<n;i++) w+=(buf[i]-'0')*pw[i]; C[M++]=w; }
    for(int i=0;i<M;i++) for(int j=i+1;j<M;j++) apply_pair(C[i],C[j],1);
    char *inC=calloc(N3,1); for(int i=0;i<M;i++) inC[C[i]]=1;
    long long bad=0; for(int i=0;i<M;i++) bad+=cnt[C[i]]-(M-1);
    fprintf(stderr,"n=%d |C|=%d bad triples in C: %lld\n",n,M,bad/3);
    cand=malloc(sizeof(int)*N3); K=0;
    for(int w=0;w<N3;w++) if(!inC[w] && cnt[w]==0) cand[K++]=w;
    fprintf(stderr,"free candidates: %d\n",K);
    if(K>20000){ fprintf(stderr,"too many candidates\n"); K=20000; }
    adj=calloc((size_t)K*K,1);
    long long edges=0;
    for(int a=0;a<K;a++) for(int b=a+1;b<K;b++){ int ok=1;
        for(int c=0;c<M;c++) if(!rainbow(C[c],cand[a],cand[b])){ok=0;break;}
        if(ok){adj[(size_t)a*K+b]=adj[(size_t)b*K+a]=1; edges++;} }
    fprintf(stderr,"compatible candidate pairs: %lld\n",edges);
    int *pool=malloc(sizeof(int)*K); for(int i=0;i<K;i++) pool[i]=i;
    t0=time(0);
    dfs(0,pool,K);
    fprintf(stderr,"best extension %d, nodes %lld, %s\n",best,nodes,(time(0)-t0>tlim)?"TIMEOUT (not exhaustive)":"exhaustive");
    for(int i=0;i<M;i++){ for(int t=0;t<n;t++) putchar('0'+D(C[i],t)); putchar(' ');}
    for(int i=0;i<best;i++){ for(int t=0;t<n;t++) putchar('0'+D(cand[bestset[i]],t)); putchar(' ');}
    putchar('\n');
    return 0;
}
