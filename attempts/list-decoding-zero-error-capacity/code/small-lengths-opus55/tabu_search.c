/* Tabu / min-conflicts search for trifferent codes.
 * Usage: tabu_search n M iters seed [tabu=10] [timelimit_s=60] [initfile]
 * Build: cc -O3 -o tabu_search tabu_search.c
 * Maintains cnt[w] = #{pairs {x,y} in S : w in Bad(x,y)}, where
 * Bad(x,y) = {z : for all i with x_i != y_i, z_i in {x_i,y_i}}.
 * A triple {x,y,z} is non-trifferent iff z in Bad(x,y).
 * Prints the code (base-3 integers, coordinate 0 = least significant digit) when cost 0.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

static int n, M, N3;
static int *cnt;
static int *code;      /* current code words */
static char *inS;
static unsigned char *dig; /* digits: dig[w*n+i] */
static int pw[32];
static long long *tabu_until;
static uint64_t rs;
static inline uint64_t rnd(void){ rs ^= rs<<13; rs ^= rs>>7; rs ^= rs<<17; return rs; }

/* enumerate Bad(x,y) and add delta */
static void apply_pair(int x, int y, int delta){
    int opts[32][3], no[32], idx[32];
    int base = 0;
    for(int i=0;i<n;i++){
        int a=dig[x*n+i], b=dig[y*n+i];
        if(a==b){ no[i]=3; opts[i][0]=0; opts[i][1]=pw[i]; opts[i][2]=2*pw[i]; }
        else { no[i]=2; opts[i][0]=a*pw[i]; opts[i][1]=b*pw[i]; }
        idx[i]=0;
    }
    /* odometer */
    int cur = 0; for(int i=0;i<n;i++) cur += opts[i][0];
    (void)base;
    while(1){
        cnt[cur]+=delta;
        int i=0;
        while(i<n){
            cur -= opts[i][idx[i]];
            idx[i]++;
            if(idx[i]<no[i]){ cur += opts[i][idx[i]]; break; }
            idx[i]=0; cur += opts[i][0]; i++;
        }
        if(i==n) break;
    }
}

static int is_bad(int x,int y,int z){
    for(int i=0;i<n;i++){
        int a=dig[x*n+i], b=dig[y*n+i], c=dig[z*n+i];
        if(a!=b && b!=c && a!=c) return 0;
    }
    return 1;
}

int main(int argc, char **argv){
    if(argc<5){ fprintf(stderr,"usage\n"); return 1; }
    n=atoi(argv[1]); M=atoi(argv[2]); long long iters=atoll(argv[3]); rs=strtoull(argv[4],0,10)*2654435761ULL+12345;
    int tabu = argc>5? atoi(argv[5]) : 10;
    int tlim = argc>6? atoi(argv[6]) : 60;
    N3=1; for(int i=0;i<n;i++){ pw[i]=N3; N3*=3; }
    cnt = calloc(N3,sizeof(int)); inS=calloc(N3,1); dig=malloc((size_t)N3*n);
    tabu_until = calloc(N3,sizeof(long long));
    for(int w=0;w<N3;w++){ int t=w; for(int i=0;i<n;i++){ dig[w*n+i]=t%3; t/=3; } }
    code = malloc(sizeof(int)*M);
    int ninit=0; int initw[4096];
    if(argc>7){ FILE*f=fopen(argv[7],"r"); char b[64];
        while(ninit<M && fscanf(f,"%63s",b)==1){ int w=0; for(int i=0;i<n;i++) w+=(b[i]-'0')*pw[i]; initw[ninit++]=w; } fclose(f);
        fprintf(stderr,"loaded %d initial words\n",ninit); }
    for(int k=0;k<M;k++){
        int w; if(k<ninit) w=initw[k]; else do{ w = rnd()%N3; } while(inS[w]);
        for(int j=0;j<k;j++) apply_pair(w, code[j], 1);
        code[k]=w; inS[w]=1;
    }
    long long best=1LL<<60;
    int *cand = malloc(sizeof(int)*N3);
    time_t t0=time(0);
    for(long long it=0; it<iters; it++){
        if((it&1023)==0 && time(0)-t0>tlim){ printf("TIMEOUT best %lld it %lld\n",best,it); return 0; }
        /* conflicts of each code word */
        long long cost=0; int maxc=-1;
        int confl[4096];
        for(int k=0;k<M;k++){ confl[k]=cnt[code[k]]-(M-1); cost+=confl[k]; }
        cost/=3;
        if(cost<best){ best=cost; fprintf(stderr,"it %lld cost %lld\n",it,cost); }
        if(cost==0){
            printf("n=%d M=%d:", n, M);
            for(int k=0;k<M;k++) printf(" %d", code[k]);
            printf("\n"); fflush(stdout); return 0;
        }
        /* choose word to remove */
        int ku=-1;
        if(rnd()%100 < 50){
            /* random member of a random conflicting word's triple: pick conflicted word at random weighted uniformly */
            int nc=0; for(int k=0;k<M;k++) if(confl[k]>0 && tabu_until[code[k]]<=it) cand[nc++]=k;
            if(nc>0) ku=cand[rnd()%nc];
        }
        if(ku<0){
            int nc=0; maxc=-1;
            for(int k=0;k<M;k++){ if(tabu_until[code[k]]>it) continue;
                if(confl[k]>maxc){maxc=confl[k]; nc=0;} if(confl[k]==maxc) cand[nc++]=k; }
            if(nc==0) ku=rnd()%M; else ku=cand[rnd()%nc];
        }
        int u=code[ku];
        code[ku]=code[M-1];
        for(int j=0;j<M-1;j++) apply_pair(u, code[j], -1);
        inS[u]=0;
        tabu_until[u]=it+tabu+(rnd()%tabu);
        /* choose word to add: min cnt over non-tabu, not in S */
        int minc=1<<30, nc=0;
        for(int w=0;w<N3;w++){
            if(inS[w]) continue;
            int c=cnt[w];
            if(c<minc){ if(tabu_until[w]>it && !(c==0)) continue; minc=c; nc=0; cand[nc++]=w; }
            else if(c==minc){ if(tabu_until[w]>it && c!=0) continue; cand[nc++]=w; }
        }
        int w=cand[rnd()%nc];
        for(int j=0;j<M-1;j++) apply_pair(w, code[j], 1);
        code[M-1]=w; inS[w]=1;
        tabu_until[w]=it+tabu/2;
    }
    (void)is_bad;
    printf("FAIL best %lld\n", best);
    return 0;
}
