/* Can a single word be added to a linear trifferent code L (over F3, generator systematic
 * on the LAST k coordinates)?  w is addable iff for every u in w+L the zero set Z(u)
 * meets supp(a) for every nonzero a in L.  (Triple {x,y,w}, x,y in L, translated by -x is
 * {0,a,u} with a=y-x, u=w-x; it is rainbow iff some i has a_i!=0 and u_i = -a_i... see notes;
 * we use the direct definition below instead to stay safe:)
 * For safety we test the definition directly: w addable iff for all a!=0 in L and all c in L,
 * the triple {0, a, w+c} has a rainbow coordinate, i.e. exists i: a_i!=0, (w+c)_i != 0,
 * (w+c)_i != a_i.
 * Usage: linext row1 row2 ... (strings over 012, same length n<=32)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef struct { uint32_t o, t; } V; /* o: positions equal 1, t: positions equal 2 */
static int n,k;
static V add(V a, V b){ /* coordinatewise mod-3 addition, done digitwise for clarity */
    V r={0,0};
    for(int i=0;i<n;i++){ int x=((a.o>>i)&1)+2*((a.t>>i)&1), y=((b.o>>i)&1)+2*((b.t>>i)&1);
        int z=(x+y)%3; if(z==1) r.o|=1u<<i; else if(z==2) r.t|=1u<<i; }
    return r;
}
int main(int argc,char**argv){
    k=argc-1; n=strlen(argv[1]);
    V G[16];
    for(int r=0;r<k;r++){ G[r].o=G[r].t=0; for(int i=0;i<n;i++){ if(argv[r+1][i]=='1') G[r].o|=1u<<i; if(argv[r+1][i]=='2') G[r].t|=1u<<i; } }
    int nL=1; for(int r=0;r<k;r++) nL*=3;
    V *L=malloc(sizeof(V)*nL);
    for(int m=0;m<nL;m++){ V s={0,0}; int t=m; for(int r=0;r<k;r++){ int c=t%3; t/=3; for(int j=0;j<c;j++) s=add(s,G[r]); } L[m]=s; }
    uint32_t full=(n==32)?0xffffffffu:((1u<<n)-1);
    long long cosets=0, addable=0;
    int fr=n-k; long long nc=1; for(int i=0;i<fr;i++) nc*=3;
    for(long long w=0; w<nc; w++){
        V W={0,0}; long long t=w;
        for(int i=0;i<fr;i++){ int d=t%3; t/=3; if(d==1) W.o|=1u<<i; else if(d==2) W.t|=1u<<i; }
        cosets++;
        if(w==0) continue; /* the code itself */
        int ok=1;
        for(int ci=0; ci<nL && ok; ci++){
            V U = add(W, L[ci]);    /* u = w + c */
            uint32_t unz = U.o|U.t;
            for(int ai=0; ai<nL; ai++){
                V A=L[ai]; uint32_t anz=A.o|A.t; if(!anz) continue;
                /* rainbow {0,a,u} at i: a_i!=0, u_i!=0, u_i!=a_i */
                uint32_t neq = (U.o ^ A.o) | (U.t ^ A.t);
                if(!(anz & unz & neq & full)){ ok=0; break; }
            }
        }
        if(ok){ addable++; if(addable<=5){ printf("addable coset rep: "); for(int i=0;i<n;i++) putchar('0'+((W.o>>i)&1)+2*((W.t>>i)&1)); putchar('\n'); } }
    }
    printf("n=%d k=%d cosets=%lld addable_nonzero_cosets=%lld\n",n,k,cosets,addable);
    return 0;
}
