# Rank profile of the GF(17) Gamma_2 scheme of the 2026-12-05 attempt (run from this directory).
# Prints [coalition] rank rank_with_secret. claude-opus-5-5, 2026-12-07.
import numpy as np
src=open("verify_matching_selector_sharpening.py").read()
start=src.index("    parts = ["); end=src.index("    ]",start)+5
ns={"np":np}; exec("parts = ["+src[start:end].split("parts = [",1)[1],ns); parts=ns["parts"]
P=17
def rank(M):
    A=[list(map(int,r)) for r in M]; r=0
    for c in range(10):
        piv=next((i for i in range(r,len(A)) if A[i][c]%P),None)
        if piv is None: continue
        A[r],A[piv]=A[piv],A[r]; inv=pow(A[r][c],P-2,P); A[r]=[x*inv%P for x in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]%P: f=A[i][c]; A[i]=[(x-f*y)%P for x,y in zip(A[i],A[r])]
        r+=1
    return r
names=["X0","X1","Y0","Y1","h0","h1"]
S=[[1,0]+[0]*8,[0,1]+[0]*8]
def H(idx,withS=False):
    rows=[r for i in idx for r in parts[i]]+(S if withS else [])
    return rank(rows) if rows else 0
import itertools
for r in range(1,7):
    for c in itertools.combinations(range(6),r):
        print([names[i] for i in c],H(c),H(c,True))
