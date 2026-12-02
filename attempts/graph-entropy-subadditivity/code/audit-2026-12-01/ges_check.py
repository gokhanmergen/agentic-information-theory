# Independent audit checks for graph-entropy-subadditivity attempt c5-or-power.
import itertools
Dset={0,2,3}  # differences that are "equal or non-adjacent" in C5: 0, +-2
def nonadj_block(d):  # distinct & non-adjacent in G = C5^{v3}
    return any(d) and all(c in Dset for c in d)
def indep(S, blocks):
    for a,b in itertools.combinations(S,2):
        d=[(x-y)%5 for x,y in zip(a,b)]
        if not any(nonadj_block(d[3*i:3*i+3]) for i in range(blocks)): return False
    return True
# alpha(G)=8 by brute force via clique of differences
V3=list(itertools.product(range(5),repeat=3))
best=0
def rec(S,cands):
    global best
    best=max(best,len(S))
    for i,v in enumerate(cands):
        if len(S)+len(cands)-i<=best: return
        rec(S+[v],[w for w in cands[i+1:] if nonadj_block([(a-b)%5 for a,b in zip(v,w)])])
rec([(0,0,0)],[w for w in V3 if nonadj_block(w)])
print("alpha(C5^{v3}) =",best)
# S80: vertex (x,y), x,y in Z5^3; fibre u_j=(x_j,y_j)
I5=[(t,2*t%5) for t in range(5)]; F2=list(itertools.product((0,2),repeat=2))
S80=[(u1[0],u2[0],u3[0],u1[1],u2[1],u3[1]) for u1 in F2 for u2 in F2 for u3 in I5]
print("|S80| =",len(set(S80)),"independent in G^{x2}:",indep(S80,2))
# Claim 2 arithmetic
import math
print("125/(5*sqrt5) =",125/(5*math.sqrt(5)),"= 5sqrt5 =",5*math.sqrt(5))
print("Rosenfeld-Hales k=3: floor(12.5*99) =",math.floor(12.5*99), "; 8*391600 == 31328*100:",8*391600==31328*100, "; 391600*10/125 =",391600*10/125)
