import itertools, math
# GF(4): 0,1,2=a,3=a^2 ; addition = xor; mult table
def mul(x,y):
    if x==0 or y==0: return 0
    lg={1:0,2:1,3:2}; ex=[1,2,3]
    return ex[(lg[x]+lg[y])%3]
G=[[1,0,1,1,1],[0,1,1,2,3]]
C=[]
for a in range(4):
  for b in range(4):
    C.append(tuple(mul(a,G[0][i])^mul(b,G[1][i]) for i in range(5)))
def sep(t):
    return any(len({w[i] for w in t})==4 for i in range(5))
S=sum(sep(t) for t in itertools.combinations(C,4))
M=len(C); n=5
p=1-24*S/M**4
print(S, p, math.log2(1/p)/(3*n))
