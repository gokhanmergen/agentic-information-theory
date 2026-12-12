import itertools, sys, pickle, time, cdd
from fractions import Fraction as F
# usage: facets.py n p out.pkl
# Cone N = cone{ r_U : U nonempty } + cone{ e_S : S not in {B,C} } in R^{2^n-1}, B = first p elements, C = rest.
# Compute its facets (H-representation) exactly (rational arithmetic).
n=int(sys.argv[1]); p=int(sys.argv[2])
subs=list(range(1,1<<n)); D=len(subs); full=(1<<n)-1
Bm=(1<<p)-1; Cm=full&~Bm
gens=[[0]+[1 if (S&U) else 0 for S in subs] for U in subs]
gens+=[[0]+[1 if S==T else 0 for S in subs] for T in subs if T not in (Bm,Cm)]
t=time.time()
mat=cdd.matrix_from_array(gens, rep_type=cdd.RepType.GENERATOR)
P=cdd.polyhedron_from_matrix(mat)
H=cdd.copy_inequalities(P)
rows=[list(r) for r in H.array]
lin=set(H.lin_set)
print("facets",len(rows),"lin",len(lin),time.time()-t)
pickle.dump((rows,lin),open(sys.argv[3],"wb"))
