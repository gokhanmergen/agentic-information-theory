"""Exhaustive check (k=1..5) of the difference-set reformulation of Williamson's Gamma_k:
A is forbidden iff R(A) is a subset of U(A)-V(A) (U, V = missing X / Y indices, R = present helpers);
and of the dual: B in Gamma_k^* iff W(B) subset of P(B)-Q(B) (P,Q present X/Y indices, W missing helpers),
with Gamma^* := {B : complement(B) not in Gamma}."""
for k in range(1,6):
    N=3*k; full=(1<<N)-1
    def auth(A): return any((A>>(2*k+s))&1 and all(((A>>(k+i))&1) or ((A>>((i+s)%k))&1) for i in range(k)) for s in range(k))
    def parts(A):
        P={i for i in range(k) if A>>i&1}; Q={i for i in range(k) if A>>(k+i)&1}; Rr={s for s in range(k) if A>>(2*k+s)&1}
        return P,Q,Rr
    ok=True
    for A in range(1<<N):
        P,Q,Rr=parts(A); U=set(range(k))-P; V=set(range(k))-Q
        diff={(u-v)%k for u in U for v in V}
        ok&= (not auth(A))==(Rr<=diff)
        B=full^A  # B in dual iff A=complement(B) not in Gamma
        Pb,Qb,Rb=parts(B); Wb=set(range(k))-Rb
        ok&= (not auth(A))==(Wb<={(p-q)%k for p in Pb for q in Qb})
    print(k,ok)
