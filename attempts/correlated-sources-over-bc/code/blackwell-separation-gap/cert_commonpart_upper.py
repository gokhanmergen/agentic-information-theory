"""Certified UPPER bound on rho* for the common-part source over the Blackwell channel.

Source (Lean weights w over Fin 3 x Fin 3): w(0,0)=4, w(i,j)=7 for i,j in {1,2}, else 0 (total 32), i.e.
C = 1{U>=1} ~ Bern(7/8) is the Gacs-Korner common part and, given C=1, U,V are independent uniform on {1,2}.
H(C) = h(1/8), H(U,V) = h(1/8) + 7/4.

Converse (Claim 2): if rho is transmissible then for some p(w,x)
   rho H(C) <= min_j I(W;Y_j),   rho H(U,V) <= min_j I(W;Y_j) + H(Y1,Y2|W).
Hence for mu0 >= 0:  rho (mu0 H(C) + H(UV)) <= max_{p(w,x)} [(1+mu0) Ibar + H(Y|W)]
                                          <= max (A+ell) + max (B-ell)   (same A,B as cert_sep_upper.py)
"""
from flint import arb, fmpq
from simplexbnb import certify_max

mu0 = fmpq(257, 625)
c = (1 + mu0)/2
ell = fmpq(-5637, 10000)
T1 = fmpq(92465, 100000)      # float grid max ~ 0.924556
T2 = fmpq(67585, 100000)      # float grid max ~ 0.675753
FA = ([(c, 's0'), (c, '1-s0'), (c, 's2'), (c, '1-s2')], ell, ell, fmpq(0))
FB = ([(1 - c, 's0'), (-c, '1-s0'), (1 - c, 's2'), (-c, '1-s2'), (fmpq(1), 's1')], -ell, -ell, fmpq(0))
ok1, n1, _ = certify_max(FA, T1); print('max(A+ell) <=', T1, ok1, n1, 'boxes', flush=True)
ok2, n2, _ = certify_max(FB, T2); print('max(B-ell) <=', T2, ok2, n2, 'boxes', flush=True)
assert ok1 and ok2
LN2 = arb(2).log()
def hb(p): p = arb(p); return -(p*p.log() + (1-p)*(1-p).log())/LN2
HC = hb(fmpq(1, 8)); HUV = HC + arb(fmpq(7, 4))
bound = (arb(T1) + arb(T2))/(arb(mu0)*HC + HUV)
print('H(C) =', HC, ' H(UV) =', HUV)
print('certified: rho* <=', bound, ' upper end', bound.upper())
