"""Certified UPPER bound on the separation ratio rho_sep for the triangular source
P(0,0)=P(0,1)=P(1,1)=1/3 over the Blackwell channel x=0->(0,0), x=1->(0,1), x=2->(1,1).

Weak duality (Claim 5 in the attempt file): for any lambda0 >= 0 and affine tangents ell, L,
  rho_sep <= [ max_pi (A+ell)(pi) + max_s (B-ell)(s) ] / [ (1+lambda0) log2 3 + L(P) + min_s (d-L)(s) ]
with (simplex coordinates s=(s0,s1,s2) = (P(x=0),P(x=1),P(x=2)) on the channel side and
(P(00),P(01),P(11)) on the source side; h(t)=phi(t)+phi(1-t), phi(t)=-t log2 t)
  A(s) = c (h(s0)+h(s2)),           c = (1+lambda0)/2
  B(s) = -c (h(s0)+h(s2)) + H(s)
  d(s) = -(1+lambda0) H(s) + h(s0) + h(s2).
Each max/min over the simplex is certified by ball-arithmetic branch and bound (simplexbnb.py).
"""
import time
from flint import arb, fmpq
from simplexbnb import certify_max, certify_min

lam0 = fmpq(79, 200)
c = (1 + lam0)/2
ell = fmpq(-5832, 10000)       # tangent slope (same for s0 and s2 by symmetry)
L = fmpq(6183, 10000)
T1 = fmpq(89516, 100000)       # claimed bound: max (A + ell)  <= T1   (float grid max ~ 0.895139)
T2 = fmpq(69994, 100000)       # claimed bound: max (B - ell)  <= T2   (float grid max ~ 0.699922)
T3 = fmpq(-80520, 100000)      # claimed bound: min (d - L)    >= T3   (float grid min ~ -0.805186)

FA = ([(c, 's0'), (c, '1-s0'), (c, 's2'), (c, '1-s2')], ell, ell, fmpq(0))
FB = ([(1 - c, 's0'), (-c, '1-s0'), (1 - c, 's2'), (-c, '1-s2'), (fmpq(1), 's1')], -ell, -ell, fmpq(0))
Fd = ([(-lam0, 's0'), (fmpq(1), '1-s0'), (-lam0, 's2'), (fmpq(1), '1-s2'), (-(1 + lam0), 's1')], -L, -L, fmpq(0))

t = time.time()
ok1, n1, bad1 = certify_max(FA, T1); print('max(A+ell) <= %s : %s  (%d boxes)' % (T1, ok1, n1), flush=True)
ok2, n2, bad2 = certify_max(FB, T2); print('max(B-ell) <= %s : %s  (%d boxes)' % (T2, ok2, n2), flush=True)
ok3, n3, bad3 = certify_min(Fd, T3); print('min(d-L)   >= %s : %s  (%d boxes)' % (T3, ok3, n3), flush=True)
assert ok1 and ok2 and ok3, (bad1, bad2, bad3)
log3 = arb(3).log()/arb(2).log()
num = arb(T1) + arb(T2)
den = (1 + arb(lam0))*log3 + arb(2*L/3) + arb(T3)
bound = num/den
print('certified: rho_sep <=', bound, ' upper end', bound.upper())
print('elapsed %.1fs' % (time.time() - t))
