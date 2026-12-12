"""3+2+1 with P, Q, R collinear on a stored line l (class j0).  P=(0,0), Q=v (direction of j0), R=r*v.
For the triangle choice (a,b,c) (classes != j0), R lies on S_c iff r = r(a,b,c) and on S_b iff r = r(a,c,b),
  r(a,u,w) = det(v,w_a) det(w_u,w_w) / ( det(w_u,w_a) det(v,w_w) ).
Part 1 (exact rationals): for each j0 find two choices whose killed r-sets are disjoint, and list the primes
  dividing a numerator of a difference (only those primes can merge the sets mod p).
Part 2 (all small primes): direct check with three_two_one.serve for every collinear (P,Q,R), 5<=p<=pmax.
Usage: python collinear_321.py pmax"""
import sys, itertools
from fractions import Fraction

W = [(0, 1), (1, 0), (1, 1), (1, 2), (1, 3)]
det = lambda x, y: x[0] * y[1] - x[1] * y[0]


def r(v, a, u, w):
    return Fraction(det(v, W[a]) * det(W[u], W[w]), det(W[u], W[a]) * det(v, W[w]))


def killed(j0, a, b, c):
    v = W[j0]
    return {r(v, a, b, c), r(v, a, c, b)}


bad_primes = set()
for j0 in range(5):
    others = [i for i in range(5) if i != j0]
    choices = [(a, b, c) for a in others for b, c in itertools.combinations([i for i in others if i != a], 2)]
    found = None
    for c1, c2 in itertools.combinations(choices, 2):
        K1, K2 = killed(j0, *c1), killed(j0, *c2)
        if not (K1 & K2):
            nums = [abs((x - y).numerator) for x in K1 for y in K2]
            # also killed values 0 and 1 are irrelevant (R != P,Q); keep it simple and record all primes
            primes = {q for n in nums for q in range(2, n + 1) if n % q == 0 and all(q % d for d in range(2, q))}
            if found is None or max(primes or {0}) < max(found[2] or {0}):
                found = (c1, c2, primes, K1, K2)
    print("j0=%d disjoint pair %s %s killed %s %s; primes that could merge them: %s"
          % (j0, found[0], found[1], sorted(found[3]), sorted(found[4]), sorted(found[2])))
    bad_primes |= found[2]
print("union of exceptional primes:", sorted(bad_primes))

if len(sys.argv) > 1:
    from three_two_one import serve, cls
    pmax = int(sys.argv[1])
    for p in [q for q in range(5, pmax + 1) if all(q % d for d in range(2, q))]:
        fails = 0
        for j0 in range(5):
            v = W[j0]
            Q = (v[0] % p, v[1] % p)
            if Q[0] == 0:
                Q = (0, 1)
            else:  # normalise to (1, s) form used by triangle_config
                inv = pow(Q[0], p - 2, p)
                Q = (1, Q[1] * inv % p)
            for t in range(2, p):
                R = (Q[0] * t % p, Q[1] * t % p)
                if serve(p, (0, 0), Q, R) is None:
                    fails += 1
        print("p=%d collinear 3+2+1 failures: %d" % (p, fails), flush=True)
