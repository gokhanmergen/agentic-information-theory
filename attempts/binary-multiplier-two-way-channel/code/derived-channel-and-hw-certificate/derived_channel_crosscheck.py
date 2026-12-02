#!/usr/bin/env python3
"""Independent float cross-checks of the derived-channel rate formula (no shared code with
derived_channel_opt.py / derived_channel_certify.py).
 (A) n = 2, random behavioural policy: compute I(S1; Y^2 | S2) = H(Y^2 | S2) literally, by
     enumerating deterministic strategies S_i (Kuhn: independent coins per local history) and
     compare with (1/n)-unnormalised  sum_t H(Y_t | Y^{t-1}, X2^t).
 (B) For a policy JSON: compute sum_t [H(Y^t, X2^t) - H(Y^{t-1}, X2^t)] from dictionary
     marginals of the full joint law of (X1^n, X2^n) and compare with the certified value.
Usage: derived_channel_crosscheck.py [policy.json ...]"""
import sys, json, itertools, math
from collections import defaultdict
import numpy as np
def H(d):
    return -sum(p*math.log2(p) for p in d.values() if p > 0)
def obs(x_own, x_other):
    return 0 if x_own == 0 else (1 if x_other == 0 else 2)
def joint(n, pol1, pol2):
    """dict (x1 tuple, x2 tuple) -> prob; pol(t, local-history tuple) -> P(X=1)."""
    out = {((), ()): 1.0}
    for t in range(n):
        new = defaultdict(float)
        for (x1, x2), pr in out.items():
            h1 = tuple(obs(a, b) for a, b in zip(x1, x2)); h2 = tuple(obs(b, a) for a, b in zip(x1, x2))
            a, b = pol1(t, h1), pol2(t, h2)
            for u in (0, 1):
                for v in (0, 1):
                    q = pr*(a if u else 1-a)*(b if v else 1-b)
                    if q > 0: new[(x1+(u,), x2+(v,))] += q
        out = new
    return out
def dirinfo(n, J):
    """sum_t H(Y_t | Y^{t-1}, X2^t) and the mirror term, from marginals."""
    R = [0.0, 0.0]
    for side in (0, 1):
        for t in range(1, n+1):
            A = defaultdict(float); B = defaultdict(float)
            for (x1, x2), pr in J.items():
                y = tuple(a*b for a, b in zip(x1, x2)); xo = x2 if side == 0 else x1
                A[(y[:t], xo[:t])] += pr; B[(y[:t-1], xo[:t])] += pr
            R[side] += H(A) - H(B)
    return R
# (A)
rng = np.random.default_rng(0); n = 2
hists = [((),)] + [((o,),) for o in range(3)]
P1 = {(): rng.uniform(.05, .95)}; P1.update({(o,): rng.uniform(.05, .95) for o in range(3)})
P2 = {(): rng.uniform(.05, .95)}; P2.update({(o,): rng.uniform(.05, .95) for o in range(3)})
keys = [(), (0,), (1,), (2,)]
def strategies(P):
    for bits in itertools.product((0, 1), repeat=4):
        pr = 1.0
        for k, b in zip(keys, bits): pr *= P[k] if b else 1-P[k]
        yield dict(zip(keys, bits)), pr
S1 = list(strategies(P1)); S2 = list(strategies(P2))
def run(s1, s2):
    x1a, x2a = s1[()], s2[()]; ya = x1a*x2a
    x1b, x2b = s1[(obs(x1a, x2a),)], s2[(obs(x2a, x1a),)]
    return (ya, x1b*x2b)
HY_S2 = 0.0; HY_S1 = 0.0
for s2, p2 in S2:
    d = defaultdict(float)
    for s1, p1 in S1: d[run(s1, s2)] += p1
    HY_S2 += p2*H(d)
for s1, p1 in S1:
    d = defaultdict(float)
    for s2, p2 in S2: d[run(s1, s2)] += p2
    HY_S1 += p1*H(d)
J = joint(2, lambda t, h: P1[h], lambda t, h: P2[h])
R = dirinfo(2, J)
print(f"(A) n=2: I(S1;Y^2|S2) = {HY_S2:.12f}  vs  sum_t H(Y_t|Y^(t-1),X2^t) = {R[0]:.12f}")
print(f"         I(S2;Y^2|S1) = {HY_S1:.12f}  vs  sum_t H(Y_t|Y^(t-1),X1^t) = {R[1]:.12f}")
assert abs(HY_S2-R[0]) < 1e-12 and abs(HY_S1-R[1]) < 1e-12
# (B)
for f in sys.argv[1:]:
    P = json.load(open(f)); n, den, num = P["n"], P["den"], P["num"]
    off = [(3**t-1)//2 for t in range(n+1)]
    def pol(t, h):
        idx = 0
        for o in h: idx = 3*idx + o
        return num[off[t]+idx]/den
    J = joint(n, pol, pol); R = dirinfo(n, J)
    print(f"(B) {f}: n={n}, joint support {len(J)}, R1 = {R[0]/n:.12f}, R2 = {R[1]/n:.12f}")
