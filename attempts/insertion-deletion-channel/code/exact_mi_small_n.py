"""Independent exact check (no ambiguity counting): I(X^n; Y) for i.i.d. uniform X^n, computed from the full transition
law P(y | x) restricted to <= 2 edits (neglected mass O((n a)^3)), for the simple insertion channel (x_k -> x_k B)
and the Gallager channel (x_k -> B1 B2).  For uniform input Y | L is uniform, so
   I = H(L) + E[L] - n (h(a) + r a) + H(edits | X, Y),     r = 1 (simple), 2 (Gallager).
We report the per-edit ambiguity  A_n(a) = [I - H(L) - E L + n(h(a) + r a)] / (n a)  from the exact I, at a = 1e-4.
To first order A_n -> E log2 M as n grows (boundary effects O(1/n)); the uniform-input first-order capacity
coefficient is then G = -log2 e - (r - 1) + A.  Tegin-Duman's constants would need A = G1 + log2 e = 1.9328 (simple)
and A = G2 + log2 e + 1 = 1.8562 (Gallager)."""
import itertools, math, sys
from collections import defaultdict
def h(p): return 0 if p <= 0 or p >= 1 else -p*math.log2(p) - (1-p)*math.log2(1-p)
def channel_law(x, a, model):
    n = len(x); out = defaultdict(float)
    reps = ['0', '1'] if model == 'simple' else ['00', '01', '10', '11']
    def apply(x, pos_bits):
        s = list(x)
        for k, B in sorted(pos_bits, reverse=True):
            s[k] = (x[k] + B) if model == 'simple' else B
        return ''.join(s)
    for e in range(3):
        pe = a**e*(1-a)**(n-e)/len(reps)**e
        for pos in itertools.combinations(range(n), e):
            for Bs in itertools.product(reps, repeat=e):
                out[apply(x, list(zip(pos, Bs)))] += pe
    return out
a = float(sys.argv[1]) if len(sys.argv) > 1 else 1e-4
for model, r in (('simple', 1), ('gallager', 2)):
    for n in (4, 6, 8, 10, 12, 14):
        X = [''.join(b) for b in itertools.product('01', repeat=n)]
        PY = defaultdict(float); HYgX = 0.0; laws = {}
        for x in X:
            law = channel_law(x, a, model); tot = sum(law.values())
            for y, p in law.items():
                p /= tot; PY[y] += p/len(X); HYgX -= p*math.log2(p)/len(X)
        HY = -sum(p*math.log2(p) for p in PY.values()); I = HY - HYgX
        PL = defaultdict(float)
        for y, p in PY.items(): PL[len(y)] += p
        HL = -sum(p*math.log2(p) for p in PL.values()); EL = sum(l*p for l, p in PL.items())
        A = (I - HL - EL + n*(h(a) + r*a))/(n*a)
        print(f"{model:9s} n={n:2d}: per-edit ambiguity A_n = {A:.4f};  G_n = {-math.log2(math.e) - (r-1) + A:+.4f}", flush=True)
# Richardson extrapolation A_n = A - c/n + O(1/n^2) using consecutive even n is done in the attempt file from this log.
