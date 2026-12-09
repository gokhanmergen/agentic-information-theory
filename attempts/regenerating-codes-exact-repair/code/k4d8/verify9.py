"""Independent standard-library verifier for certificates written by export9.py.

Model: n = d+1 storage variables W_0..W_{n-1} (bits 0..n-1) and repair messages
S_{j->i} (bit n + running index over ordered pairs j != i, j-major).  Valid
functional dependencies: W_j -> S_{j->i};  {S_{j->i}: j != i} -> W_i (exact
repair from the other d = n-1 nodes);  any k storage variables -> everything.
For any polymatroid h satisfying the constraints, h(X) = h(cl(X)), and the
S_n-average of h is again feasible, so h may be taken constant on S_n-orbits.

The certificate asserts the exact identity, coordinatewise on orbits,
  wa*h(W_0) + wb*h(S_{0->1}) - (1/den) * sum_r w_r * E_r = rhs*h(ALL) + c*h(empty)
with every E_r >= 0 an elemental submodularity h(Xa)+h(Xb)-h(Xab)-h(X) or a
monotonicity h(X+v)-h(X).  With h(empty)=0, h(ALL)=1 this gives
wa*alpha + wb*beta >= rhs."""
import json, sys
from fractions import Fraction
from itertools import permutations, product

def make_ops(n, k):
    nv = n * n; FULL = (1 << nv) - 1; NODES = (1 << n) - 1
    eidx, out_m, in_m = {}, [0] * n, [0] * n
    idx = n
    for j in range(n):
        for i in range(n):
            if i != j:
                eidx[(j, i)] = idx; out_m[j] |= 1 << idx; in_m[i] |= 1 << idx; idx += 1
    def close(m):
        while True:
            p = m
            for j in range(n):
                if m >> j & 1: m |= out_m[j]
            for i in range(n):
                if not (m >> i & 1) and m & in_m[i] == in_m[i]: m |= 1 << i
            if bin(m & NODES).count("1") >= k: return FULL
            if m == p: return m
    cache = {}
    def canon(m):
        m = close(m)
        if m == FULL or m == 0: return m
        if m in cache: return cache[m]
        S = [i for i in range(n) if m >> i & 1]
        E = [(j, i) for (j, i), b in eidx.items() if j not in S and m >> b & 1]
        col = {}
        for v in range(n):
            od = sum(1 for (j, i) in E if j == v); idg = sum(1 for (j, i) in E if i == v)
            col.setdefault((v not in S, od, idg), []).append(v)
        groups = []
        for key in sorted(col):
            g = col[key]
            groups.append([tuple(g)] if (key[0] and key[1] == 0 and key[2] == 0) else list(permutations(g)))
        base = 0
        for s in range(len(S)): base |= (1 << s) | out_m[s]
        best = None
        for pick in product(*groups):
            order = [v for g in pick for v in g]
            pos = {v: t for t, v in enumerate(order)}
            cand = base
            for (j, i) in E: cand |= 1 << eidx[(pos[j], pos[i])]
            if best is None or cand < best: best = cand
        cache[m] = best
        return best
    return close, canon, eidx, FULL

def run(path):
    C = json.load(open(path))
    n, k = C["n"], C["k"]
    close, canon, eidx, FULL = make_ops(n, k)
    bal = {}
    def add(m, v):
        key = canon(m); bal[key] = bal.get(key, 0) + v
    den = C["denominator"]
    add(1 << 0, C["w_alpha"] * den); add(1 << eidx[(0, 1)], C["w_beta"] * den)
    for w, X, a, b in C["sub"]:
        X = int(X); assert w > 0 and not (X >> a & 1) and not (X >> b & 1) and a != b
        add(X | 1 << a, -w); add(X | 1 << b, -w); add(X | 1 << a | 1 << b, w); add(X, w)
    for w, X, v in C["mono"]:   # h(X + v) - h(X) >= 0
        X = int(X); assert w > 0
        add(X | 1 << v, -w); add(X, w)
    bal.pop(0, None)
    full = bal.pop(FULL, 0)
    bad = {k_: v for k_, v in bal.items() if v != 0}
    assert not bad, f"{len(bad)} nonzero orbit coordinates"
    assert Fraction(full, den) == C["rhs"], (Fraction(full, den), C["rhs"])
    print(f"OK {path}: {C['w_alpha']}*alpha + {C['w_beta']}*beta >= {C['rhs']} on ({n},{k},{n-1}); "
          f"{len(C['sub'])} submodularity + {len(C['mono'])} monotonicity terms, den {den}")

if __name__ == "__main__":
    for p in sys.argv[1:]: run(p)
