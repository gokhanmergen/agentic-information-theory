"""Independent implementation of the finite LP of 2026-12-02-codex-scheduled.md (orbital-codes-capacity, Claim 1) and
check of Claim 2: C_ab(p) = J_3(p)/3 for 0 < p <= 1/48.
Blocks: abelian groups A of order s <= S (one per isomorphism class), every binary pattern u: A -> {0,1};
B_b = A/Stab(u); rows = translates of u through s BSC uses; I_b(H) = mutual information of the uniform prior on H's rows.
S: smallest integer >= 3 with log2(s)/s <= L for all s > S, L = I_b(B_b)/2 for A = Z2, u = 01.
LP: max sum r x_{l,r}  s.t.  sum_b s_b w_b = 1,  sum (r - a_{l,r}) x_{l,r} <= sum_b w_b I_b(H_{b,a})  for all a."""
import itertools, sys, numpy as np
from math import log2
from scipy.optimize import linprog
def groups_of_order(s):
    # finite abelian groups as tuples of cyclic orders (invariant-factor-free list is fine for s <= 8)
    out = []
    def parts(n, m):
        if n == 1: yield (); return
        for d in range(min(n, m), 1, -1):
            if n % d == 0:
                for rest in parts(n//d, d): yield (d,) + rest
    for c in parts(s, s):
        # keep only canonical (each prime-power decomposition once): use sorted primary decomposition as key
        out.append(c)
    # dedupe isomorphic ones via primary decomposition
    def primary(c):
        res = []
        for m in c:
            k = m; q = 2
            while k > 1:
                if k % q == 0:
                    e = 1
                    while k % q == 0: k //= q; e *= q
                    res.append(e)
                q += 1
        return tuple(sorted(res))
    seen = {}
    for c in out: seen.setdefault(primary(c), c)
    return list(seen.values()) if s > 1 else [()]
def h2(t): return 0 if t in (0, 1) else -t*log2(t) - (1-t)*log2(1-t)
def block_data(cyc, p):
    elems = list(itertools.product(*[range(m) for m in cyc])) if cyc else [()]
    s = len(elems); idx = {e: i for i, e in enumerate(elems)}
    add = lambda x, y: tuple((a + b) % m for a, b, m in zip(x, y, cyc))
    ys = np.array(list(itertools.product((0, 1), repeat=s)))
    blocks = []
    for u in itertools.product((0, 1), repeat=s):
        stab = [g for g in elems if all(u[idx[add(x, g)]] == u[idx[x]] for x in elems)]
        # coset representatives of Stab; B = A/Stab with addition on representatives
        reps, cos = [], {}
        for g in elems:
            key = frozenset(add(g, t) for t in stab)
            if key not in cos: cos[key] = len(reps); reps.append(g)
        def make(reps=reps, stab=stab, cos=cos):
            coset_of = lambda g: cos[frozenset(add(g, t) for t in stab)]
            def mult(m, z):  # m * reps[z] in B
                g = tuple([0]*len(cyc))
                for _ in range(m): g = add(g, reps[z])
                return coset_of(g)
            addB = lambda z1, z2: coset_of(add(reps[z1], reps[z2]))
            return coset_of, mult, addB
        coset_of, mult, addB = make()
        rows = []
        for g in reps:
            w = np.array([u[idx[add(x, g)]] for x in elems])
            d = (ys != w).sum(1); rows.append(p**d*(1-p)**(s-d))
        rows = np.array(rows)
        blocks.append(dict(s=s, rows=rows, nB=len(reps), mult=mult, add=addB))
    return blocks
def I_uniform(rows, H):
    R = rows[sorted(H)]; Q = R.mean(0)
    return float(np.mean(np.sum(R*np.log2(R/Q), 1)))
def subgroup_sum(b, gens_sets):
    H = {0}
    for G in gens_sets: H |= set(G)
    changed = True
    while changed:
        changed = False
        for x in list(H):
            for y in list(H):
                z = b['add'](x, y)
                if z not in H: H.add(z); changed = True
    return H
def lp_value(p, S=None):
    # cutoff
    w01 = np.array([[1, 0]]); L = None
    blk = [bb for bb in block_data((2,), p) if bb['nB'] == 2][0]
    L = I_uniform(blk['rows'], set(range(2)))/2
    if S is None:
        S = 3
        while any(log2(s)/s > L for s in range(S+1, 200)): S += 1
    from math import lcm
    E = lcm(*range(1, S+1))
    pr = [(l, r) for l in range(2, S+1) if all(l % q for q in range(2, l)) for r in range(1, 50) if E % (l**r) == 0]
    avecs = list(itertools.product(*[range(r+1) for (l, r) in pr]))
    blocks = []
    for s in range(1, S+1):
        for cyc in groups_of_order(s):
            for b in block_data(cyc, p):
                coeffs = []
                for a in avecs:
                    parts = []
                    for (l, r), al in zip(pr, a):
                        Bm = [z for z in range(b['nB']) if b['mult'](l**r, z) == 0]
                        parts.append({b['mult'](l**al, z) for z in Bm})
                    H = subgroup_sum(b, parts)
                    coeffs.append(I_uniform(b['rows'], H) if len(H) > 1 else 0.0)
                blocks.append((s, coeffs))
    nb, nx = len(blocks), len(pr)
    # variables: w_b (nb), x (nx); minimize -sum r x
    c = np.r_[np.zeros(nb), -np.array([r for (l, r) in pr], float)]
    A_ub = [np.r_[-np.array([blk[1][k] for blk in blocks]), np.array([r - al for (l, r), al in zip(pr, a)], float)] for k, a in enumerate(avecs)]
    A_eq = [np.r_[np.array([blk[0] for blk in blocks], float), np.zeros(nx)]]
    res = linprog(c, A_ub=np.array(A_ub), b_ub=np.zeros(len(avecs)), A_eq=np.array(A_eq), b_eq=[1.0], bounds=(0, None), method='highs')
    return -res.fun, S, L, len(blocks)
def J3(p):
    rows = [b for b in block_data((3,), p) if b['nB'] == 3 and b['rows'].shape[0] == 3]
    # pick pattern 100 (weight 1)
    for b in block_data((3,), p):
        if b['nB'] == 3 and abs(b['rows'][0].sum() - 1) < 1e-12:
            pass
    from itertools import product
    words = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]; ys = np.array(list(product((0, 1), repeat=3)))
    R = np.array([[p**(ys[j] != w).sum()*(1-p)**(3-(ys[j] != w).sum()) for j in range(8)] for w in words])
    Q = R.mean(0); return float(np.mean(np.sum(R*np.log2(R/Q), 1)))
if __name__ == '__main__':
    print(f"{'p':>9} {'S':>2} {'#blocks':>7} {'C_ab (LP)':>11} {'J3/3':>10} {'LP - J3/3':>11} {'C=1-h(p)':>9}")
    for p in [1/200, 1/100, 1/60, 1/48, 1/40, 1/30, 1/20, 0.08]:
        v, S, L, nb = lp_value(p)
        print(f"{p:9.5f} {S:2d} {nb:7d} {v:11.6f} {J3(p)/3:10.6f} {v - J3(p)/3:+11.2e} {1-h2(p):9.5f}", flush=True)
