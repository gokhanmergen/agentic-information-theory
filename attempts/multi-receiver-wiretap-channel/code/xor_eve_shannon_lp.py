#!/usr/bin/env python3
"""Shannon-LP evidence for the common-function lemma (attempt 2026-12-08, claude-opus-5-5).

Channel W_xor(0,pa,pb,pc): X=(X1,X2) in {0,1}^2, Y1=X1 ("a"), Y2=X2 ("b"), Eve sees per letter
an independent view S_i in {a,b,c} with probabilities (pa,pb,pc), where c = X1 xor X2.

Ground set of the polymatroid: M, and a_i,b_i,c_i for i<n.  Constraints used: all elemental
Shannon inequalities, H(view)<=1, and the per-letter triangle H(a_i b_i)=H(a_i c_i)=H(b_i c_i)=H(a_i b_i c_i).
Modes:
  exact  n pa pb        : max E_S H(M|Z_S)  s.t. H(M|a^n)=H(M|b^n)=0
  robust n pa pb kappa  : max E_S H(M|Z_S) - kappa*(H(M|a^n)+H(M|b^n))   (M arbitrary)
  tau    n              : for each type vector tau in {A,B}^n, max E_T H(M|c_T, e_{T^c}),  T uniform
  skbound n pa pb       : max E_S I(a^n;b^n|Z_S)  (no M; secret-key bound, Dead End 1)
  pair   n              : pointwise pairing H(M|Z)+H(M|Z') for complementary c-sets (fails)
Requires scipy>=1.9 (HiGHS).  Each run takes < 10 s for n<=3.
"""
import itertools, sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, csr_matrix

def build(n, common_function=True):
    G = 1 + 3 * n; N = 1 << G
    A = lambda i: 1 << (1 + 3 * i); B = lambda i: 1 << (2 + 3 * i); C = lambda i: 1 << (3 + 3 * i)
    v = lambda T: T - 1
    ub, rhs, eq, eqb = [], [], [], []
    full = N - 1
    for i in range(G):
        c = {v(full): -1.0}
        if full ^ (1 << i): c[v(full ^ (1 << i))] = 1.0
        ub.append(c); rhs.append(0.0)
    for i in range(G):
        for j in range(i + 1, G):
            rest = [k for k in range(G) if k not in (i, j)]
            for r in range(len(rest) + 1):
                for K in itertools.combinations(rest, r):
                    Km = sum(1 << k for k in K); c = {}
                    for T, x in ((Km | 1 << i, -1), (Km | 1 << j, -1), (Km | 1 << i | 1 << j, 1), (Km, 1)):
                        if T: c[v(T)] = c.get(v(T), 0) + x
                    ub.append(c); rhs.append(0.0)
    for i in range(n):
        for x in (A(i), B(i), C(i)):
            ub.append({v(x): 1.0}); rhs.append(1.0)
        abc = A(i) | B(i) | C(i)
        for pr in (A(i) | B(i), A(i) | C(i), B(i) | C(i)):
            eq.append({v(abc): 1.0, v(pr): -1.0}); eqb.append(0.0)
    an = sum(A(i) for i in range(n)); bn = sum(B(i) for i in range(n))
    if common_function:
        eq.append({v(an | 1): 1.0, v(an): -1.0}); eqb.append(0.0)
        eq.append({v(bn | 1): 1.0, v(bn): -1.0}); eqb.append(0.0)
    nv = N - 1
    def mk(rs):
        Mx = lil_matrix((len(rs), nv))
        for r, cf in enumerate(rs):
            for k, x in cf.items(): Mx[r, k] += x
        return csr_matrix(Mx)
    return dict(n=n, A=A, B=B, C=C, v=v, nv=nv, an=an, bn=bn, Aub=mk(ub), bub=rhs, Aeq=mk(eq), beq=eqb)

def maximize(L, terms):
    """terms: list of (set, coeff) -> maximize sum coeff*h(set)."""
    c = np.zeros(L['nv'])
    for T, x in terms:
        if T: c[L['v'](T)] -= x
    res = linprog(c, A_ub=L['Aub'], b_ub=L['bub'], A_eq=L['Aeq'], b_eq=L['beq'], bounds=(0, None), method='highs')
    assert res.status == 0, res.message
    return -res.fun

def cond_terms(Z, w):  # w * H(M|Z) = w*(h(MZ)-h(Z))
    return [(Z | 1, w), (Z, -w)]

def eve_terms(L, pa, pb):
    n = L['n']; pc = 1 - pa - pb; terms = []
    for pt in itertools.product('abc', repeat=n):
        pr = float(np.prod([{'a': pa, 'b': pb, 'c': pc}[t] for t in pt]))
        if pr == 0: continue
        Z = sum({'a': L['A'], 'b': L['B'], 'c': L['C']}[t](i) for i, t in enumerate(pt))
        terms += cond_terms(Z, pr)
    return terms

if __name__ == '__main__':
    mode = sys.argv[1]; n = int(sys.argv[2])
    if mode == 'exact':
        pa, pb = float(sys.argv[3]), float(sys.argv[4]); L = build(n)
        val = maximize(L, eve_terms(L, pa, pb))
        print(f"exact n={n} (pa,pb,pc)=({pa},{pb},{1-pa-pb:.3f}): max E H(M|Z)/n = {val/n:.6f}")
    elif mode == 'robust':
        pa, pb, kap = map(float, sys.argv[3:6]); L = build(n, common_function=False)
        t = eve_terms(L, pa, pb) + cond_terms(L['an'], -kap) + cond_terms(L['bn'], -kap)
        val = maximize(L, t)
        print(f"robust n={n} (pa,pb,pc)=({pa},{pb},{1-pa-pb:.3f}) kappa={kap}: max/n = {val/n:.6f}")
    elif mode == 'tau':
        L = build(n)
        for tau in itertools.product('AB', repeat=n):
            t = []
            for T in itertools.product([0, 1], repeat=n):
                Z = sum(L['C'](i) if T[i] else (L['A'](i) if tau[i] == 'A' else L['B'](i)) for i in range(n))
                t += cond_terms(Z, 0.5 ** n)
            print(f"tau={''.join(tau)}: max E_T H(M|Z)/n = {maximize(L, t)/n:.6f}")
    elif mode == 'skbound':
        pa, pb = float(sys.argv[3]), float(sys.argv[4]); L = build(n, common_function=False)
        t = []
        for pt in itertools.product('abc', repeat=n):
            pr = float(np.prod([{'a': pa, 'b': pb, 'c': 1 - pa - pb}[x] for x in pt]))
            Z = sum({'a': L['A'], 'b': L['B'], 'c': L['C']}[x](i) for i, x in enumerate(pt))
            t += [(L['an'] | Z, pr), (L['bn'] | Z, pr), (L['an'] | L['bn'] | Z, -pr), (Z, -pr)]
        print(f"skbound n={n}: max E I(a;b|Z)/n = {maximize(L, t)/n:.6f}")
    elif mode == 'pair':
        L = build(n); worst = 0.0
        for tau in itertools.product('AB', repeat=n):
            for T in itertools.product([0, 1], repeat=n):
                Z = Zp = 0
                for i in range(n):
                    own = L['A'](i) if tau[i] == 'A' else L['B'](i)
                    if T[i]: Z |= L['C'](i); Zp |= own
                    else: Z |= own; Zp |= L['C'](i)
                worst = max(worst, maximize(L, cond_terms(Z, 1) + cond_terms(Zp, 1)) - n)
        print(f"pair n={n}: max over patterns of [H(M|Z)+H(M|Z')] - n = {worst:.6f}")
