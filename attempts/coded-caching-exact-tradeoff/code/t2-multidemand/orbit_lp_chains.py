"""(Variant of orbit_lp.py that also adds J-broadcast genie chains.)
Orbit-reduced LP: demand-free symmetric polymatroid x(u,f), single distinct demand g(a,p,r),
plus YMA Lemma 5 multi-demand inequalities.  Exploration."""
import sys, itertools
from fractions import Fraction as Fr
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog


class OrbitLP:
    def __init__(self, N, K, use_single=True, lemma5='orig'):
        self.N, self.K = N, K
        self.idx = {}
        self.rows = []  # list of (dict key->coef, const)  meaning sum coef*var + const >= 0
        self.eqs = []
        self.var('R'); self.var('M')
        N_, K_ = N, K
        # demand-free elemental inequalities
        for u in range(K + 1):
            for f in range(N + 1):
                S = (False, frozenset(range(u)), frozenset(range(f)))
                self.add_elemental_from(S, single=False)
        if use_single:
            for u in range(K + 1):
                for p in range(u + 1):
                    for q in range(K - u + 1):
                        for r in range(N - K + 1):
                            U = frozenset(range(u))
                            A = frozenset(range(p)) | frozenset(range(u, u + q)) | frozenset(range(K, K + r))
                            self.add_elemental_from((False, U, A), single=True)
                            self.add_elemental_from((True, U, A), single=True)
        # cache and rate
        self.rows.append(({'M': 1, self.key(False, {0}, set()): -1}, 0))
        if use_single:
            self.rows.append(({'R': 1, self.key(True, set(), set()): -1}, 0))
        self.lemma5 = lemma5
        if getattr(self, 'multi', True):
            # J-broadcast genie chains: J R >= sum_i x(i,F_i)-x(i,F_{i-1}), F_i = min(N, J i)
            for J in range(1, N + 1):
                for s in range(1, K + 1):
                    terms = [(J, 'R')]
                    for i in range(1, s + 1):
                        Fi, Fp = min(N, J * i), min(N, J * (i - 1))
                        if Fi == Fp: break
                        terms += [(-1, self.key(False, set(range(i)), set(range(Fi)))), (1, self.key(False, set(range(i)), set(range(Fp))))]
                    d, c = self.lin(terms)
                    self.rows.append((d, c))
        if lemma5:
            for n in range(max(1, K - N + 1), K):
                amax = (N - 1) // (K - n)
                alist = [amax] if lemma5 == 'orig' else range(1, amax + 1)
                for a in alist:
                    b = N - a * (K - n)
                    self.add_lemma5(n, a, b)

    def var(self, k):
        if k not in self.idx:
            self.idx[k] = len(self.idx)
        return k

    def key(self, hasX, U, A):
        N, K = self.N, self.K
        U = frozenset(U); A = frozenset(A)
        if hasX:
            A = A | frozenset(U)  # user k requests file k
            if len(A) == N:
                return 'full'
            return self.var(('g', len(U), len([i for i in A if i < K]), len([i for i in A if i >= K])))
        if len(A) == N:
            return 'full'
        if len(U) == 0:
            return ('const', len(A))
        return self.var(('x', len(U), len(A)))

    def lin(self, terms):
        """terms: list of (coef, key) -> (dict, const)"""
        d = {}; c = 0
        for co, k in terms:
            if k == 'full':
                c += co * self.N
            elif isinstance(k, tuple) and k[0] == 'const':
                c += co * k[1]
            else:
                d[k] = d.get(k, 0) + co
        d = {k: v for k, v in d.items() if v != 0}
        return d, c

    def add_elemental_from(self, S, single):
        hasX, U, A = S
        N, K = self.N, self.K
        # candidate new elements (one rep per type, two reps for pairs of the same type)
        cands = []
        if single and not hasX:
            cands.append(('X',))
        Aall = A | (U if hasX else frozenset())
        cu = [k for k in range(K) if k not in U]
        on = [k for k in cu if k in Aall]
        off = [k for k in cu if k not in Aall]
        for lst in (on, off):
            for k in lst[:2]:
                cands.append(('Z', k))
        fr = [i for i in range(K) if i not in Aall and i in U]
        fo = [i for i in range(K) if i not in Aall and i not in U]
        fu = [i for i in range(K, N) if i not in Aall]
        for lst in (fr, fo, fu):
            for i in lst[:2]:
                cands.append(('W', i))

        def add(S, e):
            hX, U2, A2 = S
            if e[0] == 'X':
                return (True, U2, A2)
            if e[0] == 'Z':
                return (hX, U2 | {e[1]}, A2)
            return (hX, U2, A2 | {e[1]})
        k0 = self.key(*S)
        for i, j in itertools.combinations(cands, 2):
            Si = add(S, i); Sj = add(S, j); Sij = add(Si, j)
            d, c = self.lin([(1, self.key(*Si)), (1, self.key(*Sj)), (-1, k0), (-1, self.key(*Sij))])
            if d:
                self.rows.append((d, c))
        for i in cands:
            Si = add(S, i)
            d, c = self.lin([(1, self.key(*Si)), (-1, k0)])
            if d:
                self.rows.append((d, c))

    def add_lemma5(self, n, a, b):
        N, K = self.N, self.K
        c = Fr(2, n * (n + 1) * a)
        x = lambda f: self.key(False, {0}, set(range(f)))
        terms = [(1, 'R'), (-1, x(1)), (1, x(0))]
        const = -c * a * n * (K - n)
        terms.append((c * n, x(b))); const -= c * n * b
        for i in range(K - n):
            terms.append((c, x(b + i * a))); const -= c * (b + i * a)
        d, cc = self.lin(terms)
        self.rows.append((d, cc + const))

    def solve(self, M):
        nv = len(self.idx)
        # dedupe rows
        seen = set(); R_ = []
        for d, c in self.rows:
            key = (tuple(sorted((self.idx[k], Fr(v)) for k, v in d.items())), Fr(c))
            if key in seen:
                continue
            seen.add(key); R_.append((d, c))
        self.urows = R_
        data, ri, ci, b = [], [], [], []
        for r, (d, c) in enumerate(R_):
            for k, v in d.items():
                ri.append(r); ci.append(self.idx[k]); data.append(-float(v))
            b.append(float(c))
        A = sp.csr_matrix((data, (ri, ci)), shape=(len(R_), nv))
        obj = np.zeros(nv); obj[self.idx['R']] = 1
        bounds = [(None, None)] * nv
        bounds[self.idx['M']] = (float(M), float(M))
        res = linprog(obj, A_ub=A, b_ub=np.array(b), bounds=bounds, method='highs')
        self.res = res
        return res.fun if res.status == 0 else None


if __name__ == '__main__':
    N, K, t = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    mode = sys.argv[4] if len(sys.argv) > 4 else 'orig'
    single = (sys.argv[5] != '0') if len(sys.argv) > 5 else True
    lp = OrbitLP(N, K, use_single=single, lemma5=(None if mode == 'none' else mode))
    M = Fr(t * N, K)
    v = lp.solve(M)
    print(f"N={N} K={K} t={t} M={M} MAN={Fr(K-t,t+1)}={float(Fr(K-t,t+1)):.6f} LP={v:.6f} vars={len(lp.idx)} rows={len(lp.urows)} lemma5={mode} single={single}")
