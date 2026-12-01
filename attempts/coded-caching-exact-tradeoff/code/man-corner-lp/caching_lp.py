"""Symmetry-reduced Shannon LP outer bound for centralized (N, K) coded caching
with arbitrary (coded) placement, after C. Tian, Entropy 20(8):603, 2018
(arXiv:1611.00024).

Random variables:  W_1..W_N (files), Z_1..Z_K (caches), X_d for d in a chosen
demand list D (a subset of [N]^K).  Constraints on the entropy vector h:

  * elemental Shannon inequalities on all n = N + K + |D| variables;
  * H(W_S) = |S| for every set S of files (independent, unit-size files);
  * functional dependencies: everything is a function of (W_1..W_N), and
    W_{d_k} is a function of (Z_k, X_d)  [zero-error decoding];
    i.e. h(S) = h(cl(S)) for the closure cl under these dependencies;
  * symmetry: by Tian's Prop. 3.1 we may assume the code is invariant under
    G = S_N x S_K (file relabelling pi, user relabelling sigma, acting on
    demands by (g d)_{sigma(k)} = pi(d_k)).  The symmetrised code is a code for
    *all* demands, so its entropy vector over all variables is G-invariant;
    restricting to the variables V_D gives h(S) = h(gS) whenever S and gS both
    lie inside V_D (D need not be G-closed);
  * H(Z_k) <= M,  H(X_d) <= R.

Minimise R.  The optimum is a valid lower bound on R*(N, K, M) (peak rate,
also for vanishing error up to the usual Fano limit).

All entropies are classes of subsets that are forced equal by closure or
symmetry; elemental inequalities are mapped to classes and de-duplicated.
"""
import itertools
import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components
from scipy.optimize import linprog


class CachingLP:
    def __init__(self, N, K, D, use_symmetry=True, verbose=False):
        self.N, self.K = N, K
        self.D = [tuple(d) for d in D]
        assert len(set(self.D)) == len(self.D)
        self.n = N + K + len(self.D)
        n = self.n
        self.names = [f"W{i+1}" for i in range(N)] + [f"Z{k+1}" for k in range(K)] + \
            ["X" + "".join(str(x + 1) for x in d) for d in self.D]
        self.verbose = verbose
        masks = np.arange(1 << n, dtype=np.int64)
        self.masks = masks
        # ---- closure under functional dependencies
        Wall = (1 << N) - 1
        full = (1 << n) - 1
        fds = []  # (premise mask, conclusion bit)
        for j, d in enumerate(self.D):
            xb = N + K + j
            for k in range(K):
                fds.append(((1 << (N + k)) | (1 << xb), d[k]))
        cl = masks.copy()
        while True:
            old = cl.copy()
            for prem, c in fds:
                hit = (cl & prem) == prem
                cl[hit] |= (1 << c)
            cl[(cl & Wall) == Wall] = full
            if np.array_equal(old, cl):
                break
        self.closure = cl
        # ---- equivalence classes via union of closure edges and symmetry edges
        rows = [masks]
        cols = [cl]
        self.group = []
        if use_symmetry:
            Didx = {d: j for j, d in enumerate(self.D)}
            for pi, sg in self._relevant_group():
                if True:
                    img = np.full(n, -1, dtype=np.int64)
                    for i in range(N):
                        img[i] = pi[i]
                    for k in range(K):
                        img[N + k] = N + sg[k]
                    for j, d in enumerate(self.D):
                        e = [None] * K
                        for k in range(K):
                            e[sg[k]] = pi[d[k]]
                        e = tuple(e)
                        if e in Didx:
                            img[N + K + j] = N + K + Didx[e]
                    if np.array_equal(img, np.arange(n)):
                        continue
                    self.group.append((pi, sg, img))
                    outside = 0
                    for b in range(n):
                        if img[b] < 0:
                            outside |= (1 << b)
                    valid = masks[(masks & outside) == 0]
                    gm = np.zeros_like(valid)
                    for b in range(n):
                        if img[b] >= 0:
                            gm |= ((valid >> b) & 1) << img[b]
                    rows.append(valid)
                    cols.append(gm)
            # demand-free subsets W_A Z_B: h depends only on (|A|, |B|) (full group)
            nofX = masks[(masks >> (N + K)) == 0]
            a = np.zeros_like(nofX)
            b = np.zeros_like(nofX)
            for i in range(N):
                a += (nofX >> i) & 1
            for k in range(K):
                b += (nofX >> (N + k)) & 1
            canon = ((1 << a) - 1) | (((1 << b) - 1) << N)
            rows.append(nofX)
            cols.append(canon)
        r = np.concatenate(rows)
        c = np.concatenate(cols)
        A = sp.coo_matrix((np.ones(len(r), dtype=np.int8), (r, c)), shape=(1 << n, 1 << n))
        ncomp, lab = connected_components(A, directed=False)
        # relabel so that class of empty set is -1 (h = 0) and others 0..m-1
        z = lab[0]
        uniq, inv = np.unique(lab, return_inverse=True)
        cid = inv.copy()
        zc = cid[0]
        cid = np.where(cid == zc, -1, np.where(cid > zc, cid - 1, cid))
        self.cid = cid
        self.m = ncomp - 1
        # representative (smallest mask) of each class
        rep = np.full(self.m, -1, dtype=np.int64)
        order = np.argsort(cid, kind="stable")
        cs = cid[order]
        first = np.r_[True, cs[1:] != cs[:-1]]
        for ms, cc in zip(order[first], cs[first]):
            if cc >= 0:
                rep[cc] = ms
        self.rep = rep
        if verbose:
            print(f"n={n} subsets={1<<n} classes={self.m} group elems used={len(self.group)}")
        self._build_ineqs()

    def _relevant_group(self):
        """All g = (pi, sigma) in S_N x S_K with g d = d' for some d, d' in D.

        A subset S of V_D that contains some X_d can only be mapped inside V_D
        by such a g; demand-free subsets are handled separately (their class
        depends only on the numbers of files and caches).  Enumerating these
        cosets of demand stabilisers instead of all N! K! elements is what
        makes K >= 5 tractable.  If self.full_group is set, all of G is used.
        """
        N, K = self.N, self.K
        if getattr(self, "full_group", False):
            for pi in itertools.permutations(range(N)):
                for sg in itertools.permutations(range(K)):
                    yield pi, sg
            return
        seen = set()
        for d in self.D:
            for d2 in self.D:
                for sg in itertools.permutations(range(K)):
                    pi = {}
                    ok = True
                    for k in range(K):
                        a, b = d[k], d2[sg[k]]
                        if pi.setdefault(a, b) != b:
                            ok = False
                            break
                    if not ok or len(set(pi.values())) != len(pi):
                        continue
                    free_src = [i for i in range(N) if i not in pi]
                    free_dst = [i for i in range(N) if i not in pi.values()]
                    for ext in itertools.permutations(free_dst):
                        full = dict(pi)
                        full.update(zip(free_src, ext))
                        g = (tuple(full[i] for i in range(N)), tuple(sg))
                        if g not in seen:
                            seen.add(g)
                            yield g

    def _build_ineqs(self):
        n = self.n
        masks = self.masks
        cid = self.cid
        allrows = []
        meta = []
        # h(V) - h(V - i) >= 0
        full = (1 << n) - 1
        for i in range(n):
            a = np.array([[cid[full], -1, cid[full & ~(1 << i)], -1]])
            allrows.append(a)
            meta.append(np.array([[1, i, i, full & ~(1 << i)]]))
        for i in range(n):
            for j in range(i + 1, n):
                Kset = masks[((masks >> i) & 1 == 0) & ((masks >> j) & 1 == 0)]
                a = np.stack([cid[Kset | (1 << i)], cid[Kset | (1 << j)],
                              cid[Kset | (1 << i) | (1 << j)], cid[Kset]], axis=1)
                allrows.append(a)
                mm = np.stack([np.full(len(Kset), 2), np.full(len(Kset), i),
                               np.full(len(Kset), j), Kset], axis=1)
                meta.append(mm)
        X = np.concatenate(allrows)
        Mt = np.concatenate(meta)
        # canonical sparse representation: ids p1,p2 (+1), q1,q2 (-1); -1 means zero (empty or absent)
        ids = X.copy()
        coef = np.tile(np.array([1, 1, -1, -1]), (len(X), 1))
        coef[ids < 0] = 0
        ids[ids < 0] = -1
        # cancel equal ids with opposite signs
        for a_ in (0, 1):
            for b_ in (2, 3):
                hit = (ids[:, a_] == ids[:, b_]) & (coef[:, a_] != 0) & (coef[:, b_] != 0)
                coef[hit, a_] = 0
                coef[hit, b_] = 0
        ids[coef == 0] = -1
        # merge equal positive ids (coef 2) and equal negative ids
        hit = (ids[:, 0] == ids[:, 1]) & (ids[:, 0] >= 0)
        coef[hit, 0] = 2
        coef[hit, 1] = 0
        ids[hit, 1] = -1
        hit = (ids[:, 2] == ids[:, 3]) & (ids[:, 2] >= 0)
        coef[hit, 2] = -2
        coef[hit, 3] = 0
        ids[hit, 3] = -1
        nz = (coef != 0).any(axis=1)
        ids, coef, Mt = ids[nz], coef[nz], Mt[nz]
        # sort positions by id for canonical key
        o = np.argsort(ids, axis=1)
        ids = np.take_along_axis(ids, o, 1)
        coef = np.take_along_axis(coef, o, 1)
        key = np.concatenate([ids, coef], axis=1)
        _, first = np.unique(key, axis=0, return_index=True)
        self.ineq_ids = ids[first]
        self.ineq_coef = coef[first]
        self.ineq_meta = Mt[first]  # (kind, i, j, Kmask) original elemental inequality
        if self.verbose:
            print(f"elemental inequalities: {len(X)} -> distinct reduced: {len(first)}")

    def solve(self, M, extra=None):
        """min R s.t. constraints at cache size M. Returns (R, res)."""
        m = self.m
        N, K = self.N, self.K
        nv = m + 1  # last var = R
        Rv = m
        # inequality rows: -(sum coef*h) <= 0
        nI = len(self.ineq_ids)
        r = np.repeat(np.arange(nI), 4)
        c = self.ineq_ids.ravel()
        v = -self.ineq_coef.ravel().astype(float)
        keep = c >= 0
        A1 = sp.coo_matrix((v[keep], (r[keep], c[keep])), shape=(nI, nv))
        ub_rows = [A1]
        b_ub = [np.zeros(nI)]
        self.ub_labels = [("elem", i) for i in range(nI)]
        extra_rows = []
        lab = []
        for k in range(K):
            row = np.zeros(nv); row[self.cid[1 << (N + k)]] += 1
            extra_rows.append((row, float(M))); lab.append(("cache", k))
        for j in range(len(self.D)):
            row = np.zeros(nv); row[self.cid[1 << (N + K + j)]] += 1; row[Rv] -= 1
            extra_rows.append((row, 0.0)); lab.append(("rate", j))
        A2 = sp.csr_matrix(np.array([e[0] for e in extra_rows]))
        ub_rows.append(A2)
        b_ub.append(np.array([e[1] for e in extra_rows]))
        self.ub_labels += lab
        A_ub = sp.vstack(ub_rows).tocsr()
        b_ub = np.concatenate(b_ub)
        # equalities H(W_S) = |S|
        eq = {}
        for s in range(1, 1 << N):
            ccl = self.cid[s]
            eq.setdefault(ccl, bin(s).count("1"))
            assert eq[ccl] == bin(s).count("1"), "inconsistent file-entropy classes"
        A_eq = np.zeros((len(eq), nv))
        b_eq = np.zeros(len(eq))
        self.eq_labels = []
        for t, (ccl, val) in enumerate(sorted(eq.items())):
            A_eq[t, ccl] = 1
            b_eq[t] = val
            self.eq_labels.append(ccl)
        cvec = np.zeros(nv); cvec[Rv] = 1
        res = linprog(cvec, A_ub=A_ub, b_ub=b_ub, A_eq=sp.csr_matrix(A_eq), b_eq=b_eq,
                      bounds=[(0, None)] * nv, method="highs")
        self.A_ub, self.b_ub, self.A_eq, self.b_eq, self.c = A_ub, b_ub, A_eq, b_eq, cvec
        return res.fun if res.status == 0 else None, res
