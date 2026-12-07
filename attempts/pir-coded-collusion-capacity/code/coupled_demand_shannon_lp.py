"""Coupled-demand Shannon LP for MDS-TPIR (N,K,T,M)=(4,2,2,2).

Ground set (all entropies conditioned on the coupled seed pair):
  shares s[j][m], j in 0..3, m in 0..1   (8 elements)
  A_j : answers for demand 0 (file 0), j=0..3
  B_j : answers for demand 1 (file 1), j=0..3, with optional identification B_j = A_j on a coupling set.
"""
import sys, itertools, time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

N, K, T, M = 4, 2, 2, 2


def build(coupled=(0, 1), extra_copies=(), use_sym=True, verbose=True, extra=None):
    # elements
    elems = []
    for j in range(N):
        for m in range(M):
            elems.append(('s', j, m))
    for j in range(N):
        elems.append(('A', j))
    # copies: list of (name, coupling set) for demand-1 answers
    copies = [('B', tuple(coupled))] + list(extra_copies)
    copy_idx = {}
    for name, cset in copies:
        for j in range(N):
            if j in cset:
                copy_idx[(name, j)] = elems.index(('A', j))
            else:
                elems.append((name, j))
                copy_idx[(name, j)] = len(elems) - 1
    n = len(elems)
    eidx = {e: i for i, e in enumerate(elems)}
    S = [[eidx[('s', j, m)] for m in range(M)] for j in range(N)]
    Aidx = [eidx[('A', j)] for j in range(N)]
    FULL = (1 << n) - 1
    share_mask = [sum(1 << S[j][m] for j in range(N)) for m in range(M)]
    allshares = share_mask[0] | share_mask[1]
    # answer groups: (list of element idx, files they are functions of)
    answer_elems = []  # (idx, j)
    for j in range(N):
        answer_elems.append((Aidx[j], j))
    for name, cset in copies:
        for j in range(N):
            if j not in cset:
                answer_elems.append((copy_idx[(name, j)], j))
    decoders = [(sum(1 << Aidx[j] for j in range(N)), 0)]
    for name, cset in copies:
        decoders.append((sum(1 << copy_idx[(name, j)] for j in range(N)), 1))

    def closure(x):
        while True:
            y = x
            for m in range(M):
                if bin(y & share_mask[m]).count('1') >= K:
                    y |= share_mask[m]
            for (ai, j) in answer_elems:
                if (y >> S[j][0]) & 1 and (y >> S[j][1]) & 1:
                    y |= 1 << ai
            for (dm, f) in decoders:
                if (y & dm) == dm:
                    y |= share_mask[f]
            if y == x:
                return x
            x = y

    t0 = time.time()
    cl = np.empty(1 << n, dtype=np.int64)
    for x in range(1 << n):
        cl[x] = closure(x)
    closed = sorted(set(cl.tolist()))
    if verbose:
        print(f"n={n}, closed sets={len(closed)}, closure time {time.time()-t0:.1f}s")

    # symmetry group: server perms preserving every coupling set structure, combined with
    # optional demand/file swap (only when a single copy).
    def perm_of(server_perm, swap):
        p = [0] * n
        for i, e in enumerate(elems):
            if e[0] == 's':
                _, j, m = e
                mm = (1 - m) if swap else m
                p[i] = eidx[('s', server_perm[j], mm)]
            else:
                name, j = e
                jj = server_perm[j]
                if swap:
                    if name == 'A':
                        newname = 'B'
                    elif name == 'B':
                        newname = 'A'
                    else:
                        return None
                else:
                    newname = name
                if newname == 'A':
                    p[i] = Aidx[jj]
                else:
                    p[i] = copy_idx[(newname, jj)]
        return p

    group = []
    if use_sym:
        csets = [frozenset(c) for _, c in copies]
        for sp in itertools.permutations(range(N)):
            if all(frozenset(sp[j] for j in c) == c for c in csets):
                for swap in ([False, True] if len(copies) == 1 else [False]):
                    p = perm_of(sp, swap)
                    if p is not None:
                        group.append(p)
    else:
        group = [list(range(n))]

    def apply(p, x):
        y = 0
        while x:
            b = x & -x
            i = b.bit_length() - 1
            y |= 1 << p[i]
            x ^= b
        return y

    canon = {}
    for x in closed:
        if x in canon:
            continue
        orb = [apply(p, x) for p in group]
        rep = min(orb)
        for o in orb:
            canon[o] = rep
    reps = sorted(set(canon.values()))
    # fixed values
    def share_val(x):
        return sum(min(bin(x & share_mask[m]).count('1') / K, 1.0) for m in range(M))
    var = {}
    fixed = {}
    for r in reps:
        if int(cl[r & allshares]) == r:
            fixed[r] = share_val(r & allshares)
        else:
            var[r] = len(var)
    nv = len(var)
    if verbose:
        print(f"orbits={len(reps)}, free vars={nv}, group order={len(group)}")

    def term(x):
        return canon[int(cl[x])]

    rows = {}

    def add(terms):  # sum coef*h >= 0
        vm = {}
        const = 0.0
        for x, c in terms:
            r = term(x)
            if r in fixed:
                const += c * fixed[r]
            else:
                v = var[r]
                vm[v] = vm.get(v, 0) + c
        items = tuple(sorted((v, c) for v, c in vm.items() if c != 0))
        if not items:
            assert const >= -1e-12, ("infeasible const", const)
            return
        # store as  -sum c h <= const
        if items not in rows or const < rows[items]:
            rows[items] = const

    t0 = time.time()
    for x in reps:
        out = [i for i in range(n) if not (x >> i) & 1]
        ext = {}
        for a in out:
            ext[a] = int(cl[x | (1 << a)])
        for a in out:
            if ext[a] != x:
                add([(ext[a], 1), (x, -1)])
        outs = [a for a in out if ext[a] != x]
        for ia in range(len(outs)):
            a = outs[ia]
            for ib in range(ia + 1, len(outs)):
                b = outs[ib]
                if (ext[a] >> b) & 1 or (ext[b] >> a) & 1:
                    continue
                add([(ext[a], 1), (ext[b], 1), (x, -1), (x | (1 << a) | (1 << b), -1)])
    if extra is not None:
        extra(elems, eidx, add, n)
    if verbose:
        print(f"ineqs={len(rows)}, build time {time.time()-t0:.1f}s")

    # privacy equalities: for |P|<=T, any storage subset X, h(A_P u X) = h(Copy_P u X)
    eqs = {}
    for name, cset in copies:
        for size in range(1, T + 1):
            for P in itertools.combinations(range(N), size):
                aP = sum(1 << Aidx[j] for j in P)
                bP = sum(1 << copy_idx[(name, j)] for j in P)
                if aP == bP:
                    continue
                for X in range(1 << (N * M)):
                    xm = 0
                    for t in range(N * M):
                        if (X >> t) & 1:
                            xm |= 1 << t  # shares are elements 0..7
                    for (l, r) in ((aP | xm, bP | xm),):
                        rl, rr = term(l), term(r)
                        if rl == rr:
                            continue
                        vm = {}
                        const = 0.0
                        for rr_, c in ((rl, 1), (rr, -1)):
                            if rr_ in fixed:
                                const += c * fixed[rr_]
                            else:
                                vm[var[rr_]] = vm.get(var[rr_], 0) + c
                        items = tuple(sorted((v, c) for v, c in vm.items() if c != 0))
                        if items:
                            eqs[items] = -const
    if verbose:
        print(f"privacy eqs={len(eqs)}")

    # objective: sum_j h(A_j)
    c = np.zeros(nv)
    for j in range(N):
        r = term(1 << Aidx[j])
        c[var[r]] += 1.0
    R, C, D = [], [], []
    b = []
    for k, (items, const) in enumerate(rows.items()):
        for v, co in items:
            R.append(k); C.append(v); D.append(-co)
        b.append(const)
    A_ub = coo_matrix((D, (R, C)), shape=(len(b), nv)).tocsc()
    R, C, D = [], [], []
    beq = []
    for k, (items, const) in enumerate(eqs.items()):
        for v, co in items:
            R.append(k); C.append(v); D.append(co)
        beq.append(const)
    A_eq = coo_matrix((D, (R, C)), shape=(len(beq), nv)).tocsc() if beq else None
    t0 = time.time()
    res = linprog(c, A_ub=A_ub, b_ub=np.array(b), A_eq=A_eq,
                  b_eq=np.array(beq) if beq else None, bounds=(0, None), method='highs')
    if verbose:
        print(f"LP status {res.status} {res.message}; time {time.time()-t0:.1f}s")
        print(f"min D = {res.fun:.9f}  -> rate <= {1/res.fun:.9f}")
    return res, dict(elems=elems, var=var, fixed=fixed, rows=rows, eqs=eqs, c=c, term=term)


def ingleton_atoms(elems, eidx, add, n):
    """Ingleton I(a;b) <= I(a;b|c)+I(a;b|d)+I(c;d) for all single elements a,b,c,d."""
    def I(a, b, c=0):
        return [(a | c, 1), (b | c, 1), (a | b | c, -1), (c, -1)]
    atoms = [1 << i for i in range(n)]
    for a, b in itertools.combinations(atoms, 2):
        for c, d in itertools.combinations([x for x in atoms if x not in (a, b)], 2):
            t = I(a, b, c) + I(a, b, d) + I(c, d) + [(x, -k) for x, k in I(a, b)]
            add([(x, k) for x, k in t if x != 0])


if __name__ == '__main__':
    # Usage: python3 this.py [case]
    #   0: two demands on the same seed (no coupling)            -> 13/8
    #   1: demand-2 copy re-sampled to agree with demand 1 on {0,1} -> 13/8
    #   2: case 0 plus all Ingleton instances on atoms            -> 13/8
    #   3: copies coupled on {0,1} and on {2,3}
    case = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    if case == 0:
        build(coupled=())
    elif case == 1:
        build(coupled=(0, 1))
    elif case == 2:
        build(coupled=(), extra=ingleton_atoms)
    elif case == 3:
        build(coupled=(0, 1), extra_copies=(('C', (2, 3)),))
