#!/usr/bin/env python3
"""Binary abelian group codes (ideals of F_2[G], G abelian of odd order) in
normbfs input format.

G acts regularly on its own coordinates by translation, so every ideal is a
code with a transitive automorphism group and all N^(i) are equal: such a code
is abnormal iff coordinate 0 is not acceptable.  (Same reason cyclic codes are
the natural suspects.)

For |G| odd, f in F_2[G] is idempotent iff f is constant on the orbits of the
squaring map g -> 2g (f^2 = sum f_g (2g) in characteristic 2), so the ideals
are exactly f F_2[G] with f a sum of orbit sums; we enumerate all subsets of
orbits (no equivalence reduction -- every ideal is processed), compute
k = rank of the translates of f, and a parity-check matrix by elimination.

Usage: abelian_codes.py a1,a2[,a3] RMIN RMAX KMIN
"""
import sys
from itertools import product


def main():
    dims = tuple(int(x) for x in sys.argv[1].split(","))
    rmin, rmax, kmin = map(int, sys.argv[2:5])
    elems = list(product(*[range(a) for a in dims]))
    idx = {g: i for i, g in enumerate(elems)}
    n = len(elems)
    add = lambda g, h: tuple((x + y) % a for x, y, a in zip(g, h, dims))
    dbl = lambda g: tuple((2 * x) % a for x, a in zip(g, dims))
    seen, orbits = set(), []
    for g in elems:
        if g in seen:
            continue
        o, h = [], g
        while h not in o:
            o.append(h)
            h = dbl(h)
        seen.update(o)
        orbits.append(o)
    t = len(orbits)
    sys.stderr.write(f"G={dims} n={n} orbits={t}\n")
    if t > 22:
        sys.stderr.write("too many orbits, skipping\n")
        return
    # translate tables: shift[g] permutation of indices
    shifts = [[idx[add(g, h)] for h in elems] for g in elems]
    osum = [sum(1 << idx[h] for h in o) for o in orbits]
    # exact (possibly incomplete) equivalence reduction: union-find of orbit
    # masks under a few random automorphisms of G (group automorphisms permute
    # coordinates and squaring orbits, hence map ideals to equivalent ideals)
    import random
    random.seed(1)
    oidx = {}
    for j, o in enumerate(orbits):
        for h in o:
            oidx[h] = j
    gensG = [tuple(int(i == j) for i in range(len(dims))) for j in range(len(dims))]
    def mul(c, g):
        return tuple((c * x) % a for x, a in zip(g, dims))
    auts = []
    tries = 0
    while len(auts) < 6 and tries < 20000:
        tries += 1
        imgs = [random.choice(elems) for _ in dims]
        if any(mul(a, im) != tuple(0 for _ in dims) for a, im in zip(dims, imgs)):
            continue
        def phi(g):
            res = tuple(0 for _ in dims)
            for c, im in zip(g, imgs):
                res = add(res, mul(c, im))
            return res
        image = set(phi(g) for g in elems)
        if len(image) != n:
            continue
        auts.append([oidx[phi(o[0])] for o in orbits])
    sys.stderr.write(f"{len(auts)} automorphisms for reduction\n")
    parent = list(range(1 << t))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for perm in auts:
        for mask in range(1 << t):
            m2 = 0
            for j in range(t):
                if mask >> j & 1:
                    m2 |= 1 << perm[j]
            a, b = find(mask), find(m2)
            if a != b:
                parent[max(a, b)] = min(a, b)
    reps = [m for m in range(1, 1 << t) if find(m) == m]
    sys.stderr.write(f"{len(reps)} ideal classes after reduction\n")
    # dimension of the ideal from orbit sizes is not simply additive (orbit
    # sums are not the primitive idempotents), so compute rank explicitly
    seen_codes = set()
    for mask in reps:
        f = 0
        for j in range(t):
            if mask >> j & 1:
                f ^= osum[j]
        # translates of f
        gens = []
        for g in range(n):
            v = 0
            sh = shifts[g]
            for j in range(n):
                if f >> j & 1:
                    v |= 1 << sh[j]
            gens.append(v)
        # row-reduce
        piv = {}
        for v in gens:
            for p in sorted(piv, reverse=True):
                if v >> p & 1:
                    v ^= piv[p]
            if v:
                p = v.bit_length() - 1
                for q in list(piv):
                    if piv[q] >> p & 1:
                        piv[q] ^= v
                piv[p] = v
        k = len(piv)
        r = n - k
        if not (rmin <= r <= rmax) or k < kmin:
            continue
        key = frozenset(piv.values())
        if key in seen_codes:
            continue
        seen_codes.add(key)
        # parity check: for each free coordinate f, dual vector e_f + sum_{p: row_p has f} e_p
        free = [j for j in range(n) if j not in piv]
        H = []
        for fc in free:
            v = 1 << fc
            for p, rw in piv.items():
                if rw >> fc & 1:
                    v |= 1 << p
            H.append(v)
        cols = [sum(((H[s] >> j) & 1) << s for s in range(r)) for j in range(n)]
        # coordinate 0 = identity element (index 0)
        print(f"G{'x'.join(map(str, dims))}_{n}_{k}_m{mask:x} {n} {r} " + " ".join(map(str, cols)) + " 1 0")


if __name__ == "__main__":
    main()
