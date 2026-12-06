import sys, itertools, random, time, pickle
import numpy as np
from fractions import Fraction
from symslice import *


def ingleton_ineqs():
    out = []
    for lab in itertools.product(range(5), repeat=N):  # 0..3 = A,B,C,D ; 4 = unused
        S = [sum(1 << i for i in range(N) if lab[i] == t) for t in range(4)]
        A, B, C, D = S
        if not all(S) or A > B:  # A,B symmetric roles
            continue
        c = {}
        for m, a in ((A | B, 1), (A | C, 1), (A | D, 1), (B | C, 1), (B | D, 1),
                     (A, -1), (B, -1), (C | D, -1), (A | B | C, -1), (A | B | D, -1)):
            c[m] = c.get(m, 0) + a
        out.append(c)
    return out


def slice_ineqs(sl, fam):
    seen, out = set(), []
    for c in fam:
        v = normalise(sl.restrict_ineq(c))
        if v is None or v in seen:
            continue
        seen.add(v)
        out.append(v)
    return out


def configs():
    cs = [Config(proj_points(2, 3), 2), Config(proj_points(2, 4), 2), Config(proj_points(3, 3), 3),
          Config(proj_points(3, 4), 3), Config(proj_points(5, 3), 5)]
    rng = random.Random(1)
    for p, dim, k in ((7, 3, 9), (7, 4, 10), (11, 3, 10), (13, 5, 10)):
        cs.append(Config([tuple(rng.randrange(p) for _ in range(dim)) for _ in range(k)], p))
    for dim in range(1, 7):  # generic points: rank = min(#points, dim) (checked exactly by rank_mod_p)
        cs.append(Config([tuple(rng.randrange(101) for _ in range(dim)) for _ in range(12)], 101))
    return cs


def witness_pool(sl, samples, seed=0):
    rng = random.Random(seed)
    pool = {}
    cs = configs()
    for t in range(samples):
        c = cs[t % len(cs)]
        npts = len(c.pts)
        kmax = rng.choice([1, 2, 3, 4])
        bsz = {}
        assign = []
        for i in range(N):
            b = next(j for j, bm in enumerate(sl.blocks) if bm >> i & 1)
            if b not in bsz:
                bsz[b] = rng.randint(0, kmax)
            k = bsz[b] if rng.random() < 0.8 else rng.randint(0, kmax)
            m = 0
            for j in rng.sample(range(npts), k):
                m |= 1 << j
            assign.append(m)
        h = c.hvec(assign)
        v = normalise([Fraction(int(round(x * 720))) for x in sl.avg(h) * 720 / 720])
        if v is not None and v not in pool:
            pool[v] = (c.p, [c.pts[j] for j in range(npts)], assign)
    return pool


if __name__ == "__main__":
    sizes = [int(x) for x in sys.argv[1].split(",")]
    samples = int(sys.argv[2])
    sl = Slice(sizes)
    sh = slice_ineqs(sl, shannon_ineqs(N))
    ing = slice_ineqs(sl, ingleton_ineqs())
    print(f"blocks {sizes}: dim {sl.d}, shannon {len(sh)}, ingleton-type {len(ing)}", flush=True)
    t0 = time.time()
    raysS = extreme_rays(sh, sl.d)
    print(f"Shannon slice rays: {len(raysS)} ({time.time()-t0:.1f}s)", flush=True)
    P = sh + [v for v in ing if v not in set(sh)]
    rays = extreme_rays(P, sl.d)
    print(f"Shannon+Ingleton slice rays: {len(rays)}", flush=True)
    pool = witness_pool(sl, samples)
    print(f"pool size {len(pool)}", flush=True)
    miss = [r for r in rays if r not in pool]
    print(f"rays without witness: {len(miss)}")
    for r in miss:
        print("  ", dict(zip(sl.keys, r)))
    pickle.dump(dict(sizes=sizes, keys=sl.keys, P=P, rays=rays, miss=miss,
                     wit={r: pool[r] for r in rays if r in pool}), open(f"slice_{'_'.join(map(str,sizes))}.pkl", "wb"))
