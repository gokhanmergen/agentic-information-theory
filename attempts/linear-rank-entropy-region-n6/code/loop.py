import sys, pickle, itertools, time
import numpy as np
from fractions import Fraction
from symslice import *
from run_slice import witness_pool, slice_ineqs, ingleton_ineqs

b = sys.argv[1]
samples = int(sys.argv[2])
sizes = [int(x) for x in b.split("_")]
sl = Slice(sizes)
P = slice_ineqs(sl, shannon_ineqs(N))
Pset = set(P)
pool = witness_pool(sl, samples)
pool.update({k: v for k, v in coverage_pool(sl, 20 * samples).items() if k not in pool})
print("pool", len(pool), flush=True)
reps = {}
for lab in itertools.product(range(3), repeat=N):
    A = sum(1 << i for i in range(N) if lab[i] == 1)
    B = sum(1 << i for i in range(N) if lab[i] == 2)
    if A and B:
        reps.setdefault(tuple(sorted([sl.key(A), sl.key(B)])), (A, B))
cutlog = []
for it in range(30):
    rays = extreme_rays(P, sl.d)
    miss = [r for r in rays if r not in pool]
    new = 0
    unsep = []
    for r in miss:
        h = sl.lift(np.array(r, float))
        found = False
        for key, (A, B) in reps.items():
            c = ci_cut(h, A, B)
            if c is None:
                continue
            cs = [float(x) for x in sl.restrict_ineq({m: Fraction(v).limit_denominator(10**6) for m, v in c.items()})]
            mx = max(abs(x) for x in cs)
            v = normalise([Fraction(x / mx).limit_denominator(2000) for x in cs])
            if sum(a * b for a, b in zip(v, r)) >= 0:
                continue  # rationalisation lost the cut; try next pair
            if v not in Pset:
                Pset.add(v); P.append(v); new += 1
                cutlog.append((key, v))
            found = True
            break
        if not found:
            unsep.append(r)
    print(f"iter {it}: ineqs {len(P)}, rays {len(rays)}, no-witness {len(miss)}, new cuts {new}, unseparated {len(unsep)}", flush=True)
    if new == 0:
        break
pickle.dump(dict(sizes=sizes, keys=sl.keys, P=P, rays=rays, unsep=unsep, cutlog=cutlog,
                 wit={r: pool[r] for r in rays if r in pool}), open(f"loop_{b}.pkl", "wb"))
for r in unsep:
    print("  unsep", dict(zip(sl.keys, r)))
