import sys, pickle, random, itertools, time
import numpy as np
from symslice import *
b, trials = sys.argv[1], int(sys.argv[2])
D = pickle.load(open(f"loop_{b}.pkl", "rb"))
sl = Slice(D["sizes"])
rng = random.Random(5)
reps = {}
for lab in itertools.product(range(3), repeat=N):
    A = sum(1 << i for i in range(N) if lab[i] == 1); B = sum(1 << i for i in range(N) if lab[i] == 2)
    if A and B: reps.setdefault(tuple(sorted([sl.key(A), sl.key(B)])), (A, B))
pairs7 = []
for lab in itertools.product(range(3), repeat=7):
    A = sum(1 << i for i in range(7) if lab[i] == 1); B = sum(1 << i for i in range(7) if lab[i] == 2)
    if A and B and A < B and (A | B) >> 6: pairs7.append((A, B))   # second CI must involve Z1
sep = {}
t0 = time.time()
for idx, r in enumerate(D["left"]):
    h = sl.lift(np.array(r, float))
    done = False
    for p1 in reps.values():
        for p2 in rng.sample(pairs7, trials):
            c = multi_ci_cut(h, [p1, p2])
            if c is not None:
                sep[r] = ([p1, p2], c); done = True; break
        if done: break
    print(f"ray {idx}: {'SEPARATED by ' + str(sep[r][0]) if done else 'not separated'} ({time.time()-t0:.0f}s)", flush=True)
D["sep2"] = sep
pickle.dump(D, open(f"loop_{b}.pkl", "wb"))
