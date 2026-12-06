import sys, pickle, time
from symslice import *
b, S = sys.argv[1], int(sys.argv[2])
D = pickle.load(open(f"loop_{b}.pkl", "rb"))
sl = Slice(D["sizes"])
t0 = time.time()
fp = flat_pool(sl, S, seed=int(sys.argv[3]) if len(sys.argv) > 3 else 0)
hit = {r: fp[r] for r in D["left"] if r in fp}
D.setdefault("flat_wit", {}).update(hit)
D["left"] = [r for r in D["left"] if r not in hit]
print(f"flat pool {len(fp)} in {time.time()-t0:.0f}s; witnessed {len(hit)}; left {len(D['left'])}")
pickle.dump(D, open(f"loop_{b}.pkl", "wb"))
