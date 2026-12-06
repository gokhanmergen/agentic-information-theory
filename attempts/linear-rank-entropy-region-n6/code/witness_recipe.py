import sys, pickle, time
from symslice import *
b, S, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
D = pickle.load(open(f"loop_{b}.pkl", "rb"))
sl = Slice(D["sizes"])
t0 = time.time()
import os
rp = (recipe2_pool if len(sys.argv) > 4 else recipe_pool)(sl, S, seed, p=int(os.environ.get('PRIME', '101')))
hit = {r: rp[r] for r in D["left"] if r in rp}
D.setdefault("recipe_wit", {}).update(hit)
D["left"] = [r for r in D["left"] if r not in hit]
print(f"recipe pool {len(rp)} in {time.time()-t0:.0f}s; witnessed {len(hit)}; left {len(D['left'])}")
pickle.dump(D, open(f"loop_{b}.pkl", "wb"))
