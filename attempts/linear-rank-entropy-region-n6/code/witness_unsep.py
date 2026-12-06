import sys, pickle
from symslice import *
b = sys.argv[1]
D = pickle.load(open(f"loop_{b}.pkl", "rb"))
sl = Slice(D["sizes"])
left = []
cw = {}
for r in D["unsep"]:
    w = coverage_witness(sl, r)
    if w:
        cw[r] = w
    else:
        left.append(r)
print(f"{len(D['unsep'])} unseparated rays: {len(cw)} have symmetric generic-coverage witnesses; {len(left)} left")
for r in left:
    print("  left", dict(zip(sl.keys, r)))
D["cov_wit"] = cw; D["left"] = left
pickle.dump(D, open(f"loop_{b}.pkl", "wb"))
