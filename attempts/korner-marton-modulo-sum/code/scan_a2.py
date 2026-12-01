"""Where does the exhaustive 2-letter deterministic AH (a_2) beat min(SW, KM)?
3000 Dirichlet(1,1,1,1) sources, seed 7. Prints counts and the best winners."""
import numpy as np
from km_bounds import basic, nw
from det_search import a_m
rng = np.random.default_rng(7)
res = []
for _ in range(3000):
    T = rng.dirichlet(np.ones(4)).reshape(2, 2)
    b = basic(T); v, fg = a_m(T, 2)
    base = min(b["SW"], b["KM"])
    res.append((base - v, T.ravel().copy(), fg, b["SW"], b["KM"], v))
wins = [r for r in res if r[0] > 1e-9]
print("a2 beats min(SW,KM) on", len(wins), "of", len(res))
from collections import Counter
print(Counter(str(r[2]) for r in wins).most_common(10))
wins.sort(key=lambda r: -r[0])
for r in wins[:10]:
    T = r[1].reshape(2, 2)
    print(np.round(r[1], 4), "gain %.5f SW %.4f KM %.4f a2 %.4f NW %.4f" % (r[0], r[3], r[4], r[5], nw(T, 4001)), r[2])
