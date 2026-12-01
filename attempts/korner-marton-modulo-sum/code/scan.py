"""Gap map: best known inner vs best known outer bound on R*_sum.
Family 1: theta = (a, b, b, 1-a-2b) (Tsujino-Watanabe Fig. 1 family).
Family 2: 4000 Dirichlet(1,1,1,1) random sources (seed 0).
Prints summary statistics; writes scan_family1.csv and scan_random.csv."""
import numpy as np, csv, sys
from km_bounds import basic, nw, kw_m

MS = (2, 3, 4, 6, 8, 12, 16, 24, 32)

def sw_opt(T):
    t00, t01, t10, t11 = T.ravel()
    return (t00 - t10) * (t01 - t11) >= 0 or (t00 - t01) * (t10 - t11) >= 0

def row(T):
    b = basic(T)
    n = nw(T, 4001)
    kw = [kw_m(T, m) for m in MS]
    kwbest = min(kw); mbest = MS[int(np.argmin(kw))]
    inner = min(b["SW"], b["KM"], kwbest)
    outer = max(b["CS"], n)
    return [*T.ravel(), b["SW"], b["KM"], b["CS"], n, kwbest, mbest, inner, outer, inner - outer, int(sw_opt(T))]

hdr = ["t00","t01","t10","t11","SW","KM","CS","NW","KWbest","mbest","inner","outer","gap","SWopt_region"]

def run(rows, fn):
    with open(fn, "w", newline="") as f:
        w = csv.writer(f); w.writerow(hdr); w.writerows(rows)
    R = np.array(rows)
    gap = R[:, 12]; swopt = R[:, 13] == 1
    kwwin = R[:, 8] < np.minimum(R[:, 4], R[:, 5]) - 1e-12
    nwwin = R[:, 7] > R[:, 6] + 1e-9
    print(fn, "points", len(R), "| SW-optimal region:", swopt.sum(),
          "| max gap on SW-opt region:", gap[swopt].max() if swopt.any() else None)
    no = ~swopt
    print("  outside SW-opt region:", no.sum(), " KW m-letter beats min(SW,KM):", (kwwin & no).sum(),
          " NW beats cut-set:", (nwwin & no).sum())
    print("  gap stats outside: min %.4g median %.4g max %.4g" % (gap[no].min(), np.median(gap[no]), gap[no].max()))
    i = np.argmax(np.where(no, gap, -1)); print("  worst:", dict(zip(hdr, R[i])))

if __name__ == "__main__":
    rows = []
    step = 0.02
    for a in np.arange(step, 1, step):
        for b in np.arange(step / 2, (1 - a) / 2, step / 2):
            t11 = 1 - a - 2 * b
            if t11 <= 1e-9: continue
            rows.append(row(np.array([[a, b], [b, t11]])))
    run(rows, "scan_family1.csv")
    rng = np.random.default_rng(0)
    rows = [row(rng.dirichlet(np.ones(4)).reshape(2, 2)) for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 1500)]
    run(rows, "scan_random.csv")
