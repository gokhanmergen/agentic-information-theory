#!/usr/bin/env python3
"""Kill-switch Test 1 of hypotheses/binary-input-marton-tightness-dichotomy.md, with a calibrated
detector (gdual.py; stochastic X|U,V, |U| = |V| = 4 and (2,3)/(3,2), blind Dirichlet starts).

The same detector, at the same settings, finds HLL's ternary two-letter dual gain from blind
starts (hll_control.py).  Here it is run on binary-input channels with |Y|,|Z| in {2,3,4}.

Per trial: a binary-input channel T and a dual point c of AGN Thm-3 form
  c = (kY, kZ, bU, bV, bUV, a),  kY = d1 + lam (d0 + 1), kZ = (1 - lam)(d0 + 1),
  bU = d1 + 1, bV = bUV = 1   (or the mirror, boosting V),  a = (0, a1).
d1 = d0 = 0 is a private-message sum-rate dual point (HLL's own form).  On 'tied' trials a1 is
tuned by bisection so that the two one-letter branch maxima coincide (the RTD regime).
We report d = (best two-letter G found) - 2 B1 (nats), where B1 is the one-letter dual (two 1-D
branches by AGN Thm 3).  All two-letter values are LOWER bounds (no coverage guarantee).

usage: python -I binary_search.py <ntrials> <starts> <iters> <seed> <nproc> <out.json>
"""
import json
import os
import sys
import time
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gdual as g  # noqa: E402

# HLL arXiv:2608.19869v1 (14)-(15) base channel (same constants as ../review/search_FT.py)
HLL_TY = np.array([[0.385361043864, 0.358548005177, 0.256090950959],
                   [0.790302113033, 0.091025394735, 0.118672492232],
                   [0.113168779849, 0.520687239901, 0.366143980250]])
HLL_TZ = np.array([[0.390396602690, 0.207292393713, 0.402311003597],
                   [0.293627666338, 0.040944965497, 0.665427368165],
                   [0.396880111705, 0.507497881167, 0.095622007128]])

FAMILIES = ['dirichlet', 'skew', 'zbe', 'hll_restrict', 'hll_mix', 'bsc_bec_z', 'near_det']


def sample_channel(rng, fam):
    kY, kZ = int(rng.integers(3, 5)), int(rng.integers(2, 5))
    if rng.random() < 0.5:
        kY, kZ = kZ, kY
    if fam == 'dirichlet':
        conc = float(rng.choice([0.2, 0.5, 1.0, 3.0]))
        TY = rng.dirichlet([conc] * kY, size=2)
        TZ = rng.dirichlet([conc] * kZ, size=2)
        for T in (TY, TZ):
            if rng.random() < 0.4:
                T[int(rng.integers(2)), int(rng.integers(T.shape[1]))] = 0.0
        TY /= TY.sum(1, keepdims=True)
        TZ /= TZ.sum(1, keepdims=True)
    elif fam == 'skew':                      # TZ = TY with inputs swapped and outputs reversed
        TY = rng.dirichlet([0.5] * kY, size=2)
        if rng.random() < 0.6:
            TY[0] = 0.0
            TY[0, 0] = 1.0                       # Z-like row
        TZ = TY[::-1, ::-1].copy()
        if rng.random() < 0.5:
            TZ = 0.9 * TZ + 0.1 * rng.dirichlet([1.0] * kY, size=2)
    elif fam == 'zbe':                       # Z / S channel followed by erasure (3 outputs) +noise
        e1, e2 = rng.uniform(0, 0.6, 2)
        p1, p2 = rng.uniform(0.1, 0.9, 2)
        TY = np.array([[1 - e1, 0, e1], [p1 * (1 - e1), (1 - p1) * (1 - e1), e1]])
        TZ = np.array([[(1 - p2) * (1 - e2), p2 * (1 - e2), e2], [0, 1 - e2, e2]])
        if rng.random() < 0.5:
            TZ = np.hstack([TZ, np.zeros((2, 1))])
            f = rng.uniform(0, 0.4)
            TZ[:, 3] = f * TZ[:, 2]
            TZ[:, 2] *= 1 - f
    elif fam == 'bsc_bec_z':
        def one(k):
            t = rng.choice(['bsc', 'bec', 'z', 's'])
            p = rng.uniform(0.02, 0.5)
            if t == 'bsc':
                T = np.array([[1 - p, p], [p, 1 - p]])
            elif t == 'z':
                T = np.array([[1, 0], [p, 1 - p]])
            elif t == 's':
                T = np.array([[1 - p, p], [0, 1]])
            else:
                return np.array([[1 - p, 0, p], [0, 1 - p, p]])
            if k >= 3:                           # add an erasure output
                e = rng.uniform(0, 0.5)
                T = np.hstack([(1 - e) * T, np.full((2, 1), e)])
            return T
        TY, TZ = one(kY), one(kZ)
    elif fam == 'hll_restrict':
        pair = [(0, 1), (0, 2), (1, 2)][int(rng.integers(3))]
        TY, TZ = HLL_TY[list(pair)].copy(), HLL_TZ[list(pair)].copy()
    elif fam == 'hll_mix':
        K = rng.dirichlet([0.4] * 3, size=2)
        TY, TZ = K @ HLL_TY, K @ HLL_TZ
    else:                                    # near_det: nearly deterministic, k outputs
        TY = np.full((2, kY), 1e-3)
        TZ = np.full((2, kZ), 1e-3)
        for T in (TY, TZ):
            for x in range(2):
                T[x, rng.choice(T.shape[1], size=int(rng.integers(1, 3)), replace=False)] += 1.0
            T += rng.dirichlet([1.0] * T.shape[1], size=2) * rng.uniform(0, 0.3)
        TY /= TY.sum(1, keepdims=True)
        TZ /= TZ.sum(1, keepdims=True)
    return TY, TZ


def make_c(rng, mode):
    lam = float(rng.uniform(0.02, 0.98))
    if mode == 'sum':
        d1, d0 = 0.0, 0.0
    else:
        d1 = float(rng.choice([0.0, rng.uniform(0, 1), rng.uniform(0, 3)]))
        d0 = float(rng.choice([0.0, 0.0, rng.uniform(0, 1)]))
    if rng.random() < 0.5:                   # boost U
        c = (d1 + lam * (d0 + 1), (1 - lam) * (d0 + 1), d1 + 1, 1.0, 1.0)
        side = 'U'
    else:                                    # mirror: boost V
        c = (lam * (d0 + 1), d1 + (1 - lam) * (d0 + 1), 1.0, d1 + 1, 1.0)
        side = 'V'
    return c, dict(lam=lam, d1=d1, d0=d0, side=side)


def tie_a(TY, TZ, c5):
    """a1 with both one-letter branch maxima equal (scan + bisection); None if not found."""
    def diff(a1):
        kY, kZ, bU, bV, bUV = c5
        q = np.linspace(0, 1, 4001)
        P = np.stack([1 - q, q], -1)
        HY, HZ = g.ent(P @ TY), g.ent(P @ TZ)
        base = -kY * HY - kZ * HZ + a1 * q
        vY = base + bU * (HY - P @ g.ent(TY))
        vZ = base + bV * (HZ - P @ g.ent(TZ))
        return vY.max() - vZ.max(), q[np.argmax(vY)], q[np.argmax(vZ)]
    grid = np.linspace(-4, 4, 801)
    vals = [diff(a)[0] for a in grid]
    nz = [i for i in range(len(grid)) if abs(vals[i]) > 1e-12]   # endpoint-only maxima tie trivially
    for i, j in zip(nz[:-1], nz[1:]):
        if vals[i] * vals[j] < 0:
            lo, hi = grid[i], grid[j]
            for _ in range(60):
                mid = 0.5 * (lo + hi)
                if diff(mid)[0] * diff(lo)[0] <= 0:
                    hi = mid
                else:
                    lo = mid
            dd, qy, qz = diff(lo)
            if 0.01 < qy < 0.99 or 0.01 < qz < 0.99:
                return float(lo)
    return None


def run_trial(args):
    idx, seed, starts, iters = args
    rng = np.random.default_rng([seed, idx])
    fam = FAMILIES[idx % len(FAMILIES)]
    mode = 'sum' if idx % 2 == 0 else 'weighted'
    TY, TZ = sample_channel(rng, fam)
    c5, meta = make_c(rng, mode)
    tied = (idx // 2) % 2 == 0
    a1 = None
    for _ in range(6 if tied else 0):       # resample the dual point until a tie exists
        a1 = tie_a(TY, TZ, c5)
        if a1 is not None:
            break
        c5, meta = make_c(rng, mode)
    if a1 is None:
        tied = False
        a1 = float(rng.normal(0, 1))
    c1 = (*c5, np.array([0.0, a1]))
    B1, arg1 = g.B1_binary(TY, TZ, c1)
    TY2, TZ2 = np.kron(TY, TY), np.kron(TZ, TZ)
    a2 = np.array([0.0, a1, a1, 2 * a1])
    D = g.Dual(TY2, TZ2, (*c5, a2))
    best, bestcorr, info = -np.inf, -np.inf, {}
    for nu, nv, B in ((4, 4, starts), (2, 3, starts // 2), (3, 2, starts // 2)):
        P0 = g.random_starts(rng, B, nu, nv, 4)
        G, P = g.mirror_ascent(D, P0, iters)
        d = G - 2 * B1
        I12 = g.mi_x1x2(P, 2)
        best = max(best, float(d.max()))
        corr = d[I12 > 0.05]
        if corr.size:
            bestcorr = max(bestcorr, float(corr.max()))
        info[f"{nu}{nv}"] = dict(best=float(d.max()), reached=int((d > -1e-9).sum()))
    return dict(idx=idx, fam=fam, mode=mode, tied=tied, meta=meta, c5=list(c5), a1=a1,
                TY=TY.tolist(), TZ=TZ.tolist(), B1=B1, q1=arg1, d=best, d_corr=bestcorr, info=info)


def main():
    ntr, starts, iters, seed, nproc, out = (int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]),
                                            int(sys.argv[4]), int(sys.argv[5]), sys.argv[6])
    t = time.time()
    with Pool(nproc) as pool:
        res = []
        for r in pool.imap_unordered(run_trial, [(i, seed, starts, iters) for i in range(ntr)]):
            res.append(r)
            flag = '  <-- FLAG' if r['d'] > 1e-9 else ''
            print(f"[{r['idx']:4d}] {r['fam']:12s} {r['mode']:8s} tied={int(r['tied'])} "
                  f"|Y|={len(r['TY'][0])} |Z|={len(r['TZ'][0])}  B2-2B1={r['d']:+.3e}  "
                  f"best correlated (I(X1;X2)>0.05) {r['d_corr']:+.3e}{flag}", flush=True)
    res.sort(key=lambda r: r['idx'])
    json.dump(res, open(out, 'w'), indent=1)
    d = np.array([r['d'] for r in res])
    reached = sum(r['d'] > -1e-9 for r in res)
    print(f"SUMMARY seed={seed}: {ntr} trials ({sum(r['tied'] for r in res)} tied, "
          f"{sum(r['mode'] == 'sum' for r in res)} sum-rate points); max(B2-2B1) = {d.max():+.3e} nats; "
          f"#flag(>1e-9) = {(d > 1e-9).sum()}; #reached 2B1 (>-1e-9) = {reached}; "
          f"#outputs>=3 on some receiver = {sum(max(len(r['TY'][0]), len(r['TZ'][0])) >= 3 for r in res)}; "
          f"time {time.time() - t:.0f}s")
    dc = np.array([r['d_corr'] for r in res])
    dc = dc[np.isfinite(dc)]
    if dc.size:
        print(f"correlated-input local maxima: {dc.size} trials have one; max (G - 2B1) among them = "
              f"{dc.max():+.3e}; median {np.median(dc):+.3e}")


if __name__ == '__main__':
    main()
