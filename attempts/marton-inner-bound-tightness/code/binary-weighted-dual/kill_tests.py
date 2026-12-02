#!/usr/bin/env python3
"""
Kill-switch tests 1 and 2 of hypotheses/binary-input-marton-tightness-dichotomy.md, in dual form.

  bssc  : Test 2.  At each CERTIFIED one-letter dual point of the BSSC (out/one_letter_certs.json,
          produced by certify_one_letter.py) search the two-letter dual B_2 = B_{T(x)T}(c, a(+)a)
          and report B_2 - 2 B_1.  By Claim 1 of the attempt file, B_2 <= 2 B_1 + eps at that
          point implies  V_2(lam)/2 <= V_1(lam) + gap + eps/2  (gap = certified one-letter gap).
  random: Test 1.  Binary-input channels with |Y|,|Z| in {2,3,4} from structured families and
          binary-input restrictions of the HLL ternary base channel; dual points c random in
          the AGN family (bU >= bV = bUV or mirror) and 'tied' (both one-letter branches optimal).

All two-letter numbers are LOWER bounds from multistart search (no coverage guarantee).

usage:  python kill_tests.py bssc  <starts> <iters> <seed>
        python kill_tests.py random <ntrials> <starts> <iters> <seed> <nproc>
"""
import json
import os
import sys
from fractions import Fraction as Fr

import numpy as np

import wdual as w

HERE = os.path.dirname(os.path.abspath(__file__))

# HLL arXiv:2608.19869 (14)-(15) base channel (decimals as printed; same constants as
# ../independent-cert/model.py, re-asserted there against the earlier transcription).
HLL_TY = np.array([[0.385361043864, 0.358548005177, 0.256090950959],
                   [0.790302113033, 0.091025394735, 0.118672492232],
                   [0.113168779849, 0.520687239901, 0.366143980250]])
HLL_TZ = np.array([[0.390396602690, 0.207292393713, 0.402311003597],
                   [0.293627666338, 0.040944965497, 0.665427368165],
                   [0.396880111705, 0.507497881167, 0.095622007128]])


def two_letter(TY, TZ, c, rng, starts, iters):
    b1, q1, br1, other = w.B1(TY, TZ, c, return_arg=True)
    b2, cand, info = w.B2_search(TY, TZ, c, rng, B=starts, iters=iters)
    I12, m1, m2 = w.structure(TY, TZ, c, cand)
    return dict(B1=b1, q1=q1, br1=br1, other_branch=other, B2=b2, d=b2 - 2 * b1,
                shape=cand['shape'], map=cand['map'], I12=I12, marg=(m1, m2), info=info)


def run_bssc(starts, iters, seed):
    certs = json.load(open(os.path.join(HERE, 'out', 'one_letter_certs.json')))
    TY, TZ = w.bssc()
    rng = np.random.default_rng(seed)
    worst = -np.inf
    for rec in certs:
        c2 = rec['c2']
        c = tuple(float(Fr(c2[k])) for k in ('kY', 'kZ', 'bU', 'bV', 'bUV', 'a'))
        r = two_letter(TY, TZ, c, rng, starts, iters)
        worst = max(worst, r['d'])
        eps = max(r['d'], 0.0)
        print(f"lam={tuple(rec['lam'])}: B1={r['B1']:.15f} (q*={r['q1']:.6f},{r['br1']}, other branch "
              f"{r['other_branch'] - r['B1']:+.2e})  B2-2B1={r['d']:+.3e}  best shape={r['shape']} "
              f"I(X1;X2)={r['I12']:.1e} marg=({r['marg'][0]:.5f},{r['marg'][1]:.5f})  "
              f"V1 cert=[{rec['LB_cert']:.10f},{rec['UB_cert']:.10f}]", flush=True)
    print(f"BSSC SUMMARY: {len(certs)} certified dual points, max (B2 found - 2 B1) = {worst:+.3e}")


# ---------------------------------------------------------------------------------------
# random channels
# ---------------------------------------------------------------------------------------
def rand_row(rng, k, conc):
    return rng.dirichlet([conc] * k)


def sample_channel(rng):
    fam = rng.choice(['dirichlet', 'skew', 'zbe', 'hll_restrict', 'hll_mix', 'bsc_bec_z'])
    kY, kZ = int(rng.integers(2, 5)), int(rng.integers(2, 5))
    if fam == 'dirichlet':
        conc = float(rng.choice([0.3, 1.0, 3.0]))
        TY = np.array([rand_row(rng, kY, conc) for _ in range(2)])
        TZ = np.array([rand_row(rng, kZ, conc) for _ in range(2)])
        for T in (TY, TZ):
            if rng.random() < 0.4:                       # Z-like zero
                i, j = int(rng.integers(2)), int(rng.integers(T.shape[1]))
                T[i, j] = 0
                T[i] /= T[i].sum()
    elif fam == 'skew':                                  # skew-symmetric: Z(.|x) = Y(.|1-x)
        conc = float(rng.choice([0.3, 1.0, 3.0]))
        TY = np.array([rand_row(rng, kY, conc) for _ in range(2)])
        if rng.random() < 0.5:
            TY[0, -1] = 0; TY[0] /= TY[0].sum()
        TZ = TY[::-1].copy()
    elif fam == 'zbe':                                   # Z-channel followed by erasure, vs S/BSC
        p, e = rng.uniform(0.05, 0.95), rng.uniform(0, 0.8)
        Zc = np.array([[1, 0], [p, 1 - p]])
        TY = np.hstack([Zc * (1 - e), np.full((2, 1), e)])
        s, e2 = rng.uniform(0.0, 0.5), rng.uniform(0, 0.8)
        if rng.random() < 0.5:
            S = np.array([[1 - s, s], [0, 1]])
        else:
            S = np.array([[1 - s, s], [s, 1 - s]])
        TZ = np.hstack([S * (1 - e2), np.full((2, 1), e2)])
    elif fam == 'bsc_bec_z':                             # one receiver BSC/BEC, other Z or S
        base = [lambda: np.array([[1 - (s := rng.uniform(0, .5)), s], [s, 1 - s]]),
                lambda: np.array([[1 - (e := rng.uniform(0, 1)), 0, e], [0, 1 - e, e]]),
                lambda: np.array([[1, 0], [(p := rng.uniform(0, 1)), 1 - p]]),
                lambda: np.array([[1 - (p := rng.uniform(0, 1)), p], [0, 1]])]
        i, j = rng.choice(4, 2, replace=False)
        TY, TZ = base[i](), base[j]()
    elif fam == 'hll_restrict':                          # binary sub-alphabet of HLL's input
        pair = [(0, 1), (0, 2), (1, 2)][int(rng.integers(3))]
        TY, TZ = HLL_TY[list(pair)], HLL_TZ[list(pair)]
    else:                                                # binary input through a 2x3 pre-channel K
        K = np.array([rng.dirichlet([0.4] * 3) for _ in range(2)])
        TY, TZ = K @ HLL_TY, K @ HLL_TZ
    return str(fam), np.asarray(TY, float), np.asarray(TZ, float)


def sample_dual(rng, TY, TZ, tied):
    """c = (kY, kZ, bU, bV, bUV, a) in the AGN family: bUV = gam, and one of bU, bV = gam + delta.
    Constraints: kY + kZ >= gam + delta (with delta0 >= 0), kY >= delta if U boosted, etc."""
    gam = 1.0
    delta = float(rng.choice([0.0, 0.0, rng.uniform(0, 1), rng.uniform(0, 3)]))
    delta0 = float(rng.choice([0.0, 0.0, rng.uniform(0, 1)]))
    lam = rng.uniform(0.02, 0.98)
    boostU = rng.random() < 0.5
    tot = gam + delta0
    if boostU:
        kY, kZ, bU, bV = delta + lam * tot, (1 - lam) * tot, gam + delta, gam
    else:
        kY, kZ, bU, bV = lam * tot, delta + (1 - lam) * tot, gam, gam + delta
    if not tied:
        return (kY, kZ, bU, bV, gam, float(rng.normal()))
    # choose a so that both one-letter branches attain B1 at NON-trivial points (both branches
    # coincide at q in {0,1}, so ties there are excluded): grid scan for a strict sign change of
    # the branch-maximum difference, then bisection.
    def br_max(a, n=2001):
        c = (kY, kZ, bU, bV, gam, a)
        rY = w.max1d(lambda q: w.branches1(q, TY, TZ, c)[0], n=n, iters=80)
        rZ = w.max1d(lambda q: w.branches1(q, TY, TZ, c)[1], n=n, iters=80)
        return rY[0] - rZ[0], rY[1], rZ[1]
    grid = np.linspace(-15, 15, 31)
    ds = [br_max(a)[0] for a in grid]
    idx = [k for k in range(30) if (ds[k] > 1e-12 and ds[k + 1] < -1e-12) or (ds[k] < -1e-12 and ds[k + 1] > 1e-12)]
    if not idx:
        return None
    k = idx[int(rng.integers(len(idx)))]
    lo, hi, dlo = grid[k], grid[k + 1], ds[k]
    for _ in range(45):
        mid = 0.5 * (lo + hi)
        dm = br_max(mid)[0]
        if dm * dlo > 0:
            lo, dlo = mid, dm
        else:
            hi = mid
    a = 0.5 * (lo + hi)
    d, qy, qz = br_max(a, n=20001)
    if abs(d) > 1e-9 or (min(qy, 1 - qy) < 1e-6 and min(qz, 1 - qz) < 1e-6):
        return None
    return (kY, kZ, bU, bV, gam, a)


def trial(args):
    idx, seed, starts, iters = args
    rng = np.random.default_rng([seed, idx])
    tied = bool(idx % 2)
    for _ in range(40):
        fam, TY, TZ = sample_channel(rng)
        c = sample_dual(rng, TY, TZ, tied)
        if c is not None:
            break
    else:
        tied = False
        c = sample_dual(rng, TY, TZ, False)
    r = two_letter(TY, TZ, c, rng, starts, iters)
    return dict(idx=idx, fam=fam, tied=tied, TY=TY.tolist(), TZ=TZ.tolist(), c=list(c),
                B1=r['B1'], B2=r['B2'], d=r['d'], br1=r['br1'], other=r['other_branch'] - r['B1'],
                shape=r['shape'], I12=r['I12'])


def run_random(ntrials, starts, iters, seed, nproc):
    from multiprocessing import Pool
    tasks = [(i, seed, starts, iters) for i in range(ntrials)]
    out = []
    with Pool(nproc) as pool:
        for r in pool.imap_unordered(trial, tasks):
            out.append(r)
            flag = '  <-- FLAG' if r['d'] > 1e-9 else ''
            print(f"[{r['idx']:4d}] {r['fam']:13s} kY,kZ={len(r['TY'][0])},{len(r['TZ'][0])} "
                  f"tied={int(r['tied'])} c=({', '.join(f'{x:.3f}' for x in r['c'])})  "
                  f"B1={r['B1']:+.6f} B2-2B1={r['d']:+.2e} reached2B1={int(r['d'] > -1e-9)} "
                  f"I12={r['I12']:.1e}{flag}", flush=True)
    out.sort(key=lambda r: r['idx'])
    json.dump(out, open(os.path.join(HERE, 'out', f'random_seed{seed}.json'), 'w'))
    d = np.array([r['d'] for r in out])
    fams = sorted(set(r['fam'] for r in out))
    print(f"RANDOM SUMMARY seed={seed}: {len(out)} trials, max(B2-2B1)={d.max():+.3e}, "
          f"#flag(>1e-9)={(d > 1e-9).sum()}, #reached 2B1 (>-1e-9)={(d > -1e-9).sum()}, "
          f"#tied={sum(r['tied'] for r in out)}")
    for f in fams:
        dd = np.array([r['d'] for r in out if r['fam'] == f])
        print(f"   {f:13s} n={len(dd):3d}  max={dd.max():+.2e}  min={dd.min():+.2e}")


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'bssc':
        run_bssc(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    else:
        run_random(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]))
