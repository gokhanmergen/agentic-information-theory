#!/usr/bin/env python3
"""Float (numpy) evaluation and weight search for complement-gluing constructions.

  python3 optimize.py reproduce     # Balogh et al. (w=1, m=142) and Yu (w=(2,2,9,3,3,4), m=112) threshold gluing,
                                    # and the collision-exact gluing optimum (w=(0,0,1,1,1,1), m=47, omega=15)
  python3 optimize.py yu-local      # integer local search of Yu-style threshold gluing weights (start: Yu's)
  python3 optimize.py exhaustive R  # collision-exact gluing: all w in {-R..R}^6, both seeds below

Float results are for search only; the certificate is certify_rate.py (exact integers)."""
import sys, math, itertools, random
import numpy as np

YU_A = (3, 4, 7, 10, 14, 17, 21, 27, 32, 36, 42, 49, 56, 59, 60)
YU_B = (8, 9, 16, 18, 24, 29, 30, 31, 32, 33, 34, 39, 45, 47, 54, 55)
MO_A12 = (0, 3, 5, 10, 20, 24, 39, 43, 53, 58, 60, 63)            # 12x20 pair of the PR #17 attempt
MO_B20 = (0, 13, 14, 19, 22, 25, 29, 30, 31, 32, 38, 41, 44, 45, 46, 49, 50, 51, 54, 57)
d = 6

def tern(x): return sum(((x >> j) & 1) * 3 ** j for j in range(d))
def S(x, w): return sum(wj for j, wj in enumerate(w) if (x >> j) & 1)

# ---------------- threshold gluing (Balogh et al. 2023; Yu 2026, Lemma 8.1) ----------------
def threshold_glue(A, B, w, ms, slack=6):
    mask = sum(1 << j for j in range(d) if w[j] < 0)          # negative weight = flip coordinate in both codes
    A = [x ^ mask for x in A]; B = [y ^ mask for y in B]; w = [abs(t) for t in w]
    W = sum(w)
    pA = np.bincount([S(x, w) for x in A], minlength=W + 1) / len(A)
    pB = np.bincount([S(y, w) for y in B], minlength=W + 1) / len(B)
    if (np.arange(W + 1) * pA).sum() > W / 2: pA, pB = pA[::-1].copy(), pB[::-1].copy()
    muA = (np.arange(W + 1) * pA).sum(); muB = (np.arange(W + 1) * pB).sum()
    if muA >= W / 2 - 1e-12: return (-1, None)
    base = math.log2(len(A) * len(B)) / d
    best = (-1, None); qA = qB = np.array([1.0]); m = 0
    for target in sorted(ms):
        while m < target: qA = np.convolve(qA, pA); qB = np.convolve(qB, pB); m += 1
        D = W * m; cA = np.cumsum(qA); cB = np.concatenate([[0.0], np.cumsum(qB)])
        ells = np.arange(max(1, int(muA * m)), D // 2 + 1)
        PA = cA[ells - 1] + cA[ells]; widths = D - 2 * ells; PB = np.zeros(len(ells))
        for s in range(-slack, slack + 1):
            L = np.clip(np.round(muB * m - widths / 2).astype(int) + s, 0, D); U = np.clip(L + widths, 0, D)
            PB = np.maximum(PB, cB[U + 1] - cB[L])
        with np.errstate(divide='ignore'): g = np.log2(PA) + np.log2(PB)
        i = int(np.argmax(g)); r = base + g[i] / (d * m)
        if r > best[0]: best = (r, (m, int(ells[i])))
    return best

# ---------------- collision-exact gluing (this attempt) ----------------
def phis(G, P, w):
    """phi(g') = min bad-pair term; 'inf' if no bad partner; 'forb' if some term < 0 (symbol not admitted)."""
    W = sum(w); DP = {tern(b) - tern(c) for b in P for c in P}; out = {}
    for gp in G:
        vals = [W - S(g, w) - S(gp, w) for g in G if tern(g) + tern(gp) - tern(63) in DP]
        out[gp] = 'inf' if not vals else ('forb' if min(vals) < 0 else min(vals))
    return out

def exact_glue(G, P, w, ms, shifts=4):
    ph = phis(G, P, w); fin = [v for v in ph.values() if isinstance(v, int)]
    if not fin: return (-1, None)
    pA = np.bincount(fin, minlength=max(fin) + 1) / len(G); pfin = pA.sum()
    pinf = sum(v == 'inf' for v in ph.values()) / len(G)
    sB = [S(y, w) for y in P]; lo = min(sB)
    pB = np.bincount([s - lo for s in sB]) / len(P); muB = (np.arange(len(pB)) * pB).sum()
    base = math.log2(len(G) * len(P)) / d
    best = (-1, None); qA = qB = np.array([1.0]); m = 0
    for target in sorted(ms):
        while m < target: qA = np.convolve(qA, pA); qB = np.convolve(qB, pB); m += 1
        tailA = np.concatenate([np.cumsum(qA[::-1])[::-1], [0.0]])
        cB = np.concatenate([[0.0], np.cumsum(qB)]); R = len(qB) - 1; om = np.arange(R + 1)
        PA = 1 + ((pfin + pinf) ** m - pfin ** m) + tailA[np.minimum(om + 1, len(tailA) - 1)]
        PB = np.zeros(len(om))
        for s in range(-shifts, shifts + 1):
            L = np.clip(np.round(muB * m - om / 2).astype(int) + s, 0, R); U = np.clip(L + om, 0, R)
            PB = np.maximum(PB, cB[U + 1] - cB[L])
        with np.errstate(divide='ignore'): g = np.log2(PA) + np.log2(PB)
        i = int(np.argmax(g)); r = base + g[i] / (d * m)
        if r > best[0]: best = (r, (m, int(om[i])))
    return best

def local_search(f, w0, steps=(-1, 1, -2, 2)):
    w = list(w0); cur = f(w); imp = True
    while imp:
        imp = False
        for j in range(d):
            for dl in steps:
                w2 = list(w); w2[j] += dl
                if not any(w2): continue
                v = f(w2)
                if v[0] > cur[0] + 1e-13: w, cur, imp = w2, v, True
    return cur, w

if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "reproduce"
    if cmd == "reproduce":
        print("Balogh et al. w=1      :", threshold_glue(YU_A, YU_B, (1,) * 6, range(130, 150)))
        print("Yu w=(2,2,9,3,3,4)     :", threshold_glue(YU_A, YU_B, (2, 2, 9, 3, 3, 4), range(100, 125)))
        print("collision-exact w=(0,0,1,1,1,1):", exact_glue(YU_A, YU_B, (0, 0, 1, 1, 1, 1), range(30, 70)))
    elif cmd == "yu-local":
        f = lambda w: threshold_glue(YU_A, YU_B, w, range(16, 801, 8))
        print(local_search(f, (2, 2, 9, 3, 3, 4)))
    elif cmd == "exhaustive":
        R = int(sys.argv[2]); ms = range(10, 120, 3)
        for name, G, P in (("Yu seed, glue A15", YU_A, YU_B), ("12x20 seed, glue B20", MO_B20, MO_A12)):
            best = (-1,)
            for w in itertools.product(range(-R, R + 1), repeat=d):
                if not any(w): continue
                r = exact_glue(G, P, w, ms)
                if r[0] > best[0]: best = (r[0], w, r[1])
            print(name, "best over {-%d..%d}^6:" % (R, R), best, flush=True)
