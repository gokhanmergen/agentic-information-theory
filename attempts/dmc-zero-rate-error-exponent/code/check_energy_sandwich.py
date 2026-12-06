"""Falsification test of Claim 1 of 2026-12-03-codex-scheduled.md (dmc-zero-rate-error-exponent):
for an equal-weight binary code C (M words, length n) on a binary-input channel with k outputs,
   LB := min{S, (S/M)^kappa} / (2 (1 + floor(n/2))^{2(k-1)})  <=  Pe_ML(W, C)  <=  S := M^{-1} sum_{i<j} z^{d(x_i,x_j)}.
Exact ML average error by enumerating all k^n outputs.  Also reports the tighter ratio Pe / min{S,(S/M)^kappa}
(without the polynomial factor) to see how much slack the polynomial factor carries.  Seed 3."""
import itertools, numpy as np
rng = np.random.default_rng(3)
def analyse(Wm, n, M, w):
    k = Wm.shape[1]
    z = np.sum(np.sqrt(Wm[0]*Wm[1])); b = -np.log2(z)
    A = lambda s: np.sum(Wm[0]**(1-s)*Wm[1]**s)
    a = -np.log2(max(A(1/3), A(2/3)))/(2*b); kappa = 2 - 3*a
    words = [c for c in itertools.combinations(range(n), w)]
    idx = rng.choice(len(words), M, replace=False)
    C = np.zeros((M, n), int)
    for r, i in enumerate(idx): C[r, list(words[i])] = 1
    # likelihoods of every output sequence: product over coordinates
    L = np.ones((M, 1))
    for t in range(n):
        L = (L[:, :, None]*Wm[C[:, t]][:, None, :]).reshape(M, -1)
    Pe = 1 - L.max(0).sum()/M
    d = (C[:, None, :] != C[None, :, :]).sum(2)
    S = sum(z**d[i, j] for i in range(M) for j in range(i+1, M))/M
    core = min(S, (S/M)**kappa); LB = core/(2*(1 + n//2)**(2*(k-1)))
    return Pe, S, LB, core, kappa
viol = 0; ratios = []
def channel(k, clean):
    if not clean: return rng.dirichlet(np.ones(k), 2)
    # low-noise positive channel: row x concentrated on output x (outputs 0,1), small leakage elsewhere
    Wm = rng.dirichlet(np.full(k, 0.3), 2)*rng.uniform(0.02, 0.15) ; Wm[0, 0] += 1; Wm[1, 1] += 1
    return Wm/Wm.sum(1, keepdims=True)
for trial in range(120):
    clean = trial >= 60
    k = int(rng.choice([2, 3])); Wm = channel(k, clean)
    n = int(rng.integers(6, 11)); w = int(rng.integers(1, n)); M = int(rng.integers(2, 9))
    from math import comb
    if comb(n, w) < M: continue
    Pe, S, LB, core, kappa = analyse(Wm, n, M, w)
    ok = LB <= Pe + 1e-15 and Pe <= S + 1e-15
    viol += not ok; ratios.append(Pe/core)
    if trial < 6 or 60 <= trial < 66 or not ok:
        print(f"k={k} n={n:2d} w={w} M={M}: kappa={kappa:.3f}  LB={LB:.3e} <= Pe={Pe:.3e} <= S={S:.3e}  {'OK' if ok else 'VIOLATION'}")
print(f"(first 60 trials: random channels; last 60: low-noise channels)")
print(f"{len(ratios)} codes tested, {viol} violations; Pe/min(S,(S/M)^kappa) ranges over [{min(ratios):.3f}, {max(ratios):.3f}]")
