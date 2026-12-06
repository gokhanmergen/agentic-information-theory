"""Numerical search for minimum-output-entropy non-additivity among qubit-output channels.
For random channels N1: M_{d1} -> M_2 and N2: M_{d2} -> M_2 (Kraus rank k), compute
  S_min(N_i) by multistart optimisation over pure inputs, and
  S_min(N1 x N2) by multistart optimisation over pure (entangled) inputs on C^{d1} x C^{d2},
seeding also with product states of the single-channel minimisers (so the product value is an upper
bound that is at most S_min(N1)+S_min(N2) up to optimiser error).  Gap = S1 + S2 - S12; a violation
needs gap > 0.  Pairs: (N, conj N) and independent pairs."""
import sys, numpy as np
from scipy.optimize import minimize
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
def rand_channel(din, dout, k):
    G = rng.normal(size=(k * dout, din)) + 1j * rng.normal(size=(k * dout, din))
    Q, _ = np.linalg.qr(G)                       # isometry din -> k*dout
    return [Q[i * dout:(i + 1) * dout, :] for i in range(k)]
def S(rho):
    w = np.linalg.eigvalsh(rho); w = w[w > 1e-15]; return float(-(w * np.log2(w)).sum())
def out(K, psi):
    return sum(A @ np.outer(psi, psi.conj()) @ A.conj().T for A in K)
def vec(x, d): v = x[:d] + 1j * x[d:]; return v / np.linalg.norm(v)
def smin(K, d, starts=30, seeds=()):
    f = lambda x: S(out(K, vec(x, d)))
    best = (np.inf, None)
    for s in list(seeds) + [rng.normal(size=2 * d) for _ in range(starts)]:
        r = minimize(f, s, method="L-BFGS-B")
        if r.fun < best[0]: best = (r.fun, vec(r.x, d))
    return best
def kron_ch(K1, K2): return [np.kron(A, B) for A in K1 for B in K2]
def trial(d1, d2, k, conj):
    K1 = rand_channel(d1, 2, k); K2 = [A.conj() for A in K1] if conj else rand_channel(d2, 2, k)
    s1, v1 = smin(K1, d1); s2, v2 = smin(K2, d2)
    seed_prod = np.kron(v1, v2); seeds = [np.r_[seed_prod.real, seed_prod.imag]]
    # maximally entangled seed (relevant for conjugate pairs)
    if d1 == d2:
        me = np.eye(d1).reshape(-1) / np.sqrt(d1); seeds.append(np.r_[me.real, me.imag])
    s12, _ = smin(kron_ch(K1, K2), d1 * d2, starts=40, seeds=seeds)
    return s1, s2, s12
if __name__ == "__main__":
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    worst = -np.inf
    for t in range(N):
        # restrict to channels without pure outputs: Kraus rank k >= d_in + 2 (generic pure outputs need d_in >= k - 1)
        d1, d2 = int(rng.choice([3, 4])), int(rng.choice([3, 4])); conj = bool(t % 2 == 0)
        if conj: d2 = d1
        k = int(rng.integers(max(d1, d2) + 2, 2 * min(d1, d2) + 1)) if max(d1, d2) + 2 <= 2 * min(d1, d2) else 2 * min(d1, d2)
        s1, s2, s12 = trial(d1, d2, k, conj)
        gap = s1 + s2 - s12; worst = max(worst, gap)
        print(f"t={t:3d} d=({d1},{d2}) k={k} conj={conj}: S1={s1:.6f} S2={s2:.6f} S12={s12:.6f} gap={gap:+.2e}", flush=True)
    print(f"largest gap S1+S2-S12 over {N} pairs: {worst:+.3e}  (violation would need > 0 beyond optimiser noise)")
