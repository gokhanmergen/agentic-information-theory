"""Compare complete observable shadowing (Zhu-Wang 2607.24693) with antidegradability for
random qubit-to-qubit channels mixed with the completely depolarizing channel.

For a random channel N0 (k Kraus operators, Haar-random isometry C^2 -> C^2 (x) C^k) and
N_s = (1-s) N0 + s * D_full, bisect for
  s_sh = inf{s : t*(N_s) <= 1}      (shadowing threshold, SDP in shadow_sdp.py)
  s_ad = inf{s : N_s antidegradable} (SDP feasibility over the Choi matrix of the degrading map)
Since AD => shadowed, s_sh <= s_ad.  A gap s_sh < s_ad would give shadowed, non-AD qubit channels.
Usage: python shadow_vs_ad.py SEED NTRIALS
"""
import sys
import numpy as np
import cvxpy as cp
from shadow_sdp import shadow_norm, stinespring, I2, X, Y, Z

TOL = 1e-4


def comp_kraus(kraus):
    """Kraus operators of the complementary channel A -> E: (F_b)_{i,a} = (K_i)_{b,a}."""
    dE = len(kraus); dB, dA = kraus[0].shape
    F = []
    for b in range(dB):
        Fb = np.zeros((dE, dA), dtype=complex)
        for i, K in enumerate(kraus):
            Fb[i, :] = K[b, :]
        F.append(Fb)
    return F


def apply(kraus, rho):
    return sum(K @ rho @ K.conj().T for K in kraus)


def is_antidegradable(kraus):
    """Feasibility: exists CPTP D: L(E)->L(B) with D o N^c = N.  Choi C (E (x) B), D(Z)=Tr_E[(Z^T (x) 1)C]."""
    dE = len(kraus); dB, dA = kraus[0].shape
    F = comp_kraus(kraus)
    C = cp.Variable((dE * dB, dE * dB), hermitian=True)
    cons = [C >> 0, cp.partial_trace(C, [dE, dB], axis=1) == np.eye(dE)]
    for a in range(dA):
        for ap in range(dA):
            rho = np.zeros((dA, dA), dtype=complex); rho[a, ap] = 1
            Zm = apply(F, rho)
            out = cp.partial_trace(cp.kron(Zm.T, np.eye(dB)) @ C, [dE, dB], axis=0)
            cons.append(out == apply(kraus, rho))
    # maximise the smallest eigenvalue margin to get a robust feasibility verdict
    lam = cp.Variable()
    cons2 = [c for c in cons[1:]] + [C - lam * np.eye(dE * dB) >> 0]
    prob = cp.Problem(cp.Maximize(lam), cons2)
    prob.solve()
    return prob.value is not None and prob.value > -1e-5, prob.value


def random_channel(rng, k):
    G = rng.normal(size=(2 * k, 2)) + 1j * rng.normal(size=(2 * k, 2))
    Q, _ = np.linalg.qr(G)  # isometry C^2 -> C^{2k}, rows indexed (b, i) b-major
    return [Q.reshape(2, k, 2)[:, i, :] for i in range(k)]


def mix(kraus, s):
    return [np.sqrt(1 - s) * K for K in kraus] + [np.sqrt(s / 4) * P for P in (I2, X, Y, Z)]


def bisect(pred, lo=0.0, hi=1.0, iters=14):
    if pred(lo):
        return lo
    for _ in range(iters):
        mid = (lo + hi) / 2
        if pred(mid):
            hi = mid
        else:
            lo = mid
    return hi


if __name__ == "__main__":
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    ntr = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    rng = np.random.default_rng(seed)
    for trial in range(ntr):
        k = int(rng.integers(2, 4))
        N0 = random_channel(rng, k)
        s_sh = bisect(lambda s: shadow_norm(mix(N0, s))[0] <= 1 + TOL)
        s_ad = bisect(lambda s: is_antidegradable(mix(N0, s))[0])
        print("seed=%d trial=%d k=%d  s_shadow=%.5f  s_AD=%.5f  gap=%.5f" % (seed, trial, k, s_sh, s_ad, s_ad - s_sh), flush=True)
