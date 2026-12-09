"""Two-report comparison channel for the noisy Z-channel (2026-12-08, claude-opus-5-5).

Floating-point check (NOT a certificate) of the aligned-score transfer criterion
for the 3-output comparison channel W'_q:
    input 0: '+' w.p. q*A0, '-' w.p. q*B0, '*' otherwise
    input 1: '+' w.p. q*A1, '-' w.p. q*B1, '*' otherwise
against Z_q (input 0 -> 0 always; input 1 -> 1 w.p. q).
Involution swaps '+' and '-', fixes '*'.  Requirements checked on a dense p-grid:
  (mc)   I_p(W'_q) <= I_p(Z_q) for all p,
  (eta)  eta := sup_p D(pV||Q)/D(p||U) < C(B) in bits,
where V_0 = W'_q(.|0), V_1 = W'_q(sigma .|1), Q = (V_0+V_1)/2 and B is the BMS channel
with rows Q, Q o sigma.  If both hold (with slack), the transfer of
2026-12-03-codex-attack-reed-muller-dmc.md Claim 2 + more-capable tensorization gives
every rate < C(B) on Z_q.  Also prints the q -> 0 (Poisson) limit quantities.
Usage: python3 poisson_report_channel.py
"""
import numpy as np

LN2 = np.log(2)
A0, B0, A1, B1 = 0.0002, 0.059, 0.92, 0.006

t = np.concatenate([np.logspace(-14, -1, 4000), np.linspace(0.1, 0.9, 20001),
                    1 - np.logspace(-1, -14, 4000)])
P = np.unique(t)
PE = P[np.abs(P - 0.5) > 1e-6]


def xlogy(x, y):
    with np.errstate(all="ignore"):
        return np.where(x > 0, x * np.log(np.where(x > 0, x, 1) / np.where(y > 0, y, 1)), 0.0)


def H(v):
    return -xlogy(v, np.ones_like(v)).sum(-1)


def Ip(W0, W1, p):
    m = (1 - p)[:, None] * W0[None] + p[:, None] * W1[None]
    return H(m) - (1 - p) * H(W0[None]) - p * H(W1[None])


def finite(q):
    W0 = np.array([q * A0, q * B0, 1 - q * (A0 + B0)])
    W1 = np.array([q * A1, q * B1, 1 - q * (A1 + B1)])
    Z0, Z1 = np.array([1.0, 0.0]), np.array([1 - q, q])
    Pm = P[(P >= 1e-12) & (P <= 1 - 1e-9)]  # avoid float cancellation at the endpoints
    mc = (Ip(Z0, Z1, Pm) - Ip(W0, W1, Pm)).min()
    # near p = 1 both profiles vanish linearly; compare the slopes |d/dp I_p| at p = 1
    slope_ok = -np.log(1 - q) > (W0 * np.log(W0 / W1)).sum()
    mc = mc if slope_ok else -1.0
    V0, V1 = W0, W1[[1, 0, 2]]
    Q = (V0 + V1) / 2
    Qs = Q[[1, 0, 2]]
    C = xlogy(Q, (Q + Qs) / 2).sum() / LN2
    m = (1 - PE)[:, None] * V0[None] + PE[:, None] * V1[None]
    hp = -(PE * np.log(PE) + (1 - PE) * np.log(1 - PE))
    eta = (xlogy(m, Q[None]).sum(-1) / (LN2 - hp)).max()
    I = Ip(Z0, Z1, np.array([0.5]))[0] / LN2
    return mc, eta, C, I


def poisson():
    nu0 = np.array([A0, B0])
    nu1 = np.array([B1, A1])  # aligned: sigma applied to input-1 reports
    mu0, mu1 = nu0, np.array([A1, B1])
    Pm = P[(P >= 1e-12) & (P <= 1 - 1e-9)]
    m = Pm[:, None] * mu1 + (1 - Pm[:, None]) * mu0
    phi = (Pm[:, None] * xlogy(mu1[None], m) + (1 - Pm[:, None]) * xlogy(mu0[None], m)).sum(1)
    mc = (-Pm * np.log(Pm) - phi).min()
    # slope at p = 1: need generalized KL D(mu0||mu1) <= 1
    if (mu0 * np.log(mu0 / mu1) - mu0 + mu1).sum() > 1:
        mc = -1.0
    Q = (nu0 + nu1) / 2
    C = xlogy(Q, (Q + Q[::-1]) / 2).sum() / LN2
    mm = (1 - PE)[:, None] * nu0 + PE[:, None] * nu1
    D = (xlogy(mm, Q[None]) - mm + Q[None]).sum(-1)
    hp = -(PE * np.log(PE) + (1 - PE) * np.log(1 - PE))
    eta = (D / (LN2 - hp)).max()
    return mc, eta, C


if __name__ == "__main__":
    mc, eta, C = poisson()
    print(f"Poisson limit (per q): min slack mc={mc:.3e}, eta/q={eta:.6f}, C/q={C:.6f} bits,"
          f" ratio to I_unif/q=1/2: {2 * C:.5f}")
    for q in [1e-4, 1e-3, 1e-2, 3e-2]:  # mc slack >= -1e-15 is float rounding
        mc, eta, C, I = finite(q)
        ok = mc >= -1e-15 and eta < C
        print(f"q={q:g}: min_p[I_p(Z)-I_p(W')]={mc:.3e}  eta={eta:.6e}  C={C:.6e}  "
              f"I_unif(Z)={I:.6e}  C/I={C / I:.5f}  criterion {'holds' if ok else 'FAILS'}")
