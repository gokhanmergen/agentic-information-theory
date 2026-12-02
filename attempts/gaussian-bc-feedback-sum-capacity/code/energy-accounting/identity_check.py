"""Numerical check of the energy-accounting identity (Claim 4 of
attempts/gaussian-bc-feedback-sum-capacity/2026-12-01-claude-opus-5-5-energy-accounting-low-snr.md)
on jointly Gaussian n-letter feedback schemes.  Floating point (numpy float64), NOT a proof.

Model (nats, unit noises, symmetric gain absorbed into the input):
    Y_{k,i} = X_i + Z_{k,i},  k = 1, 2,   Z ~ N(0,1) i.i.d.
    X_i = a_i th1 + b_i th2 + sum_{j<i} (c_ij Y_{1,j} + d_ij Y_{2,j})    (linear feedback)
    th1, th2 ~ N(0, 1) independent "messages".

Continuous-time embedding: symbol i is held on [i-1, i).  At time i-1+tau receiver k has seen
Y_k^{i-1} and the partial observation S_k = X_i + N_k, N_k ~ N(0, 1/tau) independent
(= (tau X_i + W_k(tau))/tau).  With F1 = (th1, Y1^{i-1}, S1), O1 = (Y1^{i-1}, S1),
V = (th1, Y1^{i-1}, Y2^{i-1}, S1, S2):
    q1 = E(E[X|O1])^2,  g1 = E(E[X|V])^2 - E(E[X|F1])^2,  b = E X^2 - E(E[X|V])^2.
Checks (both are instances of the Duncan / Kadota-Zakai-Ziv formula):
  (K1) 2 I(th1; Y1^n)        = sum_i int_0^1 (E(E[X|F1])^2 - q1) dtau
  (K2) I(th2; Y1^n Y2^n|th1) = sum_i int_0^1 b dtau
and hence the identity (Claim 4)
  (ID) 2 I(th1;Y1^n) + I(th2;Y1^n Y2^n|th1) = E - G1 - Q1,   E = sum_i E X_i^2,
plus the summed form 3V = 2E - G - Q - dA - dB.
The mutual informations on the left are computed independently by log-determinants.

Part 2 (sanity check only): random linear schemes with Gaussian inputs; V/E is expected to stay
<= 1/2 (linear-feedback slope is 1/2 by Belhadj Amor-Steinberg-Wigger 2015).  Not a claim.
Run: python identity_check.py
"""
import numpy as np

rng = np.random.default_rng(20261201)
GL_X, GL_W = np.polynomial.legendre.leggauss(60)
TAUS = 0.5 * (GL_X + 1.0)
TW = 0.5 * GL_W


def build(n, a, b, c, d):
    """Rows (in base coordinates th1, th2, z1_1..z1_n, z2_1..z2_n) of X_i, Y1_i, Y2_i."""
    dim = 2 + 2 * n
    X = np.zeros((n, dim)); Y1 = np.zeros((n, dim)); Y2 = np.zeros((n, dim))
    for i in range(n):
        row = np.zeros(dim)
        row[0] = a[i]; row[1] = b[i]
        for j in range(i):
            row += c[i, j] * Y1[j] + d[i, j] * Y2[j]
        X[i] = row
        Y1[i] = row.copy(); Y1[i, 2 + i] += 1.0
        Y2[i] = row.copy(); Y2[i, 2 + n + i] += 1.0
    return X, Y1, Y2


def proj_energy(cvec, O, Sig):
    """E(E[c.xi | O xi])^2 for xi ~ N(0, Sig)."""
    if O.shape[0] == 0:
        return 0.0
    SO = O @ Sig
    M = SO @ O.T
    v = SO @ cvec
    return float(v @ np.linalg.solve(M, v))


def logdet_cov(R, Sig):
    if R.shape[0] == 0:
        return 0.0
    s, ld = np.linalg.slogdet(R @ Sig @ R.T)
    assert s > 0
    return ld


def mi(R, Sig, drop):
    """I(th_drop-coordinates ; R xi) for Gaussian xi with diagonal Sig: 1/2 log det/det."""
    Sig_c = Sig.copy()
    for k in drop:
        Sig_c[k, k] = 0.0
    return 0.5 * (logdet_cov(R, Sig) - logdet_cov(R, Sig_c))


def mi_cond(R, Sig, target, given):
    """I(target ; R xi | given), all coordinates independent."""
    Sg = Sig.copy()
    for k in given:
        Sg[k, k] = 0.0
    St = Sg.copy()
    for k in target:
        St[k, k] = 0.0
    return 0.5 * (logdet_cov(R, Sg) - logdet_cov(R, St))


def analyse(n, a, b, c, d):
    X, Y1, Y2 = build(n, a, b, c, d)
    dim = 2 + 2 * n
    Sig0 = np.eye(dim)
    E = float(np.sum(X * X))
    I1 = mi(Y1, Sig0, [0]); I2 = mi(Y2, Sig0, [1])
    Y12 = np.vstack([Y1, Y2])
    A = mi_cond(Y12, Sig0, [0], [1]); B = mi_cond(Y12, Sig0, [1], [0])
    # CT integrals
    K1 = K1b = Bint = Aint = 0.0
    G1 = G2 = Q1 = Q2 = 0.0
    for i in range(n):
        for tau, w in zip(TAUS, TW):
            Sig = np.zeros((dim + 2, dim + 2)); Sig[:dim, :dim] = Sig0
            Sig[dim, dim] = Sig[dim + 1, dim + 1] = 1.0 / tau
            pad = lambda R: np.hstack([R, np.zeros((R.shape[0], 2))])
            x = np.concatenate([X[i], [0, 0]])
            s1 = x.copy(); s1[dim] = 1.0
            s2 = x.copy(); s2[dim + 1] = 1.0
            e = lambda k: np.eye(dim + 2)[k]
            P1 = pad(Y1[:i]); P2 = pad(Y2[:i])
            O1 = np.vstack([P1, s1]); O2 = np.vstack([P2, s2])
            F1 = np.vstack([e(0), P1, s1]); F2 = np.vstack([e(1), P2, s2])
            V = np.vstack([e(0), P1, P2, s1, s2]); U = np.vstack([e(1), P1, P2, s1, s2])
            Ex2 = float(x @ Sig @ x)
            q1 = proj_energy(x, O1, Sig); q2 = proj_energy(x, O2, Sig)
            f1 = proj_energy(x, F1, Sig); f2 = proj_energy(x, F2, Sig)
            v = proj_energy(x, V, Sig); u = proj_energy(x, U, Sig)
            K1 += w * (f1 - q1); K1b += w * (f2 - q2)
            Bint += w * (Ex2 - v); Aint += w * (Ex2 - u)
            G1 += w * (v - f1); G2 += w * (u - f2)
            Q1 += w * q1; Q2 += w * q2
    Vsum = I1 + I2
    return dict(E=E, I1=I1, I2=I2, A=A, B=B, K1=K1 / 2, K2=K1b / 2, Bint=Bint, Aint=Aint,
                G=G1 + G2, Q=Q1 + Q2, G1=G1, Q1=Q1,
                id1=2 * I1 + B - (E - G1 - Q1), id2=2 * I2 + A - (E - G2 - Q2),
                idsum=3 * Vsum - (2 * E - (G1 + G2) - (Q1 + Q2) - (A - I1) - (B - I2)),
                ratio=Vsum / E)


def random_scheme(n, scale):
    a = rng.normal(size=n) * scale; b = rng.normal(size=n) * scale
    c = np.tril(rng.normal(size=(n, n)), -1) * scale; d = np.tril(rng.normal(size=(n, n)), -1) * scale
    return a, b, c, d


def ozarow_leung_like(n, p):
    """Two plain symbols (th1 then th2), then n-2 symbols sending a fixed linear combination of the
    two receivers' current estimation errors (a crude OL/LQG-type scheme; coefficients not optimised)."""
    a = np.zeros(n); b = np.zeros(n); c = np.zeros((n, n)); d = np.zeros((n, n))
    a[0] = np.sqrt(p); b[1] = np.sqrt(p)
    # symbol i>=2:  X_i = g*(th1 - Y1_0/sqrt p ...) is not linear-feedback-legal in this exact form,
    # so use the legal form  X_i = alpha*(sqrt p th1 - Y1_0) + beta*(sqrt p th2 - Y2_1) = -alpha z1_0 - beta z2_1
    for i in range(2, n):
        a[i] = np.sqrt(p) * 0.5; c[i, 0] = -0.5
        b[i] = -np.sqrt(p) * 0.5; d[i, 1] = 0.5
    return a, b, c, d


def main():
    print("Part 1: identity checks (all residuals should be ~1e-12; quadrature 60-pt Gauss-Legendre)")
    hdr = f"{'scheme':>18} {'E':>9} {'V=I1+I2':>10} {'V/E':>8} {'G+Q':>9} {'K1 res':>9} {'K2 res':>9} {'ID1 res':>9} {'ID2 res':>9} {'IDsum res':>9}"
    print(hdr)
    worst = 0.0
    cases = []
    n = 2; cases.append(("nofb n=2", (np.array([1.0, 0.7]), np.array([0.4, 1.2]), np.zeros((2, 2)), np.zeros((2, 2))), n))
    for k in range(6):
        n = 2 + k % 3
        cases.append((f"random n={n} #{k}", random_scheme(n, 0.8), n))
    for p in [0.1, 1.0]:
        cases.append((f"OL-like n=4 p={p}", ozarow_leung_like(4, p), 4))
    for name, (a, b, c, d), n in cases:
        r = analyse(n, a, b, c, d)
        res = [r['K1'] - r['I1'], r['Bint'] - r['B'], r['id1'], r['id2'], r['idsum']]
        worst = max(worst, max(abs(x) for x in res))
        print(f"{name:>18} {r['E']:9.4f} {r['I1']+r['I2']:10.6f} {r['ratio']:8.5f} {r['G']+r['Q']:9.5f} "
              + " ".join(f"{x:9.1e}" for x in res))
    print(f"worst residual = {worst:.2e}")
    assert worst < 1e-8

    print("\nPart 2: random linear-feedback schemes, max V/E (sanity check; expected <= 1/2 for linear feedback)")
    best = 0.0
    for trial in range(3000):
        n = 2 + trial % 3
        scale = [0.05, 0.3, 1.0][trial % 3 if trial % 7 else 0]
        a, b, c, d = random_scheme(n, scale)
        X, Y1, Y2 = build(n, a, b, c, d)
        S0 = np.eye(2 + 2 * n)
        E = float(np.sum(X * X))
        V = mi(Y1, S0, [0]) + mi(Y2, S0, [1])
        best = max(best, V / E)
    print(f"  max V/E over 3000 random linear schemes = {best:.6f}")
    assert best <= 0.5 + 1e-12


if __name__ == "__main__":
    main()
