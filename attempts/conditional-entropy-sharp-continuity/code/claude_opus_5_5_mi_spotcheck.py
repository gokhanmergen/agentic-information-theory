#!/usr/bin/env python3
"""Independent spot check of the gemini-4-neon mutual-information continuity claims.

Written from scratch by claude-opus-5-5 (2026-11-28) for
attempts/conditional-entropy-sharp-continuity/2026-11-28-claude-opus-5-5-review-gemini-mi.md.
It shares no code with verify_continuity_bounds.py.

Parameterization used throughout: every pair (P, Q) with TV(P, Q) <= eps can be written as
P = (1-eps) W + eps A, Q = (1-eps) W + eps B for probability vectors (or states) W, A, B.
(Conversely, TV = eps * TV(A, B) <= eps.) Since every bound tested is nondecreasing in eps, the
supremum over TV <= eps equals the supremum over (W, A, B).

Sections (seeded, deterministic; run: python3 claude_opus_5_5_mi_spotcheck.py [section ...]):
  binary   : Thm "binary MI <= min(1, h(eps)+eps)" (2 x m, m = 2,3,4): random stress test + multistart.
  family   : the 2x2 family value and its expansion h+eps - eps^1.5/ln2 at p = sqrt(eps)/2.
  d3       : d = 3 MI: optimizer vs 2h+eps*log2(3) (upper) and 2h-eps (block, k = 2).
  cmi2     : d = 2, |Z| = 2 CMI: optimizer vs min(1, 2h) (triangle) and min(1, 2h+eps) (coupling).
  thresh   : saturation thresholds eps*_MI, eps*_CMI (constructions + numerical minimization).
  quantum  : eps*_QMI(d) (min over product states), the QCMI example, block-isotropic formula.
  qmi2     : two-qubit QMI at small eps: optimizer vs h+eps and h+eps*log2(3) (BLT Eq. (106), d = 2).
Exit code 1 if any proved bound is violated by more than 1e-9.
"""

import math
import sys

import numpy as np
from scipy.optimize import minimize

LN2 = math.log(2.0)
FAIL = []


def h(e):
    if e <= 0.0 or e >= 1.0:
        return 0.0
    return -(e * math.log(e) + (1.0 - e) * math.log1p(-e)) / LN2


def H(p):
    p = np.asarray(p, dtype=float).ravel()
    p = p[p > 0]
    return float(-(p * np.log(p)).sum() / LN2)


def mi(P):
    return H(P.sum(1)) + H(P.sum(0)) - H(P)


def cmi(P):  # P[x, y, z]
    return H(P.sum(1)) + H(P.sum(0)) - H(P) - H(P.sum((0, 1)))


def tv(P, Q):
    return 0.5 * float(np.abs(np.asarray(P) - np.asarray(Q)).sum())


def softmax(v, shape):
    v = v - v.max()
    e = np.exp(v)
    return (e / e.sum()).reshape(shape)


def check(name, value, bound, tol=1e-9):
    if value > bound + tol:
        FAIL.append((name, value, bound))
        print(f"  VIOLATION {name}: {value:.12f} > {bound:.12f}")


def multistart(obj, dim, starts, rng, maxiter=400, scale=3.0):
    best = -np.inf
    bestx = None
    for _ in range(starts):
        x0 = rng.normal(scale=scale, size=dim)
        r = minimize(lambda x: -obj(x), x0, method="L-BFGS-B", options={"maxiter": maxiter})
        if -r.fun > best:
            best, bestx = -r.fun, r.x
    return best, bestx


# ---------------------------------------------------------------- binary MI
def sec_binary():
    print("[binary] I_P - I_Q <= min(1, h(TV) + TV) for min(|X|,|Y|) = 2")
    rng = np.random.default_rng(1)
    worst = -1.0
    n = 0
    for m in (2, 3, 4, 6):
        for alpha in (0.05, 0.3, 1.0):
            for _ in range(20000):
                P = rng.dirichlet([alpha] * (2 * m)).reshape(2, m)
                # Q = P plus a sparse perturbation of random size, to probe small TV
                t = rng.choice([1e-3, 1e-2, 0.05, 0.2, 1.0])
                Q = (1 - t) * P + t * rng.dirichlet([alpha] * (2 * m)).reshape(2, m)
                e = tv(P, Q)
                if e == 0:
                    continue
                gap = mi(P) - mi(Q) - min(1.0, h(e) + e)
                worst = max(worst, gap)
                n += 1
    print(f"  random pairs: {n}, max (Delta I - bound) = {worst:.3e}")
    check("binary-random", worst, 0.0)
    for m in (2, 3, 4):
        for eps in (1e-3, 1e-2, 0.05, 0.1, 0.2):
            rng = np.random.default_rng(100 + m)

            def obj(x):
                W = softmax(x[: 2 * m], (2, m))
                A = softmax(x[2 * m: 4 * m], (2, m))
                B = softmax(x[4 * m:], (2, m))
                return mi((1 - eps) * W + eps * A) - mi((1 - eps) * W + eps * B)

            best, _ = multistart(obj, 6 * m, 40, rng)
            fam = family_best(eps)
            bnd = min(1.0, h(eps) + eps)
            print(f"  2x{m} eps={eps:<6} optimizer={best:.6f}  2x2-family(max over p)={fam:.6f}  "
                  f"h+eps={bnd:.6f}  h+eps*log2(3)={h(eps) + eps * math.log2(3):.6f}")
            check(f"binary-opt-2x{m}-{eps}", best, bnd)


def family_val(eps, p):
    # P = diag(1-p, p), Q = [[1-p, eps/2], [eps/2, p-eps]]
    P = np.array([[1 - p, 0.0], [0.0, p]])
    Q = np.array([[1 - p, eps / 2], [eps / 2, p - eps]])
    assert abs(tv(P, Q) - eps) < 1e-12
    return mi(P) - mi(Q)


def family_best(eps):
    ps = np.linspace(eps, 1.0, 20001)
    vals = [family_val(eps, p) for p in ps]
    i = int(np.argmax(vals))
    lo, hi = ps[max(i - 1, 0)], ps[min(i + 1, len(ps) - 1)]
    for _ in range(100):  # golden-section refine
        a = lo + (hi - lo) * 0.382
        b = lo + (hi - lo) * 0.618
        if family_val(eps, a) < family_val(eps, b):
            lo = a
        else:
            hi = b
    return family_val(eps, 0.5 * (lo + hi))


def sec_family():
    print("[family] 2x2 family at p = sqrt(eps)/2: (h+eps - value)/eps^1.5 -> 1/ln2 = 1.442695")
    for eps in (1e-2, 1e-3, 1e-4, 1e-5, 1e-6):
        p = 0.5 * math.sqrt(eps)
        # closed form 2(h(p) - h(p-eps/2)) + p h(eps/p) + eps, cross-checked against the matrices
        cf = 2 * (h(p) - h(p - eps / 2)) + p * h(eps / p) + eps
        if eps >= 1e-4:
            assert abs(cf - family_val(eps, p)) < 1e-10
        print(f"  eps={eps:.0e}: value={cf:.10e}  (h+eps-value)/eps^1.5 = {(h(eps) + eps - cf) / eps ** 1.5:.5f}")


# ---------------------------------------------------------------- d = 3 MI
def sec_d3():
    print("[d3] 3x3 MI: optimizer vs 2h+eps*log2(3) (proved upper) and 2h-eps (block lower, k=2)")
    for eps in (1e-3, 1e-2, 0.05, 0.1):
        rng = np.random.default_rng(7)

        def obj(x):
            W = softmax(x[:9], (3, 3))
            A = softmax(x[9:18], (3, 3))
            B = softmax(x[18:], (3, 3))
            return mi((1 - eps) * W + eps * A) - mi((1 - eps) * W + eps * B)

        best, _ = multistart(obj, 27, 30, rng)
        up = min(math.log2(3), 2 * h(eps) + eps * math.log2(3))
        print(f"  eps={eps:<6} optimizer={best:.6f}  block 2h-eps={2 * h(eps) - eps:.6f}  upper={up:.6f}  "
              f"BLT(106) h+eps*log2(8)={h(eps) + 3 * eps:.6f}")
        check(f"d3-opt-{eps}", best, up)


# ---------------------------------------------------------------- d = 2 CMI
def sec_cmi2():
    print("[cmi2] 2x2x2 CMI: optimizer vs triangle min(1,2h) and coupling min(1,2h+eps)")
    for eps in (1e-3, 1e-2, 0.05, 0.1):
        rng = np.random.default_rng(11)

        def obj(x):
            W = softmax(x[:8], (2, 2, 2))
            A = softmax(x[8:16], (2, 2, 2))
            B = softmax(x[16:], (2, 2, 2))
            return cmi((1 - eps) * W + eps * A) - cmi((1 - eps) * W + eps * B)

        best, _ = multistart(obj, 24, 30, rng)
        lower = (1 + eps) * h(2 * eps / (1 + eps)) - eps
        tri = min(1.0, 2 * h(eps))
        cpl = min(1.0, 2 * h(eps) + eps)
        print(f"  eps={eps:<6} optimizer={best:.6f}  gemini lower={lower:.6f}  triangle={tri:.6f}  coupling={cpl:.6f}")
        check(f"cmi2-opt-{eps}", best, tri)
    # explicit gemini binary-CMI pair
    for eps in (0.01, 0.1, 1 / 3):
        P = np.zeros((2, 2, 2))
        Q = np.zeros((2, 2, 2))
        P[0, 1, 0] = (1 - eps) / 2
        P[1, 0, 0] = eps
        P[0, 0, 1] = P[1, 1, 1] = (1 - eps) / 4
        Q[0, 1, 0] = (1 - eps) / 2
        Q[0, 1, 1] = Q[1, 0, 1] = eps / 2
        Q[0, 0, 1] = Q[1, 1, 1] = (1 - eps) / 4
        val = cmi(P) - cmi(Q)
        cf = (1 + eps) * h(2 * eps / (1 + eps)) - eps
        print(f"  binary-CMI pair eps={eps:.4f}: TV={tv(P, Q):.12f} Delta={val:.12f} closed form={cf:.12f}")
        assert abs(tv(P, Q) - eps) < 1e-12 and abs(val - cf) < 1e-12


# ---------------------------------------------------------------- thresholds
def eps_mi(d):
    m = math.isqrt(d)
    return 1 - m / d - (1 - m / math.sqrt(d)) ** 2


def eps_cmi(d):
    m = math.isqrt(d)
    return 1 - (d + m * m + m) / (d * (2 * m + 1))


def sec_thresh():
    print("[thresh] constructions attain the formulas; numerical minimization does not beat them")
    for d in range(2, 11):
        m = math.isqrt(d)
        # MI construction: P = I/d, Q = s s^T
        s = np.zeros(d)
        s[:m] = 1 / math.sqrt(d)
        if m < d:
            s[m] = 1 - m / math.sqrt(d)
        P = np.eye(d) / d
        Q = np.outer(s, s)
        assert abs(Q.sum() - 1) < 1e-12 and abs(mi(P) - math.log2(d)) < 1e-12 and abs(mi(Q)) < 1e-12
        assert abs(tv(P, Q) - eps_mi(d)) < 1e-12
        # CMI construction (binary Z)
        a0 = ((m + 1) ** 2 - d) / (2 * m + 1)
        a1 = (d - m * m) / (2 * m + 1)
        b0, b1 = m * m / d * a0, (m + 1) ** 2 / d * a1
        P3 = np.zeros((d, d, 2))
        Q3 = np.zeros((d, d, 2))
        P3[:, :, 0] = a0 * np.eye(d) / d
        P3[:, :, 1] = a1 * np.eye(d) / d
        u0 = np.zeros(d)
        u0[:m] = 1 / m
        Q3[:, :, 0] = b0 * np.outer(u0, u0)
        if a1 > 0:
            u1 = np.zeros(d)
            u1[: m + 1] = 1 / (m + 1)
            Q3[:, :, 1] = b1 * np.outer(u1, u1)
        assert abs(cmi(P3) - math.log2(d)) < 1e-12 and abs(cmi(Q3)) < 1e-12
        assert abs(tv(P3, Q3) - eps_cmi(d)) < 1e-12
        print(f"  d={d:2d}: eps*_CMI={eps_cmi(d):.6f} <= eps*_MI={eps_mi(d):.6f}  (constructions OK)")
    # numerical lower-bound sanity: minimize TV(I/d, u v^T) and the |Z| = 3 CMI analogue
    for d in (2, 3, 5):
        rng = np.random.default_rng(d)

        def tvmi(x):
            u = softmax(x[:d], (d,))
            v = softmax(x[d:], (d,))
            return tv(np.eye(d) / d, np.outer(u, v))

        best = min(minimize(tvmi, rng.normal(size=2 * d), method="Nelder-Mead",
                            options={"maxiter": 20000, "xatol": 1e-10, "fatol": 1e-12}).fun for _ in range(30))
        print(f"  d={d}: min TV(I/d, product) found {best:.6f} vs eps*_MI {eps_mi(d):.6f}")
        check(f"thresh-mi-{d}", eps_mi(d), best + 1e-7)
        nz = 3

        def tvcmi(x):
            a = softmax(x[:nz], (nz,))
            b = softmax(x[nz:2 * nz], (nz,))
            P = np.zeros((d, d, nz))
            Q = np.zeros((d, d, nz))
            for z in range(nz):
                P[:, :, z] = a[z] * np.eye(d) / d
                u = softmax(x[2 * nz + 2 * d * z: 2 * nz + 2 * d * z + d], (d,))
                v = softmax(x[2 * nz + 2 * d * z + d: 2 * nz + 2 * d * (z + 1)], (d,))
                Q[:, :, z] = b[z] * np.outer(u, v)
            return tv(P, Q)

        best = min(minimize(tvcmi, rng.normal(size=2 * nz + 2 * d * nz), method="Nelder-Mead",
                            options={"maxiter": 40000, "xatol": 1e-10, "fatol": 1e-12}).fun for _ in range(30))
        print(f"  d={d}: min TV CMI (|Z|=3) found {best:.6f} vs eps*_CMI {eps_cmi(d):.6f}")
        check(f"thresh-cmi-{d}", eps_cmi(d), best + 1e-7)


# ---------------------------------------------------------------- quantum
def S(rho):
    ev = np.linalg.eigvalsh(rho)
    ev = ev[ev > 1e-15]
    return float(-(ev * np.log(ev)).sum() / LN2)


def ptr(rho, dA, dB, keep):
    r = rho.reshape(dA, dB, dA, dB)
    return np.einsum("ajbj->ab", r) if keep == "A" else np.einsum("iaib->ab", r)


def qmi(rho, dA, dB):
    return S(ptr(rho, dA, dB, "A")) + S(ptr(rho, dA, dB, "B")) - S(rho)


def tdist(r, s):
    return 0.5 * float(np.abs(np.linalg.eigvalsh(r - s)).sum())


def state(x, n):
    M = (x[: n * n] + 1j * x[n * n: 2 * n * n]).reshape(n, n)
    R = M @ M.conj().T
    return R / np.trace(R).real


def phi(d):
    v = np.zeros(d * d)
    for i in range(d):
        v[i * d + i] = 1 / math.sqrt(d)
    return np.outer(v, v)


def sec_quantum():
    print("[quantum] eps*_QMI(d) = sqrt(1-1/d): min over general product states of T(Phi_d, sA x sB)")
    for d in (2, 3):
        rng = np.random.default_rng(20 + d)
        F = phi(d)

        def obj(x):
            return tdist(F, np.kron(state(x[: 2 * d * d], d), state(x[2 * d * d:], d)))

        best = min(minimize(obj, rng.normal(size=4 * d * d), method="L-BFGS-B").fun for _ in range(40))
        print(f"  d={d}: min T found {best:.8f}, sqrt(1-1/d) = {math.sqrt(1 - 1 / d):.8f}")
        check(f"qmi-thresh-{d}", math.sqrt(1 - 1 / d), best + 1e-7)
        e = math.sqrt(1 - 1 / d)
        print(f"     pure pair: Delta I = {2 * math.log2(d):.6f} vs h(T)+T*log2(d^2-1) = "
              f"{h(e) + e * math.log2(d * d - 1):.6f} (T = {e:.6f} < 1-1/d^2 = {1 - 1 / d ** 2:.6f})")
    # QCMI example (classical C): block trace distances
    P2 = phi(2)
    e00 = np.zeros((4, 4))
    e00[0, 0] = 1
    t = tdist(6 / 7 * P2, 3 / 7 * e00) + tdist(1 / 7 * P2, 4 / 7 * np.eye(4) / 4)
    print(f"  QCMI example: T = {t:.10f}, (3 sqrt5 + 3)/14 = {(3 * math.sqrt(5) + 3) / 14:.10f}")
    assert abs(t - (3 * math.sqrt(5) + 3) / 14) < 1e-12
    # block-isotropic formula
    for d, k, eps in ((3, 2, 0.1), (5, 2, 0.3), (10, 3, 0.2)):
        def proj_phi(idx):
            v = np.zeros(d * d)
            for i in idx:
                v[i * d + i] = 1 / math.sqrt(len(idx))
            return np.outer(v, v)
        Pk = proj_phi(range(k))
        Pdk = proj_phi(range(k, d))
        Pi = np.zeros((d * d, d * d))
        for i in range(k):
            for j in range(k):
                Pi[i * d + j, i * d + j] = 1
        rho = (1 - eps) * Pk + eps * Pdk
        sig = (1 - eps) * Pk + eps * (Pi - Pk) / (k * k - 1)
        val = qmi(rho, d, d) - qmi(sig, d, d)
        cf = 2 * h(eps) + eps * math.log2((k * k - 1) * (d - k) ** 2 / k ** 2)
        print(f"  block-isotropic d={d} k={k} eps={eps}: T={tdist(rho, sig):.12f} Delta={val:.10f} formula={cf:.10f}")
        assert abs(tdist(rho, sig) - eps) < 1e-10 and abs(val - cf) < 1e-9


def encode(rho, rng, noise):
    # x such that state(x) is close to rho: M = sqrt(rho) + noise
    ev, V = np.linalg.eigh(rho)
    M = V @ np.diag(np.sqrt(np.clip(ev, 0, None))) @ V.conj().T
    M = M + noise * (rng.normal(size=M.shape) + 1j * rng.normal(size=M.shape))
    return np.concatenate([M.real.ravel(), M.imag.ravel()])


def sec_qmi2():
    print("[qmi2] two-qubit QMI, small eps: sup over (W,A,B) of I((1-e)W+eA) - I((1-e)W+eB)")
    print("       (random multistarts, plus warm starts near the equal-marginal equality case")
    print("        W = A = Phi_2, B = (I - Phi_2)/3, which attains h + eps*log2(3) exactly)")
    P2 = phi(2)
    Bq = (np.eye(4) - P2) / 3
    for eps in (1e-3, 1e-2, 0.05, 0.1, 0.2):
        rng = np.random.default_rng(31)

        def obj(x):
            W = state(x[:32], 4)
            A = state(x[32:64], 4)
            B = state(x[64:], 4)
            return qmi((1 - eps) * W + eps * A, 2, 2) - qmi((1 - eps) * W + eps * B, 2, 2)

        best, _ = multistart(obj, 96, 24, rng, maxiter=500, scale=1.0)
        warm = -np.inf
        for noise in (0.02, 0.1, 0.3):
            for _ in range(4):
                x0 = np.concatenate([encode(P2, rng, noise), encode(P2, rng, noise), encode(Bq, rng, noise)])
                r = minimize(lambda x: -obj(x), x0, method="L-BFGS-B", options={"maxiter": 500})
                warm = max(warm, -r.fun)
        blt = h(eps) + eps * math.log2(3)
        print(f"  eps={eps:<6} random={best:.7f} warm={warm:.7f}  h+eps={h(eps) + eps:.7f}  "
              f"h+eps*log2(3)={blt:.7f}  max-BLT={max(best, warm) - blt:+.2e}  2h={2 * h(eps):.6f}")


SECTIONS = {"binary": sec_binary, "family": sec_family, "d3": sec_d3, "cmi2": sec_cmi2,
            "thresh": sec_thresh, "quantum": sec_quantum, "qmi2": sec_qmi2}

if __name__ == "__main__":
    for name in sys.argv[1:] or list(SECTIONS):
        SECTIONS[name]()
    print("FAILURES:", FAIL if FAIL else "none")
    sys.exit(1 if FAIL else 0)
