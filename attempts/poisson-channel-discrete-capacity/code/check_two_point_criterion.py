"""Numerical check of the two-point criterion of 2026-12-02-codex-open-entropy.md.

Claim there: with dark current b > 0, peak A, a = log(1 + A/b),
gamma = 1/(b + A) - 2 log cosh(a/2); if gamma >= 0 the peak-constrained
optimizer is the two-point law on {0, A}.  (Sufficient condition A <= 2 sqrt b.)

For each b we
  1. compute A_gamma = sup{A : gamma(A) >= 0} by bisection;
  2. find, by continuation in A (step factor 1.01) with the KKT/Newton solver of
     kkt_newton_continuation.py, the first peak A_3 at which a third atom is
     needed, i.e. the binary law stops satisfying max_x i(x) <= I + 1e-12;
  3. check A_gamma <= A_3 (the criterion is only sufficient) and report
     2 sqrt(b) <= A_gamma, and the square-root width at the threshold,
     S_3 = 2 (sqrt(A_3 + b) - sqrt(b)), to compare with Smith's binary
     threshold 2 x 1.6651 = 3.330 for the amplitude-constrained AWGN channel.
Column "excess" is max_x i(x) - I(binary law) at A = A_gamma (should be <= 0
up to rounding: the binary law satisfies the KKT conditions there).
The Gaussian reference threshold S_G is computed in gaussian_threshold():
for unit-noise AWGN with input on [-a, a], the symmetric binary law is optimal
iff max_{|x|<=a} i(x) <= i(a); the first violation is at x = 0, so S_G = 2 a*
where i(0) = i(a*) (quadrature on a fine grid).
Usage: python3 check_two_point_criterion.py
"""
import numpy as np

import kkt_newton_continuation as k


def gamma(b, A):
    a = np.log1p(A / b)
    return 1.0 / (b + A) - 2.0 * np.log(np.cosh(a / 2))


def A_gamma(b):
    lo, hi = 1e-9, 2.0 * np.sqrt(b)
    while gamma(b, hi) >= 0:
        lo, hi = hi, 2 * hi
    for _ in range(200):
        m = 0.5 * (lo + hi)
        lo, hi = (m, hi) if gamma(b, m) >= 0 else (lo, m)
    return lo


def binary_ok(b, A):
    ch = k.Chan(A, b)
    x = np.array([0.0, A])
    w, _ = k.weight_newton(ch, x, np.array([0.5, 0.5]))
    F, I, p, lp, iv = k.residual_and_jac(ch, x, w, 0.0, need_jac=False)
    peaks = k.global_check(ch, lp, dr=0.01)
    return max(v for _, v in peaks) - I


def first_three(b, A0):
    A = A0
    while binary_ok(b, A) <= 1e-12:
        A *= 1.01
    lo, hi = A / 1.01, A
    for _ in range(40):
        m = 0.5 * (lo + hi)
        lo, hi = (m, hi) if binary_ok(b, m) <= 1e-12 else (lo, m)
    return hi


def gaussian_threshold():
    t = np.linspace(-25, 25, 250001); dt = t[1] - t[0]
    phi = lambda z: np.exp(-z * z / 2) / np.sqrt(2 * np.pi)

    def excess(a):
        p = 0.5 * (phi(t - a) + phi(t + a)); lp = np.log(p)
        i0 = -np.sum(phi(t) * lp) * dt
        ia = -np.sum(phi(t - a) * lp) * dt
        return i0 - ia
    lo, hi = 1.0, 2.5
    for _ in range(60):
        m = 0.5 * (lo + hi)
        lo, hi = (m, hi) if excess(m) <= 0 else (lo, m)
    return 2 * lo


if __name__ == "__main__":
    print(f"AWGN binary threshold width S_G = {gaussian_threshold():.4f}")
    print(f"{'b':>7} {'2sqrt(b)':>10} {'A_gamma':>10} {'A_3 (num.)':>11} {'ratio':>6} {'S_3':>7} {'excess@A_gamma(nats)':>21}")
    for b in [0.01, 0.1, 0.5, 1, 2, 5, 10, 30, 100, 300]:
        Ag = A_gamma(b)
        exc = binary_ok(b, Ag)
        A3 = first_three(b, max(Ag, 0.05))
        print(f"{b:7g} {2*np.sqrt(b):10.4f} {Ag:10.4f} {A3:11.4f} {A3/Ag:6.3f} {2*(np.sqrt(A3+b)-np.sqrt(b)):7.4f} {exc:21.2e}", flush=True)
