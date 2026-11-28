"""Independent numerical audit of the 4x3x3 Wyner-Ziv counterexample constants.

Written from scratch (does not reuse attempts/non-asymptotic-lossy-dispersion/code/).
Checks the single-letter ingredients and the asymptotic success-probability formula:
  (a) golden-ratio linear segment of the point-to-point R(D) (Blahut-Arimoto KKT check);
  (b) binary WZ tangent point d_c and slope lambda_1 (from (p,0) to g(a)=h(p*a)-h(a));
  (c) sigma_A, sigma_B, tau and eps_ach(c) = 1 - E[max(Phi((-tau G - c)/sB), Phi((-tau G - c)/sA))]
      by quadrature, versus the arctan closed form at c = 0, and the root c*;
  for both the attempt-file parameters (p = 0.40) and the Lean-file parameters
  (p0 = (1 - 1e-5)/2, tau = 1400 sigma_B, C0 offset).
"""
import math

from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.stats import norm


def h2(x):
    return 0.0 if x <= 0 or x >= 1 else -x * math.log2(x) - (1 - x) * math.log2(1 - x)


def h2p(x):
    return math.log2((1 - x) / x)


def conv(p, a):
    return p * (1 - a) + (1 - p) * a


# (a) golden ratio segment
t = (math.sqrt(5) - 1) / 2
lam_star = math.log2((1 + math.sqrt(5)) / 2)
print("(a) t^3 - 2t + 1 =", t ** 3 - 2 * t + 1, " lambda* = log2 phi =", lam_star)
# KKT: for q = (a/2, a/2, 1-a), Z(x) = a/2 (1 + t^3) + (1-a) t must equal t for every a
for a in (0.0, 0.3, 0.7, 1.0):
    Z = a / 2 * (1 + t ** 3) + (1 - a) * t
    D = (a / 2 * (3 * t ** 3) + (1 - a) * t) / Z  # E d under the tilted test channel
    R = -lam_star * D - math.log2(Z)
    print("    a=%.1f Z-t=%.1e D=%.6f R=%.6f lambda*(1-D)=%.6f" % (a, Z - t, D, R, lam_star * (1 - D)))
print("    d0- = 3 t^2/2 =", 3 * t * t / 2)


def wz_tangent(p):
    g = lambda a: h2(conv(p, a)) - h2(a)
    gp = lambda a: (1 - 2 * p) * h2p(conv(p, a)) - h2p(a)
    F = lambda a: g(a) + (p - a) * gp(a)  # tangent from (p, 0): g'(a) = -g(a)/(p-a)
    dc = brentq(F, 1e-12, p - 1e-12, xtol=1e-15)
    return dc, g(dc) / (p - dc)


def eps_ach(c, tau, sA, sB):
    f = lambda G: max(norm.cdf((-tau * G - c) / sB), norm.cdf((-tau * G - c) / sA)) * norm.pdf(G)
    val = quad(f, -12, 0, limit=400, epsabs=1e-13)[0] + quad(f, 0, 12, limit=400, epsabs=1e-13)[0]
    return 1 - val


for label, p, mode in (("attempt (p=0.40)", 0.40, "attempt"), ("Lean (p0=(1-1e-5)/2)", (1 - 1e-5) / 2, "lean")):
    dc, lam1 = wz_tangent(p)
    sd = math.sqrt(p * (1 - p) / 2)
    sA = lam1 * sd
    sB = h2p(conv(p, dc)) * sd
    if mode == "attempt":
        tau = (lam_star - lam1 * p) / 2
        w0 = lam_star / lam1
        D = 0.415
        rwz = (lam_star + lam1 * p) / 2 - lam1 * D
    else:
        tau = 1400 * sB
        w0 = lam_star / lam1
        C0 = w0 - p - 2 * tau / lam1
        D = (0.75 * w0 + p + C0) / 2
        rwz = (lam_star + lam1 * (p + C0)) / 2 - lam1 * D
    print("(b/c) %s: d_c=%.8f lambda1=%.8f w0=%.6f D=%.6f R_WZ(D)=%.8f" % (label, dc, lam1, w0, D, rwz))
    if mode == "lean":
        print("      lambda*/8 =", lam_star / 8, " C0 =", C0)
    print("      sigma_A=%.8g sigma_B=%.8g tau=%.8g" % (sA, sB, tau))
    e0 = eps_ach(0.0, tau, sA, sB)
    closed = 0.5 - (math.atan(tau / sB) - math.atan(tau / sA)) / (2 * math.pi)
    print("      eps_ach(0) quadrature=%.8f closed form=%.8f" % (e0, closed))
    cstar = brentq(lambda c: eps_ach(c, tau, sA, sB) - 0.5, 0.0, 10 * tau)
    print("      root c* with eps_ach(c*) = 1/2: %.6f" % cstar)
    if mode == "lean":
        print("      Lean uses c = tau/400 = %.6g; eps_ach(tau/400) = %.6f (< 1/2 needed)" % (tau / 400, eps_ach(tau / 400, tau, sA, sB)))
    else:
        print("      eps_ach(0.03) = %.6f ; second-order rate at eps=0.40:" % eps_ach(0.03, tau, sA, sB),
              "%.6f" % -brentq(lambda c: eps_ach(c, tau, sA, sB) - 0.40, -1, 1))
