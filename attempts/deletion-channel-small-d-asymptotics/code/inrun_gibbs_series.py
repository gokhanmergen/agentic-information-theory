"""In-run degeneracy (Gibbs) model for the small-d deletion-channel expansion.

Model: kappa*(d) is the unique root kappa >= ln 2 of
    Z(kappa, d) = sum_{l>=1} exp(-kappa*l + B_l(d)) = 1,
    B_l(d) = E ln C(l, K),  K ~ Bin(l, d)   (nats),
equivalently kappa*(d) = sup_p [H(p) + E_p B_L(d)] / E_p L over run laws p.

Part 1 (series): formal Taylor coefficients kappa_k of kappa*(d) - ln 2 at d = 0,
computed in Decimal arithmetic.  [d^k] B_l = C(l,k) * sum_j C(k,j)(-1)^{k-j} ln C(l,j).
The identity sum_j v^j M_j(d) = 1 with v = exp(-(kappa - ln2)) - 1 and
M_j(d) = sum_l 2^-l C(l,j) exp(B_l(d)) is solved order by order.

Part 2 (check): direct real-d root of Z = 1 in floats, compared to partial sums.

Usage:  python3 inrun_gibbs_series.py [K L PREC]   (default 60 600 150; the
attempt's table used 120 1300 320 and was cross-checked with 60 700 250).
Standard library only.
"""
import sys, math
from decimal import Decimal as D, getcontext

K = int(sys.argv[1]) if len(sys.argv) > 1 else 60
L = int(sys.argv[2]) if len(sys.argv) > 2 else 600
getcontext().prec = int(sys.argv[3]) if len(sys.argv) > 3 else 150

lnf = [D(0)]
for j in range(1, L + 1):
    lnf.append(lnf[-1] + D(j).ln())
comb = math.comb


def Bser(l):
    lb = [lnf[l] - lnf[j] - lnf[l - j] for j in range(0, min(l, K) + 1)]
    out = [D(0)] * (K + 1)
    for k in range(1, min(l, K) + 1):
        s = D(0)
        for j in range(0, k + 1):
            t = comb(k, j) * lb[j]
            s += t if (k - j) % 2 == 0 else -t
        out[k] = comb(l, k) * s
    return out


def sexp(b):
    e = [D(0)] * (K + 1)
    e[0] = D(1)
    for n in range(1, K + 1):
        e[n] = sum(k * b[k] * e[n - k] for k in range(1, n + 1)) / n
    return e


def mul(a, b):
    c = [D(0)] * (K + 1)
    for i in range(K + 1):
        if a[i] == 0:
            continue
        for j in range(K + 1 - i):
            c[i + j] += a[i] * b[j]
    return c


M = [[D(0)] * (K + 1) for _ in range(K + 1)]
for l in range(1, L + 1):
    E = sexp(Bser(l))
    w = D(2) ** (-l)
    for j in range(0, min(l, K) + 1):
        c = comb(l, j) * w
        for k in range(K + 1):
            M[j][k] += c * E[k]

v = [D(0)] * (K + 1)
for n in range(1, K + 1):
    tot = D(0)
    p = [D(1)] + [D(0)] * K
    for j in range(0, n + 1):
        tot += sum(p[i] * M[j][n - i] for i in range(n + 1))
        p = mul(p, v)
    v[n] = -tot / M[1][0]

lg = [D(0)] * (K + 1)
p = [D(1)] + [D(0)] * K
for j in range(1, K + 1):
    p = mul(p, v)
    for k in range(K + 1):
        lg[k] += p[k] / j if j % 2 == 1 else -p[k] / j
kap = [-x for x in lg]

print("# k  kappa_k  |kappa_k|^(1/k)  |kappa_k|^(1/k)/k")
for k in range(1, K + 1):
    r = float(abs(kap[k]) ** (D(1) / k)) if kap[k] != 0 else 0.0
    print(k, "%.12e" % float(kap[k]), "%.6f" % r, "%.5f" % (r / k))


# ---- Part 2: direct real-d check ----
def B(l, d):
    s = 0.0
    for j in range(l + 1):
        lp = math.lgamma(l + 1) - math.lgamma(j + 1) - math.lgamma(l - j + 1)
        lw = lp + (j * math.log(d) if j else 0) + ((l - j) * math.log1p(-d) if l - j else 0)
        s += math.exp(lw) * lp
    return s


def kstar(d, LL=3000):
    Bs = [B(l, d) for l in range(1, LL + 1)]
    lo, hi = 0.5, 1.0
    for _ in range(200):
        k = (lo + hi) / 2
        Z = math.fsum(math.exp(-k * l + Bs[l - 1]) for l in range(1, LL + 1))
        lo, hi = (k, hi) if Z > 1 else (lo, k)
    return (lo + hi) / 2


c = [float(x) for x in kap]
print("# d  kappa*(d)-ln2 (direct)  error of partial sums N=1,2,3,4,6,8,10")
for d in [0.002, 0.005, 0.01, 0.02]:
    ex = kstar(d) - math.log(2)
    ps = [sum(c[k] * d ** k for k in range(1, N + 1)) for N in (1, 2, 3, 4, 6, 8, 10)]
    print(d, "%.15e" % ex, " ".join("%.2e" % (ex - q) for q in ps))
