"""Strict concavity of f_1(u) = h(uc+(1-u)(1-d)) - h(uc+(1-u)d) on [0,1] (u = P(X=0), channel fixed).
f'' < 0  <=>  (c+d-1)^2 B(1-B) > (c-d)^2 A(1-A) for all u, A = uc+(1-u)(1-d), B = uc+(1-u)d.
(1) float scan over exchangeable sources (a, b, b, g) outside the Csiszar-Korner region;
(2) arb-certified strict concavity at G1 = (23,38,38,1)/100 and G2 = (2,38,38,22)/100.
Usage: python3 exch_concavity.py   (part 2 needs python-flint)"""
import numpy as np
from fractions import Fraction as Fr


def ck_region(t):
    t00, t01, t10, t11 = t
    return (t00 - t10) * (t01 - t11) >= 0 or (t00 - t01) * (t10 - t11) >= 0


def margin(c, d, n=4001):
    u = np.linspace(0, 1, n)
    A = u * c + (1 - u) * (1 - d); B = u * c + (1 - u) * d
    return np.min((c + d - 1) ** 2 * B * (1 - B) - (c - d) ** 2 * A * (1 - A))


def scan(step=0.005):
    bad = []; tot = 0
    for b in np.arange(step, 0.5, step):
        for a in np.arange(step, 1 - 2 * b, step):
            g = 1 - a - 2 * b
            if g <= 1e-12: continue
            t = (a, b, b, g)
            if ck_region(t): continue
            tot += 1
            px0 = a + b; c = a / px0; d = g / (1 - px0)
            if margin(c, d) <= 0: bad.append(t)
    print(f"exchangeable non-CK sources on grid step {step}: {tot}; f_1 not strictly concave on {len(bad)}")
    if bad: print(" e.g.", np.round(bad[:5], 4))


def certify(w, K=2000):
    from flint import arb, fmpq
    tot = sum(w); t = [Fr(v, tot) for v in w]
    px0 = t[0] + t[1]; c = t[0] / px0; d = t[3] / (1 - px0)
    q = lambda x: arb(fmpq(x.numerator, x.denominator))
    worst = None
    for k in range(K):
        mid, rad = Fr(2 * k + 1, 2 * K), Fr(1, 2 * K)
        u = arb(fmpq(mid.numerator, mid.denominator), fmpq(rad.numerator, rad.denominator))
        A = u * q(c) + (1 - u) * q(1 - d); B = u * q(c) + (1 - u) * q(d)
        m = q(c + d - 1) ** 2 * B * (1 - B) - q(c - d) ** 2 * A * (1 - A)
        lo = m.lower()
        worst = lo if worst is None or lo < worst else worst
    print(f"source {w}: min over [0,1] of concavity margin >= {worst}  ->", "CERTIFIED strictly concave" if worst > 0 else "FAILED")
    assert worst > 0


if __name__ == "__main__":
    scan()
    try:
        certify((23, 38, 38, 1)); certify((2, 38, 38, 22))
    except ImportError:
        print("python-flint missing: skipped certification")
