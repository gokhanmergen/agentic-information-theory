"""Certified (python-flint arb ball arithmetic) illustration of Claim 3 of
attempts/gaussian-bc-feedback-sum-capacity/2026-12-01-claude-opus-5-5-energy-accounting-low-snr.md:

    C_LF(P) = ln t  (nats),  t > 1 the unique root of g(t) = t^2 + t - 1 - 1/t - 2P,
    and  C_LF(P) < P/2  for every P > 0     (proved in the attempt for all P; checked here at sample P).

Also prints the certified "refutation margin" P/2 - C_LF(P): by Claims 1-3, any n-letter feedback
scheme with expected energy E and V = I(U1;Y1^n) + I(U2;Y2^n) > E/2 (nats) refutes the Lean
Statement at every P in (0, E/n]; at a single P it suffices that V/n > C_LF(P).
And the slope sandwich 1/2 <= kappa <= 2/3 (nats per unit energy) from no-feedback and the
enhanced-receiver bound U(P) = ln((sqrt(9+8P)-1)/2): U(P)/P is printed and decreases to 2/3.
Run: python clf_half.py
"""
from flint import arb, ctx

ctx.prec = 200
PS = ["0.0001", "0.001", "0.01", "0.1", "1", "10", "100", "1000"]


def t_root(P):
    lo, hi = arb(1), 1 + P
    g = lambda x: x * x + x - 1 - 1 / x - 2 * P
    for _ in range(400):
        mid = arb(((lo + hi) / 2).mid())
        v = g(mid)
        if v < 0:
            lo = mid
        elif v > 0:
            hi = mid
        else:
            break
    return lo.union(hi)


def main():
    print(f"{'P':>8} {'C_LF (nats)':>16} {'P/2':>10} {'P/2 - C_LF':>14} {'C_LF/P':>12} {'U/P':>12}")
    for ps in PS:
        P = arb(ps)
        t = t_root(P)
        clf = t.log()
        # independent certificate of C_LF < P/2:  g(e^{P/2}) > 0 and g increasing
        e = (P / 2).exp()
        ge = e * e + e - 1 - 1 / e - 2 * P
        assert ge > 0, ps
        margin = P / 2 - clf
        assert margin > 0, ps
        U = (((9 + 8 * P).sqrt() - 1) / 2).log()
        f = lambda x, d=8: x.str(d, radius=False)
        print(f"{ps:>8} {f(clf, 10):>16} {f(P / 2, 6):>10} {f(margin, 6):>14} {f(clf / P):>12} {f(U / P):>12}")
    print("asserted in ball arithmetic: g(e^{P/2}) > 0 and P/2 - C_LF(P) > 0 at every listed P")


if __name__ == "__main__":
    main()
