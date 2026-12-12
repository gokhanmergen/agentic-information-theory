"""Rigorous (arb ball arithmetic) certificate for the two-weight Nair-Wang sum-rate bound.

For a rational full-support source T, rational weights lam, mu >= 1 (lam*mu > 1) and rational
slopes sX, sY, it certifies
   C_x[H(Y) - lam H(Z)](p_X) <= MX := max_u [fX(u) - sX (u - p_X)]   (any line bounds the envelope)
   C_y[H(X) - mu  H(Z)](p_Y) <= MY
so  R_X + R_Y >= Lcert := [(mu-1)(H(XY)-MX) + (lam-1)(H(XY)-MY)] / (lam mu - 1).
The max over u in [0,1] is bounded by subdividing into K cells: sup_cell phi <= phi(mid) +
sup_cell|phi'| * halfwidth, with phi' enclosed by interval evaluation on the whole cell.
It also certifies an UPPER bound on the lambda = 1 Nair-Wang bound NW1 = max(CS, H-C1x, H-C1y)
via explicit chords (lower bounds on concave envelopes), and compares with inner bounds.
Usage: python3 certify_two_weight.py   (needs python-flint; ~1 min)."""
import sys
from fractions import Fraction as Fr
from flint import arb, fmpq, ctx

ctx.prec = 200
LN2 = arb(2).log()


def A(q):  # exact rational -> arb
    q = Fr(q)
    return arb(fmpq(q.numerator, q.denominator))


def h(p):  # binary entropy in bits, arb (p ball inside (0,1))
    return -(p * p.log() + (1 - p) * (1 - p).log()) / LN2


def hprime(p):
    return ((1 - p) / p).log() / LN2


def H(ps):
    return sum((-A(p) * A(p).log() / LN2 for p in ps if p > 0), arb(0))


def side(t00, t01, t10, t11):
    """(x0, c, d) for the X-side channel: x0=P(X=0), c=P(Y=0|X=0), d=P(Y=1|X=1)."""
    x0 = t00 + t01
    return x0, t00 / x0, t11 / (1 - x0)


def sup_phi(x0, c, d, lam, s, K):
    """Certified upper bound on max_{u in [0,1]} h(a) - lam h(b) - s (u - x0)."""
    ca, cb = A(c - (1 - d)), A(c - d)
    best = None
    for k in range(K):
        lo, hi = Fr(k, K), Fr(k + 1, K)
        mid, rad = (lo + hi) / 2, (hi - lo) / 2
        um = A(mid)
        val = h(A(1 - d) + um * ca) - A(lam) * h(A(d) + um * cb) - A(s) * (um - A(x0))
        cell = arb(fmpq(mid.numerator, mid.denominator), fmpq(rad.numerator, rad.denominator))
        der = ca * hprime(A(1 - d) + cell * ca) - A(lam) * cb * hprime(A(d) + cell * cb) - A(s)
        bound = val + abs(der) * A(rad)
        up = bound.upper()
        best = up if best is None or up > best else best
    return best


def f_at(x0, c, d, lam, u):
    u = A(u)
    return h(A(1 - d) + u * A(c - (1 - d))) - A(lam) * h(A(d) + u * A(c - d))


def chord_lb(x0, c, d, lam, u1, u2):
    """Lower bound on the concave envelope at x0 from the chord between u1 <= x0 <= u2."""
    if u1 == u2:
        return f_at(x0, c, d, lam, u1)
    w = A((Fr(x0) - u1) / (u2 - u1))
    return f_at(x0, c, d, lam, u1) * (1 - w) + f_at(x0, c, d, lam, u2) * w


def certify(name, w, lam, mu, sX, sY, chordX, chordY, inner, K=4000):
    tot = sum(w); t = [Fr(v, tot) for v in w]
    t00, t01, t10, t11 = t
    Hxy = H(t); Hx = H([t00 + t01, t10 + t11]); Hy = H([t00 + t10, t01 + t11]); Hz = H([t00 + t11, t01 + t10])
    x0, c, d = side(t00, t01, t10, t11)
    y0, cy, dy = side(t00, t10, t01, t11)          # transpose: roles of X and Y swapped
    MX = sup_phi(x0, c, d, lam, sX, K); MY = sup_phi(y0, cy, dy, mu, sY, K)
    lam_, mu_ = A(lam), A(mu)
    Lc = ((mu_ - 1) * (Hxy - MX) + (lam_ - 1) * (Hxy - MY)) / (lam_ * mu_ - 1)
    # upper bound on NW1 via chords at weight 1
    C1x = chord_lb(x0, c, d, 1, *chordX); C1y = chord_lb(y0, cy, dy, 1, *chordY)
    nw1x, nw1y = Hxy - C1x, Hxy - C1y
    print(f"[{name}] t={[str(v) for v in t]}  lam={lam} mu={mu}")
    print(f"   H(XY)={Hxy.str(12)}  2H(Z)={(2*Hz).str(12)}  CS<= {max((Hxy-Hy+Hxy-Hx).upper(), Hz.upper())}")
    print(f"   NW1 <= max({nw1x.upper()}, {nw1y.upper()})")
    print(f"   two-weight lower bound  Lcert = {Lc.str(12)}   (lower end {Lc.lower()})")
    nw1_up = max(nw1x.upper(), nw1y.upper(), (Hxy - Hy + Hxy - Hx).upper(), Hz.upper())
    gain = Lc - arb(nw1_up)
    print(f"   Lcert - max(CS,NW1) >= {gain.lower()}")
    assert gain.lower() > 0
    if inner is not None:
        print(f"   inner bound {inner}: certified gap <= {(arb(inner) - Lc).upper()}")
    return Lc


if __name__ == "__main__":
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    # parameters (lam, mu, slopes, chord endpoints) found by nw_two_weight.py / find_params.py; any
    # rational choice gives a valid bound -- the certificate does not depend on how they were found.
    import json, os
    P = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "two_weight_params.json")))
    for name, p in P.items():
        certify(name, p["w"], Fr(p["lam"]), Fr(p["mu"]), Fr(p["sX"]), Fr(p["sY"]),
                tuple(Fr(v) for v in p["chordX"]), tuple(Fr(v) for v in p["chordY"]),
                p.get("inner"), K)
