#!/usr/bin/env python3
"""Rigorous (ball-arithmetic) primitives for certifying inequalities on the ternary simplex.

Everything here is exact or outward-rounded:
  * points of the simplex are exact rationals (python-flint fmpq), written in the
    coordinates (p0, p1) with p2 = 1 - p0 - p1;
  * channel rows are exact rationals; output probabilities y_j = sum_x p_x T[x][j] are
    exact rationals at every vertex/centroid;
  * logarithms are python-flint arb balls (guaranteed enclosures).

The one non-trivial tool is a branch-and-bound "certify phi <= 0 on the closed simplex",
where phi(p) = sum_c a_c I_{T_c}(p) + (affine function of p) and I_T(p) = I(X;Y) for
X ~ p and channel T (nats).  On a triangle Delta with centroid c we use the centred
(mean-value) form
      phi(p) <= phi(c) + sum_i max(Glo_i d_i, Ghi_i d_i),   d = p - c,
where [Glo_i, Ghi_i] encloses d phi / d p_i over Delta.  The right side is convex in d, so its
maximum over the triangle is attained at a vertex; we take the max over the 3 vertices.
The gradient enclosure uses that every y_j is linear in p, so its range over a triangle is
the [min, max] of its three vertex values, and every channel entry is > 0, so y_j > 0 on the
whole closed simplex and ln y_j is bounded (no boundary singularity).
A triangle is discarded only when the arb upper bound is certainly < 0; otherwise it is
split into 4 congruent sub-triangles (midpoints, exact rationals).  Coverage is by
construction (the 4 children tile the parent).
"""
from __future__ import annotations

from fractions import Fraction as Fr

from flint import arb, ctx, fmpq

ctx.prec = 160

ZERO = fmpq(0)
ONE = fmpq(1)
HALF = fmpq(1, 2)
THIRD = fmpq(1, 3)


def q(x) -> fmpq:
    """Exact rational from fmpq / Fraction / int / decimal string."""
    if isinstance(x, fmpq):
        return x
    f = Fr(x)
    return fmpq(f.numerator, f.denominator)


class Channel:
    """A channel with exact rational, strictly positive rows (3 inputs)."""

    def __init__(self, rows, name=""):
        self.name = name
        self.rows = [[q(v) for v in r] for r in rows]
        assert len(self.rows) == 3
        for r in self.rows:
            assert sum(r, ZERO) == ONE, (name, r)
            assert all(v > 0 for v in r), (name, r)
        self.m = len(self.rows[0])
        # HR_x = H(row_x) as arb balls
        self.HR = [sum((-arb(v) * arb(v).log() for v in r), arb(0)) for r in self.rows]
        # coefficient differences for the reduced gradient
        self.d0 = [self.rows[0][j] - self.rows[2][j] for j in range(self.m)]
        self.d1 = [self.rows[1][j] - self.rows[2][j] for j in range(self.m)]

    def y(self, P):
        """exact output law at the point P = (p0, p1) (fmpq)."""
        p0, p1 = P
        p2 = ONE - p0 - p1
        return [p0 * self.rows[0][j] + p1 * self.rows[1][j] + p2 * self.rows[2][j]
                for j in range(self.m)]

    def I_at(self, P):
        """I(X;Y) at the exact point P, as an arb ball."""
        p0, p1 = P
        p2 = ONE - p0 - p1
        ys = self.y(P)
        hy = sum((-arb(v) * arb(v).log() for v in ys if v != 0), arb(0))
        return hy - arb(p0) * self.HR[0] - arb(p1) * self.HR[1] - arb(p2) * self.HR[2]

    def grad_I_at(self, P):
        """full 3-vector of partial derivatives dI/dp_x at P (homogeneous coordinates):
        dI/dp_x = -1 - sum_j T[x][j] ln y_j - HR_x."""
        ys = [arb(v).log() for v in self.y(P)]
        return [-1 - sum((arb(self.rows[x][j]) * ys[j] for j in range(self.m)), arb(0)) - self.HR[x]
                for x in range(3)]

    def reduced_grad_box(self, verts):
        """enclosure of (dI/dp0, dI/dp1) in the reduced coordinates over the triangle."""
        yv = [self.y(V) for V in verts]
        logs = []
        for j in range(self.m):
            lo = min(yv[0][j], yv[1][j], yv[2][j])
            hi = max(yv[0][j], yv[1][j], yv[2][j])
            assert lo > 0
            logs.append(arb(lo).union(arb(hi)).log())
        g0 = -sum((arb(self.d0[j]) * logs[j] for j in range(self.m)), arb(0)) - self.HR[0] + self.HR[2]
        g1 = -sum((arb(self.d1[j]) * logs[j] for j in range(self.m)), arb(0)) - self.HR[1] + self.HR[2]
        return g0, g1


class Affine:
    """l(p) = a0 p0 + a1 p1 + a2 p2 (homogeneous form; a's exact rationals)."""

    def __init__(self, a0, a1, a2):
        self.a = (q(a0), q(a1), q(a2))

    def at(self, P):
        p0, p1 = P
        return self.a[0] * p0 + self.a[1] * p1 + self.a[2] * (ONE - p0 - p1)

    def rgrad(self):
        return (self.a[0] - self.a[2], self.a[1] - self.a[2])

    def shifted(self, eps):
        e = q(eps)
        return Affine(self.a[0] + e, self.a[1] + e, self.a[2] + e)

    def __repr__(self):
        return "Affine(%s, %s, %s)" % self.a


def _upper_centered(fc, g0, g1, verts, c):
    """upper bound of phi on the triangle via the centred form (arb ball; take .upper())."""
    best = None
    for V in verts:
        dx = V[0] - c[0]
        dy = V[1] - c[1]
        t0 = (g0.upper() if dx >= 0 else g0.lower()) * arb(dx)
        t1 = (g1.upper() if dy >= 0 else g1.lower()) * arb(dy)
        s = t0 + t1
        best = s if best is None else (s if s.upper() > best.upper() else best)
    return fc + best


def centroid(verts):
    return ((verts[0][0] + verts[1][0] + verts[2][0]) * THIRD,
            (verts[0][1] + verts[1][1] + verts[2][1]) * THIRD)


def split4(verts):
    a, b, c = verts
    ab = ((a[0] + b[0]) * HALF, (a[1] + b[1]) * HALF)
    bc = ((b[0] + c[0]) * HALF, (b[1] + c[1]) * HALF)
    ca = ((c[0] + a[0]) * HALF, (c[1] + a[1]) * HALF)
    return [(a, ab, ca), (ab, b, bc), (ca, bc, c), (ab, bc, ca)]


SIMPLEX = ((ZERO, ZERO), (ONE, ZERO), (ZERO, ONE))   # (p0,p1) = (0,0) is the vertex p2 = 1


def certify_nonpos(terms, affines, max_nodes=5_000_000, max_depth=40, order_fn=None):
    """Certify   min_k [ sum_c a_c I_{T_c}(p) + affines[k](p) ] < 0   for every p in the
    closed simplex (for each triangle it suffices that ONE k works on the whole triangle).
    terms: list of (coef fmpq/int, Channel).  affines: list of Affine.
    order_fn (optional, untrusted heuristic): maps the centroid (floats) to the list of indices k
    to try on that triangle; it only affects speed, never soundness (a triangle is accepted only
    if some tried k is certified on it, otherwise it is split).
    Returns a dict of statistics; raises AssertionError on failure."""
    stack = [(SIMPLEX, 0)]
    nodes = leaves = 0
    maxd = 0
    worst = None
    while stack:
        verts, depth = stack.pop()
        nodes += 1
        maxd = max(maxd, depth)
        assert nodes <= max_nodes, "node budget exhausted"
        assert depth <= max_depth, "depth budget exhausted (inequality may be false or too tight)"
        c = centroid(verts)
        fc = arb(0)
        g0 = arb(0)
        g1 = arb(0)
        for a, T in terms:
            aa = arb(a)
            fc += aa * T.I_at(c)
            r0, r1 = T.reduced_grad_box(verts)
            g0 += aa * r0
            g1 += aa * r1
        ok = False
        best_ub = None
        cand = affines if order_fn is None else [affines[k] for k in order_fn((float(c[0]), float(c[1])))]
        for A in cand:
            ga, gb = A.rgrad()
            ub = _upper_centered(fc + arb(A.at(c)), g0 + arb(ga), g1 + arb(gb), verts, c)
            if best_ub is None or ub.upper() < best_ub.upper():
                best_ub = ub
            if ub < 0:
                ok = True
                break
        if ok:
            leaves += 1
            u = float(best_ub.upper())
            worst = u if worst is None else max(worst, u)
            continue
        stack.extend((ch, depth + 1) for ch in split4(verts))
    return {"nodes": nodes, "leaves": leaves, "max_depth": maxd, "worst_leaf_upper": worst}


def h2(t):
    t = arb(t)
    return -t * t.log() - (1 - t) * (1 - t).log()
