"""Certified (arb ball) witness that g(q) = H(q) - sum_a q_a h(q_a) is NOT concave on Delta_3.
Chord along q(s) = (1-2s, s, s): g(q(0.01)) < (g(q(0.005)) + g(q(0.015)))/2."""
import flint
flint.ctx.prec = 200
L2 = flint.arb(2).log()
def xlog(x): return x * x.log() / L2
def h(x): return -(xlog(x) + xlog(1 - x))
def g(q): return -sum(xlog(x) for x in q) - sum(x * h(x) for x in q)
def q(s): s = flint.arb(s); return [1 - 2 * s, s, s]
a, m, b = q("0.005"), q("0.01"), q("0.015")
gap = g(m) - (g(a) + g(b)) / 2
print("g(mid) - chord average =", gap.str(15, radius=True), " certified negative:", gap < 0)
