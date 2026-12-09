import sys, time, json, numpy as np
from flint import arb
from core import quantities

# ---- float helper for choosing a test point (not part of the proof) ----
yy = np.linspace(-40, 40, 16001); dyy = yy[1] - yy[0]
def _lc(t): t = np.abs(t); return t + np.log1p(np.exp(-2 * t)) - np.log(2)
def fG(A, a, al, xs):
    with np.errstate(divide='ignore'):
        t1 = np.log(max(1 - al, 1e-300)) - A * A / 2 + _lc(A * yy)
        t2 = np.log(max(al, 1e-300)) - a * a / 2 + _lc(a * yy)
    lm = np.logaddexp(t1, t2)
    def i(x): return x * x / 2 - np.sum(np.exp(-(yy - x) ** 2 / 2) * lm) * dyy / np.sqrt(2 * np.pi)
    iA = i(A); return np.array([i(x) - iA for x in xs])

def mid(lo, hi): return (lo + hi) / 2
def ball(lo, hi): return arb(lo).union(arb(hi))   # lo, hi exact binary floats

def test_box(b, kraw):
    (A0, A1), (r0, r1), (l0, l1) = b
    if kraw is not None:
        cell, Ualpha, Ua = kraw
        if cell[0] <= A0 and A1 <= cell[1]:
            Ab, rb, lb = ball(A0, A1), ball(r0, r1), ball(l0, l1)
            ab = rb * Ab
            if Ualpha.contains(lb) and Ua.contains(ab):
                return "krawczyk", None
    Ac, rc, lc = mid(A0, A1), mid(r0, r1), mid(l0, l1)
    xs = np.linspace(0, A0, 81)[1:-1]
    g = fG(Ac, rc * Ac, lc, xs)
    xstar = float(np.round(xs[np.argmax(g)] * 2**20) / 2**20)
    xt = [arb(xstar)]
    nb = quantities(ball(A0, A1), ball(r0, r1), ball(l0, l1), xt, False)
    if not nb[1].contains(0): return "R1", None
    if not nb[2].contains(0): return "R2", None
    if nb[0] > 0: return "R3_0", None
    if nb[3] > 0: return "R3_x", None
    vc = quantities(arb(Ac), arb(rc), arb(lc), xt, False)
    # exact (arb) radii about the float centre: every box point is within rad of the centre
    rad = [max(abs(arb(hi) - arb(c)), abs(arb(c) - arb(lo))).upper()
           for (lo, hi), c in zip(b, (Ac, rc, lc))]
    vb, gr = quantities(ball(A0, A1), ball(r0, r1), ball(l0, l1), xt, True)
    enc = []
    for v, gg, nv in zip(vc, gr, [None]*4):
        mv = v + sum(gj * arb(0, rj) for gj, rj in zip(gg, rad))
        enc.append((mv, nv))
    vb_naive = vb
    enc = [(mv, nv) for (mv, _), nv in zip(enc, vb_naive)]
    # a quantity is excluded if either valid enclosure (mean-value or naive) excludes it
    def pos(q): return q[0] > 0 or q[1] > 0
    def nonzero(q): return not q[0].contains(0) or not q[1].contains(0)
    G0, Ga, ipa, Gx = enc
    if nonzero(Ga): return "R1", None
    if nonzero(ipa): return "R2", None
    if pos(G0): return "R3_0", None
    if pos(Gx): return "R3_x", None
    # choose split direction
    w = []
    for j in range(3):
        m = max(float(abs(gr[q][j]).upper()) for q in range(4))
        w.append(m * float(rad[j]) if np.isfinite(m) else np.inf)
    if not all(np.isfinite(w)):
        w = [float(rad[0]) * 1.0, float(rad[1]) * 4.0, float(rad[2]) * 3.0]
    return "split", int(np.argmax(w))

def run(box, kraw=None, maxboxes=10**6, log=None):
    stack = [box]; stats = {}; n = 0; mindepth = None
    while stack:
        b = stack.pop()
        res, d = test_box(b, kraw); n += 1
        stats[res] = stats.get(res, 0) + 1
        if res == "split":
            lo, hi = b[d]; m = (lo + hi) / 2
            if hi - lo < 1e-9: raise RuntimeError(f"box too small {b}")
            b1 = list(b); b2 = list(b); b1[d] = (lo, m); b2[d] = (m, hi)
            stack += [tuple(b1), tuple(b2)]
        if n > maxboxes: raise RuntimeError("too many boxes")
        if log and n % 200 == 0:
            print(n, len(stack), stats, b, flush=True)
    return stats

if __name__ == "__main__":
    A0, A1 = float(sys.argv[1]), float(sys.argv[2])
    t = time.time()
    st = run(((A0, A1), (0.0, 1.0), (0.0, 1.0)), log=True, maxboxes=int(sys.argv[3]) if len(sys.argv)>3 else 10**6)
    print(A0, A1, st, round(time.time() - t, 1), flush=True)
