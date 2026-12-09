"""Search joint laws on A^4 for small integer chamber points d (m=1) with c(p) <= d.

Labels i=0,j=1,k=2,l=3 (bit a of a subset mask <-> variable a, axis a of the array).
c_s(p) = coords(h(p))_s / (-J(h(p)))  computed on the TIGHTENED entropy vector (equal to the
raw vector when p is tight).  Mode 'record': minimise J/H(N) and print c*.  Mode 'target d':
minimise max_s (coords_s - d_s * (-J)) / H(N); a negative optimum certifies (numerically;
see integer_frontier_certify.py for the exact check) that r + sum d_s v_s is almost entropic.
"""
import sys
import numpy as np
from scipy.optimize import minimize
from integer_frontier_core import J, coords, tighten, RANKS


def entvec(p):
    A = p.shape[0]
    H = []
    for m in range(16):
        axes = tuple(a for a in range(4) if not (m >> a) & 1)
        q = p.sum(axis=axes) if axes else p
        q = q[q > 1e-300]
        H.append(float(-(q * np.log2(q)).sum()))
    return H


def law(z, A):
    p = np.exp(z - z.max())
    p /= p.sum()
    return p.reshape((A,) * 4)


def run(A, starts, obj, seed=0):
    rng = np.random.default_rng(seed)
    best = (np.inf, None)
    for _ in range(starts):
        res = minimize(obj, rng.normal(scale=rng.choice([1, 3, 6]), size=A ** 4),
                       method="Nelder-Mead" if A ** 4 <= 16 and False else "L-BFGS-B",
                       options={"maxiter": 3000})
        if res.fun < best[0]:
            best = (res.fun, res.x)
    return best


if __name__ == "__main__":
    mode = sys.argv[1]
    A = int(sys.argv[2])
    starts = int(sys.argv[3])
    if mode == "record":
        def obj(z):
            h = tighten(entvec(law(z, A)))
            return J(h) / max(h[15], 1e-9)
        f, z = run(A, starts, obj)
        h = tighten(entvec(law(z, A)))
        print("score", f, " -J", -J(h), " c =", [round(x / -J(h), 4) for x in coords(h)])
        print("rho_real = h_ti(N)/(-J) =", h[15] / -J(h))
    else:
        d = [int(x) for x in sys.argv[4].split(",")]

        def rec(z):
            h = tighten(entvec(law(z, A)))
            return J(h) / max(h[15], 1e-9)

        def gap(z, beta=None):
            h = tighten(entvec(law(z, A)))
            mJ = -J(h)
            if mJ <= 1e-6 * max(h[15], 1e-9):
                return 1e3 + J(h) / max(h[15], 1e-9)
            g = np.array([c / mJ - ds for c, ds in zip(coords(h), d)])
            if beta is None:
                return float(g.max())
            return float(g.max() + np.log(np.exp(beta * (g - g.max())).sum()) / beta)

        rng = np.random.default_rng(int(sys.argv[5]) if len(sys.argv) > 5 else 0)
        f, z = np.inf, None
        for _ in range(starts):
            z0 = minimize(rec, rng.normal(scale=rng.choice([1, 3, 6]), size=A ** 4), method="L-BFGS-B").x
            for beta in (5, 20, 80):
                z0 = minimize(lambda w: gap(w, beta), z0, method="L-BFGS-B", options={"maxiter": 2000}).x
            z0 = minimize(gap, z0, method="Powell", options={"maxiter": 20000, "xtol": 1e-9, "ftol": 1e-12}).x
            v = gap(z0)
            if v < f:
                f, z = v, z0
        p = law(z, A)
        h = tighten(entvec(p))
        print("target", d, "rho", 4 + sum(a * b for a, b in zip(d, RANKS)), "best margin", f)
        print("  -J", -J(h), " c(p) =", [round(x / -J(h), 4) for x in coords(h)] if J(h) < 0 else None)
        np.save(f"/private/tmp/claude-501/s/976802172356/scratchpad/law_{'_'.join(map(str, d))}_A{A}.npy", p)
