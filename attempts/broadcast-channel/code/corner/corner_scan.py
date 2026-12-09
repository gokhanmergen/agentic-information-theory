#!/usr/bin/env python3
"""Corner-point experiment for the two-receiver DM-BC (private messages).

Setting (attempt 2026-12-08-claude-opus-5-5-corner-points):
  X = {0,1,2}; receiver 1 cannot distinguish inputs 1 and 2, i.e. the
  Y1-row-class map is kappa(0)=A, kappa(1)=kappa(2)=B, and Y1 = channel(K).
  P1* = {p : I(X;Y1)=C1} = {(q*, (1-q*)s, (1-q*)(1-s)) : s in [0,1]}.

At the corner R1 = C1 we compare (all in bits):
  G      = max_s I(X;Y2|K)                                 (Claim 1 upper bound)
  UVc    = max_s min( I(X;Y2|K), Env_s )                    (UV corner, Claim 2)
           with Env_s = max_V I(V;Y2)-I(V;Y1) at p_s
  Marton = max_{s,W,V} E_W[I(V;Y2|W)-I(V;K|W)] + min(0, I(W;Y2)-I(W;Y1))
                                                            (Marton corner, Claim 3)
Marton and Env are maxima over auxiliaries: numerical values are lower
estimates of the true maxima (local search, random restarts).  G is exact
up to a 1-D bounded scalar optimisation.

Usage: python3 corner_scan.py [n_channels] [seed] [random|weak]
"""
import sys
import numpy as np
from scipy.optimize import minimize, minimize_scalar

LOG = np.log(2.0)


def H(p):
    p = np.asarray(p, float).ravel()
    p = p[p > 1e-300]
    return float(-(p * np.log(p)).sum() / LOG)


def MI(px, Wm):
    """I(X;Y) for input law px and channel matrix Wm (rows = inputs)."""
    py = px @ Wm
    return H(py) - float(sum(px[i] * H(Wm[i]) for i in range(len(px))))


def softmax(z, axis=0):
    z = z - z.max(axis=axis, keepdims=True)
    e = np.exp(z)
    return e / e.sum(axis=axis, keepdims=True)


def cap_binary(a, b):
    """Capacity and optimal P(input 0) of a binary-input channel rows a, b."""
    Wm = np.vstack([a, b])
    r = minimize_scalar(lambda q: -MI(np.array([q, 1 - q]), Wm),
                        bounds=(0.0, 1.0), method="bounded",
                        options={"xatol": 1e-12})
    return -r.fun, r.x


class Corner:
    def __init__(self, W1K, W2):
        # W1K: 2 x m1 (rows: class A, class B); W2: 3 x m2
        self.W1K = W1K
        self.W1 = np.vstack([W1K[0], W1K[1], W1K[1]])
        self.W2 = W2
        self.C1, self.q = cap_binary(W1K[0], W1K[1])
        self.kappa = np.array([0, 1, 1])

    def p_s(self, s):
        q = self.q
        return np.array([q, (1 - q) * s, (1 - q) * (1 - s)])

    def G_s(self, s):
        # I(X;Y2|K) = P(B) * I(T;Y2 | K=B)
        return (1 - self.q) * MI(np.array([s, 1 - s]), self.W2[1:])

    def G(self):
        r = minimize_scalar(lambda s: -self.G_s(s), bounds=(0, 1),
                            method="bounded", options={"xatol": 1e-12})
        return -r.fun, r.x

    def f(self, px):
        return MI(px, self.W2) - MI(px, self.W1)

    def env(self, px, nv=3, restarts=16, rng=None):
        """max_V [I(V;Y2) - I(V;Y1)] at input law px
        = f(px) - (lower convex envelope of f)(px),  f = I_Y2 - I_Y1."""
        rng = rng or np.random.default_rng(0)
        fp = self.f(px)
        best = 0.0  # V constant

        def obj(z):
            pv_x = softmax(z.reshape(nv, 3), axis=0)  # p(v|x)
            joint = pv_x * px[None, :]
            pv = joint.sum(1)
            val = 0.0
            for v in range(nv):
                if pv[v] > 1e-15:
                    val += pv[v] * self.f(joint[v] / pv[v])
            return val  # E_V f(p_{X|V}); minimise

        for _ in range(restarts):
            z0 = rng.normal(scale=3.0, size=nv * 3)
            r = minimize(obj, z0, method="L-BFGS-B")
            best = max(best, fp - r.fun)
        return best

    def uv_corner(self, grid=21, rng=None):
        rng = rng or np.random.default_rng(1)
        best = (-1, None)
        for s in np.linspace(0, 1, grid):
            v = min(self.G_s(s), self.env(self.p_s(s), rng=rng))
            if v > best[0]:
                best = (v, s)
        return best

    def marton_terms(self, s, pw_x, pv_wx):
        px = self.p_s(s)
        P = px[None, None, :] * pw_x[:, None, :] * pv_wx  # P[w,v,x]
        pw = P.sum((1, 2))
        tot = 0.0
        for w in range(P.shape[0]):
            if pw[w] < 1e-15:
                continue
            C = P[w] / pw[w]  # p(v,x|w)
            pv = C.sum(1)
            # I(V;Y2|W=w)
            pvy = C @ self.W2
            i_vy2 = H(pv) + H(pvy.sum(0)) - H(pvy)
            # I(V;K|W=w)
            pvk = np.stack([C[:, 0], C[:, 1] + C[:, 2]], axis=1)
            i_vk = H(pv) + H(pvk.sum(0)) - H(pvk)
            tot += pw[w] * (i_vy2 - i_vk)
        pwx = P.sum(1)
        i_wy2 = H(pw) + H(pwx.sum(0) @ self.W2) - H(pwx @ self.W2)
        i_wy1 = H(pw) + H(pwx.sum(0) @ self.W1) - H(pwx @ self.W1)
        return tot + min(0.0, i_wy2 - i_wy1)

    def marton_corner(self, nw=3, nv=3, restarts=12, rng=None):
        rng = rng or np.random.default_rng(2)
        best = (-1, None)

        def unpack(z):
            s = 1 / (1 + np.exp(-z[0]))
            pw_x = softmax(z[1:1 + nw * 3].reshape(nw, 3), axis=0)
            pv_wx = softmax(z[1 + nw * 3:].reshape(nw, nv, 3), axis=1)
            return s, pw_x, pv_wx

        def obj(z):
            return -self.marton_terms(*unpack(z))

        for _ in range(restarts):
            z0 = rng.normal(scale=3.0, size=1 + nw * 3 + nw * nv * 3)
            r = minimize(obj, z0, method="L-BFGS-B")
            if -r.fun > best[0]:
                best = (-r.fun, unpack(r.x)[0])
        return best


def random_channel(rng, rows, cols, conc=0.6):
    return rng.dirichlet(np.full(cols, conc), size=rows)


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 2026
    mode = sys.argv[3] if len(sys.argv) > 3 else "random"
    rng = rng0 = np.random.default_rng(seed)
    print("idx  C1      I(K;Y2)@G  G        UVc      Marton   G-Marton  UVc-Marton")
    for k in range(n):
        W1K = random_channel(rng0, 2, 2)
        W2 = random_channel(rng0, 3, 3)
        if mode == "weak":
            # receiver 1 sees K almost noiselessly; receiver 2's row for
            # input 0 is a mixture of its rows for inputs 1, 2, so Y2 sees
            # K poorly (I(K;Y2) < C1 typically).
            e = rng0.uniform(0.0, 0.1, size=2)
            W1K = np.array([[1 - e[0], e[0]], [e[1], 1 - e[1]]])
            t = rng0.uniform(0.2, 0.8)
            W2[0] = t * W2[1] + (1 - t) * W2[2]
        c = Corner(W1K, W2)
        g, sg = c.G()
        iky2 = MI(np.array([c.q, 1 - c.q]),
                  np.vstack([W2[0], sg * W2[1] + (1 - sg) * W2[2]]))
        uv, _ = c.uv_corner()
        m, _ = c.marton_corner()
        print(f"{k:3d}  {c.C1:.4f}  {iky2:.4f}     {g:.5f}  {uv:.5f}  {m:.5f}  "
              f"{g - m:+.5f}  {uv - m:+.5f}")


if __name__ == "__main__":
    main()
