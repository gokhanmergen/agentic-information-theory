"""Two-letter tensorization probe on chain B = (BEC(0.33), BEC(0.35), BSC(0.1), BSC(0.105)),
which certify_chains.py proves is NOT Wang-Nair interleavable.  NUMERICAL ONLY (not certified).

By Claim 1 of 2026-12-01-claude-opus-5-5-reductions-and-two-letter-test.md, a counterexample to
the Statement on this chain would show up as h_S(W (x) W, lam) > 2 h_S(W, lam) for some lam.

* h1_env : support of the 4-level superposition region of W in direction lam, from the exact
           nested upper-concave-envelope formula on a uniform grid of P(X=1) (N = 200001);
           grid values are achievable, so h1_env is a (very tight) LOWER bound on h_S(W, lam).
* tree1  : best value found by direct optimisation over explicit nested auxiliaries
           U4 -> U3 -> U2 -> X with alphabet sizes (2,2,2) (validates the optimiser vs h1_env).
* best2  : best value found on W (x) W (input alphabet 4) over auxiliaries of sizes (4,4,4):
           one run started at the product of the best single-letter tree, 15 perturbations of
           it, and 25 random starts.  LBFGS (torch, float64) on softmax logits.
A violation would need best2 > 2 h1_env + (grid error of h1_env, < 1e-8 here).

Weights: the two BEC receivers make lam1 I(X;Y1|U2) + lam2 I(U2;Y2|U3) linear in H(X|U2) and
I(U2;X|U3), so R1 and R2 are both positive at the single-letter optimum only on the tie
lam2/lam1 = (1-e1)/(1-e2) = 67/65.  We use that tie, and lam4/lam3 values for which R3, R4 > 0.

usage: python3 two_letter_chainB.py      (numpy + torch; seed 1; ~3-6 min)
"""
import time
import numpy as np
import torch

torch.set_default_dtype(torch.float64)


def bec(e): return np.array([[1 - e, e, 0.0], [0.0, e, 1 - e]])
def bsc(p): return np.array([[1 - p, p], [p, 1 - p]])


# ------------------------------------------------------------ single-letter envelope (binary input)
def mi1(W, q):
    py = np.outer(1 - q, W[0]) + np.outer(q, W[1])
    Hr = np.array([-(r[r > 0] * np.log2(r[r > 0])).sum() for r in W])
    Hy = -np.where(py > 0, py * np.log2(np.where(py > 0, py, 1)), 0).sum(1)
    return Hy - ((1 - q) * Hr[0] + q * Hr[1])


def uce(f):
    hull = []
    for i in range(len(f)):
        while len(hull) >= 2:
            i0, i1 = hull[-2], hull[-1]
            if (f[i1] - f[i0]) * (i - i0) <= (f[i] - f[i0]) * (i1 - i0):
                hull.pop()
            else:
                break
        hull.append(i)
    return np.interp(np.arange(len(f)), hull, f[hull])


def h1_env(Ws, lam, N=200001):
    q = np.linspace(0, 1, N)
    I = [mi1(W, q) for W in Ws]
    g = np.zeros(N)
    for l in range(3):
        g = uce(g + lam[l] * I[l] - lam[l + 1] * I[l + 1])
    return (g + lam[3] * I[3]).max()


# ------------------------------------------------------------ explicit-auxiliary objective
def Hn(P): return -(P * torch.log2(P.clamp_min(1e-300))).sum(-1)


class Obj:
    def __init__(s, Ws, lam):
        s.W = [torch.tensor(W) for W in Ws]
        s.lam = torch.tensor(lam, dtype=torch.float64)
        s.HW = [Hn(W) for W in s.W]

    def value(s, p4, p3, p2, px):
        P3 = p4[:, None] * p3
        P = P3[:, :, None] * p2
        py = [px @ W for W in s.W]
        I1 = (P * (Hn(py[0]) - (px * s.HW[0]).sum(-1))).sum()
        y2 = (p2[..., None] * py[1]).sum(2)
        I2 = (P3 * Hn(y2)).sum() - (P * Hn(py[1])).sum()
        y3u3 = (p2[..., None] * py[2]).sum(2)
        y3u4 = (p3[..., None] * y3u3).sum(1)
        I3 = (p4 * Hn(y3u4)).sum() - (P3 * Hn(y3u3)).sum()
        y4u4 = (p3[..., None] * (p2[..., None] * py[3]).sum(2)).sum(1)
        y4 = (p4[:, None] * y4u4).sum(0)
        I4 = Hn(y4) - (p4 * Hn(y4u4)).sum()
        R = torch.stack([I1, I2, I3, I4])
        return (s.lam * R).sum(), R


def unpack(th, k4, k3, k2, nx):
    i = 0
    a = th[i:i + k4]; i += k4
    b = th[i:i + k4 * k3].reshape(k4, k3); i += k4 * k3
    c = th[i:i + k4 * k3 * k2].reshape(k4, k3, k2); i += k4 * k3 * k2
    d = th[i:].reshape(k4, k3, k2, nx)
    return torch.softmax(a, 0), torch.softmax(b, -1), torch.softmax(c, -1), torch.softmax(d, -1)


def nparams(k4, k3, k2, nx): return k4 + k4 * k3 + k4 * k3 * k2 + k4 * k3 * k2 * nx


def optimize(obj, k, nx, th0, iters=400):
    th = torch.tensor(th0, requires_grad=True)
    opt = torch.optim.LBFGS([th], lr=1, max_iter=iters, tolerance_grad=1e-13, tolerance_change=1e-15,
                            history_size=50, line_search_fn="strong_wolfe")

    def clo():
        opt.zero_grad()
        v, _ = obj.value(*unpack(th, *k, nx))
        (-v).backward()
        return -v
    opt.step(clo)
    with torch.no_grad():
        v, R = obj.value(*unpack(th, *k, nx))
    return v.item(), R.numpy(), th.detach().numpy()


def product_start(th1, k1):
    p4, p3, p2, px = [t.numpy() for t in unpack(torch.tensor(th1), *k1, 2)]
    a, b, c = k1
    lg = lambda p: np.log(np.clip(p, 1e-12, None)).ravel()
    P4 = np.kron(p4, p4)
    P3 = np.einsum("ij,kl->ikjl", p3, p3).reshape(a * a, b * b)
    P2 = np.einsum("ijm,kln->ikjlmn", p2, p2).reshape(a * a, b * b, c * c)
    PX = np.einsum("ijmx,klny->ikjlmnxy", px, px).reshape(a * a, b * b, c * c, 4)
    return np.concatenate([lg(P4), lg(P3), lg(P2), lg(PX)])


if __name__ == "__main__":
    rng = np.random.default_rng(1)
    B = [bec(0.33), bec(0.35), bsc(0.1), bsc(0.105)]
    B2 = [np.kron(W, W) for W in B]
    tie = 67 / 65
    lams = [(1, tie, 1.5, 1.545), (1, tie, 2.5, 2.575), (1, tie, 1.2, 1.236), (1, tie, 1.1, 1.15)]
    worst = -np.inf
    for lam in lams:
        t = time.time()
        hh = h1_env(B, lam)
        o1 = Obj(B, lam); k1 = (2, 2, 2)
        best1 = (-1, None, None)
        for r in range(40):
            v, R, th = optimize(o1, k1, 2, rng.normal(size=nparams(*k1, 2)) * 2)
            if v > best1[0]:
                best1 = (v, R, th)
        o2 = Obj(B2, lam); k2 = (4, 4, 4)
        thp = product_start(best1[2], k1)
        v0, R0, _ = optimize(o2, k2, 4, thp)
        best2 = (v0, R0)
        for r in range(15):
            v, R, _ = optimize(o2, k2, 4, thp + rng.normal(size=len(thp)) * 0.3)
            if v > best2[0]: best2 = (v, R)
        for r in range(25):
            v, R, _ = optimize(o2, k2, 4, rng.normal(size=nparams(*k2, 4)) * 2)
            if v > best2[0]: best2 = (v, R)
        worst = max(worst, best2[0] - 2 * hh)
        print("lam=(1, 67/65, %.3f, %.3f)  h1_env=%.10f  tree1=%.10f  R1=%s" % (lam[2], lam[3], hh, best1[0],
              np.round(best1[1], 4)))
        print("     2*h1_env=%.10f  product-start=%.10f  best2=%.10f  best2-2h1=%+.2e  best2-2*tree1=%+.2e"
              % (2 * hh, v0, best2[0], best2[0] - 2 * hh, best2[0] - 2 * best1[0]))
        print("     R(2-letter)=%s  [%.0fs]" % (np.round(best2[1], 4), time.time() - t), flush=True)
    print("max over lam of best2 - 2*h1_env: %+.2e" % worst)
