"""Checks for 2026-12-08-claude-opus-5-5-chi2-submultiplicativity.md.

Part 1 (floating point, exhaustive over S_q): for random p, r in the simplex,
  (a) the orbit inequality E_pi[A_pi/B_pi] <= P2*R2 (Theorem 1),
  (b) the two monotonicity lemmas used in its proof:
        k_i = E_pi[r_{pi(i)}^2 / B_pi]  is non-increasing in p_i,
        g_j = E_pi[p_{pi^{-1}(j)} / B_pi] is non-increasing in r_j,
  (c) the one-sided channel corollary: W1 arbitrary, W2 S_q-symmetric (finite output).
Part 2: the hybrid constant c_new(q) = 2 alpha_KL(q)/(q-1) vs c_an(q), and the sufficient
  conditions of the 2026-12-05 Claim 2 (Case 1 discriminant brackets) at c_new.
Part 3: exact rational certificate R_{5,c}(d, 13/20) < 1 at c = 1/8 <= c_new(5), reusing the
  certifier of verify_hybrid_kl_chi2_converse.py (which is conditional on Claims 2-3 there).
Run from the repository root:  python3 attempts/sbm-multi-community-threshold/code/chi2_submultiplicativity.py
"""
import itertools, math, sys, os
from fractions import Fraction as Q
import numpy as np

rng = np.random.default_rng(20261208)


def sample(q):
    a = [0.05, 0.3, 1.0, 3.0][rng.integers(4)]
    v = rng.dirichlet(np.ones(q) * a)
    if rng.random() < 0.2:  # face centres / sparse
        k = rng.integers(1, q + 1)
        v = np.zeros(q); v[rng.choice(q, k, replace=False)] = 1.0 / k
    return v


def part1(trials=3000):
    print("=== PART 1: orbit inequality and lemmas (exhaustive over S_q) ===")
    for q in [2, 3, 4, 5, 6]:
        perms = np.array(list(itertools.permutations(range(q))))
        inv = np.argsort(perms, axis=1)
        worst_thm = -np.inf; worst_k = -np.inf; worst_g = -np.inf
        for _ in range(trials if q < 6 else trials // 3):
            p = sample(q) + 1e-12; p /= p.sum()
            r = sample(q) + 1e-12; r /= r.sum()
            Rm = r[perms]                       # R_i = r_{pi(i)}
            B = (p[None, :] * Rm).sum(1)
            A = (p[None, :] ** 2 * Rm ** 2).sum(1)
            P2, R2 = (p ** 2).sum(), (r ** 2).sum()
            worst_thm = max(worst_thm, (A / B).mean() / (P2 * R2) - 1)
            k = (Rm ** 2 / B[:, None]).mean(0)
            g = (p[inv] / B[:, None]).mean(0)   # P_j = p_{pi^{-1}(j)}
            for i in range(q):
                for l in range(q):
                    if p[i] < p[l] - 1e-9:
                        worst_k = max(worst_k, (k[l] - k[i]) / k[i])
                    if r[i] < r[l] - 1e-9:
                        worst_g = max(worst_g, (g[l] - g[i]) / g[i])
        print(f"  q={q}: max rel excess of Thm1 = {worst_thm:+.2e}; "
              f"max rel violation k-monotone = {worst_k:+.2e}; g-monotone = {worst_g:+.2e}")
    # one-sided channel corollary
    print("  one-sided corollary (W1 arbitrary, W2 symmetric orbit channel):")
    for q in [3, 4, 5]:
        perms = list(itertools.permutations(range(q)))
        worst = -np.inf
        for _ in range(400):
            m1 = rng.integers(2, 6)
            W1 = rng.dirichlet(np.ones(m1) * 0.5, size=q)          # q x m1, arbitrary channel
            r = sample(q) + 1e-12; r /= r.sum()
            # symmetric channel with posterior orbit of r: output pi, W2(pi|x) = q r_{pi(x)}/q!
            W2 = np.array([[q * r[pi[x]] / len(perms) for pi in perms] for x in range(q)])
            def chi(Ws):
                J = np.ones((q,) + tuple(W.shape[1] for W in Ws)) / q
                for t, W in enumerate(Ws):
                    sh = [q] + [1] * len(Ws); sh[t + 1] = W.shape[1]
                    J = J * W.reshape(sh)
                Py = J.sum(0)
                return (J ** 2 / (Py[None] / q)).sum()           # = 1 + chi^2
            worst = max(worst, chi([W1, W2]) / (chi([W1]) * chi([W2])) - 1)
        print(f"    q={q}: max rel excess of 1+chi2 submultiplicativity = {worst:+.2e}")


def alpha(q):
    return (q * math.log(q) - q + 1) / (q - 1) ** 2


def part2():
    print("=== PART 2: hybrid constants ===")
    for q in range(3, 13):
        can = 8 * alpha(q) / ((q - 1) * (q + 5)); cnew = 2 * alpha(q) / (q - 1)
        dl = q * cnew; ka = 1 + dl
        conds = ((q - 2) ** 2 * ka ** 2 - 4 * (q - 1) ** 2 * ka < 0,
                 (q - 2) ** 2 * dl - 2 * q * (q - 1) < 0,
                 (q - 2) ** 2 * dl - 4 * (q - 1) < 0)
        print(f"  q={q:2d}: c_an={can:.6f}  c_new={cnew:.6f}  ratio={cnew/can:.3f}  "
              f"Claim-2 Case-1 brackets negative at c_new: {all(conds)}")


def part3():
    print("=== PART 3: exact certificate at q=5, lam=13/20 with c=1/8 ===")
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, here)
    import verify_hybrid_kl_chi2_converse as V
    a_lo, _ = V.alpha_kl_interval(5)
    cnew_lo = 2 * a_lo / 4
    c = Q(1, 8)
    assert c <= cnew_lo, (float(c), float(cnew_lo))
    print(f"  c_new(5) >= {float(cnew_lo):.8f} >= c = 1/8")
    V.c_an_interval = lambda q: (2 * V.alpha_kl_interval(q)[0] / (q - 1),
                                 2 * V.alpha_kl_interval(q)[1] / (q - 1))
    lam = Q(13, 20)
    for d in [Q(2250, 1000), Q(2252, 1000)]:
        # bracket p: root of ln(p/d) + d - p = 0 in (0,1)
        df = float(d); lo, hi = 1e-9, 1 - 1e-9
        for _ in range(200):
            mid = (lo + hi) / 2
            if math.log(mid / df) + df - mid < 0: lo = mid
            else: hi = mid
        p_lo = Q(math.floor(lo * 1e9) - 1, 10 ** 9); p_hi = Q(math.ceil(hi * 1e9) + 1, 10 ** 9)
        try:
            cov = V.certify_hybrid_point(5, lam, d, c, p_lo, p_hi, path_cutoff=8,
                                         target=Q(99999, 100000))
            print(f"  [CERTIFIED] d={float(d)}: R_(5,1/8)(d,13/20) < 99999/100000 on {cov} dyadic intervals")
        except AssertionError as e:
            print(f"  d={float(d)}: not certified ({e})")


if __name__ == "__main__":
    part1()
    part2()
    part3()
