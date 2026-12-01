"""Random search for a two-letter violation h_sup(W(x)W) > 2 h_sup(W) on random
binary-input, ternary-output 4-receiver less-noisy chains whose middle pair (Y2, Y3)
is NOT stochastically degraded (so Wang-Nair's sufficient conditions (a) fail).

Seed 0, 'trials' channels accepted, 4 random strictly increasing weight vectors each.
usage: python random_search.py [trials]
"""
import sys
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from ln4_core import sup_support, less_noisy_defect, degraded_lp
from two_letter_test import cloud, h2_lower


def rand_chan(rng, k=3):
    W = rng.dirichlet(np.ones(k) * 0.6, size=2)
    return W


def main(trials=40):
    rng = np.random.default_rng(0)
    P = cloud(m=51, G=16)
    acc = 0
    best = -1
    tries = 0
    while acc < trials:
        tries += 1
        Ws = [rand_chan(rng) for _ in range(4)]
        caps = [max(sup_support([W], [1.0], N=801), 0) for W in Ws]
        Ws = [Ws[i] for i in np.argsort(caps)[::-1]]
        if any(less_noisy_defect(Ws[i], Ws[i + 1], N=4001) > 1e-12 for i in range(3)):
            continue
        if degraded_lp(Ws[1], Ws[2]) < 1e-3:
            continue
        acc += 1
        for _ in range(4):
            lam = np.sort(rng.random(4)) + np.arange(4) * 1e-3
            h1 = sup_support(Ws, lam, N=20001)
            h2 = h2_lower(Ws, lam, P)
            d = h2 - 2 * h1
            best = max(best, d)
            if d > 1e-7:
                print("FLAG", d, lam, [W.tolist() for W in Ws], flush=True)
        print("accepted %d (tries %d) best diff so far %+.2e" % (acc, tries, best),
              flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 40)
