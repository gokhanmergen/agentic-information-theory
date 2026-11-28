"""Driver: k=2 random qubit channels, mixed with (a) completely depolarizing, (b) reset-to-|0> channel.
Usage: python shadow_vs_ad_run.py SEED NTRIALS"""
import sys
import numpy as np
from shadow_vs_ad import *

E00 = np.array([[1, 0], [0, 0]], dtype=complex)
E01 = np.array([[0, 1], [0, 0]], dtype=complex)


def mix_reset(kraus, s):
    return [np.sqrt(1 - s) * K for K in kraus] + [np.sqrt(s) * E00, np.sqrt(s) * E01]


seed = int(sys.argv[1]); ntr = int(sys.argv[2])
rng = np.random.default_rng(seed)
for trial in range(ntr):
    N0 = random_channel(rng, 2)
    for name, mixer in (("depol", mix), ("reset", mix_reset)):
        s_sh = bisect(lambda s: shadow_norm(mixer(N0, s))[0] <= 1 + TOL)
        s_ad = bisect(lambda s: is_antidegradable(mixer(N0, s))[0])
        print("seed=%d trial=%d target=%s  s_shadow=%.5f  s_AD=%.5f  gap=%.5f"
              % (seed, trial, name, s_sh, s_ad, s_ad - s_sh), flush=True)
