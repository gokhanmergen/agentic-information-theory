"""Certificate for D_p (x) A_{1/2}^{(x) k}: load a float-optimal input saved by
three_factor.py (npy) and certify I_c > 0 in ball arithmetic.
Usage: python certify_k.py k p_numer/p_denom rho.npy"""
import sys
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from certify_pair import certify
k, p, path = int(sys.argv[1]), F(sys.argv[2]), sys.argv[3]
Ic = certify(p, np.load(path), k)
print(f"k={k} p={p}: certified I_c(D_p x A_1/2^{k}) in {Ic.str(10)} bits; positive: {Ic > 0}")
