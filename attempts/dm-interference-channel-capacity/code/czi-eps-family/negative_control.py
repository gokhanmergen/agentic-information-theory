"""Negative control for certify_hk1_binary_czi.py: on the p-interval of width 2^-j centred at the
float maximiser p*, the certified box bound must stay >= the float maximum of g + Cf for every j
(otherwise the certificate could 'prove' a false target).  Prints UB for j = 6..16.
Usage: python negative_control.py AL BE GA DE LAM
"""
import sys
from mpmath import iv
args = sys.argv[1:6]
sys.argv = ["x"] + args + ["1"]
import certify_hk1_binary_czi as C
v, p = C.float_max()
print(f"float max of g + Cf = {v:.7f} at p* = {p:.4f}")
ok = True
for j in range(6, 17):
    w = 2.0 ** -j
    P = iv.mpf([p - w / 2, p + w / 2])
    ub, n = C.box_bound(P, max(iv.mpf("1e-5"), 2 * (P.b - P.a)))
    ok &= float(ub.b) >= v - 1e-9
    print(f"  width 2^-{j}: UB = {float(ub.b):.7f}  (UB - float max = {float(ub.b) - v:+.2e})", flush=True)
print("negative control passed (UB never below the float maximum):", ok)
