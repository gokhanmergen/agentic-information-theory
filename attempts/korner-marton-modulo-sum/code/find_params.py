"""Produce rational parameters (lam, mu, slopes, chords) for certify_two_weight.py from the float
optimizer.  Writes two_weight_params.json.  Any parameters give a valid certificate."""
import json, sys
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from nw_two_weight import two_weight, refine, env, fvals, U

SRC = {"P0": (1, 95, 60, 44), "P1": (22385, 34262, 43328, 25), "G1": (23, 38, 38, 1),
       "G2": (2, 38, 38, 22), "F": (2251, 3931, 3818, 1)}
INNER = {"P0": "1.52200986634", "P1": "1.49841465851"}   # certified in earlier attempts (KW_3, R2)


def rat(x, den=10**4):
    return str(Fr(float(x)).limit_denominator(den))


def chord(T, lam):
    C, s = env(T, lam, return_slope=True)
    f, x0 = fvals(T, lam)
    g = f - s * (U - x0)
    left = np.where(U <= x0)[0]; right = np.where(U >= x0)[0]
    i = left[np.argmax(g[left])]; j = right[np.argmax(g[right])]
    return [rat(U[i], 20000), rat(U[j], 20000)]


if __name__ == "__main__":
    out = {}
    for name, w in SRC.items():
        t = np.array(w, float); t /= t.sum(); T = t.reshape(2, 2)
        v, l, m = two_weight(T); v, l, m = refine(T, l, m)
        l, m = Fr(rat(l, 1000)), Fr(rat(m, 1000))
        _, sX = env(T, float(l), return_slope=True); _, sY = env(T.T, float(m), return_slope=True)
        out[name] = dict(w=list(w), lam=str(l), mu=str(m), sX=rat(sX), sY=rat(sY),
                         chordX=chord(T, 1.0), chordY=chord(T.T, 1.0), inner=INNER.get(name))
        print(name, out[name], "float L=", v)
    json.dump(out, open(__file__.rsplit("/", 1)[0] + "/two_weight_params.json", "w"), indent=1)
