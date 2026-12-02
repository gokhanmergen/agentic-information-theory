"""Exact certification of E_ns^{(3)}(P) for an explicit rational P.

Reads a JSON written by ens_opt.py (m, support, weights), rounds the weights to integers
w_x = round(D * weight_x) (D given on the command line; zero weights dropped), so
P = w / sum(w) is an explicit rational distribution.  Then computes
  p_ns(P) = sum_{x,y,z} w_x w_y w_z T(x,y,z) / W^3        (exact Python integers)
and encloses E_ns(P) = -(1/m) log2 p_ns with python-flint arb balls (200 bits), printing a
lower endpoint rounded DOWN to 10 decimals.

usage: python certify_ens.py run.json D [out_rational.txt]
"""
import json, sys
from fractions import Fraction
import numpy as np
import flint

flint.ctx.prec = 200


def nonsep_matrix(W, i_idx):
    """W: (s,m) int array of words. Return bool array T[i,j,k] for i in i_idx."""
    X = W[i_idx][:, None, None, :]
    Y = W[None, :, None, :]
    Z = W[None, None, :, :]
    rainbow = (X != Y) & (Y != Z) & (X != Z)
    return ~rainbow.any(-1)


def exact_pns(words, w):
    s = len(w)
    w = np.array(w, dtype=np.int64)
    total = 0
    for i0 in range(0, s, 8):
        idx = np.arange(i0, min(s, i0 + 8))
        T = nonsep_matrix(words, idx)  # (b,s,s)
        M2 = (T.astype(np.int64) * w[None, None, :]).sum(-1)  # (b,s), sum_z T w_z  (fits int64)
        for a, i in enumerate(idx):
            total += int(w[i]) * sum(int(w[j]) * int(M2[a, j]) for j in range(s))
    return Fraction(total, int(w.sum()) ** 3)


def main():
    d = json.load(open(sys.argv[1])); D = int(sys.argv[2])
    m = d["m"]
    wts = [round(D * x) for x in d["weights"]]
    sup = [i for i, x in zip(d["support"], wts) if x > 0]
    wts = [x for x in wts if x > 0]
    words = np.array([np.unravel_index(i, (3,) * m) for i in sup])
    p = exact_pns(words, wts)
    E = -flint.arb(p.numerator).log() / flint.arb(p.denominator).log() * 0 if False else \
        -(flint.arb(p.numerator) / flint.arb(p.denominator)).log() / (flint.arb(2).log() * m)
    lo = float(E.lower())
    lo10 = np.floor(lo * 1e10) / 1e10
    print(f"m={m} support={len(sup)} W={sum(wts)}")
    print(f"p_ns = {p.numerator}/{p.denominator}")
    print(f"E_ns in {E.str(20, radius=True)}")
    print(f"certified E_ns >= {lo10:.10f}")
    if len(sys.argv) > 3:
        with open(sys.argv[3], "w") as f:
            f.write(f"# m={m}; P(word) = weight/{sum(wts)}; word digits = coordinates 1..m\n")
            for i, x in zip(sup, wts):
                f.write("".join(map(str, np.unravel_index(i, (3,) * m))) + f" {x}\n")


if __name__ == "__main__":
    main()
