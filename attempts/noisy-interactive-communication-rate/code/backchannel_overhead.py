"""Heuristic overhead accounting (see 2026-12-06-claude-opus-5-5-backchannel-hashing.md).
Plain Haeupler block scheme:   o(b) = r/b + eps*b                      -> 2 sqrt(r eps)
Back-channel hashing (Lean):   hashes ride on signalling at listener-erasure rate eta with
   (1/2) h(eta) * b >= r, forward loss ~ eta per round:  o(b) = eta(b) + eps*b.
Prints optimised overheads and their ratios to sqrt(eps), sqrt(eps/log(1/eps)) and h(eps)."""
import numpy as np
from scipy.optimize import brentq, minimize_scalar
h = lambda p: -p*np.log2(p) - (1-p)*np.log2(1-p)
r = 8.0  # hash bits per block (constant)
def eta_of_b(b):
    return brentq(lambda e: 0.5*h(e)*b - r, 1e-300, 0.5) if 0.5*b > r else 0.5
for eps in [1e-2, 1e-3, 1e-4, 1e-5, 1e-6, 1e-8]:
    plain = minimize_scalar(lambda lb: r/np.exp(lb) + eps*np.exp(lb), bounds=(0, 40), method="bounded").fun
    bc = minimize_scalar(lambda lb: eta_of_b(np.exp(lb)) + eps*np.exp(lb), bounds=(np.log(2*r+1), 40), method="bounded").fun
    print(f"eps={eps:.0e}  plain={plain:.3e}  backchannel={bc:.3e}  bc/sqrt(eps)={bc/np.sqrt(eps):.3f}"
          f"  bc/sqrt(eps/log2(1/eps))={bc/np.sqrt(eps/np.log2(1/eps)):.3f}  bc/h(eps)={bc/h(eps):.1f}")
