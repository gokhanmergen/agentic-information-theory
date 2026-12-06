"""Illustrate Claim 2 of 2026-12-05-codex-scheduled.md (binary-input puncturing modulus):
  new slope  S(kappa) = (F(kappa) - E)/(r - kappa),  F(kappa) = 2 b h^{-1}(1 - kappa),
  old slope  S_old    = (B - E)/r,                   B = Chernoff information of the two rows, b = Bhattacharyya distance.
For an asymmetric positive binary-input channel and a grid of (r, E) values (E ranges over [0, F(r)): every
feasible reliability value obeys E(r) <= F(r) = 2 b h^{-1}(1-r) by the pair test at the Hamming-bound distance), report the best kappa and the improvement ratio min S / S_old."""
import numpy as np
from scipy.optimize import brentq, minimize_scalar
W = np.array([[0.90, 0.07, 0.03], [0.15, 0.25, 0.60]])           # rows W(.|0), W(.|1)
c = lambda s: -np.log2(np.sum(W[0]**(1-s)*W[1]**s))
b = c(0.5); B = -minimize_scalar(lambda s: -c(s), bounds=(0, 1), method='bounded').fun
h = lambda t: -t*np.log2(t) - (1-t)*np.log2(1-t)
hinv = lambda v: 0.5 if v >= 1 else (0.0 if v <= 0 else brentq(lambda t: h(t) - v, 1e-15, 0.5))
F = lambda k: 2*b*hinv(1 - k)
# capacity (Blahut-Arimoto) for the rate range
p = np.array([.5, .5])
for _ in range(5000):
    q = p @ W; Dd = np.sum(W*np.log2(W/q), 1); p = p*2**Dd; p /= p.sum()
Cap = float(p @ np.sum(W*np.log2(W/(p @ W)), 1))
print(f"b = {b:.6f}, Chernoff B = {B:.6f}, C = {Cap:.6f} bits")
print(f"{'r':>6} {'E':>7} {'best kappa':>11} {'S_new/S_old':>12}")
for r in [0.1*Cap, 0.3*Cap, 0.6*Cap]:
    for E in [0.0, 0.5*F(r), 0.9*F(r), 0.99*F(r)]:
        ks = np.linspace(0, r*0.999, 4000)
        S = np.array([(F(k) - E)/(r - k) for k in ks]); i = int(np.argmin(S))
        print(f"{r:6.3f} {E:7.4f} {ks[i]:11.5f} {S[i]/((B - E)/r):12.5f}")
