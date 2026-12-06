"""Monte Carlo check of Claim 3 of 2026-12-06-codex-scheduled.md (discrete EPI):
 A_d(lam) = E[V log V],  V = (1/lam) * sum_{points z of Poisson(lam dz) on R^d} phi_d(z).
 Predicted: A ~ (4 pi)^{-d/2}/(2 lam) as lam -> inf;  A ~ -log lam - (d/2) log(2 pi e) as lam -> 0;
 ambiguity entropy A + log lam + (d/2) log(2 pi e) > 0 for all lam > 0.
Points simulated in the ball of radius 7 (phi_d < e^{-24} outside); 200k samples per lam, seed 1."""
import numpy as np
from math import gamma, pi, log, e
rng = np.random.default_rng(1)
Rmax = 7.0
def sample_V(d, lam, S):
    vol = pi**(d/2)/gamma(d/2+1)*Rmax**d
    counts = rng.poisson(lam*vol, S); tot = counts.sum()
    # uniform points in the ball
    g = rng.normal(size=(tot, d)); g /= np.linalg.norm(g, axis=1, keepdims=True)
    r = Rmax*rng.random(tot)**(1/d); z = g*r[:, None]
    phi = np.exp(-0.5*np.sum(z*z, 1))/(2*pi)**(d/2)
    idx = np.repeat(np.arange(S), counts)
    return np.bincount(idx, weights=phi, minlength=S)/lam
print(f"{'d':>2} {'lam':>8} {'A_MC':>12} {'+-':>9} {'large-lam':>11} {'small-lam':>11} {'ambiguity':>10}")
for d in (1, 2):
    for lam in [0.01, 0.1, 1, 10, 100]:
        S = 200000 if lam <= 10 else 40000
        V = sample_V(d, lam, S); f = np.where(V > 0, V*np.log(np.where(V > 0, V, 1)), 0)
        A, se = f.mean(), f.std()/np.sqrt(S)
        big = (4*pi)**(-d/2)/(2*lam); small = -log(lam) - d/2*log(2*pi*e)
        print(f"{d:2d} {lam:8.3g} {A:12.5f} {se:9.1e} {big:11.5f} {small:11.5f} {A - small:10.5f}", flush=True)
