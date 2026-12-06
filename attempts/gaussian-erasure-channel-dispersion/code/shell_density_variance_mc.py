"""Monte Carlo of the information-density variance for Gaussian-erasure shell codewords (nats).
x uniform on the sphere ||x||^2 = nP (random codeword), H_i ~ Bern(1/2), Z ~ N(0,1), reference output law
N(0, 1+P) on unerased symbols:  i = sum_i H_i [ 0.5 ln(1+P) - y_i^2/(2(1+P)) + (y_i - x_i)^2/2 ],  y = x + Z.
Compares Var(i)/n with V_cat = ln^2(1+P)/16 + P(P+2)/(4(1+P)^2) (the frozen value) and with
V_cat + P^2/(8(1+P)^2) (the corrected value of the 2026-12-02/03 codex attempts; PV 2011 eq. (27)).
The excess arises because the symbol energies x_i^2 vary across a shell codeword while the erasures sample them.
n = 4000, 20000 samples per P, seed 2."""
import numpy as np
rng = np.random.default_rng(2)
n, S = 4000, 20000
for P in [0.5, 1.0, 3.0, 10.0]:
    vals = np.empty(S)
    for s in range(S):
        g = rng.normal(size=n); x = g*np.sqrt(n*P)/np.linalg.norm(g)
        H = rng.random(n) < 0.5; z = rng.normal(size=n); y = x + z
        vals[s] = np.sum(H*(0.5*np.log1p(P) - y**2/(2*(1+P)) + z**2/2))
    v = vals.var()/n; se = v*np.sqrt(2/(S-1))
    vcat = np.log1p(P)**2/16 + P*(P+2)/(4*(1+P)**2); vcor = vcat + P**2/(8*(1+P)**2)
    print(f"P={P:5.1f}: Var(i)/n = {v:.5f} +- {se:.5f};  V_cat = {vcat:.5f};  V_cat + P^2/(8(1+P)^2) = {vcor:.5f};  "
          f"mean(i)/n = {vals.mean()/n:.5f} vs C = {np.log1p(P)/4:.5f}", flush=True)
