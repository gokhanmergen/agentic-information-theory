"""Numerical window for the noisy Cover-El Gamal-Salehi family of 2026-12-03-codex-attack-correlated-mac.md.
(U,V) uniform on {00,01,11}; W_e: on inputs 00,01,11 the sum s in {0,1,2} goes through the ternary symmetric channel
with rows (1-e, e/2, e/2); input 10 gives a uniform ternary output.  H = log2 3, C_e = H - H(1-e,e/2,e/2).
Computes:
  cut     = C_e / H                                  (cooperative cut, upper bound)
  C_prod  = I(X1 X2; Y) for independent fair inputs   (also checks I(X1;Y|X2) = I(X2;Y|X1))
  lower   = 1 / (1 + (H - C_e)/C_prod)               (Claim 2 achievability)
  B_max   = largest B with (C_e - B)/(H - B) >= lower; any valid B_e of Claim 1 must satisfy B_e <= B_max.
Also checks the consistency condition C_prod <= C_e (needed for lower <= cut)."""
import numpy as np
L2 = np.log(2)
def Hb(p): p = np.asarray(p, float); p = p[p > 0]; return -np.sum(p*np.log2(p))
H = np.log2(3)
def W(e, x1, x2):
    if (x1, x2) == (1, 0): return np.ones(3)/3
    s = x1 + x2; r = np.full(3, e/2); r[s] = 1 - e; return r
print(f"{'e':>8} {'C_e':>9} {'C_prod':>9} {'I1|2':>8} {'I2|1':>8} {'lower':>9} {'cut':>9} {'gap':>9} {'B_max':>9}")
for e in [1e-4, 1e-3, 0.01, 0.05, 0.1, 0.2, 1/3, 0.5]:
    Ce = H - Hb([1-e, e/2, e/2])
    PY = sum(W(e, a, b) for a in (0, 1) for b in (0, 1))/4
    Cp = Hb(PY) - np.mean([Hb(W(e, a, b)) for a in (0, 1) for b in (0, 1)])
    def cond(i):   # I(X_i; Y | X_other)
        out = 0
        for o in (0, 1):
            rows = [W(e, a, o) if i == 1 else W(e, o, a) for a in (0, 1)]
            out += 0.5*(Hb(sum(rows)/2) - np.mean([Hb(r) for r in rows]))
        return out
    lower = 1/(1 + (H - Ce)/Cp); cut = Ce/H
    Bmax = (Ce - lower*H)/(1 - lower)     # solve (C_e - B)/(H - B) = lower
    assert Cp <= Ce + 1e-12
    print(f"{e:8.4g} {Ce:9.6f} {Cp:9.6f} {cond(1):8.5f} {cond(2):8.5f} {lower:9.6f} {cut:9.6f} {cut-lower:9.2e} {Bmax:9.2e}")
