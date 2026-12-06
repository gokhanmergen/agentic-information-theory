"""Check of Claim 1 of 2026-12-05-codex-scheduled.md: for A >= sqrt(15) and every w in [1/4, 1], the information density
i_w(x) = D(N(x,1) || phi * P_w) of the three-point law P_w = w delta_0 + (1-w)(delta_{-A} + delta_A)/2 has
i_w''(0) > 1/100 (nats).  Since i_w''(0) = -E[(ln p)''(Z)], Z ~ N(0,1), with p = phi * P_w, we integrate
(ln p)'' = p''/p - (p'/p)^2 against phi on a fine grid (closed-form Gaussian-mixture derivatives).
Also compares with K(A) from 2026-11-30-claude-opus-5-5-transition-table.md (K >= 4 already from A ~ 2.786)."""
import numpy as np
z = np.linspace(-12, 12, 48001); dz = z[1] - z[0]; phi = np.exp(-z**2/2)/np.sqrt(2*np.pi)
def i2(w, A):
    ms = np.array([0.0, -A, A]); ws = np.array([w, (1-w)/2, (1-w)/2])
    g = np.exp(-(z[None, :] - ms[:, None])**2/2)/np.sqrt(2*np.pi)
    p = ws @ g; p1 = ws @ (-(z[None, :] - ms[:, None])*g); p2 = ws @ (((z[None, :] - ms[:, None])**2 - 1)*g)
    return -np.sum(phi*(p2/p - (p1/p)**2))*dz
As = np.concatenate([np.linspace(np.sqrt(15), 10, 120), np.linspace(10, 60, 101)])
ws = np.linspace(0.25, 1.0, 301)
vals = np.array([[i2(w, A) for w in ws] for A in As])
i, j = np.unravel_index(vals.argmin(), vals.shape)
print(f"min over A in [sqrt15, 60] x w in [1/4, 1] of i_w''(0) = {vals.min():.6f} at A = {As[i]:.4f}, w = {ws[j]:.4f}  (claim: > 0.01)")
print("sanity: w = 1 (point mass at 0): i(x) = x^2/2 so i''(0) must be 1:", round(i2(1.0, 5.0), 10))
print("below the range, A = 3.0:", min(i2(w, 3.0) for w in ws), " A = 2.5:", min(i2(w, 2.5) for w in ws))
