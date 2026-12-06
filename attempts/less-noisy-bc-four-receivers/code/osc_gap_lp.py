"""Quantitative form of Claim 1 (codex-attack): h_C(lam) - h_S(lam) <= min over c>=0, channels D of
osc(lam1 J1 - lam2 J2 - c J_D)  [top]  and  osc(lam4 J4 - lam3 J3 - c J_D)  [bottom].
For symmetric binary f, symmetric D suffices up to mirror averaging (osc is convex, mirror-invariant), so
c J_D ranges over the cone of BSC profiles.  LP:  min u + l  s.t.  -l <= f - Dict w <= u,  w >= 0
(all functions vanish at p=0,1 so osc = sup(resid)^+ + (-inf resid)^+).  Grid on p; values are grid LP optima
(lower-semicontinuity caveat: a grid optimum may slightly underestimate the continuum osc).
Chain: Y1=BEC(e1) >= Y2=BSC(p2) >= Y3=BSC(p3) >= Y4=BSC(p4)  (less noisy needs e1 <= 4 p2 (1-p2)).
Reference scale: superposition support h_S(lam) >= max_j lam_j C_j (single-user)."""
import numpy as np, itertools
from scipy.optimize import linprog
h = lambda x: np.where((x <= 0) | (x >= 1), 0.0, -x*np.log2(np.clip(x, 1e-300, 1)) - (1-x)*np.log2(np.clip(1-x, 1e-300, 1)))
P = np.linspace(0, 1, 401)
g = lambda d: h(P*(1-d) + (1-P)*d) - h(np.array(d))
ds = np.concatenate([[0], np.geomspace(1e-4, 0.5, 120)])
Dict = np.stack([g(d) for d in ds], axis=1)
def minosc(f):
    n, k = Dict.shape
    # vars: w (k), u, l
    c = np.r_[np.zeros(k), 1, 1]
    A = np.block([[-Dict, -np.ones((n, 1)), np.zeros((n, 1))],     # f - Dw <= u  -> -Dw - u <= -f
                  [Dict, np.zeros((n, 1)), -np.ones((n, 1))]])     # -(f - Dw) <= l -> Dw - l <= f
    b = np.r_[-f, f]
    r = linprog(c, A_ub=A, b_ub=b, bounds=[(0, None)]*(k+2), method="highs")
    return r.fun
e1, p2, p3, p4 = 0.3, 0.1, 0.12, 0.15
assert e1 <= 4*p2*(1-p2) and p2 <= p3 <= p4
J = [(1-e1)*h(P), g(p2), g(p3), g(p4)]
C = [1-e1, 1-h(p2), 1-h(p3), 1-h(p4)]
print(f"chain BEC({e1}) > BSC({p2}) > BSC({p3}) > BSC({p4});  single-user capacities {np.round(C,4)}")
for lam in [(1,1,1,1), (1,2,2,2), (2,1,1,1), (1,1,2,2), (1,1,1,2), (1,3,1,1), (1,1,3,1)]:
    top = minosc(lam[0]*J[0] - lam[1]*J[1]); bot = minosc(lam[3]*J[3] - lam[2]*J[2])
    print(f"lambda={lam}: top osc bound {top:.5f}, bottom osc bound {bot:.5f};  gap <= {min(top,bot):.5f}"
          f"  (vs scale max lam_j C_j = {max(l*c for l, c in zip(lam, C)):.4f})")
