"""Doubly symmetric binary source P(x,y) = (1-p)/2 [x=y], p/2 [x!=y].
Compare the Slepian-Wolf sphere-packing bound E_sp^SW(R1,R2) (min of three terms) with the
channel-transfer bound E_SW(R1,R2) <= E_BSC(1-R1) <= SL_p(1-R1), where SL_p is the
Shannon-Gallager-Berlekamp straight line from (0, E(0)) tangent to the BSC sphere-packing curve,
E(0) = -(1/2) log2 (2 sqrt(p(1-p))) (exact zero-rate reliability of the BSC).  All logs base 2."""
import numpy as np
from scipy.optimize import brentq, minimize_scalar

h = lambda q: 0.0 if q <= 0 or q >= 1 else -q*np.log2(q) - (1-q)*np.log2(1-q)
D = lambda a, b: (a*np.log2(a/b) if a > 0 else 0) + ((1-a)*np.log2((1-a)/(1-b)) if a < 1 else 0)

def esp_bsc(R, p):            # BSC sphere packing: D(d||p), h(d) = 1 - R, d in [p, 1/2]
    if R >= 1 - h(p): return 0.0
    d = brentq(lambda d: h(d) - (1 - R), p, 0.5)
    return D(d, p)

def straight_line(R, p):
    E0 = -0.5*np.log2(2*np.sqrt(p*(1-p)))
    if R <= 0: return E0
    # best line from (0,E0) to (Rt, Esp(Rt)) evaluated at R, Rt >= R
    res = minimize_scalar(lambda Rt: E0 + (esp_bsc(Rt, p) - E0) * R / Rt, bounds=(R, 1 - h(p)), method="bounded")
    return min(res.fun, esp_bsc(R, p))

def esp_sw_term_cond(R, p):   # min_{Q: H_Q(X|Y) >= R} D(Q||P) for the DSBS (by symmetry = BSC sphere packing,
    return esp_bsc(1 - R, p)  # verified numerically below over general binary Q)

def esp_sw_general(R1, R2, p, grid=81):
    """Brute-force check over joint binary Q of the three-term SW sphere-packing bound."""
    P = np.array([[(1-p)/2, p/2], [p/2, (1-p)/2]])
    best = [np.inf]*3
    g = np.linspace(1e-4, 1-1e-4, grid)
    for a in g:
        for b in g:
            for c in g:
                q = np.array([a*b, a*(1-b), (1-a)*c, (1-a)*(1-c)]).reshape(2, 2)
                d = float(np.sum(q*np.log2(q/P)))
                Hxy = -float(np.sum(q*np.log2(q)))
                qy = q.sum(0); qx = q.sum(1)
                Hx_y = Hxy + float(np.sum(qy*np.log2(qy))); Hy_x = Hxy + float(np.sum(qx*np.log2(qx)))
                if Hx_y >= R1: best[0] = min(best[0], d)
                if Hy_x >= R2: best[1] = min(best[1], d)
                if Hxy >= R1 + R2: best[2] = min(best[2], d)
    return min(best), best

def esp_sw(R1, R2, p):
    """Exact three-term SW sphere-packing for the DSBS: each term's minimiser is an exponential tilt
    of P, which keeps the symmetric form ((1-q)/2, q/2); the terms are E_sp^BSC at channel rates
    1-R1, 1-R2 and 2-R1-R2, and the last one is the smallest."""
    return min(esp_bsc(1 - R1, p), esp_bsc(1 - R2, p), esp_bsc(2 - R1 - R2, p))

if __name__ == "__main__":
    R2 = 0.995
    print(f"R2 = {R2} (strictly below log2|Y| = 1)")
    for p in (0.05, 0.1, 0.2):
        E0 = -0.5*np.log2(2*np.sqrt(p*(1-p)))
        print(f"p={p}: E_BSC(0)={E0:.4f}")
        for R1 in (0.85, 0.9, 0.95, 0.99):
            sp = esp_sw(R1, R2, p); sl = straight_line(1 - R1, p)
            print(f"   R1={R1:.2f}: E_sp^SW = {sp:.4f}   new bound SL(1-R1) = {sl:.4f}   improvement {sp - sl:+.4f}")
    for (R1, p) in ((0.95, 0.05), (0.9, 0.1)):
        v, terms = esp_sw_general(R1, R2, p, grid=61)
        print(f"grid check p={p} R1={R1}: three-term grid min {v:.4f} (terms {[round(t,4) for t in terms]}) vs formula {esp_sw(R1,R2,p):.4f}")
