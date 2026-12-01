"""Single-letter Ahlswede-Han sum-rate  min I(XY;UV) + 2H(Z|UV)  over stochastic
P(U|X), P(V|Y) with |U| = |V| = 3, multistart L-BFGS (numerical; no global guarantee).
Used to test the Sefidgaran-Gohari-Aref conjecture (AH_1 >= min(SW, KM)) at chosen sources."""
import numpy as np
from scipy.optimize import minimize
from km_bounds import basic

def ah_val(params, T, K=3):
    A = params[:2 * K].reshape(2, K); B = params[2 * K:].reshape(2, K)
    Pu = np.exp(A - A.max(1, keepdims=True)); Pu /= Pu.sum(1, keepdims=True)
    Pv = np.exp(B - B.max(1, keepdims=True)); Pv /= Pv.sum(1, keepdims=True)
    J = np.einsum("xy,xu,yv->xyuv", T, Pu, Pv)
    Puv = J.sum((0, 1))
    Pzuv = np.stack([J[0, 0] + J[1, 1], J[0, 1] + J[1, 0]])
    def Hn(p):
        p = p[p > 1e-300]; return -(p * np.log2(p)).sum()
    Hxy = Hn(T.ravel()); Huv = Hn(Puv.ravel()); Hxyuv = Hn(J.ravel())
    I = Hxy + Huv - Hxyuv
    return I + 2 * (Hn(Pzuv.ravel()) - Huv)

def ah1(T, starts=60, seed=0):
    rng = np.random.default_rng(seed); best = np.inf
    for _ in range(starts):
        x0 = rng.normal(scale=rng.choice([0.5, 3, 10]), size=12)
        r = minimize(ah_val, x0, args=(T,), method="L-BFGS-B")
        best = min(best, r.fun)
    return best

if __name__ == "__main__":
    for w in [(1, 95, 60, 44), (1, 94, 60, 45), (5, 77, 76, 42)]:
        T = np.array(w, float).reshape(2, 2) / sum(w); b = basic(T)
        print(w, "AH1 %.6f  min(SW,KM) %.6f" % (ah1(T), min(b["SW"], b["KM"])))
