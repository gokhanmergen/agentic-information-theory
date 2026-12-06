"""Independent check of the one-shot private-information threshold of the qubit depolarizing channel
N(rho) = (1-p) rho + p/3 (X rho X + Y rho Y + Z rho Z)   (p = total Pauli error probability).
P1(N) = max over ensembles {q_x, rho_x} of chi_B - chi_E.  We search ensembles of m<=4 (possibly mixed)
qubit states by multistart L-BFGS and compare with the antipodal-pair value."""
import sys, numpy as np
from scipy.optimize import minimize
I2 = np.eye(2); X = np.array([[0,1],[1,0]],complex); Y = np.array([[0,-1j],[1j,0]]); Z = np.diag([1.,-1]).astype(complex)
def kraus(p): return [np.sqrt(1-p)*I2, np.sqrt(p/3)*X, np.sqrt(p/3)*Y, np.sqrt(p/3)*Z]
def S(r):
    w = np.linalg.eigvalsh(r); w = w[w > 1e-14]; return float(-(w*np.log2(w)).sum())
def rho_of(v):
    return 0.5*(I2 + v[0]*X + v[1]*Y + v[2]*Z)
def chans(p):
    K = kraus(p)
    B = lambda r: sum(k@r@k.conj().T for k in K)
    E = lambda r: np.array([[np.trace(K[i]@r@K[j].conj().T) for j in range(4)] for i in range(4)])
    return B, E
def priv(params, m, B, E):
    w = np.exp(params[:m] - params[:m].max()); w /= w.sum()
    vs = params[m:].reshape(m, 3)
    n = np.maximum(np.linalg.norm(vs, axis=1), 1e-12)
    vs = vs * (np.tanh(n) / n)[:, None]          # Bloch vectors in the open unit ball
    rs = [rho_of(v) for v in vs]
    avg = sum(wi*r for wi, r in zip(w, rs))
    chiB = S(B(avg)) - sum(wi*S(B(r)) for wi, r in zip(w, rs))
    chiE = S(E(avg)) - sum(wi*S(E(r)) for wi, r in zip(w, rs))
    return chiB - chiE
def antipodal(p):
    B, E = chans(p); r1, r2 = rho_of([0,0,1]), rho_of([0,0,-1]); avg = 0.5*(r1+r2)
    return (S(B(avg)) - 0.5*S(B(r1)) - 0.5*S(B(r2))) - (S(E(avg)) - 0.5*S(E(r1)) - 0.5*S(E(r2)))
def mixed_pair(p, t):
    """equiprobable antipodal pair with Bloch radius t"""
    B, E = chans(p); r1, r2 = rho_of([0,0,t]), rho_of([0,0,-t]); avg = 0.5*(r1+r2)
    return (S(B(avg)) - 0.5*S(B(r1)) - 0.5*S(B(r2))) - (S(E(avg)) - 0.5*S(E(r1)) - 0.5*S(E(r2)))
def best_pair(p):
    from scipy.optimize import minimize_scalar
    r = minimize_scalar(lambda t: -mixed_pair(p, t), bounds=(1e-6, 1), method="bounded", options={"xatol": 1e-12}); return -r.fun, r.x
if __name__ == "__main__":
    lo, hi = 0.20, 0.215
    for _ in range(40):
        mid = (lo+hi)/2
        if best_pair(mid)[0] > 0: lo = mid
        else: hi = mid
    print(f"mixed antipodal pair: P1>0 threshold p* = {lo:.8f}; at p=0.211 best radius = {best_pair(0.211)[1]:.4f}, value {best_pair(0.211)[0]:.3e}")
    rng = np.random.default_rng(1)
    for p in [0.20, 0.2110, 0.21167, 0.21169, 0.2120, 0.2150]:
        B, E = chans(p); best = -1
        for m in (2, 3, 4):
            for s in range(40):
                x0 = np.r_[rng.normal(size=m), rng.normal(scale=2, size=3*m)]
                r = minimize(lambda z: -priv(z, m, B, E), x0, method="L-BFGS-B")
                best = max(best, -r.fun)
        print(f"p={p:.5f}  antipodal pair={antipodal(p):+.3e}  best searched (m<=4, mixed allowed)={best:+.3e}", flush=True)
