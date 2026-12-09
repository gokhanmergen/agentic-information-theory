# Noisy-preprocessing private information of the two-Pauli channel T_p (float scan).
import numpy as np
from scipy.optimize import minimize_scalar, brentq
I2=np.eye(2); X=np.array([[0,1],[1,0]],complex); Z=np.diag([1,-1]).astype(complex)
Y=np.array([[0,-1j],[1j,0]])
def S(r):
    w=np.linalg.eigvalsh(r); w=w[w>1e-15]; return float(-(w*np.log2(w)).sum())
def chan(p):
    return [np.sqrt(1-p)*I2, np.sqrt(p/2)*X, np.sqrt(p/2)*Z]
def BE(rho,K):
    B=sum(k@rho@k.conj().T for k in K)
    E=np.array([[np.trace(K[i]@rho@K[j].conj().T) for j in range(len(K))] for i in range(len(K))])
    return B,E
def Ic(rho,K):
    B,E=BE(rho,K); return S(B)-S(E)
def priv(ens,K):
    rbar=sum(px*r for px,r in ens)
    return Ic(rbar,K)-sum(px*Ic(r,K) for px,r in ens)
def bloch(v):
    return 0.5*(I2+v[0]*X+v[1]*Y+v[2]*Z)
def np_rate(p,q,axis=2):
    v=np.zeros(3); v[axis]=1-2*q
    return priv([(0.5,bloch(v)),(0.5,bloch(-v))],chan(p))
if __name__=="__main__":
    for p in [0.22,0.23,0.24,0.25,0.26,0.27,0.28,0.29,0.30]:
        best=max((np_rate(p,q),q) for q in np.linspace(0,0.5,501))
        print(p, [round(np_rate(p,q,a),6) for a,q in [(0,best[1]),(1,best[1])]], best)
