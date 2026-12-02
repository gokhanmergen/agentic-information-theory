"""DeltaJ_n(r) = -4 f''(r) (nats; f(r) = I_c(rho_r)) along the mixing line of a stored rank-two code
rho_r = (1+r)/2 |psi_0><psi_0| + (1-r)/2 |psi_1><psi_1| (psi_0, psi_1 = the two rows after Gram-Schmidt;
the stored rho_0 = sum_i |psi_i><psi_i| is not of this balanced form in general, so we use its eigenvectors).
usage: python curv_of_code.py state.npy {rot2p|depol} p r1 r2 ..."""
import sys, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '../../../quantum-capacity-depolarizing/code/symmetric-rank2-cert'))
import paulicoh as pc
v = np.load(sys.argv[1]); n = v.shape[1] - 1; p = float(sys.argv[3])
w = (1 - p, p / 2, p / 2, 0.0) if sys.argv[2] == 'rot2p' else pc.depol_weights(p)
# eigen-decomposition of rho = V^T V^*: eigenvectors of the 2x2 Gram matrix
G = v.conj() @ v.T
lam, U = np.linalg.eigh(G)
q = (U.T @ v) / np.sqrt(lam)[:, None]          # orthonormal eigenvectors (rows)
print(f'n={n} p={p} rho eigenvalues {lam/lam.sum()}')
def f(r):
    return pc.coh_info_stream(n, w, np.stack([np.sqrt((1 + r) / 2) * q[1], np.sqrt((1 - r) / 2) * q[0]])) * np.log(2)
r_rho = (lam[1] - lam[0]) / lam.sum()
print(f'  stored state sits at r = {r_rho:.6f}; I_c there = {f(r_rho)/np.log(2):+.6e} bits')
h = 1e-3
for r in map(float, sys.argv[4:]):
    vals = [f(r + k * h) for k in (-2, -1, 0, 1, 2)]
    d2 = (-vals[0] + 16 * vals[1] - 30 * vals[2] + 16 * vals[3] - vals[4]) / (12 * h * h)
    print(f'  r={r:+.3f}  I_c={vals[2]/np.log(2):+.6e} bits  DeltaJ_n(r)={-4*d2:+.6e}', flush=True)
