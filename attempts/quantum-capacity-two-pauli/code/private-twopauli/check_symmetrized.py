# Independent float check: build the swap-symmetric flagged input Phi on R (x) A (x) P' (x) S'
# (P' = P (x) flag, S' = S (x) flag), verify Phi lies in Sym(P'(x)S'), and compute the coherent
# information of T_p (x) A_{2d} directly (Bob: B,P'; Eve: E,S'), compare with G(psi)/2.
import numpy as np, json, sys
from qss_opt import iso
W = json.load(open(sys.argv[1])); d = W['d']
psi = (np.array(W['re']) + 1j*np.array(W['im'])).reshape(2, d, d, 2); psi /= np.linalg.norm(psi)
t = W['t'][0]/W['t'][1]; a = 2*t/(2+t*t); p = 2*a*a
D = 2*d
Phi = np.zeros((2, D, D, 2), complex)            # r, p', s', a ; p' = (flag, p)
Phi[:, :d, d:, :] = psi                            # flag_P=0, flag_S=1
Phi[:, d:, :d, :] = psi.transpose(0, 2, 1, 3)      # swapped branch
Phi /= np.sqrt(2)
print('swap-symmetric:', np.allclose(Phi, Phi.transpose(0, 2, 1, 3)))
V = iso(p).reshape(2, 3, 2)
w = np.einsum('beA,rpsA->rpsbe', V, Phi)
def S(M):
    n = int(np.sqrt(M.size)); l = np.linalg.eigvalsh(M.reshape(n, n)); l = l[l > 1e-18]; return -(l*np.log2(l)).sum()
SBP = S(np.einsum('rpsbe,rPsBe->pbPB', w, w.conj()))
SES = S(np.einsum('rpsbe,rpSbE->seSE', w, w.conj()))
SRBP = S(np.einsum('rpsbe,RPsBe->rpbRPB', w, w.conj()))
print('p =', p)
print('I_c(T_p x A_%d) = S(BP\')-S(RBP\') = %.9e ;  S(BP\')-S(ES\') = %.9e' % (D, SBP - SRBP, SBP - SES))
