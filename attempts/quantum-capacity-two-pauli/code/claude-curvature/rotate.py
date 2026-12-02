"""Map Sym^n states between the frame of N_p = (1-p, p/2, 0, p/2) [catalog two-Pauli, Z-basis Dicke] and the
Clifford-rotated frame N'_p = (1-p, p/2, p/2, 0): C = exp(-i pi/4 X) per qubit (C Y C^dag = Z, C Z C^dag = -Y,
C X C^dag = X), so N'_p(C rho C^dag) = C N_p(rho) C^dag and I_c(C^{(x)n} rho C^{dag (x)n}, N'^{(x)n}) = I_c(rho, N^{(x)n}).
On Sym^n, C^{(x)n} = exp(-i (pi/2) J_x)."""
import numpy as np
from scipy.linalg import expm
def Jx(n):
    J = np.zeros((n + 1, n + 1))
    for s in range(n):
        J[s + 1, s] = J[s, s + 1] = 0.5 * np.sqrt((s + 1) * (n - s))
    return J
def to_rotated(psi):
    n = psi.shape[1] - 1
    U = expm(-1j * np.pi / 2 * Jx(n))
    return psi @ U.T
def from_rotated(psi):
    n = psi.shape[1] - 1
    U = expm(-1j * np.pi / 2 * Jx(n))
    return psi @ U.conj()
