"""Checks of bosonic.py:
 (1) gradient vs finite differences; (2) trace preservation; (3) the bosonic limit claim: for a fixed code with
 Fock support <= M embedded at the bottom of the Dicke ladder (psi_n[j] = code[j], j = number of |1>s),
 I_c(code, N^{(x)n}) computed exactly-in-float by the Schur-Weyl evaluator converges to I_c(code, Phi) as n grows.
 For two-Pauli the Y pole is moved to the Z pole by the Clifford Y->Z, i.e. Pauli weights (1-p, p/2, p/2, 0).
usage: python test_limit.py
"""
import sys, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '../../../quantum-capacity-depolarizing/code/symmetric-rank2-cert'))
import bosonic as bo
import paulicoh as pc

rng = np.random.default_rng(1)
M = 8
code = rng.normal(size=(2, M + 1)) + 1j * rng.normal(size=(2, M + 1))
code /= np.linalg.norm(code)

# (1) gradient
ch = bo.Channel(*bo.two_pauli_Ypole(0.24), M, M + 50)
I0, g = bo.coh_info(ch, code, grad=True)
dz = (rng.normal(size=code.shape) + 1j * rng.normal(size=code.shape)) * 1e-6
I1 = bo.coh_info(ch, code + dz)
print('grad check: fd', I1 - I0, ' lin', 2 * np.real(np.vdot(g, dz)))
print('trace loss', ch.trace_loss(code))

# (3) limits
for name, wfun, chpar in [('two-Pauli Y-pole p=0.24', lambda p: (1 - p, p / 2, p / 2, 0.0), bo.two_pauli_Ypole),
                          ('depolarizing p=0.19', pc.depol_weights, bo.depol_limit)]:
    p = 0.24 if 'Pauli' in name else 0.19
    ch = bo.Channel(*chpar(p), M, M + 60)
    lim = bo.coh_info(ch, code)
    print(name, ' bosonic limit I_c =', lim)
    for n in [10, 20, 40, 60, 80]:
        psi = np.zeros((2, n + 1), complex); psi[:, :M + 1] = code
        print(f'   n={n:3d}  I_c = {pc.coh_info_stream(n, wfun(p), psi):.10f}', flush=True)
