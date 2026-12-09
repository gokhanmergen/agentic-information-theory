# Re-optimise at the exact rational p(t) and write a Gaussian-rational witness.
# Usage: python3 make_witness.py src.npy d tnum tden den out.json
import numpy as np, sys, json, qssG_opt as Q
from fractions import Fraction as Fr
src, d, tn, td, den, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
Q.DR = 2
t = Fr(tn, td); a = 2*t/(2+t*t); b = (2-t*t)/(2+t*t); p = 2*a*a
print('p =', float(p))
x = np.load(src)
bval, bx = Q.best(float(p), d, d, trials=0, x0s=[x])
n = 2*d*d*2
psi = bx[:n] + 1j*bx[n:]; psi /= np.linalg.norm(psi)
re = [int(round(v)) for v in psi.real*den]; im = [int(round(v)) for v in psi.imag*den]
q = (np.array(re) + 1j*np.array(im))/den
from qss_opt import iso
print('float G (opt) =', bval, ' float G (rounded) =', Q.G_and_grad(q, d, d, iso(float(p)), dR=2)[0])
json.dump({'t': [tn, td], 'dR': 2, 'd': d, 'den': den, 're': re, 'im': im,
           'index_order': 'r,p,s,a  (R=2, P=S=d, A=2)'}, open(out, 'w'))
