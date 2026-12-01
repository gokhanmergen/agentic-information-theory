"""I_c at p = 0.1945 of zero-padding embeddings of state A (n = 45) into Sym^n, n = 46..51 (numerical evidence).
Offset d: psi_n[s + d] = A[s]; 't<d>': psi_n[s + d] = A[s] sqrt(C(45,s) C(n-45,d) / C(n,s+d)) (Sym^n projection of
A (x) |D^{n-45}_d> (Dicke state with d ones), up to normalization).  Output: logs/embedding_offsets_p0.1945.log"""
import numpy as np
from math import comb
from paulicoh import build_L, coh_info
A = np.load('states/kg_A_n45.npy')
p = 0.1945
print(45, coh_info(build_L(45, p), A / np.linalg.norm(A)))
for n in [46, 47, 48, 49, 50, 51]:
    Ls = build_L(n, p); res = []
    for off in range(n - 45 + 1):
        w = np.zeros((2, n + 1), complex); w[:, off:off + 46] = A; w /= np.linalg.norm(w)
        res.append((off, coh_info(Ls, w)))
        u = np.zeros((2, n + 1), complex)
        for s in range(46): u[:, s + off] = A[:, s] * np.sqrt(comb(45, s) * comb(n - 45, off) / comb(n, s + off))
        u /= np.linalg.norm(u); res.append(('t%d' % off, coh_info(Ls, u)))
    print(n, ' '.join(f'{o}:{v:+.2e}' for o, v in res), flush=True)
