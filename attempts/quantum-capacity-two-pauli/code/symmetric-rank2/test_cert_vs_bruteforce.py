"""Check cert.py's exact/interval pipeline against explicit 2^n-dimensional density matrices (n = 2..6).
Run with a python that has python-flint:  python test_cert_vs_bruteforce.py"""
import numpy as np, json, os, tempfile
from math import comb
from test_bruteforce import dicke_vec, apply_channel_all, S
import cert

rng = np.random.default_rng(7)
for n, (a, b) in [(2, (1, 7)), (3, (2293, 10000)), (4, (1, 4)), (5, (3, 10)), (6, (23803, 100000))]:
    psi = rng.normal(size=(2, n + 1)) + 1j * rng.normal(size=(2, n + 1)); psi /= np.linalg.norm(psi)
    f = os.path.join(tempfile.mkdtemp(), 's.npy'); np.save(f, psi)
    cf = f.replace('.npy', '.json'); cert.make(f, n, a, b, cf)
    lo, hi = cert.check(cf)
    # brute force on the exact certified state (u dyadic), p = a/b
    C = json.load(open(cf)); E = C['E']
    u = np.array([[int(x) for x in r] for r in C['UR']], float) + 1j * np.array([[int(x) for x in r] for r in C['UI']], float)
    ps = u * np.sqrt([comb(n, s) for s in range(n + 1)])[None, :]; ps /= np.linalg.norm(ps)
    D = np.array([dicke_vec(n, s) for s in range(n + 1)]).T
    Psi = np.kron([1, 0], D @ ps[0]) + np.kron([0, 1], D @ ps[1])
    rhoRB = apply_channel_all(np.outer(Psi, Psi.conj()), n, a / b)
    rhoB = rhoRB[:2 ** n, :2 ** n] + rhoRB[2 ** n:, 2 ** n:]
    bf = S(rhoB) - S(rhoRB)
    ok = float(lo.str(20, radius=False)) - 1e-12 <= bf <= float(hi.str(20, radius=False)) + 1e-12
    print(f'n={n} p={a}/{b}: brute force {bf:.15f}  cert [{lo.str(16, radius=False)}, {hi.str(16, radius=False)}]  {"OK" if ok else "MISMATCH"}')
