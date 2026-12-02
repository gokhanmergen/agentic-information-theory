"""Cross-check cert_pauli.py (exact + Arb) against dense 2^n x 2^n brute force for the rotated two-Pauli channel
(1-p, p/2, p/2, 0), n = 2..5, random rank-two Sym^n inputs.  usage: python test_cert_pauli.py"""
import sys, os, io, contextlib, itertools
import numpy as np
from math import comb
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cert_pauli as cp
I2 = np.eye(2); X = np.array([[0, 1], [1, 0]]); Y = np.array([[0, -1j], [1j, 0]]); Z = np.diag([1, -1])
def dicke(n, s):
    v = np.zeros(2 ** n)
    for bits in itertools.product([0, 1], repeat=n):
        if sum(bits) == s:
            v[int(''.join(map(str, bits)), 2)] = 1
    return v / np.sqrt(comb(n, s))
def S(M):
    w = np.linalg.eigvalsh(M); w = w[w > 1e-15]; return -np.sum(w * np.log2(w))
def brute(n, p, psi):
    K = [np.sqrt(1 - p) * I2, np.sqrt(p / 2) * X, np.sqrt(p / 2) * Y]
    vecs = [sum(psi[i, s] * dicke(n, s) for s in range(n + 1)) for i in range(2)]
    Psi = np.concatenate(vecs)            # R (x) system, R first
    rho = np.outer(Psi, Psi.conj()); rho /= np.trace(rho)
    for q in range(n):
        out = 0
        for k in K:
            op = np.kron(I2, np.kron(np.eye(2 ** q), np.kron(k, np.eye(2 ** (n - q - 1)))))
            out = out + op @ rho @ op.conj().T
        rho = out
    d = 2 ** n
    B = rho[:d, :d] + rho[d:, d:]
    return S(B) - S(rho)
rng = np.random.default_rng(7)
for n in range(2, 6):
    for (a, b) in [(2389, 10000), (1, 4)]:
        psi = rng.normal(size=(2, n + 1)) + 1j * rng.normal(size=(2, n + 1))
        np.save('/tmp/_tc.npy' if False else os.path.join(os.path.dirname(os.path.abspath(__file__)), '_tc.npy'), psi)
        f = os.path.join(os.path.dirname(os.path.abspath(__file__)), '_tc.json')
        with contextlib.redirect_stdout(io.StringIO()):
            cp.make(f.replace('.json', '.npy'), n, a, b, f)
            lo, hi = cp.check(f)
        bf = brute(n, a / b, psi)
        ok = float(lo.mid()) - 1e-12 <= bf <= float(hi.mid()) + 1e-12
        print(f'n={n} p={a}/{b}: brute {bf:+.15f}  cert [{float(lo.mid()):+.15f}, {float(hi.mid()):+.15f}]  {"OK" if ok else "MISMATCH"}')
for f in ['_tc.npy', '_tc.json']:
    os.remove(os.path.join(os.path.dirname(os.path.abspath(__file__)), f))
