"""Rigorous evaluation of H(f^2)/(I(f)-1) for explicit balanced Boolean functions.
Exact integer Walsh-Hadamard transform; I(f) as an exact Fraction; H(f^2) enclosed in an
interval using Python's decimal module (ln is correctly rounded; we add a generous error
budget of 10 ulps per term).  Usage:  python3 certify.py   (no arguments)"""
import numpy as np, itertools, os
from fractions import Fraction
from decimal import Decimal, getcontext
getcontext().prec = 60
HERE = os.path.dirname(os.path.abspath(__file__))

def wht_int(f):
    c = np.array(f, dtype=np.int64).copy(); N = c.size; h = 1
    while h < N:
        c = c.reshape(-1, 2, h); a = c[:, 0, :].copy(); b = c[:, 1, :].copy()
        c[:, 0, :] = a + b; c[:, 1, :] = a - b; c = c.reshape(N); h *= 2
    return c

def certify(f):
    """f: sequence of +-1 of length 2^n. Returns dict with exact I, H interval, ratio interval."""
    f = np.asarray(f, dtype=np.int64); N = f.size; n = N.bit_length() - 1
    assert 1 << n == N and set(np.unique(f)) <= {-1, 1}
    c = wht_int(f)                                   # c_S = 2^n * fhat(S), exact integers
    assert int((c.astype(object) ** 2).sum()) == N * N  # Parseval, exact
    pc = np.array([bin(S).count('1') for S in range(N)])
    I = Fraction(int((pc.astype(object) * c.astype(object) ** 2).sum()), N * N)
    # H = sum_S (c^2/N^2) * log2(N^2/c^2) = sum over distinct |c| of mult * (c^2/N^2)*(2n - 2 log2|c|)
    vals, mult = np.unique(np.abs(c[c != 0]), return_counts=True)
    ln2 = Decimal(2).ln(); H = Decimal(0); err = Decimal(0)
    for v, k in zip(vals.tolist(), mult.tolist()):
        p = Decimal(v * v) / Decimal(N * N)
        term = Decimal(k) * p * (Decimal(2 * n) - 2 * Decimal(v).ln() / ln2)
        H += term; err += abs(term) * Decimal(10) ** (-55) + Decimal(10) ** (-58)
    Hlo, Hhi = H - err, H + err
    out = dict(n=n, balanced=(c[0] == 0), I=I, H_lo=Hlo, H_hi=Hhi, nonzero=int((c != 0).sum()))
    if c[0] == 0 and I > 1:
        d = Decimal(I.numerator) / Decimal(I.denominator) - 1
        out['ratio_lo'] = Hlo / d * (1 - Decimal(10) ** -50); out['ratio_hi'] = Hhi / d * (1 + Decimal(10) ** -50)
    return out

def from_hex(s, n):
    b = int(s, 16); return np.array([-1 if (b >> x) & 1 else 1 for x in range(1 << n)])

def core_from_design(m, A, B):
    """Majority on m=2k+1 core variables, with promoted (k-1)-sets A (and their k-supersets)
    and demoted complements of (k-1)-sets B. TRUE = -1."""
    k = (m - 1) // 2; N = 1 << m; full = N - 1
    W = np.array([bin(x).count('1') for x in range(N)]); X = np.arange(N)
    t = W >= k + 1
    for a in A: t |= ((X & a) == a) & (W <= k) & (W >= k - 1)
    for b in B: t &= ~((((full ^ X) & b) == b) & (W >= k + 1) & (W <= k + 2))
    return np.where(t, -1, 1)

def host_edges(core, m, edges):
    """Each hosted edge (a,b) of the core gets its own fresh variable z_j: f(a,z)=f(b,z)=(-1)^{z_j}."""
    h = len(edges); n = m + h; N = 1 << n; X = np.arange(N); x = X & ((1 << m) - 1)
    f = core[x].copy()
    for j, (a, b) in enumerate(edges):
        z = (X >> (m + j)) & 1; sel = (x == a) | (x == b); f[sel] = np.where(z[sel] == 1, -1, 1)
    return f, n

def ag23_classes():
    pts = [(i // 3, i % 3) for i in range(9)]; cl = {}
    for d in [(0, 1), (1, 0), (1, 1), (1, 2)]:
        cl[d] = sorted({sum(1 << (((p[0] + t * d[0]) % 3) * 3 + (p[1] + t * d[1]) % 3) for t in range(3)) for p in pts})
    return cl

def show(name, r):
    print(f"{name}: n={r['n']} balanced={r['balanced']} I={r['I']} (={float(r['I'])}) nonzero coeffs={r['nonzero']}")
    print(f"   H in [{r['H_lo']:.30f}, {r['H_hi']:.30f}]")
    if 'ratio_lo' in r: print(f"   H/(I-1) in [{r['ratio_lo']:.30f}, {r['ratio_hi']:.30f}]")

if __name__ == '__main__':
    # 1. AND_2 sanity, Maj_3 sanity (H/(I-1)=4)
    show('Maj3', certify([1 if bin(x).count('1') < 2 else -1 for x in range(8)]))
    # 2. Record replication: AG(2,3) 2-vs-2 design core + 9 hosted edges (greedy-found, listed explicitly)
    cl = ag23_classes(); A = cl[(0, 1)] + cl[(1, 0)]; B = cl[(1, 1)] + cl[(1, 2)]
    core = core_from_design(9, A, B)
    edges = [(27, 283), (45, 173), (195, 227), (360, 362), (216, 220), (54, 118), (325, 341), (390, 398), (432, 433)]
    f18, n = host_edges(core, 9, edges); r = certify(f18); show('AG(2,3) 2-vs-2 core + 9 hosted edges', r)
    # 3. Small explicit functions found by search (truth tables in tables/)
    for fn in sorted(os.listdir(os.path.join(HERE, 'tables'))):
        if not fn.endswith('.hex'): continue
        n = int(fn.split('_')[0][1:]); s = open(os.path.join(HERE, 'tables', fn)).read().strip()
        show(fn, certify(from_hex(s, n)))
