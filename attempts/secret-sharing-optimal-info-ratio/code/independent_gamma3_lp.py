"""Full Shannon LP for Williamson's Gamma_3 (9 participants X0..X2, Y0..Y2, h0..h2; 10 variables with the
secret).  Checks Claim 1 of the gemini attempt at k=3: min [sum_i H(X_i) + sum_s H(h_s)] = k(k+1) = 12,
and reports the Shannon lower bound on sigma(Gamma_3) (claimed >= (k+1)/2 = 2)."""
import itertools, numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, csr_matrix
k = 3; n = 3 * k + 1; full = (1 << n) - 1; nv = 1 << n
X = lambda i: 1 + (i % k); Y = lambda i: 1 + k + (i % k); Hh = lambda s: 1 + 2 * k + (s % k)
def auth(m):  # m: bitmask over variables (bit 0 = secret, ignored)
    return any((m >> Hh(s) & 1) and all((m >> Y(i) & 1) or (m >> X(i + s) & 1) for i in range(k)) for s in range(k))
R, C, V, b = [], [], [], []; r = 0
def add(d, rhs):
    global r
    for kk, vv in d.items():
        if vv: R.append(r); C.append(kk); V.append(vv)
    b.append(rhs); r += 1
for i in range(n): add({full ^ (1 << i): 1, full: -1}, 0)
for i, j in itertools.combinations(range(n), 2):
    rest = [t for t in range(n) if t not in (i, j)]
    for rr in range(len(rest) + 1):
        for K in itertools.combinations(rest, rr):
            Km = sum(1 << t for t in K); add({Km | 1 << i: -1, Km | 1 << j: -1, Km | 1 << i | 1 << j: 1, Km: 1}, 0)
A_ub = csr_matrix((V, (R, C)), shape=(r, nv + 1)); b_ub = np.array(b, float)
ER, EC, EV, be = [], [], [], []; e = 0
def eq(d, rhs):
    global e
    for kk, vv in d.items(): ER.append(e); EC.append(kk); EV.append(vv)
    be.append(rhs); e += 1
eq({0: 1}, 0); eq({1: 1}, 1)
for m in range(0, nv, 2):
    if m: eq({m | 1: 1, m: -1}, 0 if auth(m) else 1)
A_eq = csr_matrix((EV, (ER, EC)), shape=(e, nv + 1)); b_eq = np.array(be, float)
def solve(c, extra=None):
    Au, bu = A_ub, b_ub
    if extra is not None: Au = csr_matrix(np.vstack([A_ub.toarray(), extra[0]])) if False else __import__("scipy.sparse", fromlist=["vstack"]).vstack([A_ub, extra[0]]); bu = np.r_[b_ub, extra[1]]
    return linprog(c, A_ub=Au, b_ub=bu, A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * (nv + 1), method="highs").fun
c = np.zeros(nv + 1)
for i in range(k): c[1 << X(i)] += 1; c[1 << Hh(i)] += 1
print("min sum H(X_i) + sum H(h_s) =", round(solve(c), 9), "(claimed >= k(k+1) =", k * (k + 1), ")")
ex = lil_matrix((3 * k, nv + 1))
for t in range(3 * k): ex[t, 1 << (t + 1)] = 1; ex[t, nv] = -1
c = np.zeros(nv + 1); c[nv] = 1
print("Shannon lower bound on sigma(Gamma_3) =", round(solve(c, (csr_matrix(ex), np.zeros(3 * k))), 9), "(claimed >= 2; known upper bound k = 3)")
