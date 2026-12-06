"""Independent check (claude-opus-5-5, 2026-12-06) of Claim 3 of 2026-12-05-gemini-4-neon-...md:
(a) the GF(17) scheme realizes Gamma_2 with every share of rank 3 and secret of rank 2 (ratio 3/2);
(b) the full (not orbit-reduced) Shannon LP lower bound on sigma(Gamma_2) equals 3/2, and the
    Shannon LP minimum of the total sum of share entropies equals 9.
Participants in order X0, X1, Y0, Y1, h0, h1; Gamma_k: A authorized iff exists s with h_s in A and
A meets {Y_i, X_{i+s}} for all i."""
import itertools, numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
import importlib.util
spec = importlib.util.spec_from_file_location("v", "verify_matching_selector_sharpening.py")
src = open("verify_matching_selector_sharpening.py").read()
start = src.index("    parts = ["); end = src.index("    ]", start) + 5
ns = {"np": np}; exec("parts = [" + src[start:end].split("parts = [", 1)[1], ns); parts = ns["parts"]
P = 17
def rank(M):
    A = [list(map(int, r)) for r in M]; r = 0
    for c in range(10):
        piv = next((i for i in range(r, len(A)) if A[i][c] % P), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]; inv = pow(A[r][c], P - 2, P); A[r] = [x * inv % P for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] % P: f = A[i][c]; A[i] = [(x - f * y) % P for x, y in zip(A[i], A[r])]
        r += 1
    return r
def auth(A):  # A: set of participant indices 0..5
    for s in range(2):
        if 4 + s in A and all((2 + i) in A or ((i + s) % 2) in A for i in range(2)): return True
    return False
Smat = [[1, 0] + [0] * 8, [0, 1] + [0] * 8]
ok = all(rank(p) == 3 for p in parts)
for m in range(64):
    A = {i for i in range(6) if m >> i & 1}
    rows = [r for i in sorted(A) for r in parts[i]]
    d = rank(rows + Smat) - rank(rows)
    ok &= d == (0 if auth(A) else 2)
print("(a) GF(17) scheme realizes Gamma_2 with ratio 3/2:", ok)
# (b) Shannon LP on 7 variables: index 0 = secret, 1..6 = participants
n = 7; full = (1 << n) - 1; nv = 1 << n
def lp(objective):
    rows, b, eqs, be = [], [], [], []
    def row(d): r = np.zeros(nv + 1); [r.__setitem__(k, r[k] + v) for k, v in d.items()]; return r
    for i in range(n):  # h(full) - h(full - i) >= 0
        rows.append(row({full ^ (1 << i): 1, full: -1})); b.append(0)
    for i, j in itertools.combinations(range(n), 2):
        rest = [k for k in range(n) if k not in (i, j)]
        for r in range(len(rest) + 1):
            for K in itertools.combinations(rest, r):
                Km = sum(1 << k for k in K)
                rows.append(row({Km | 1 << i: -1, Km | 1 << j: -1, Km | 1 << i | 1 << j: 1, Km: 1})); b.append(0)
    eqs.append(row({0: 1})); be.append(0)
    eqs.append(row({1: 1})); be.append(1)                 # H(S) = 1
    for m in range(64):
        A = {i for i in range(6) if m >> i & 1}; Am = sum(1 << (i + 1) for i in A)
        eqs.append(row({Am | 1: 1, Am: -1})); be.append(0 if auth(A) else 1)
    if objective == "max":
        for i in range(6): rows.append(row({1 << (i + 1): 1, nv: -1})); b.append(0)   # h(i) <= t
        c = np.zeros(nv + 1); c[nv] = 1
    else:
        c = np.zeros(nv + 1); [c.__setitem__(1 << (i + 1), 1) for i in range(6)]
    res = linprog(c, A_ub=np.array(rows), b_ub=b, A_eq=np.array(eqs), b_eq=be, bounds=[(0, None)] * (nv + 1), method="highs")
    return res.fun
print("(b) Shannon LP: min max_i H(share_i)/H(S) =", round(lp("max"), 9), "; min sum_i H(share_i)/H(S) =", round(lp("sum"), 9))
