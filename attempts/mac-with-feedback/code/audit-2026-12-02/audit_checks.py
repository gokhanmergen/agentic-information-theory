"""Independent audit checks (claude-opus-5-5, 2026-12-02) for
attempts/mac-with-feedback/2026-12-01-gemini-4-neon-block-rank1-class-and-certified-bounds.md

Run from the repo root with the repo venv (needs numpy + mpmath only, no scipy):
    PYTHONDONTWRITEBYTECODE=1 .venv/bin/python attempts/mac-with-feedback/code/audit-2026-12-02/audit_checks.py

A. Exact (Fraction) falsification test of the load-bearing step of Claim 2 (Step 3):
   for random feedback codes (n=3 uses, 3x3 messages) on Block-Rank-1 channels, check that
   P(m1, m2 | Y^{i-1}, Z^{i-1}) factorizes EXACTLY for every i and every positive-probability
   conditioning value, with Z_i = g_{1,Y_i}(X_{1,i}) the block label. Negative controls:
   (a) same channels conditioning on Y^{i-1} only; (b) Kramer's channel (not Block-Rank-1).
B. Independent float64 recomputation of the k=2 Cover-Leung point on Kramer's channel from
   kramer_k2_best.npz (own code; only the strategy-enumeration order is shared by convention).
C. Independent rigorous (mpmath.iv) branch-and-bound of the k=1 Cover-Leung sum-rate dual on
   Kramer's channel with the attempt's rational dual parameters w = 29272/10^5, al = 41400/10^5,
   using crude monotone enclosures (no tangent trick), to tolerance 1e-6 (or 60000 boxes, whichever first; the reported bound is the exact max over all open boxes).
"""
import itertools, random, heapq
from fractions import Fraction as F
import numpy as np
import mpmath as mp
from mpmath import iv

# ---------------------------------------------------------------- A
def block_labels(M):
    """Connected-component labels of the bipartite support of slice M (dict of dicts)."""
    n1, n2 = len(M), len(M[0])
    lab1, lab2 = [None]*n1, [None]*n2
    c = 0
    for s in range(n1):
        if lab1[s] is not None or all(M[s][j] == 0 for j in range(n2)):
            continue
        stack = [(1, s)]; lab1[s] = c
        while stack:
            side, v = stack.pop()
            if side == 1:
                for j in range(n2):
                    if M[v][j] > 0 and lab2[j] is None:
                        lab2[j] = c; stack.append((2, j))
            else:
                for i in range(n1):
                    if M[i][v] > 0 and lab1[i] is None:
                        lab1[i] = c; stack.append((1, i))
        c += 1
    lab1 = [x if x is not None else -1 for x in lab1]
    lab2 = [x if x is not None else -2 for x in lab2]
    return lab1, lab2

def is_block_rank1(W, n1, n2, ny):
    for y in range(ny):
        for i, i2 in itertools.combinations(range(n1), 2):
            for j, j2 in itertools.combinations(range(n2), 2):
                p, q, r, s = W[i][j][y], W[i][j2][y], W[i2][j][y], W[i2][j2][y]
                if sum(v > 0 for v in (p, q, r, s)) >= 3 and p*s != q*r:
                    return False
    return True

def ci_test(W, n1, n2, ny, n=3, m=3, trials=200, seed=1, use_z=True):
    rng = random.Random(seed)
    labs = [block_labels([[W[a][b][y] for b in range(n2)] for a in range(n1)]) for y in range(ny)]
    worst = 0  # count of violations
    for _ in range(trials):
        f1 = {}; f2 = {}
        for i in range(n):
            for yp in itertools.product(range(ny), repeat=i):
                for mm in range(m):
                    f1[(i, yp, mm)] = rng.randrange(n1); f2[(i, yp, mm)] = rng.randrange(n2)
        # joint over (m1, m2, y^n)
        joint = {}
        for m1 in range(m):
            for m2 in range(m):
                for yn in itertools.product(range(ny), repeat=n):
                    pr = F(1, m*m)
                    for i in range(n):
                        pr *= W[f1[(i, yn[:i], m1)]][f2[(i, yn[:i], m2)]][yn[i]]
                        if pr == 0: break
                    if pr: joint[(m1, m2, yn)] = pr
        for i in range(1, n+1):
            cond = {}
            for (m1, m2, yn), pr in joint.items():
                yp = yn[:i]
                z = tuple(labs[yp[j]][0][f1[(j, yp[:j], m1)]] for j in range(i)) if use_z else ()
                key = (yp, z)
                d = cond.setdefault(key, {})
                d[(m1, m2)] = d.get((m1, m2), 0) + pr
            for key, d in cond.items():
                tot = sum(d.values())
                p1 = {a: sum(v for (x, _), v in d.items() if x == a) for a in range(m)}
                p2 = {b: sum(v for (_, x), v in d.items() if x == b) for b in range(m)}
                for a in range(m):
                    for b in range(m):
                        if d.get((a, b), 0) * tot != p1[a] * p2[b]:
                            worst += 1
                            break
                    else:
                        continue
                    break
    return worst

def W_from_slices(slices, n1, n2):
    ny = len(slices)
    return [[[F(slices[y][a][b]) for y in range(ny)] for b in range(n2)] for a in range(n1)]

def check_rows(W, n1, n2, ny):
    for a in range(n1):
        for b in range(n2):
            assert sum(W[a][b]) == 1, (a, b, sum(W[a][b]))

def part_A():
    print("== A. exact conditional-independence test of Claim 2 Step 3 ==")
    h = F(1, 2)
    # W_NUE: outputs 0,1,2,e
    WN = [[[F(0)]*4 for _ in range(2)] for _ in range(2)]
    for a in range(2):
        for b in range(2):
            pe = h * F(1, 2**(a+b)); WN[a][b][3] = pe; WN[a][b][a+b] = 1 - pe
    # 3x3-input BR1 channel with a genuine 2x2 rank-1 block: outputs {0,1,2 (=(a+b) mod 3), e, f}
    #   P(e|a,b) = al(a) al(b) (rank 1), P(f|a,b) = 1{blk(a)=blk(b)} r(a) r(b) / 2 (block-diag rank-1),
    #   remaining mass on (a+b) mod 3 (each such slice is a permutation pattern: 1x1 blocks).
    al = [F(1,2), F(1,4), F(1,8)]; blk = [0, 0, 1]; r = [F(1,2), F(1,4), F(1,2)]
    WB = [[[F(0)]*5 for _ in range(3)] for _ in range(3)]
    for a in range(3):
        for b in range(3):
            pe = al[a]*al[b]; pf = (r[a]*r[b]/2) if blk[a] == blk[b] else F(0)
            WB[a][b][3] = pe; WB[a][b][4] = pf; WB[a][b][(a+b) % 3] = 1 - pe - pf
    Kr = [[[F(0)]*4 for _ in range(2)] for _ in range(2)]
    for a in range(2):
        for b in range(2):
            for nz in range(2): Kr[a][b][a+b+nz] += h
    for name, W, n1, n2, ny in [("W_NUE", WN, 2, 2, 4), ("W_BR1_3x3", WB, 3, 3, 5), ("W_Kr", Kr, 2, 2, 4)]:
        check_rows(W, n1, n2, ny)
        br1 = is_block_rank1(W, n1, n2, ny)
        trials = 40
        v_z = ci_test(W, n1, n2, ny, trials=trials, use_z=True)
        v_y = ci_test(W, n1, n2, ny, trials=trials, use_z=False)
        print(f"  {name}: Block-Rank-1={br1}; trials={trials} random (n=3, 3x3-message) feedback codes;"
              f" CI violations given (Y^(i-1),Z^(i-1)) = {v_z}; given Y^(i-1) only = {v_y}")

# ---------------------------------------------------------------- B
def all_strategies_k(k, nx, ny):
    per_step = []
    for i in range(k):
        prefixes = list(itertools.product(range(ny), repeat=i))
        per_step.append([dict(zip(prefixes, vals)) for vals in itertools.product(range(nx), repeat=len(prefixes))])
    return list(itertools.product(*per_step))

def H(p):
    p = p[p > 0]; return float(-(p*np.log2(p)).sum())

def part_B():
    print("== B. independent float64 recomputation of the k=2 point on Kramer's channel ==")
    d = np.load("attempts/mac-with-feedback/code/wave2-nit/kramer_k2_best.npz")
    pu, P1, P2 = d["pu"].astype(float), d["P1"].astype(float), d["P2"].astype(float)
    pu = pu/pu.sum(); P1 = P1/P1.sum(1, keepdims=True); P2 = P2/P2.sum(1, keepdims=True)
    S = all_strategies_k(2, 2, 4)
    W = np.zeros((2, 2, 4))
    for a in range(2):
        for b in range(2):
            W[a, b, a+b] += .5; W[a, b, a+b+1] += .5
    ys = list(itertools.product(range(4), repeat=2))
    V = np.zeros((len(S), len(S), 16))
    for i, s1 in enumerate(S):
        for j, s2 in enumerate(S):
            for c, y in enumerate(ys):
                V[i, j, c] = W[s1[0][()], s2[0][()], y[0]] * W[s1[1][(y[0],)], s2[1][(y[0],)], y[1]]
    J = np.einsum("u,ua,ub,abc->uabc", pu, P1, P2, V)
    k = 2
    # I(S1;Y|S2,U) = H(S2,U,Y) - H(S2,U) - [H(S1,S2,U,Y) - H(S1,S2,U)]
    HUSY = H(J.ravel()); HUS = H(J.sum(3).ravel())
    I1 = (H(J.sum(1).ravel()) - H(J.sum((1, 3)).ravel())) - (HUSY - HUS)
    I2 = (H(J.sum(2).ravel()) - H(J.sum((2, 3)).ravel())) - (HUSY - HUS)
    Jab = J.sum(0)
    B = H(Jab.sum((0, 1))) + H(Jab.sum(2).ravel()) - H(Jab.ravel())
    print(f"  |U|={len(pu)}, A1/k={I1/k:.12f}, A2/k={I2/k:.12f}, B/k={B/k:.12f}")
    print(f"  symmetric rate min(A1,A2,B/2)/k = {min(I1, I2, B/2)/k:.12f}  vs Kramer 0.43879, CL(1) sym 0.43621")

# ---------------------------------------------------------------- C
def part_C():
    print("== C. independent interval B&B: Kramer CL(k=1) sum-rate dual ==")
    iv.dps = 30
    w = iv.mpf(29272)/100000; al = iv.mpf(41400)/100000; ln2 = iv.log(2)
    d0 = 1 - iv.log(1 - al*al)/(2*ln2); d1 = 1 - iv.log(1 + al)/ln2
    assert (d1 - d0).b < 0
    cache = {}
    def hpt(t):  # t: mp rational endpoint (exact dyadic)
        if t in cache: return cache[t]
        if t == 0 or t == 1: v = iv.mpf(0)
        else:
            ti = iv.mpf(t); v = -(ti*iv.log(ti) + (1-ti)*iv.log(1-ti))/ln2
        cache[t] = v; return v
    half = mp.mpf(1)/2
    def hmax(t0, t1):
        if t0 <= half <= t1: return mp.mpf(1)
        return max(hpt(t0).b, hpt(t1).b)
    def ub(a0, a1, b0, b1):
        smin = min((iv.mpf(a) + iv.mpf(b) - 2*iv.mpf(a)*iv.mpf(b)).a for a in (a0, a1) for b in (b0, b1))
        # Phi = (w/2)(h(a)+h(b)) + (1-w)(d0 + (d1-d0) s), d1-d0 < 0 so s -> smin
        v = (w/2)*(iv.mpf(hmax(a0, a1)) + iv.mpf(hmax(b0, b1))) + (1 - w)*(d0 + (d1 - d0)*iv.mpf(smin))
        return v.b
    def val(a, b):
        s = iv.mpf(a) + iv.mpf(b) - 2*iv.mpf(a)*iv.mpf(b)
        return ((w/2)*(hpt(a) + hpt(b)) + (1 - w)*(d0 + (d1 - d0)*s)).a
    z, o = mp.mpf(0), mp.mpf(1)
    heap = [(-float(ub(z, o, z, o)), 0, ub(z, o, z, o), z, o, z, o)]
    lo = val(half, half); cnt = 0
    while True:
        _, _, u, a0, a1, b0, b1 = heapq.heappop(heap)
        # global UB = max over heap incl. popped box (recompute exactly, not via float keys)
        if u - lo < mp.mpf("1e-6") or cnt > 60000:
            heapq.heappush(heap, (-float(u), -1, u, a0, a1, b0, b1))
            gub = max(it[2] for it in heap)  # exact max over all open boxes (no reliance on float keys)
            break
        am, bm = (a0+a1)/2, (b0+b1)/2
        lo = max(lo, val(am, bm))
        kids = [(a0, am, b0, b1), (am, a1, b0, b1)] if a1-a0 >= b1-b0 else [(a0, a1, b0, bm), (a0, a1, bm, b1)]
        for k_ in kids:
            cnt += 1; uu = ub(*k_); heapq.heappush(heap, (-float(uu), cnt, uu, *k_))
    print(f"  w=29272/1e5, al=41400/1e5: max_CL1 (R1+R2) <= {mp.nstr(gub, 12)} (rounded-nearest print; "
          f"best point {mp.nstr(lo, 12)}), boxes={cnt}")
    print(f"  attempt claims <= 0.8724293870; k=2 certified sum >= 0.8791766336; margin = {mp.nstr(mp.mpf('0.8791766335564887') - gub, 6)}")

# ---------------------------------------------------------------- D
def part_D():
    print("== D. independent interval check of the W_NUE feedback gain (Claim 3) ==")
    iv.dps = 30
    ln2 = iv.log(2)
    fiv = lambda q: iv.mpf(F(q).numerator) / iv.mpf(F(q).denominator)
    Wn = [[F(1,2),0,0,F(1,2)], [0,F(3,4),0,F(1,4)], [0,F(3,4),0,F(1,4)], [0,0,F(7,8),F(1,8)]]  # rows x=(x1,x2)=00,01,10,11
    def phi(t):
        t = iv.mpf(t) if not isinstance(t, type(iv.mpf(0))) else t
        if t.b == 0: return iv.mpf(0)
        return -t*iv.log(t)/ln2
    HW = [sum(phi(fiv(q)) for q in row if q) for row in Wn]
    inv_e = mp.exp(-1)
    def phimax(lo, hi):
        if lo <= inv_e <= hi: return (1/(iv.exp(1)*ln2)).b
        return max(phi(iv.mpf(lo)).b if lo > 0 else mp.mpf(0), phi(iv.mpf(hi)).b)
    def px(a, b):
        a, b = iv.mpf(a), iv.mpf(b)
        return [(1-a)*(1-b), (1-a)*b, a*(1-b), a*b]
    def ub(a0, a1, b0, b1):
        cs = [px(a, b) for a in (a0, a1) for b in (b0, b1)]
        tot = mp.mpf(0)
        for y in range(4):
            vals = [sum(c[x]*fiv(Wn[x][y]) for x in range(4) if Wn[x][y]) for c in cs]
            tot += phimax(max(mp.mpf(0), min(v.a for v in vals)), max(v.b for v in vals))
        ehw = min(sum(c[x]*HW[x] for x in range(4)).a for c in cs)
        return tot - ehw
    def val(a, b):
        c = px(a, b)
        py = [sum(c[x]*fiv(Wn[x][y]) for x in range(4) if Wn[x][y]) for y in range(4)]
        return (sum(phi(q) for q in py) - sum(c[x]*HW[x] for x in range(4))).a
    z, o, h = mp.mpf(0), mp.mpf(1), mp.mpf(1)/2
    u0 = ub(z, o, z, o); heap = [(-float(u0), 0, u0, z, o, z, o)]; lo = val(h, h); cnt = 0
    while True:
        _, _, u, a0, a1, b0, b1 = heapq.heappop(heap)
        if u - lo < mp.mpf("1e-4") or cnt > 60000:
            heapq.heappush(heap, (-float(u), -1, u, a0, a1, b0, b1))
            gub = max(it[2] for it in heap)
            break
        am, bm = (a0+a1)/2, (b0+b1)/2
        lo = max(lo, val(am, bm))
        kids = [(a0, am, b0, b1), (am, a1, b0, b1)] if a1-a0 >= b1-b0 else [(a0, a1, b0, bm), (a0, a1, bm, b1)]
        for k_ in kids:
            cnt += 1; uu = ub(*k_); heapq.heappush(heap, (-float(uu), cnt, uu, *k_))
    print(f"  C_noFB,sum(W_NUE) <= {mp.nstr(gub, 10)} (best point {mp.nstr(lo, 10)}, boxes={cnt}); attempt: <= 1.1119204858")
    # CL(1) lower bound at the attempt's rational point
    pu = [iv.mpf(4053)/10000, iv.mpf(5947)/10000]; q = [iv.mpf(1944)/10000, iv.mpf(7290)/10000]
    A1 = A2 = iv.mpf(0); pyt = [iv.mpf(0)]*4; Hc = iv.mpf(0)
    for u in range(2):
        c = px(q[u], q[u])
        Hc += pu[u]*sum(c[x]*HW[x] for x in range(4))
        for y in range(4):
            pyt[y] += pu[u]*sum(c[x]*fiv(Wn[x][y]) for x in range(4) if Wn[x][y])
        # H(Y|X2,U=u): condition on x2, average over x1 ~ Bern(q)
        for x2 in range(2):
            w2 = q[u] if x2 else 1 - q[u]
            qy = [(1-q[u])*fiv(Wn[0*2+x2][y]) + q[u]*fiv(Wn[1*2+x2][y]) for y in range(4)]
            A1 += pu[u]*w2*sum(phi(t) for t in qy)
    A1 = A1 - Hc  # by user symmetry A2 = A1 at this symmetric point
    B = sum(phi(t) for t in pyt) - Hc
    print(f"  CL(1) point: I(X1;Y|X2,U) >= {mp.nstr(A1.a, 10)}, I(X1X2;Y) >= {mp.nstr(B.a, 10)}; "
          f"sum-rate >= {mp.nstr(min((2*A1).a, B.a), 10)}; attempt: >= 1.1791483973")

if __name__ == "__main__":
    import sys
    parts = sys.argv[1:] or ['A', 'B', 'C', 'D']
    for p_ in parts: globals()['part_' + p_]()
