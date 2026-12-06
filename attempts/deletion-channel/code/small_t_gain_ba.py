"""Check of Claim 1 of 2026-12-03-codex-next-deletion.md: with survival p = t/n,
   gain_n(t) = J_n(p) - [1 - (1-p)^n] ~ t^2 2^{-a_n/t},  a_n = min_j h(j/n)/((j/n)(1-j/n))  (4 for even n).
J_n = n-bit deletion-channel capacity (bits), by Blahut-Arimoto with the dual upper bound max_x D(W_x||q) as a
certificate (we report lower = I(P;W) and upper; gain uses both).  Then the slope of log2(gain/t^2) against 1/t
between consecutive t should approach -a_n."""
import itertools, math, numpy as np
def channel(n, p):
    xs = [''.join(b) for b in itertools.product('01', repeat=n)]
    ys = [''.join(b) for L in range(n+1) for b in itertools.product('01', repeat=L)]
    yi = {y: i for i, y in enumerate(ys)}
    W = np.zeros((len(xs), len(ys)))
    for a, x in enumerate(xs):
        for L in range(n+1):
            pr = p**L*(1-p)**(n-L)
            for pos in itertools.combinations(range(n), L):
                W[a, yi[''.join(x[i] for i in pos)]] += pr
    return W
def ba(W, iters=200000, tol=1e-13):
    m = W.shape[0]; P = np.full(m, 1/m)
    # start biased toward constant words + uniform mix
    lW = np.where(W > 0, np.log2(np.where(W > 0, W, 1)), 0.0)
    for it in range(iters):
        q = P @ W
        D = np.sum(W*(lW - np.log2(np.where(q > 0, q, 1))), axis=1)
        lower = P @ D; upper = D.max()
        if upper - lower < tol: break
        P = P*np.exp2(D); P /= P.sum()
    return lower, upper
def a_n(n): return min((-(j/n)*math.log2(j/n) - (1-j/n)*math.log2(1-j/n))/((j/n)*(1-j/n)) for j in range(1, n))
for n in (2, 3, 4, 5, 6):
    rows = []
    for t in (1.2, 1.0, 0.8, 0.6, 0.5, 0.4, 0.3, 0.25):
        p = t/n; lo, up = ba(channel(n, p)); base = 1 - (1-p)**n
        rows.append((t, lo - base, up - base))
    print(f"n={n}  a_n={a_n(n):.4f}", flush=True)
    for i, (t, gl, gu) in enumerate(rows):
        s = ""
        if i:
            t0, g0, _ = rows[i-1]
            if gl > 0 and g0 > 0:
                s = f"  slope of log2(gain/t^2) vs 1/t = {(math.log2(gl/t**2) - math.log2(g0/t0**2))/(1/t - 1/t0):+.3f}"
        print(f"   t={t:4.2f}: gain in [{gl:.3e}, {gu:.3e}]{s}", flush=True)
print("Claim 2 midpoint defect 2 J_n(t/n) - J_n(2t/n) vs t^2/4:")
for n in (2, 3, 4, 6):
    for t in (0.4, 0.2, 0.1, 0.05):
        J1 = ba(channel(n, t/n))[0]; J2 = ba(channel(n, 2*t/n))[0]
        print(f"   n={n} t={t:4.2f}: defect = {2*J1 - J2:.6e},  t^2/4 = {t*t/4:.6e},  ratio = {(2*J1 - J2)/(t*t/4):.4f}", flush=True)
