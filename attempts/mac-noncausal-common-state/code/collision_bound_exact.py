"""Claim 4 of 2026-12-03-codex-attack-mac-state.md (switch MAC, k senders, alphabet M, switch law P):
every achievable sum R has gap D = L - R with  D >= H - F(D),  F(D) = max_{t in [0,1]} [v_k(t) - (L t - D)^+ / k],
v_k(t) = h(t) + t log2(k-1).  F is nondecreasing in D, so the set of admissible D is [D*, inf) with D* the least
root of D - H + F(D) = 0; hence C_sum <= L - D*.  Compare with the closed form L - k/(k+1)[H - log2(1+(k-1)M^{-1/k})]
obtained by dropping the positive part.  mpmath bisection, 40 digits, grid+golden refinement for the max over t."""
import mpmath as mp
mp.mp.dps = 40
def h(t): return mp.mpf(0) if t <= 0 or t >= 1 else -t*mp.log(t, 2) - (1-t)*mp.log(1-t, 2)
def F(D, L, k):
    v = lambda t: h(t) + t*mp.log(k-1, 2) - max(L*t - D, 0)/k
    # v is concave on [0, D/L] and on [D/L, 1]; maximize each piece by golden section
    def gmax(a, b):
        if b <= a: return v(a)
        g = (mp.sqrt(5)-1)/2; x1, x2 = b - g*(b-a), a + g*(b-a)
        for _ in range(200):
            if v(x1) < v(x2): a, x1 = x1, x2; x2 = a + g*(b-a)
            else: b, x2 = x2, x1; x1 = b - g*(b-a)
        return v((a+b)/2)
    c = min(max(D/L, 0), 1)
    return max(gmax(mp.mpf(0), c), gmax(c, mp.mpf(1)))
def Dstar(L, H, k):
    lo, hi = mp.mpf(0), mp.mpf(L)
    for _ in range(140):
        mid = (lo+hi)/2
        if mid - H + F(mid, L, k) >= 0: hi = mid
        else: lo = mid
    return hi
for (M, P) in [(2, [0.5, 0.5]), (2, [0.25, 0.75]), (2, [0.1, 0.9]), (4, [0.5, 0.5]), (3, [1/3, 1/3, 1/3])]:
    k = len(P); L = mp.log(M, 2); H = -sum(p*mp.log(p, 2) for p in P)
    ds = Dstar(L, H, k)
    closed = L - mp.mpf(k)/(k+1)*(H - mp.log(1 + (k-1)*mp.power(M, -mp.mpf(1)/k), 2))
    print(f"M={M} P={P}: exact implicit bound C_sum <= {mp.nstr(L-ds, 12)}   closed form {mp.nstr(closed, 12)}")
phi = (1+mp.sqrt(5))/2
print(f"fair binary lower bound (golden ratio) log2(phi) = {mp.nstr(mp.log(phi, 2), 12)}")
