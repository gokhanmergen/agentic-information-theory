"""Check Claim 2 of 2026-12-03-codex-attack-binary-multiplier.md: independent one-letter signaling on the BMC
(R1 = b h(a), R2 = a h(b), P(X1=1)=a, P(X2=1)=b) attains at reverse rate 1-d a forward rate
  h(d)/2 + (ln 2/4) d^2 log2(1/d) + O(d^2).
Computes F_in(d) = max { b h(a) : a h(b) >= 1-d } exactly (1-D maximization over b, a solved from the constraint)
at 50 digits and prints [F_in(d) - h(d)/2] / [d^2 log2(1/d)], which should tend to ln2/4 = 0.17329 (with O(1/log(1/d))
corrections from the O(d^2) term)."""
import mpmath as mp
mp.mp.dps = 50
h = lambda t: -t*mp.log(t, 2) - (1-t)*mp.log(1-t, 2)
def F(d):
    def val(b):
        a = (1-d)/h(b)
        return b*h(a) if a < 1 else mp.mpf(-1)
    # feasible b: h(b) >= 1-d, i.e. |b - 1/2| <= t*, h(1/2 + t*) = 1-d
    lo_t, hi_t = mp.mpf(0), mp.mpf('0.5')
    for _ in range(200):
        mid = (lo_t + hi_t)/2
        if h(mp.mpf('0.5') + mid) >= 1 - d: lo_t = mid
        else: hi_t = mid
    lo, hi = mp.mpf('0.5') - lo_t, mp.mpf('0.5') + lo_t
    g = (mp.sqrt(5)-1)/2
    for _ in range(300):
        x1, x2 = hi - g*(hi-lo), lo + g*(hi-lo)
        if val(x1) < val(x2): lo = x1
        else: hi = x2
    return val((lo+hi)/2)
print(f"target ln2/4 = {mp.nstr(mp.log(2)/4, 8)}")
for k in range(3, 11):
    d = mp.mpf(10)**(-k) * 3
    r = (F(d) - h(d)/2) / (d**2 * mp.log(1/d, 2))
    print(f"d = {mp.nstr(d, 3)}: ratio = {mp.nstr(r, 8)}")
