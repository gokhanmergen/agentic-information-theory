"""Claim 1 of 2026-12-03-codex-attack-relay-delay.md: the mixed DF/CF Shannon-strategy law on W_CSI(eps,k) gives
 c1 = log2 3 (B+R uniform for both erasure states), c2 = log2 k + (1-eps) h(p) > log2 3, and
 c3 = (1-eps)[h(1/3) + h(p)] + eps h(q),   with p = (1/3 - q)/(1 - 2q)  (so p+q-2pq = 1/3).
Rate log2 3 (= capacity) is achieved iff c3 >= log2 3, i.e. eps <= eps*(q) = (a(q) - log2 3)/(a(q) - h(q)).
Codex used q = 1/12 (p = 3/10).  Here: exact eps*(1/12), and the best q in this scheme family."""
import mpmath as mp
mp.mp.dps = 30
h = lambda t: -t*mp.log(t, 2) - (1-t)*mp.log(1-t, 2)
L3 = mp.log(3, 2)
def es(q):
    p = (mp.mpf(1)/3 - q)/(1 - 2*q); a = h(mp.mpf(1)/3) + h(p)
    return (a - L3)/(a - h(q))
print(f"eps*(q=1/12) = {mp.nstr(es(mp.mpf(1)/12), 15)}  (codex: (a-log2 3)/(a-b), between 3/20 and 1/6)")
qs = mp.findroot(lambda q: mp.diff(es, q), 0.08)
print(f"best q = {mp.nstr(qs, 12)} (p = {mp.nstr((mp.mpf(1)/3-qs)/(1-2*qs), 12)}): eps* = {mp.nstr(es(qs), 15)}")
