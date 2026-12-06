"""Compare the Cheraghchi-Ribeiro zero-intercept value  C_CR(p) = -ln rho(p) / ((1-p) ln 2)  (formulas (1),(2),(4) of
2026-12-03-codex-attack-duplication.md) with the certified capacity enclosures [L, U] of
2026-11-30-claude-opus-5-5-certified-bounds.md (code/dup_certified_bounds.jsonl).  The audited file claims C = C_CR exactly
for p <= p* in (0.421, 0.422) and C < C_CR for p > p*.  g_p(s) by mpmath quadrature (30 digits), rho by root finding
with the series truncated at s = 250 (tail term printed)."""
import json, mpmath as mp
from fractions import Fraction
mp.mp.dps = 30
def g(p, s):
    # cancellation-free form (naive powers lose all digits at the tanh-sinh nodes near t = 0)
    f = lambda t: (-mp.expm1(-s*mp.log1p(p*t)) - (1-t)**(s-1)*mp.expm1(-s*mp.log1p(-p*t)))/(-t*mp.log1p(-t))
    return mp.quad(f, [0, mp.mpf(1)/2, 1])
def C_CR(p):
    p = mp.mpf(p); q = 1-p; h = -p*mp.log(p) - q*mp.log(q)
    S = 250
    G = [g(p, s) for s in range(1, S+1)]
    F = lambda r: mp.fsum(mp.e**(G[s-1] - h*s)*r**s for s in range(1, S+1)) - 1
    rho = mp.findroot(F, (mp.mpf('1e-6'), 1 - mp.mpf('1e-6')), solver='anderson')  # F increasing, F(0) = -1
    tail = mp.e**(G[-1] - h*S)*rho**S
    return -mp.log(rho)/(q*mp.log(2)), rho, tail
rows = [json.loads(l) for l in open('code/dup_certified_bounds.jsonl')]
seen = set()
for d in rows:
    p = Fraction(d['p'])
    if d.get('exclude', 0) or p in seen: continue   # skip restricted-input runs and duplicate rows
    seen.add(p)
    if float(p) not in (0.05, 0.25, 0.38, 0.41, 0.42, 0.43, 0.45, 0.5, 0.6): continue
    c, rho, tail = C_CR(float(p))
    L = mp.mpf(d['L_lo'].split()[0].strip('[')); U = mp.mpf(d['U_hi'].split()[0].strip('['))
    print(f"p={float(p):.2f}: C_CR = {mp.nstr(c, 15)}  [L,U] = [{mp.nstr(L, 15)}, {mp.nstr(U, 15)}]  C_CR - L = {mp.nstr(c-L, 3)}  C_CR - U = {mp.nstr(c-U, 3)}  "
          f"rho/(2p) = {mp.nstr(rho/(2*p), 6)}  tail = {mp.nstr(tail, 2)}", flush=True)
