"""Provenance: orbit-summed outer bound (Shannon + DFZ five-variable list on all deletions,
contractions and pair mergers + conditional Ingleton) on the Th-fixed slice, by exact
double description. Prints the ray count (36) and facet count (29)."""
from pyritohedral_slice_lib import *
def mul(a, b): return tuple(a[b[i]] for i in range(6))
G = {tuple(range(6))}; fr = [tuple(range(6))]
gens = [(0, 1, 2, 3, 5, 4), (1, 4, 3, 5, 0, 2)]
while fr:
    nf = []
    for g in fr:
        for s in gens:
            h = mul(s, g)
            if h not in G: G.add(h); nf.append(h)
    fr = nf
seen = set(); orbs = []
for m in range(1, 64):
    if m in seen: continue
    o = sorted({sum(1 << g[i] for i in range(6) if m >> i & 1) for g in G}); seen |= set(o); orbs.append(o)
d = len(orbs)
cuts = candidate_cuts(orbs)
active = [c for c in cuts if c[1][0] == 'shannon']
rays = dd_exact_dual([list(c) for c, _ in active], d)
while True:
    viol = [(c, p) for c, p in cuts if any(sum(a * b for a, b in zip(c, r)) < 0 for r in rays)]
    if not viol: break
    active += viol[:20]
    rays = dd_exact_dual([list(c) for c, _ in active], d)
fac = []
for c, p in active:
    tight = [r for r in rays if sum(a * b for a, b in zip(c, r)) == 0]
    if rank_exact_rat([list(r) for r in tight], d) == d - 1 and c not in [f[0] for f in fac]: fac.append((c, p))
print('orbit reps', [format(o[0], '06b') for o in orbs])
print('rays', len(rays), 'facets', len(fac))
for r in sorted(rays): print(r)
