"""Sanity check of simplexbnb: bounds that are FALSE must fail to certify.
Uses the same functions as cert_sep_upper.py but with targets below the true extrema
(true extrema located on a float grid, see comments)."""
from flint import fmpq
from simplexbnb import certify_max, certify_min
lam0 = fmpq(79, 200); c = (1 + lam0)/2; ell = fmpq(-5832, 10000); L = fmpq(6183, 10000)
FA = ([(c, 's0'), (c, '1-s0'), (c, 's2'), (c, '1-s2')], ell, ell, fmpq(0))
FB = ([(1 - c, 's0'), (-c, '1-s0'), (1 - c, 's2'), (-c, '1-s2'), (fmpq(1), 's1')], -ell, -ell, fmpq(0))
Fd = ([(-lam0, 's0'), (fmpq(1), '1-s0'), (-lam0, 's2'), (fmpq(1), '1-s2'), (-(1 + lam0), 's1')], -L, -L, fmpq(0))
# float grid values: max(A+ell) ~ 0.895139, max(B-ell) ~ 0.699922, min(d-L) ~ -0.805186
for name, F, T, f in [('A', FA, fmpq(8950, 10000), certify_max), ('B', FB, fmpq(6998, 10000), certify_max),
                      ('d', Fd, fmpq(-8050, 10000), certify_min)]:
    ok, n, bad = f(F, T, maxdepth=16)
    print(name, 'false bound', T, 'certified?', ok, '(expected False)')
    assert not ok
print('negative controls passed')
