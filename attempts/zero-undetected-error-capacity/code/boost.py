"""Second pass in the crossover band: more restarts at k = 3 and a k = 4 search.
Writes results_typewriter_boost.json (same record format as certify.py; re-check with
`python boost.py --check`)."""
import json, sys, time
from fractions import Fraction as F
import numpy as np
from c0u_core import typewriter, power
from lm_opt import dense, optimise
from certify import certify_one, h2

OUT = 'results_typewriter_boost.json'
EPS = [F(1, 5), F(1, 4), F(3, 10), F(7, 20), F(2, 5)]

if '--check' in sys.argv:
    for r in json.load(open(OUT)):
        xs, _, _ = power(typewriter(3, F(r['eps'])), r['k'])
        P = [float(F(r['P'].get(''.join(map(str, x)), '0'))) for x in xs]
        rr = certify_one(F(r['eps']), r['k'], P)
        assert rr['cert_lo'] >= r['cert_lo'] - 1e-12
        print(r['eps'], r['k'], rr['cert_lm_ball'])
    print('all boost certificates re-verified'); sys.exit()

base = json.load(open('results_typewriter.json'))
def stored(eps, k):
    for r in base:
        if r['eps'] == str(eps) and r['k'] == k:
            xs, _, _ = power(typewriter(3, eps), k)
            return np.array([float(F(r['P'].get(''.join(map(str, x)), '0'))) for x in xs])
res = []
for eps in EPS:
    P1, P2, P3 = stored(eps, 1), stored(eps, 2), stored(eps, 3)
    for k, rs in ((3, 300), (4, 40)):
        t = time.time()
        xs, ys, rows = power(typewriter(3, eps), k)
        if k == 3:
            init = [P3, np.kron(P2, P1), np.kron(P1, P2)]
        else:
            init = [np.kron(P2, P2), np.kron(P3, P1), np.kron(P1, P3)]
        v, P = optimise(dense(rows, len(ys)), k, restarts=rs, seed=10 + k, init=init)
        r = certify_one(eps, k, P)
        r['C_shannon'] = float(np.log2(3) - h2(eps))
        res.append(r)
        print(f"eps={float(eps):.2f} k={k} LM={r['float_lm_bits']:.7f} cert_lo={r['cert_lo']:.7f} "
              f"supp={len(r['P'])} {time.time()-t:.0f}s", flush=True)
        json.dump(res, open(OUT, 'w'), indent=1)
