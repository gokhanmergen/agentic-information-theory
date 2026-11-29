"""Decisive-point check: pure SS layers vs. a layer mixture at one (k, E), no interpolation.

usage: python3 decisive.py k E lam_1,...,lam_{k-1} G1,G2,... warm.json[,warm2.json] layers [rounds outer step]
       layers: comma-separated pure layers to compare (e.g. 1,2)

1. Vertex parameters (diag, rho) from the closed forms (Claim 4 of the attempt), evaluated in
   mpmath at 40 digits:
      I = alpha I_d + beta J_d,  alpha_s = c_s (E-1)^2 [C(k-3,s-1) + C(k-3,s-2)/E],
                                 beta_s  = c_s (E-1)^2 [C(k-3,s-1)/E + C(k-3,s-2)],
      c_s = 1/(C(k,s) + (E-1) C(k-1,s-1)),  mixture: alpha = sum lam_s alpha_s (same for beta),
      diag = (alpha+(d-1)beta)/(alpha(alpha+d beta)),  rho = -beta/(alpha+(d-1)beta).
2. W_d(rho) solved directly at each needed rho with symlocal (G nodes per axis, several G to
   show quadrature convergence), warm-started from the nearest entry of a wfunc.py table.
3. C = sqrt(diag) * W_d(rho) for every pure layer and for the mixture.  Two gains are printed:
      gain_B   = 1 - B_mix / min_s B_s                 (Bayes-risk values throughout)
      gain_cons= 1 - Rmax_mix / min_s B_s              (conservative: B_s are lower bounds on the
                 pure-layer values, Rmax_mix is the max risk of the mixture's Bayes rule over the
                 candidate points in [0, INNER]^d, a proxy for an upper bound on its value)
"""
import sys, json
import numpy as np
import mpmath as mp
from math import comb
from wfunc import solve_rho

mp.mp.dps = 40


def vertex_params(k, E, lam):
    E = mp.mpf(E); d = k - 1
    al = mp.mpf(0); be = mp.mpf(0)
    for s, l in lam.items():
        if l == 0:
            continue
        c = 1 / (comb(k, s) + (E - 1) * comb(k - 1, s - 1))
        a2 = comb(k - 3, s - 2) if s >= 2 else 0
        al += mp.mpf(l) * c * (E - 1) ** 2 * (comb(k - 3, s - 1) + a2 / E)
        be += mp.mpf(l) * c * (E - 1) ** 2 * (comb(k - 3, s - 1) / E + a2)
    diag = (al + (d - 1) * be) / (al * (al + d * be))
    rho = -be / (al + (d - 1) * be)
    return diag, rho


if __name__ == '__main__':
    k = int(sys.argv[1]); E = sys.argv[2]
    lam = [float(x) for x in sys.argv[3].split(',')]
    Gs = [int(x) for x in sys.argv[4].split(',')]
    table = sum((json.load(open(p)) for p in sys.argv[5].split(',')), [])
    layers = [int(x) for x in sys.argv[6].split(',')]
    rounds = int(sys.argv[7]) if len(sys.argv) > 7 else 40
    outer = int(sys.argv[8]) if len(sys.argv) > 8 else 5
    step = float(sys.argv[9]) if len(sys.argv) > 9 else 0.25
    d = k - 1
    chans = {'SS%d' % s: {s: 1.0} for s in layers}
    chans['mix'] = {s + 1: l for s, l in enumerate(lam)}
    res = {}
    for name, lm in chans.items():
        diag, rho = vertex_params(k, E, lm)
        print('%s: diag=%s rho=%s' % (name, mp.nstr(diag, 20), mp.nstr(rho, 20)), flush=True)
        res[name] = dict(diag=float(diag), rho=float(rho), W={})
    for G in Gs:
        for name in chans:
            rho = res[name]['rho']
            near = min(table, key=lambda r: abs(r['rho'] - rho))
            r = solve_rho(d, rho, G, (near['reps'], near['W']), rounds, outer, step, verbose=False)
            res[name]['W'][G] = (r['B'], r['Rmax'], r['Rmax_box8'])
            sq = np.sqrt(res[name]['diag'])
            print('  G=%d %s rho=%.6f W: B=%.8f Rmax[0,inner]=%.8f Rmax[0,box]=%.8f   C: B=%.8f Rmax=%.8f' % (
                G, name, rho, r['B'], r['Rmax'], r['Rmax_box8'], sq * r['B'], sq * r['Rmax']), flush=True)
        CB = {n: np.sqrt(res[n]['diag']) * res[n]['W'][G][0] for n in chans}
        CR = {n: np.sqrt(res[n]['diag']) * res[n]['W'][G][1] for n in chans}
        best = min((v, n) for n, v in CB.items() if n != 'mix')
        print('G=%d: best pure %s C_B=%.8f ; mix C_B=%.8f C_Rmax=%.8f ; gain_B=%.5f%% gain_cons=%.5f%%' % (
            G, best[1], best[0], CB['mix'], CR['mix'], 100 * (1 - CB['mix'] / best[0]),
            100 * (1 - CR['mix'] / best[0])), flush=True)
    json.dump(res, open('data/decisive_k%d_E%s.json' % (k, E), 'w'), indent=1)
