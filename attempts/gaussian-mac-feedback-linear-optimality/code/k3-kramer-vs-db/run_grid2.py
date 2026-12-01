"""Main grid: for each (P, w) compute
  inner : best multi-mode Kramer code (+ rate splitting) -- explicit achievable point;
  CS    : cut-set value with a floating-point dual certificate (UB_cert);
  DBG   : Gaussian dependence-balance bound (outer bound on C_LF), only when CS - inner > 1e-5.
Output: data/grid2.jsonl.   Usage: python3 run_grid2.py  (2 worker processes)."""
import json, warnings, time
import numpy as np
from multiprocessing import Pool
warnings.filterwarnings('ignore')

PS = [0.3, 1.0, 10.0]
WS = [(1, l, l) for l in (0.1, 0.25, 0.5, 0.9, 0.98, 1.0, 1.1, 1.5, 2.0, 4.0)] + \
     [(1, 0.75, 0.5), (1, 0.5, 0.25), (1, 0.9, 0.8)]
RUN_DBG = False   # DBG is slow; data/dbg_lowP.jsonl holds the runs made with RUN_DBG = True

def job(args):
    P, w = args
    warnings.filterwarnings('ignore')
    from multimode_opt import mm_weighted
    from cs_cert import cs_fast
    t0 = time.time()
    inner = []
    for mpu in [(1, 1, 1), (2, 2, 2)]:
        v, r, x = mm_weighted(P, w, mpu, nstart=30, seed=1)
        inner.append({'modes': mpu, 'val': v, 'R': None if r is None else list(r), 'x': None if x is None else list(x)})
    bi = max(inner, key=lambda d: d['val'])
    cs = cs_fast(P, w)
    out = {'P': P, 'w': w, 'inner': bi['val'], 'inner_R': bi['R'], 'inner_modes': bi['modes'], 'inner_x': bi['x'],
           'kramer111': inner[0]['val'], 'CS_LB': cs['LB'], 'CS_UB_cert': cs['UB_cert'], 'CS_R': cs['R'], 'CS_Q': cs['Q']}
    if RUN_DBG and cs['UB_cert'] - bi['val'] > 1e-5:
        from db_bound import bound
        try:
            LB, UB, R, mix = bound(P, list(w), True, iters=70, tol=2e-6)
            out.update({'DBG_LB': LB, 'DBG_UB': UB, 'DBG_R': list(R), 'DBG_mix': mix})
        except Exception as e:
            out['DBG_error'] = str(e)
    out['secs'] = time.time() - t0
    return out

if __name__ == '__main__':
    jobs = [(P, w) for P in PS for w in WS]
    with Pool(2) as pool, open('data/grid2.jsonl', 'w') as fh:
        for res in pool.imap_unordered(job, jobs):
            fh.write(json.dumps(res) + '\n'); fh.flush()
