"""Markdown table for the attempt file from data/grid2.jsonl, data/refine.jsonl and the DBG files."""
import json, os
import numpy as np
from common import fvec, db_slacks

def load(fn):
    return [json.loads(l) for l in open(fn)] if os.path.exists(fn) else []

key = lambda d: (d['P'], tuple(float(x) for x in d['w']))
g = {key(d): d for d in load('data/grid2.jsonl')}
r = {key(d): d for d in load('data/refine.jsonl')}
dbg = {}
for d in load('data/dbg_lowP.jsonl') + load('data/dbg_selected.jsonl'):
    if 'DBG_LB' in d and d['DBG_UB'] - d['DBG_LB'] < 1e-3:   # skip non-converged runs
        dbg[key(d)] = (d['DBG_LB'], d['DBG_UB'])
print('| $P$ | $w$ | Kramer | best linear | CS value (primal) | CS cert. UB | CS − linear | CS optimiser DB-feasible? | $\\mathcal{DB}_G$ bracket |')
print('|---|---|---|---|---|---|---|---|---|')
for k in sorted(g, key=lambda k: (k[0], k[1][1] != k[1][2], k[1][1], k[1][2])):
    G = g[k]; best = max(G['inner'], r.get(k, {'inner': -1})['inner'])
    s = db_slacks(fvec(np.array(G['CS_Q'])))
    w = '(' + ', '.join(f'{x:g}' for x in k[1]) + ')'
    db = f'[{dbg[k][0]:.7f}, {dbg[k][1]:.7f}]' if k in dbg else '—'
    print(f"| {k[0]:g} | {w} | {G['kramer111']:.7f} | {best:.7f} | {G['CS_LB']:.7f} | {G['CS_UB_cert']:.7f} | "
          f"{G['CS_LB'] - best:.1e} | {'yes' if min(s) > -1e-6 else 'no'} | {db} |")
