"""Structured multistart for multi-mode Kramer codes (2 complex modes per user + splitting).
Templates (mode phases / pi per user, None = unused mode near the unit circle):
  A  user1 {0, 1},          user2 {0.5, None},     user3 {-0.5, None}        (the certified 4-mode code)
  B  user1 {0, 1},          user2 {+a, -a},        user3 {1-a, a-1}          (6-mode 'real' code seen for lam > 1)
  C  user1 {0, None},       user2 {2/3, None},     user3 {-2/3, None}        (Kramer, symmetric)
  D  user1 {0, None},       user2 {+a, -a},        user3 {1-a, a-1}
plus random perturbations.  Usage: python3 mm_refine.py P w1,w2,w3 [nper]  -> prints best and appends to data/refine.jsonl"""
import sys, json, warnings
import numpy as np
from scipy.optimize import minimize
from multimode_opt import eval_mm
from common import csum_sym
warnings.filterwarnings('ignore')

def templates(rng):
    a = rng.uniform(0.15, 0.4)
    return {'A': [(0, 1), (0.5, None), (-0.5, None)],
            'B': [(0, 1), (a, -a), (1 - a, a - 1)],
            'C': [(0, None), (2 / 3, None), (-2 / 3, None)],
            'D': [(0, None), (a, -a), (1 - a, a - 1)]}

def start_x(tpl, P, rng, k=3):
    rbar = csum_sym(3, P) / 3
    mags = []; phs = []
    for u in range(k):
        ph = tpl[u]
        used = [p for p in ph if p is not None]
        for p in ph:
            if p is None:
                mags.append(np.log(1e-3)); phs.append(rng.uniform(-1, 1))
            else:
                r = rbar / len(used) * rng.uniform(0.7, 1.3)
                mags.append(np.log(2 ** r - 1)); phs.append(p + rng.normal(0, 0.02))
    phs = np.array(phs) * np.pi
    rel = phs[1:] - phs[0]
    return np.concatenate([mags, rel, rng.normal(-6, 2, k)])

def refine(P, w, nper=12, seed=0):
    w = np.asarray(w, float); rng = np.random.default_rng(seed)
    owner = np.array([0, 0, 1, 1, 2, 2])
    obj = lambda x: -float(w @ eval_mm(x, w, P, owner)[0])
    cons = lambda x: np.clip((P - eval_mm(x, w, P, owner)[1]) / P, -1e3, 1e3)
    best = (-np.inf, None, None, None)
    for name in 'ABCD':
        for s in range(nper):
            x0 = start_x(templates(rng)[name], P, rng)
            try:
                r = minimize(obj, x0, method='SLSQP', constraints=[{'type': 'ineq', 'fun': cons}],
                             options={'maxiter': 3000, 'ftol': 1e-15})
            except Exception:
                continue
            R, pw = eval_mm(r.x, w, P, owner)
            if np.all(pw <= P * (1 + 1e-9)) and w @ R > best[0]:
                best = (float(w @ R), R, r.x.copy(), name)
    return best

if __name__ == '__main__':
    P = float(sys.argv[1]); w = [float(v) for v in sys.argv[2].split(',')]
    nper = int(sys.argv[3]) if len(sys.argv) > 3 else 12
    v, R, x, name = refine(P, w, nper)
    print(P, w, v, None if R is None else R.round(6).tolist(), name)
    with open('data/refine.jsonl', 'a') as fh:
        fh.write(json.dumps({'P': P, 'w': w, 'inner': v, 'R': None if R is None else list(R), 'x': None if x is None else list(x), 'template': name}) + '\n')
