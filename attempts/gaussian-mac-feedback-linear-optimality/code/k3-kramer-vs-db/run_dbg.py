"""Gaussian DB bound (DBG) for a few selected directions; appends to data/dbg_selected.jsonl.
Usage: python3 run_dbg.py P w1,w2,w3 [P w ...]   (runs the listed jobs on 2 processes)"""
import sys, json, warnings
from multiprocessing import Pool
warnings.filterwarnings('ignore')

def job(a):
    P, w = a
    warnings.filterwarnings('ignore')
    from db_bound import bound
    try:
        LB, UB, R, mix = bound(P, list(w), True, iters=70, tol=5e-6)
        return {'P': P, 'w': w, 'DBG_LB': LB, 'DBG_UB': UB, 'DBG_R': list(R), 'DBG_mix': mix}
    except Exception as e:
        return {'P': P, 'w': w, 'DBG_error': str(e)}

if __name__ == '__main__':
    args = sys.argv[1:]
    jobs = [(float(args[i]), tuple(float(v) for v in args[i + 1].split(','))) for i in range(0, len(args), 2)]
    with Pool(2) as pool, open('data/dbg_selected.jsonl', 'a') as fh:
        for r in pool.imap_unordered(job, jobs):
            fh.write(json.dumps(r) + '\n'); fh.flush()
