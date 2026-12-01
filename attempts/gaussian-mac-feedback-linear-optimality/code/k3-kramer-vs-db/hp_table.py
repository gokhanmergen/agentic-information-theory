"""Table of the 4-mode point R*(P) and its cut-set KKT interval [lam_lo, lam_hi] for weights
(1, lam, lam), plus the split family's lam(q) (covering (0, lam_lo]).  50-digit arithmetic.
Output: data/hp_table.txt"""
import mpmath as mp
from hp_kkt import analyse
from hp_split import point, cone
mp.mp.dps = 50
out = []
def run(Ps, b, g):
    for P in Ps:
        beta, gamma, R, Q, tight, rays = analyse(mp.mpf(P), float(b), float(g), verbose=False)
        b, g = beta, gamma
        lams = sorted(w[1] for _, _, w, _ in rays)
        mins = [min(y[s] for s in supp) for supp, y, w, res in rays]
        res = max(r for *_, r in rays)
        line = (f"P={P:<6} beta={mp.nstr(beta, 15)} gamma={mp.nstr(gamma, 15)} R*=({mp.nstr(R[0], 12)}, {mp.nstr(R[1], 12)}, {mp.nstr(R[2], 12)}) "
                f"Q12=Q13={mp.nstr(Q[0, 1], 12)} Q23={mp.nstr(Q[1, 2], 12)} tight={len(tight)} "
                f"lam in [{mp.nstr(lams[0], 10)}, {mp.nstr(lams[-1], 10)}]  min normalised y on ray supports={mp.nstr(min(mins), 4)}  max residual={mp.nstr(res, 3)}")
        # split family
        sl = []
        bb, gg = b, g
        for q in [mp.mpf(P) * t for t in (mp.mpf('0.001'), mp.mpf('0.1'), mp.mpf('0.3'), mp.mpf('0.6'), mp.mpf('0.9'), mp.mpf('0.99'))]:
            try:
                bq, gq, Qq, Rq = point(mp.mpf(P), q, bb, gg); bb, gg = bq, gq
                tq, rq = cone(Qq, Rq)
                lq = [w[1] for _, w in rq if abs(w[1] - w[2]) < mp.mpf(10) ** (-25)]
                sl.append(f"q/P={mp.nstr(q / P, 3)}:lam={mp.nstr(lq[0], 6) if len(lq) == 1 else [mp.nstr(x, 6) for x in lq]}")
            except Exception as e:
                sl.append(f"q/P={mp.nstr(q / P, 3)}:fail({type(e).__name__})")
        line += "\n      split family: " + "  ".join(sl)
        print(line, flush=True); out.append(line)
run([1, 0.72, 0.5, 0.3, 0.2, 0.1], 1.165, 1.333)
run([1.5, 2, 3, 5, 10, 20], 1.165, 1.333)
open('data/hp_table.txt', 'w').write('\n'.join(out) + '\n')
