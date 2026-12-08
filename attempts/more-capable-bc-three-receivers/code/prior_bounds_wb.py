"""Max of t*R1+R2+R3 on W_B=(X,BEC(9/20),BSC(11/100)) over the INTERSECTION of the outer bounds
recorded in earlier attempts (numerical; Mrs. Gerber's lemma describes sup over U exactly):
  (a) R2+R3 <= 11/20                                        [merge (R2,R3) in C23]
  (b) (11/20)(R1+R3) + R2 <= 11/20                          [merge (R1+R3,R2) in C12, X/BEC degraded]
  (c) R1+R2 <= Ainv(R3)                                     [merge (R1+R2,R3) in C13, MGL]
  (d) (11/20)R1+R2+R3 <= max_{v<=Ainv(R3)} [A(v)+(11/20)v]  [erasure-middle / Shearer bound, MGL]
  (e) R2+R3+h(p*h^-1(R1))-h(p) <= 11/20                     [residual MGL bound]
  (f) tR1+R2+R3 <= 11/20 + Delta_3(t)                       [rate transfer with V=Y3]
where A(v)=1-h(p*h^-1(v)) and Ainv(R3)=max{v: A(v)>=R3}.  For each (R1,R3) on a grid the largest
feasible S=R2+R3 is a min of explicit terms (R2>=0 imposed).
"""
import numpy as np
def h(x):
    x = np.clip(x, 1e-300, 1-1e-16); return -x*np.log2(x)-(1-x)*np.log2(1-x)
p, tau = 0.11, 0.55
qg = np.concatenate([np.logspace(-14, -2, 400), np.linspace(0.01, 0.5, 20000)])
vg = h(qg); A = 1 - h(p*(1-qg)+(1-p)*qg)            # increasing v, decreasing A
G = np.maximum.accumulate(A + tau*vg)                # max_{v'<=v} [A+tau v]
def Ainv(R3):
    idx = np.searchsorted(-A, -R3, side="right") - 1  # last index with A>=R3
    return np.where(idx >= 0, vg[np.maximum(idx, 0)], -1), np.maximum(idx, 0)
def best(t):
    d3 = np.max(t*vg - (h(p*(1-qg)+(1-p)*qg) - h(p)))
    R3 = np.linspace(0, 1-h(p), 4001)
    vinv, idx = Ainv(R3)
    out, arg = 0, None
    for R1 in np.concatenate([[0], np.logspace(-10, -0.3, 1500)]):
        q1 = qg[min(np.searchsorted(vg, R1), len(qg)-1)]
        e = tau - (h(p*(1-q1)+(1-p)*q1) - h(p))
        S = np.minimum.reduce([np.full_like(R3, tau), tau*(1-R1) + (1-tau)*R3,
                               vinv - R1 + R3, G[idx] - tau*R1, np.full_like(R3, e),
                               np.full_like(R3, tau + d3 - t*R1)])
        ok = (S >= R3) & (vinv >= R1)              # R2 = S-R3 >= 0
        if ok.any():
            k = np.argmax(np.where(ok, S, -1)); val = t*R1 + S[k]
            if val > out: out, arg = val, (R1, S[k]-R3[k], R3[k])
    return out, d3, arg
for t in [0.25, 0.30, 1/3, 27/80]:
    v, d3, arg = best(t)
    print(f"t={t:.4f}: earlier-bounds max ~ {v:.6f} at (R1,R2,R3)~({arg[0]:.2e},{arg[1]:.4f},{arg[2]:.4f})"
          f"; Delta_3={d3:.5f}; V-sandwich theorem gives exactly 0.55")
