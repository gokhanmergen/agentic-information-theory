"""Numbers for 2026-12-08-claude-opus-5-5-lean-exact-hk-sumrate.md.

Symmetric weak Gaussian IC, g = a^2 in (0,1), P1 = P2 = P.
  K   = (1+g)^2/(4g)
  s*  = (1-g)/(g(1+g))            (optimal private power)
  P0  = (1-g^3)/(g^3(1+g))        (threshold for exact attainment)
  S_G = 1/2 log2(1+(1+g)P) + 1/2 log2 K   (exact HK sum rate, Lean: sum_rate_isGreatest)
  OB  = 1/2 log2(1+(1+g)P) + 1/2 log2(1+1/(4g))  (outer bound, gemini 2026-12-06 Claim 3(a))
Also: a brute-force check that random multi-phase Gaussian HK laws never exceed S_G
(redundant with the Lean proof; a sanity check of the transcription).
"""
import math, random

def C(x): return 0.5*math.log2(1+x)

def rows(g, P1c, P1p, P2c, P2p):
    N1, N2 = 1+g*P2p, 1+g*P1p
    r = [C((P1c+P1p)/N1), C((P2c+P2p)/N2),
         C((P1c+P1p+g*P2c)/N1)+C(P2p/N2),
         C(P1p/N1)+C((P2c+P2p+g*P1c)/N2),
         C((P1p+g*P2c)/N1)+C((P2p+g*P1c)/N2),
         C((P1c+P1p+g*P2c)/N1)+C(P1p/N1)+C((P2p+g*P1c)/N2),
         C((P2c+P2p+g*P1c)/N2)+C(P2p/N2)+C((P1p+g*P2c)/N1)]
    return r

def max_sum(avg):
    # max R1+R2 subject to the 7 averaged rows (LP in 2 vars; check vertices)
    a1, a2, s3, s4, s5, w1, w2 = avg
    best = 0
    cands = []
    lines = [((1,0),a1),((0,1),a2),((1,1),s3),((1,1),s4),((1,1),s5),((2,1),w1),((1,2),w2),((1,0),0),((0,1),0)]
    for i in range(len(lines)):
        for j in range(i+1, len(lines)):
            (p,q),r = lines[i]; (u,v),t = lines[j]
            d = p*v-q*u
            if abs(d) < 1e-14: continue
            x = (r*v-q*t)/d; y = (p*t-r*u)/d
            if x < -1e-12 or y < -1e-12: continue
            ok = x <= a1+1e-9 and y <= a2+1e-9 and x+y <= min(s3,s4,s5)+1e-9 and 2*x+y <= w1+1e-9 and x+2*y <= w2+1e-9
            if ok: best = max(best, x+y)
    return best

gstar = None
lo, hi = 0.0, 0.5
for _ in range(200):
    mid = (lo+hi)/2
    if mid**3+5*mid**2+11*mid-1 < 0: lo = mid
    else: hi = mid
gstar = lo
print(f"g* (root of g^3+5g^2+11g-1) = {gstar:.10f}")
print(f"7-4*sqrt(3) (noisy-interference threshold at s*) = {7-4*math.sqrt(3):.10f}")
print(" g        P0            gap OB-S_G (bits)")
for g in [0.01, 0.02, 0.05, 0.0718, 0.08, gstar]:
    P0 = (1-g**3)/(g**3*(1+g))
    gap = 0.5*math.log2((1+4*g)/(1+g)**2)
    print(f"{g:.4f}  {P0:12.1f}  {gap:.5f}")

random.seed(1)
for g in [0.02, 0.05, 0.08]:
    P = 1.01*(1-g**3)/(g**3*(1+g))
    K = (1+g)**2/(4*g)
    SG = C((1+g)*P) + 0.5*math.log2(K)
    s = (1-g)/(g*(1+g))
    att = max_sum(rows(g, P-s, s, P-s, s))
    worst = -1e9
    for _ in range(20000):
        m = random.randint(1, 3)
        w = [random.random() for _ in range(m)]; tot = sum(w); w = [x/tot for x in w]
        ph = []
        for i in range(m):
            t1, t2 = random.random(), random.random()
            ph.append((t1, t2, random.random(), random.random()))
        # scale powers so the average budget is exactly P for each user
        e1 = sum(w[i]*ph[i][0] for i in range(m)); e2 = sum(w[i]*ph[i][1] for i in range(m))
        avg = [0]*7
        for i in range(m):
            p1, p2 = ph[i][0]*P/e1, ph[i][1]*P/e2
            f1, f2 = ph[i][2]**4, ph[i][3]**4   # private fractions skewed small
            r = rows(g, p1*(1-f1), p1*f1, p2*(1-f2), p2*f2)
            avg = [avg[k]+w[i]*r[k] for k in range(7)]
        worst = max(worst, max_sum(avg) - SG)
    print(f"g={g}: P={P:.1f}  S_G={SG:.6f}  attained={att:.6f}  max random excess={worst:.2e}")
