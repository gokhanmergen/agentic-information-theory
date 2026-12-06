"""Independent check (not reusing verify_asymmetric_gap_and_2step.py) of Claims 1-2 of
2026-12-05-gemini-4-neon-asymmetric-gap-and-unbounded-low-snr.md.
 (1) U = max{R1+R2 : (R1,R2) in A1 cap A2} equals the closed form 0.5 log2(Q + (r+1)/2 - sqrt(Q + ((r-1)/2)^2)).
     Direct: on the boundary of A1, R2 = 0.5 log2((a+b)(1+bP)/(a + b 4^R1)); maximize min of the two boundary sums over R1.
 (2) U - C_LF < log2(e)/(8P) (1/a + 1/b), C_LF = max over P1 in [0,P], rho in [0,1] of
     min(R1max + R2max, sum bound)  (Belhadj Amor-Steinberg-Wigger region; the sum is the min of the two since the
     region's corner structure makes the max sum = min(R1max+R2max, Rsum)).
 (3) P (U - C_LF) -> log2(e)/8 (1/a+1/b).   (5) U ln2 / P -> (a^2+b^2)(a+b)/(2(a^2+ab+b^2)) as P -> 0."""
import numpy as np
from scipy.optimize import minimize_scalar
L2 = np.log(2)
def U_closed(a, b, P):
    Q = (a+b)*P; r = (a+b)**2/(a*b)
    return 0.5*np.log2(Q + (r+1)/2 - np.sqrt(Q + ((r-1)/2)**2))
def U_direct(a, b, P):
    # A1: 4^R2 (a + b 4^R1) <= (a+b)(1+bP);  A2: 4^R1 (b + a 4^R2) <= (a+b)(1+aP)
    def R2max(R1):
        v1 = np.log((a+b)*(1+b*P)/(a + b*4**R1))/np.log(4)
        v2 = np.log(((a+b)*(1+a*P)/4**R1 - b)/a)/np.log(4) if (a+b)*(1+a*P)/4**R1 > b else -np.inf
        return min(v1, v2)
    hi = np.log((a+b)*(1+a*P)/b)/np.log(4)
    res = minimize_scalar(lambda R1: -(R1 + R2max(R1)) if R2max(R1) >= 0 else 1e9, bounds=(0, hi), method='bounded',
                          options={'xatol': 1e-13})
    # also check endpoints
    return max(-res.fun, max(R1 + R2max(R1) for R1 in np.linspace(0, hi, 20001) if R2max(R1) >= 0))
def C_LF(a, b, P):
    best = 0
    def val(P1, rho):
        P2 = P - P1
        r1 = 0.5*np.log2(1 + a*P1*(1-rho**2)); r2 = 0.5*np.log2(1 + b*P2*(1-rho**2))
        s = 0.5*np.log2(1 + a*P1 + b*P2 + 2*np.sqrt(a*b*P1*P2)*rho)
        return min(r1 + r2, s)
    for P1 in np.linspace(0, P, 201):
        for rho in np.linspace(0, 1, 201):
            v = val(P1, rho)
            if v > best: best, arg = v, (P1, rho)
    # local refine
    from scipy.optimize import minimize
    r = minimize(lambda z: -val(np.clip(z[0], 0, P), np.clip(z[1], 0, 1)), arg, method='Nelder-Mead',
                 options={'xatol': 1e-12, 'fatol': 1e-15, 'maxiter': 4000})
    return max(best, -r.fun)
print("Claim 1: closed form vs direct maximization")
worst = 0
for a, b in [(1, 1), (1, 0.5), (4, 1), (1, 0.05), (2.5, 0.3)]:
    for P in [0.01, 0.3, 1, 10, 1000]:
        uc, ud = U_closed(a, b, P), U_direct(a, b, P); worst = max(worst, abs(uc - ud))
        assert 0.5*np.log2(1 + max(a, b)*P) < uc < 0.5*np.log2(1 + (a+b)*P)
print(f"  max |U_closed - U_direct| = {worst:.2e}; strict sandwich holds on all 25 points")
print("Claim 2: gap U - C_LF vs bound log2(e)/(8P)(1/a+1/b), and P*gap -> limit")
for a, b in [(1, 1), (1, 0.5), (4, 1), (2.5, 0.3)]:
    lim = np.log2(np.e)/8*(1/a + 1/b)
    for P in [0.1, 1, 10, 100, 1000]:
        g = U_closed(a, b, P) - C_LF(a, b, P); bd = lim/P
        print(f"  a={a} b={b} P={P:7g}: gap={g:.6e}  bound={bd:.6e}  {'OK' if g < bd else 'VIOLATION'}  P*gap/limit={P*g/lim:.4f}")
print("Claim 2 (5): low-SNR slope of U")
for a, b in [(1, 1), (1, 0.5), (4, 1)]:
    P = 1e-7; pred = (a*a + b*b)*(a + b)/(2*(a*a + a*b + b*b))
    print(f"  a={a} b={b}: U ln2/P = {U_closed(a, b, P)*L2/P:.6f}  predicted {pred:.6f}")
