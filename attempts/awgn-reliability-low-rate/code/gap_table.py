"""AWGN low-rate reliability: lower bound E_ex vs classical upper bounds (nats, unit noise).
 E_ex(R,P)  = P/4 (1 - cos th_GV),  sin th_GV = e^{-R}
 E_md(R,P)  = P/4 (1 - cos th_KL(R))  minimum-distance bound with the Kabatiansky-Levenshtein angle bound
 E_sp(R,P)  = Shannon sphere packing (Gallager 7.4 parametrisation)
 E_up       = lower convex envelope (straight-line combination) of {E_md, E_sp} -- valid by Shannon-Gallager-Berlekamp
              style straight-line bound (Shannon 1959 Thm for the Gaussian channel).
Also checks whether E/P can be monotone in P: E_sp(R,P)/P at fixed R vs P."""
import numpy as np
from scipy.optimize import brentq

def R_KL(th):  # KL rate bound (nats) for angle th <= th* ~ 63 deg
    s = np.sin(th); a = (1 + s) / (2 * s); b = (1 - s) / (2 * s)
    return a * np.log(a) - (b * np.log(b) if b > 0 else 0)

def th_KL(R):   # largest angle allowed at rate R by KL
    return brentq(lambda t: R_KL(t) - R, 1e-6, np.pi / 2 - 1e-12)

def E_ex(R, P): return P / 4 * (1 - np.sqrt(1 - np.exp(-2 * R)))
def E_md(R, P): return P / 4 * (1 - np.cos(th_KL(R)))
def E_sp(R, P):
    # Shannon/Gallager sphere-packing exponent for AWGN with power P (nats); beta form
    if R >= 0.5 * np.log(1 + P): return 0.0
    def f(rho):  # Gallager E0 with Gaussian input optimised over shell parameter -> use Shannon's closed form below instead
        pass
    # Shannon 1959: E_sp = P/2 - (P g cos th)/2... use the standard closed form with A=P, theta: sin th = e^{-R}
    A = P; th = np.arcsin(np.exp(-R)); c = np.cos(th)
    G = 0.5 * (np.sqrt(A) * c + np.sqrt(A * c * c + 4))
    return A / 2 - np.sqrt(A) * G * c / 2 - np.log(G * np.sin(th))

def straight_line_up(R, P, grid=400):
    # min over R1 < R < R2 of the chord between (R1, E_md(R1)) and (R2, E_sp(R2)); also the curves themselves
    best = min(E_md(R, P), E_sp(R, P))
    R1s = np.linspace(1e-6, R, grid // 4 + 2)[:-1]; Cap = 0.5 * np.log(1 + P)
    R2s = np.linspace(R, Cap, grid)[1:]
    for R1 in R1s:
        e1 = E_md(R1, P)
        for R2 in R2s:
            lam = (R2 - R) / (R2 - R1)
            best = min(best, lam * e1 + (1 - lam) * E_sp(R2, P))
    return best

if __name__ == "__main__":
    for P in (1.0, 4.0, 16.0):
        Rx = 0.5 * np.log(0.5 + 0.5 * np.sqrt(1 + P * P / 4))
        print(f"P={P}: R_x={Rx:.4f}, C={0.5*np.log(1+P):.4f}, P/4={P/4}")
        for frac in (0.05, 0.25, 0.5, 1.0):
            R = frac * Rx
            lo = E_ex(R, P); up = straight_line_up(R, P, grid=120)
            print(f"   R={R:.4f}: E_ex={lo:.5f}  best classical upper={up:.5f}  (md {E_md(R,P):.5f}, sp {E_sp(R,P):.5f})  gap ratio up/lo={up/lo:.4f}")
    print("small-R asymptotics:  (P/4 - E)/(P/4) for GV vs KL")
    for R in (1e-2, 1e-3, 1e-4, 1e-6):
        print(f"   R={R:g}: GV {np.sqrt(1-np.exp(-2*R)):.5f}  KL {np.cos(th_KL(R)):.5f}  2*sqrt(R/ln(1/R)) {2*np.sqrt(R/np.log(1/R)):.5f}")
    print("E_sp(R,P)/P at fixed R = 0.2 (non-monotone in P => no 'E/P monotone' shortcut):")
    for P in (0.6, 0.8, 1.0, 2.0, 4.0, 16.0, 64.0):
        print(f"   P={P}: E_sp/P = {E_sp(0.2, P)/P:.5f}")
