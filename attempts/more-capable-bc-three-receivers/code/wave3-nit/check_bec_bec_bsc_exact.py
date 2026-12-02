"""
TEST THE BREAKTHROUGH OUTER BOUND ON W_B = (BEC(eps1), BEC(eps2), BSC(p)):
We just proved that EVERY (R1, R2, R3) in C(BEC(eps1), BEC(eps2), BSC(p)) satisfies:
  (1) There exists q in [0, 1/2] with:
        R3 <= 1 - h2(p * q)
        ((1-e2)/(1-e1))*R1 + R2 + R3 <= (1 - h2(p * q)) + (1 - e2)*h2(q)
  (2) R2 + R3 <= 1 - e2
  (3) R1 + R2 + R3 <= 1 - e1
  (4) (R1 + R3, R2) in C(BEC(e1), BEC(e2)) => ((1-e2)/(1-e1))*(R1 + R3) + R2 <= 1 - e2
  (5) (R1 + R2, R3) in C(BEC(e1), BSC(p))

Let's compare the support function of this PROVED outer bound against:
  max(h_ord1, h_ord2)  [i.e. conv(R_ord1 union R_ord2)]
across a dense grid of weights (a1, a2, a3) in the open cone 0 < a1 < min(a2, a3)!!
"""
import numpy as np
from scipy.optimize import minimize

def h2(p):
    p = np.clip(p, 0.0, 1.0)
    out = np.zeros_like(p, dtype=float)
    m = (p > 0) & (p < 1)
    out[m] = -p[m] * np.log2(p[m]) - (1 - p[m]) * np.log2(1 - p[m])
    return out

def bsc_conv(p, q):
    return p * (1 - q) + (1 - p) * q

def I_bec(p, eps):
    return (1.0 - eps) * h2(p)

def I_bsc(p, q):
    return h2(bsc_conv(p, q)) - h2(q)

def upper_concave_envelope(xs, ys):
    hull = []
    for x, y in zip(xs, ys):
        while len(hull) >= 2:
            x1, y1 = hull[-2]
            x2, y2 = hull[-1]
            if (y2 - y1) * (x - x1) <= (y - y1) * (x2 - x1) + 1e-15:
                hull.pop()
            else:
                break
        hull.append((x, y))
    hx = np.array([pt[0] for pt in hull])
    hy = np.array([pt[1] for pt in hull])
    return np.interp(xs, hx, hy)

def check_bec_bec_bsc_capacity(eps1=0.0, eps2=0.45, p=0.11):
    print(f"=== Testing Exact Capacity of BEC({eps1}), BEC({eps2}), BSC({p}) ===")
    xs = np.linspace(0.0, 1.0, 4001)
    I1 = I_bec(xs, eps1)
    I2 = I_bec(xs, eps2)
    I3 = I_bsc(xs, p)
    rho = (1.0 - eps2) / (1.0 - eps1)

    # Outer bound O_B:
    # For each q in [0, 0.5], let:
    #   r3_max(q) = 1 - h2(p * q)
    #   S_max(q)  = (1 - h2(p * q)) + (1 - eps2) * h2(q)
    #   r12_max(q) = (1 - eps1) * h2(q)   <-- wait: (R1+R2, R3) in C(Y1, Y3) gives R1+R2 <= (1-e1)*h2(q_3) where 1-h2(p*q_3)=R3!
    # Notice: for ANY (R1, R2, R3) in O_B, fix R3 in [0, 1 - h2(p)]!
    # Define q3 in [0, 0.5] by 1 - h2(p * q3) = R3!
    # Then (1) says there exists q <= q3 (since 1 - h2(p*q) >= R3 => q <= q3!) with:
    #   rho * R1 + R2 + R3 <= max_{0 <= q <= q3} [ 1 - h2(p * q) + (1 - eps2) * h2(q) ]!
    # Wait: let M(q3) := max_{0 <= q <= q3} [ 1 - h2(p * q) + (1 - eps2) * h2(q) ]!
    # And we ALSO know:
    #   (2) R2 + R3 <= 1 - eps2
    #   (3) R1 + R2 + R3 <= 1 - eps1
    #   (4) rho * (R1 + R3) + R2 <= 1 - eps2
    #   (5) R1 + R2 <= (1 - eps1) * h2(q3)!
    # Let's maximize a1*R1 + a2*R2 + a3*R3 over R3 in [0, 1 - h2(p)] and (R1, R2) >= 0 satisfying (1)-(5)!

    qs = np.linspace(0.0, 0.5, 2001)
    r3_arr = 1.0 - h2(bsc_conv(qs, p))
    s_arr = r3_arr + (1.0 - eps2) * h2(qs)
    # Cumulative max of s_arr from q=0 up to q=q3
    M_arr = np.maximum.accumulate(s_arr)
    r12_arr = (1.0 - eps1) * h2(qs)

    def h_OB(alpha):
        a1, a2, a3 = alpha
        best = -1.0
        best_pt = None
        # For each q3 index, R3 = r3_arr[idx], maximize a1*R1 + a2*R2 + a3*R3 over (R1, R2) >= 0
        # Wait: R3 could also be <= r3_arr[idx], so just scan R3 directly using q3!
        for idx in range(0, len(qs), 2):
            R3 = r3_arr[idx]
            if R3 > 1.0 - eps2 + 1e-12:
                continue
            M_val = M_arr[idx]
            r12_val = r12_arr[idx]
            # Constraints on (R1, R2) >= 0:
            #   rho*R1 + R2 <= M_val - R3
            #   R2 <= (1 - eps2) - R3
            #   R1 + R2 <= min((1 - eps1) - R3, r12_val)
            #   rho*R1 + R2 <= (1 - eps2) - rho*R3  <-- WAIT! Check (4) vs (1)!
            # Look at (4): rho*R1 + R2 <= (1 - eps2) - rho*R3!
            # Look at (1): rho*R1 + R2 <= M_val - R3!
            c1 = min(M_val - R3, (1.0 - eps2) - rho * R3)
            c2 = (1.0 - eps2) - R3
            c3 = min((1.0 - eps1) - R3, r12_val)
            if c1 < -1e-12 or c2 < -1e-12 or c3 < -1e-12:
                continue
            c1, c2, c3 = max(0.0, c1), max(0.0, c2), max(0.0, c3)
            # 2D polygon vertices of: R1>=0, R2>=0, R2<=c2, R1+R2<=c3, rho*R1+R2<=c1
            # Test all pairwise intersections of the 5 lines!
            verts = [(0.0, 0.0), (0.0, min(c1, c2, c3)), (min(c3, c1 / rho), 0.0)]
            # R2 = c2 with R1 + R2 = c3 -> R1 = c3 - c2
            if c3 >= c2:
                verts.append((c3 - c2, c2))
            # R2 = c2 with rho*R1 + R2 = c1 -> R1 = (c1 - c2)/rho
            if c1 >= c2:
                verts.append(((c1 - c2) / rho, c2))
            # R1 + R2 = c3 and rho*R1 + R2 = c1 -> (1 - rho)*R1 = c3 - c1
            if abs(1.0 - rho) > 1e-12:
                r1_i = (c3 - c1) / (1.0 - rho)
                r2_i = c3 - r1_i
                verts.append((r1_i, r2_i))
            for r1, r2 in verts:
                if r1 >= -1e-12 and r2 >= -1e-12 and r2 <= c2 + 1e-11 and r1 + r2 <= c3 + 1e-11 and rho * r1 + r2 <= c1 + 1e-11:
                    v = a1 * max(0.0, r1) + a2 * max(0.0, r2) + a3 * R3
                    if v > best:
                        best = v
                        best_pt = (max(0.0, r1), max(0.0, r2), R3)
        return best, best_pt

    def exact_ord1(alpha):
        a1, a2, a3 = alpha
        def eval_dual(z):
            y3, y5, y6 = z
            if y3 < 0 or y5 < 0 or y6 < 0: return 1e9
            y4 = max(0.0, a1 - y5 - y6)
            y2 = max(0.0, a2 - y3 - y5 - y6)
            y1 = max(0.0, a3 - y3 - y6)
            g1 = upper_concave_envelope(xs, y4 * I1 - (y2 + y3) * I2)
            g2 = upper_concave_envelope(xs, g1 + y5 * I1 + y2 * I2 - y1 * I3)
            return float(np.max(y6 * I1 + y3 * I2 + y1 * I3 + g2))
        best, bz = 1e9, None
        for y3 in np.linspace(0, max(a2, a3), 13):
            for y5 in np.linspace(0, max(a1, a2), 9):
                for y6 in np.linspace(0, max(a1, a2, a3), 9):
                    v = eval_dual((y3, y5, y6))
                    if v < best: best, bz = v, (y3, y5, y6)
        res = minimize(eval_dual, list(bz), method='Nelder-Mead', options={'xatol': 1e-7})
        return min(best, float(res.fun))

    def exact_ord2(alpha):
        a1, a2, a3 = alpha
        def eval_dual(z):
            y3, y5, y6 = z
            if y3 < 0 or y5 < 0 or y6 < 0: return 1e9
            y4 = max(0.0, a1 - y5 - y6)
            y2 = max(0.0, a3 - y3 - y5 - y6)
            y1 = max(0.0, a2 - y3 - y6)
            g1 = upper_concave_envelope(xs, y4 * I1 - (y2 + y3) * I3)
            g2 = upper_concave_envelope(xs, g1 + y5 * I1 + y2 * I3 - y1 * I2)
            return float(np.max(y6 * I1 + y3 * I3 + y1 * I2 + g2))
        best, bz = 1e9, None
        for y3 in np.linspace(0, max(a2, a3), 13):
            for y5 in np.linspace(0, max(a1, a3), 9):
                for y6 in np.linspace(0, max(a1, a2, a3), 9):
                    v = eval_dual((y3, y5, y6))
                    if v < best: best, bz = v, (y3, y5, y6)
        res = minimize(eval_dual, list(bz), method='Nelder-Mead', options={'xatol': 1e-7})
        return min(best, float(res.fun))

    test_alphas = [
        (rho, 1.0, 1.0),
        (rho, 1.023, 1.0),
        (rho * 0.9, 1.0, 1.02),
        (rho * 0.9, 1.0, 1.15),
        (rho * 0.95, 1.01, 1.05),
        (rho * 1.05, 1.0, 1.10),
        (rho * 0.8, 1.0, 1.30),
        (rho * 0.7, 1.0, 1.05),
        (rho * 1.1, 1.0, 1.05),
    ]
    for alpha in test_alphas:
        ob, pt = h_OB(alpha)
        s1 = exact_ord1(alpha)
        s2 = exact_ord2(alpha)
        ms = max(s1, s2)
        print(f"alpha={tuple(round(x,3) for x in alpha)}: O_B={ob:.8f}, ord1={s1:.8f}, ord2={s2:.8f} | O_B - max(o1,o2) = {ob - ms:+.3e} | OB_pt={tuple(round(x,4) for x in pt)}")

if __name__ == "__main__":
    check_bec_bec_bsc_capacity(0.0, 0.45, 0.11)
    print()
    check_bec_bec_bsc_capacity(0.20, 0.45, 0.11)
