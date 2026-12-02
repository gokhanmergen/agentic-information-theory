"""Deep diagnostic of the 4 remaining NPN classes (tt=7, 25, 27, 30) for
unlayered 3-input noisy circuits!
"""
import numpy as np
from itertools import permutations, product
from scipy.optimize import linprog

def eta_bin(a, b):
    if a > b:
        a, b = b, a
    return (np.sqrt(b * (1.0 - a)) - np.sqrt(a * (1.0 - b))) ** 2

def support_mask(tt, K=3):
    mask = 0
    for i in range(K):
        if any(((tt >> x) & 1) != ((tt >> (x ^ (1 << i))) & 1) for x in range(1 << K)):
            mask |= 1 << i
    return mask

def put_coord_first(tt, fresh_i):
    others = [j for j in range(3) if j != fresh_i]
    new_tt = 0
    for x in range(8):
        b0, b1, b2 = (x >> 0) & 1, (x >> 1) & 1, (x >> 2) & 1
        old_idx = (b0 << fresh_i) | (b1 << others[0]) | (b2 << others[1])
        new_tt |= ((tt >> old_idx) & 1) << x
    return new_tt

def channel_kfresh(tt, d1, d2, fresh_mask):
    p = np.zeros(8)
    fresh_bits = [i for i in range(3) if (fresh_mask >> i) & 1]
    nf = len(fresh_bits)
    for x in range(8):
        val = 0.0
        for e in range(1 << nf):
            w = bin(e).count("1")
            prob = (d2 ** w) * ((1.0 - d2) ** (nf - w))
            x_flip = x
            for bi, bit in enumerate(fresh_bits):
                if (e >> bi) & 1:
                    x_flip ^= (1 << bit)
            if (tt >> x_flip) & 1:
                val += prob
        p[x] = val * (1.0 - d1) + (1.0 - val) * d1
    return p

def prop5b_lower_bound(tt, d1, d2, fresh_mask):
    """Exact 1-bit sensitivity lower bound on sum_A alpha_A * weight(A)
    for channel with fresh_mask having BSC(d2) input noise + BSC(d1) output noise.
    For each coordinate j in {0,1,2}, maximize over deterministic settings u_{-j}
    of the other 2 bits the binary-channel SDPI eta_bin(p(0, u_{-j}), p(1, u_{-j})).
    """
    p = channel_kfresh(tt, d1, d2, fresh_mask)
    eta2 = (1.0 - 2 * d2) ** 2
    lb = 0.0
    per_coord = []
    for j in range(3):
        best = 0.0
        for x in range(8):
            if (x >> j) & 1:
                continue
            e = eta_bin(p[x], p[x ^ (1 << j)])
            if e > best:
                best = e
        w = 1.0 if ((fresh_mask >> j) & 1) else eta2
        per_coord.append((best, w, best * w))
        lb += best * w
    return lb, per_coord

def solve_mixture_lp(tt, d1, d2, fresh_mask, grid_n=40):
    p = channel_kfresh(tt, d1, d2, fresh_mask)
    eta2 = (1.0 - 2 * d2) ** 2
    grid = sorted(set(list(np.linspace(0, 1, grid_n + 1)) + list(p) + [d1, 1 - d1]))
    cols, costs = [], []
    for c in [0.0, 1.0]:
        cols.append(np.full(8, c))
        costs.append(0.0)
    for f in range(1, 255):
        m = support_mask(f, 3)
        w = sum(1.0 if ((fresh_mask >> j) & 1) else eta2 for j in range(3) if (m >> j) & 1)
        vec = np.array([(f >> x) & 1 for x in range(8)], dtype=float)
        for i in range(len(grid)):
            for j in range(i + 1, len(grid)):
                a, b = grid[i], grid[j]
                cols.append(a + (b - a) * vec)
                costs.append(w * eta_bin(a, b))
    A_eq = np.vstack([np.array(cols).T, np.ones((1, len(cols)))])
    res = linprog(np.array(costs), A_eq=A_eq, b_eq=np.append(p, 1.0), bounds=(0, None), method="highs")
    return res.fun

def main():
    # Test at Evans-Schulman threshold delta_ES = (1 - 1/sqrt(3))/2 ~ 0.211324865
    delta = (1.0 - 1.0 / np.sqrt(3.0)) / 2.0
    d2 = 0.089
    rho = 1.0 - 2 * delta
    rho2 = 1.0 - 2 * d2
    rho1 = rho / rho2
    d1 = (1.0 - rho1) / 2.0
    print(f"At delta_ES = {delta:.6f}, d1={d1:.6f}, d2={d2:.6f}, eta={rho**2:.6f} (3*eta=1.000000)")
    print()

    for tt in [7, 25, 27, 30]:
        bits = [(tt >> x) & 1 for x in range(8)]
        print(f"=== NPN class tt={tt:2d} (0x{tt:02x}) truth table (x0+2x1+4x2): {bits} ===")
        # Show for each fresh coordinate j in {0,1,2} (1-fresh) and each pair (2-fresh)
        for j in range(3):
            fm = 1 << j
            lb, pc = prop5b_lower_bound(tt, d1, d2, fm)
            lp = solve_mixture_lp(tt, d1, d2, fm, grid_n=25)
            # Also check which settings u_{-j} have dependence on x_j
            sens = [sum(1 for x in range(8) if not ((x >> c) & 1) and ((tt >> x) & 1) != ((tt >> (x ^ (1 << c))) & 1)) for c in range(3)]
            print(f"  1-fresh (coord {j}, sens={sens}): Prop5b_LB={lb:.6f} {[round(t[2],4) for t in pc]} | MixLP={lp:.6f}")
        for fm in [3, 5, 6]:
            lb, pc = prop5b_lower_bound(tt, d1, d2, fm)
            lp = solve_mixture_lp(tt, d1, d2, fm, grid_n=25)
            print(f"  2-fresh (mask {fm:03b}): Prop5b_LB={lb:.6f} | MixLP={lp:.6f}")
        print()

if __name__ == "__main__":
    main()
