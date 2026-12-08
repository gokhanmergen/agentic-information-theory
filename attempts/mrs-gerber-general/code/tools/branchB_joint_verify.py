#!/usr/bin/env python3
"""C4-B verification (independent code path, float64): for a sample of
enclosure cells (all worst cells + random sample), compute point values
of S at cell midpoints via DIRECT mu (sums of sin/cos log p, no series,
no log-mean) and check they lie inside the enclosure intervals. Also
re-checks the two kappa routes against direct mu at the worst cells,
and re-checks the C4-A necessary-condition algebra (sin-sum identity)
at random triangle points."""
import json, math, random, sys
import numpy as np
sys.path.insert(0, "tools")
from joint_common import r_of_u, h_scalar, CORNERS, V_CORNER
from branchC_validated import I, Atilde_I, Btilde_I  # noqa: E402  (series route)

PI3 = math.pi / 3.0

def kappa_logmean(r, th):
    """Float64 log-mean kappa (same formulas as the enclosure, scalar)."""
    c = [math.cos(th - 2 * math.pi * j / 3) for j in range(3)]
    A, B, Cc = 1 + 2 * r * c[2], 1 + 2 * r * c[1], 1 + 2 * r * c[0]

    def lm(X, Y):
        return (Y - X) / (math.log(Y) - math.log(X)) if abs(Y - X) > 1e-15 else X
    LAB, LBC = lm(A, B), lm(B, Cc)
    Bt = 2 * r * math.sqrt(3) * (c[0] * math.sin(PI3 - th) / LBC
                                 - c[2] * math.sin(th) / LAB)
    return math.sqrt(3) * (1 / LAB - 1 / LBC) / (Bt * math.sin(PI3 + th))

def mu_direct(r, th):
    S = C = 0.0
    for j in range(3):
        ph = th - 2 * math.pi * j / 3
        p = (1 + 2 * r * math.cos(ph)) / 3.0
        S += math.sin(ph) * math.log(p)
        C += math.cos(ph) * math.log(p)
    return S / C

def kappa_direct(r, th):
    return abs(mu_direct(r, th)) / ((r / 2.0) * math.sin(3 * th))

def S_point(u, thP, thQ):
    rP, rQ = r_of_u(u, thP), r_of_u(V_CORNER, thQ)
    R, Phi = rP * rQ, thP + thQ
    kR, kP, kQ = kappa_direct(R, Phi), kappa_direct(rP, thP), kappa_direct(rQ, thQ)
    return rP * kR / kQ + rQ * kR / kP, (kR, kP, kQ, rP, rQ, R)

def kappa_series_point(r, th):
    x = I(math.cos(3 * th))
    At = Atilde_I(I(r), x, 2 * r)
    Bt = Btilde_I(I(r), x, 2 * r)
    return 2 * (-(At.lo + At.hi) / 2) / (r * (Bt.lo + Bt.hi) / 2)

with open("results/cycle4/branchB_joint_enclosure.json") as f:
    enc = json.load(f)
delta = enc["delta"]
random.seed(42)
ok = True
for pt in enc["points"]:
    u = pt["u"]
    cells = pt["cells"]
    by_ij = {(c["i"], c["j"]): k for k, c in enumerate(cells)}
    worst = pt["worst"]
    # check ALL worst-cell candidates + 60 random cells per corner
    idx = {by_ij[(worst[0], worst[1])]}
    idx |= set(random.sample(range(len(cells)), 60))
    n_in = 0
    for k in idx:
        c = cells[k]
        # off-centre interior point: the cell midpoint can sit exactly on
        # Phi=pi/3 (worst cells have i+j=N-1), where kappa_direct is 0/0
        # in float64; (0.37,0.61) keeps Phi<pi/3 and stays in the cell.
        thP = (c["i"] + 0.37) * delta
        thQ = (c["j"] + 0.61) * delta
        s, (kR, kP, kQ, rP, rQ, R) = S_point(u, thP, thQ)
        inside = c["S_lo"] - 1e-9 <= s <= c["S_hi"] + 1e-9
        ok = ok and inside
        n_in += inside
        if (c["i"], c["j"]) == (worst[0], worst[1]):
            # kappa routes vs direct at the worst cell midpoint
            ks_R = kappa_series_point(R, thP + thQ)
            ks_P = kappa_series_point(rP, thP)
            kl_Q = kappa_logmean(rQ, thQ)
            print(f"u={u} worst cell ({c['i']},{c['j']}): S_pt={s:.6f} in "
                  f"[{c['S_lo']:.6f},{c['S_hi']:.6f}] ? {inside}")
            print(f"   kappa_R: series={ks_R:.6f} direct={kR:.6f}; "
                  f"kappa_P: series={ks_P:.6f} direct={kP:.6f}; "
                  f"kappa_Q: logmean={kl_Q:.6f} direct={kQ:.6f}")
    print(f"u={u}: {n_in}/{len(idx)} sampled midpoint S values inside enclosures")

# --- C4-A Prop 2 spot-check: analytic gradient sign formula vs finite
# differences of J at random interior points (away from Phi=pi/3).
# dJ/dthP = -h1(R,Phi)*rP*rQ*(mu(R,Phi)-mu_P); h1=-(2/3)*C, C>0.
print("Prop 2 gradient check (FD of J in bits vs sign formula in nats/ln2):")
for u in CORNERS:
    for thP, thQ in [(0.3, 0.2), (0.8, 0.1), (0.1, 0.9), (0.5, 0.4)]:
        e = 1e-6

        def J(a, b):
            return h_scalar(r_of_u(u, a) * r_of_u(V_CORNER, b), a + b)

        dP_fd = (J(thP + e, thQ) - J(thP - e, thQ)) / (2 * e)
        rP, rQ = r_of_u(u, thP), r_of_u(V_CORNER, thQ)
        R, Phi = rP * rQ, thP + thQ
        muR, muP = mu_direct(R, Phi), mu_direct(rP, thP)
        # h1(R,Phi) = -(2/3)*C, C = sum cos_j ln p_j (nats); dJ/dthP =
        # -h1*rP*rQ*(muR-muP) in nats; /ln2 for bits.
        Cn = sum(math.cos(Phi - 2 * math.pi * j / 3) *
                 math.log((1 + 2 * R * math.cos(Phi - 2 * math.pi * j / 3)) / 3)
                 for j in range(3))
        dP_formula = (2 / 3) * Cn * rP * rQ * (muR - muP) / math.log(2)
        print(f"  u={u} ({thP},{thQ}): FD={dP_fd:.6e} formula={dP_formula:.6e} "
              f"rel.diff={abs(dP_fd - dP_formula) / max(abs(dP_fd), 1e-12):.2e} "
              f"sign agree: {np.sign(dP_fd) == np.sign(dP_formula)}")
print("ALL INSIDE" if ok else "FAILURE: some midpoint outside its enclosure")
