#!/usr/bin/env python3
"""Independent re-check (claude-opus-5-5, 2026-11-28) of the Shannon-only steps in
attempts/entropic-doubling-constant/2026-11-27-gemini-4-neon.md, Claim 1.

Written from scratch (does not import the gemini scripts). For random laws X1, X2, X0, Y0 on
F_2^n (n = 1, 2, 3) it builds the exact joint law of (X1, X2, X1', X2') and checks, with no
minimality assumption, every identity and inequality the proof feeds into the endgame:
  (1)  s = 2k - I12 + I13
  (2)  d[U1;V1] + d[X1|U1; X2'|V1] + I12 = 2k
  (3)  d[U3;V3] + d[X1|U3; X2|V3]  + I13 = 2k
  (5)  sum_z P(z) d[U1|z; V3|z] <= I12 + 2 I13,         z = (U2, S)
  (6') g <= 3k - I12 - d[U1;V1]                          ("Bound B" before minimality)
  increments used for (4), (P), (Q): <= k, <= k, <= s/2, <= s/2
Then it checks the endgame algebra in exact rational arithmetic.
"""
import itertools
from fractions import Fraction
import numpy as np

LOG = np.log2


def H(p):
    p = np.asarray(p, float).ravel()
    p = p[p > 1e-300]
    return float(-(p * LOG(p)).sum())


def conv(p, q):
    """law of X+Y (XOR) for independent X~p, Y~q on {0..m-1}."""
    m = len(p)
    out = np.zeros(m)
    for a in range(m):
        if p[a] == 0:
            continue
        for b in range(m):
            out[a ^ b] += p[a] * q[b]
    return out


def dist(p, q):
    return H(conv(p, q)) - 0.5 * H(p) - 0.5 * H(q)


def cond_dist_diag(joint):
    """joint[z, a, b] = P(Z=z, A=a, B=b); returns sum_z P(z) d[A|z ; B|z] (fresh independent copies)."""
    tot = 0.0
    for z in range(joint.shape[0]):
        pz = joint[z].sum()
        if pz <= 0:
            continue
        pa = joint[z].sum(axis=1) / pz
        pb = joint[z].sum(axis=0) / pz
        tot += pz * dist(pa, pb)
    return tot


def cond_dist_indep(jA, jB):
    """jA[z,a] = P(Z=z, A=a), jB[w,b]; (A,Z) indep of (B,W): E_{z,w} d[A|z; B|w]."""
    tot = 0.0
    for z in range(jA.shape[0]):
        pz = jA[z].sum()
        if pz <= 0:
            continue
        for w in range(jB.shape[0]):
            pw = jB[w].sum()
            if pw <= 0:
                continue
            tot += pz * pw * dist(jA[z] / pz, jB[w] / pw)
    return tot


def cond_ref_dist(jA, r):
    """jA[z,a]; reference R ~ r independent: E_z d[A|z ; R]."""
    tot = 0.0
    for z in range(jA.shape[0]):
        pz = jA[z].sum()
        if pz > 0:
            tot += pz * dist(jA[z] / pz, r)
    return tot


def check(n, rng, conc):
    m = 2 ** n
    p1, p2, p0, q0 = (rng.dirichlet(conc * np.ones(m)) for _ in range(4))
    # joint of (x1, x2, x1p, x2p)
    J = np.einsum('a,b,c,d->abcd', p1, p2, p1, p2)
    idx = np.arange(m)
    A, B, C, D = np.meshgrid(idx, idx, idx, idx, indexing='ij')
    U1, V1 = A ^ B, C ^ D          # X1+X2, X1'+X2'
    U2, V2 = A ^ D, B ^ C          # X1+X2', X2+X1'
    U3, V3 = A ^ C, B ^ D          # X1+X1', X2+X2'
    S = U1 ^ V1

    def law(*vars_):
        shape = (m,) * len(vars_)
        out = np.zeros(shape)
        np.add.at(out, tuple(v.ravel() for v in vars_), J.ravel())
        return out

    k = dist(p1, p2)
    s = dist(p1, p1) + dist(p2, p2)
    Hc = lambda *v: H(law(*v))
    I12 = Hc(U1, S) + Hc(U2, S) - Hc(U1, U2, S) - Hc(S)
    I13 = Hc(U1, S) + Hc(U3, S) - Hc(U1, U3, S) - Hc(S)
    dU1V1 = Hc(S) - Hc(U1)                       # U1, V1 iid
    dU3V3 = Hc(S) - 0.5 * Hc(U3) - 0.5 * Hc(V3)
    jX1U1 = law(U1, A)                           # [u1, x1]
    jX2pV1 = law(V1, D)                          # [v1, x2']
    dfib1 = cond_dist_indep(jX1U1, jX2pV1)
    jX1U3 = law(U3, A)
    jX2V3 = law(V3, B)
    dfib3 = cond_dist_indep(jX1U3, jX2V3)
    res = {}
    res['id1'] = s - (2 * k - I12 + I13)
    res['id2'] = dU1V1 + dfib1 + I12 - 2 * k
    res['id3'] = dU3V3 + dfib3 + I13 - 2 * k
    # (5): conditional on z = (U2, S), pair (U1, V3)
    Z = U2 * m + S
    jZ = np.zeros((m * m, m, m))
    np.add.at(jZ, (Z.ravel(), U1.ravel(), V3.ravel()), J.ravel())
    res['bsg'] = cond_dist_diag(jZ) - (I12 + 2 * I13)        # want <= 0
    # Bound B: g = (d[U1|Z; X0] - d[X1;X0]) + (d[V3|Z; Y0] - d[X2;Y0])
    jU1Z = jZ.sum(axis=2)
    jV3Z = jZ.sum(axis=1)
    g = (cond_ref_dist(jU1Z, p0) - dist(p1, p0)) + (cond_ref_dist(jV3Z, q0) - dist(p2, q0))
    res['boundB'] = g - (3 * k - I12 - dU1V1)                 # want <= 0
    # increments used in (4), (P), (Q)
    res['inc_U1V1'] = (dist(conv(p1, p2), p0) - dist(p1, p0)) + (dist(conv(p1, p2), q0) - dist(p2, q0)) - k
    res['inc_fib1'] = (cond_ref_dist(jX1U1, p0) - dist(p1, p0)) + (cond_ref_dist(jX2pV1, q0) - dist(p2, q0)) - k
    res['inc_U3V3'] = (dist(conv(p1, p1), p0) - dist(p1, p0)) + (dist(conv(p2, p2), q0) - dist(p2, q0)) - s / 2
    res['inc_fib3'] = (cond_ref_dist(jX1U3, p0) - dist(p1, p0)) + (cond_ref_dist(jX2V3, q0) - dist(p2, q0)) - s / 2
    return res


def endgame_algebra():
    """Exact check: for rational eta in (0, 4 - sqrt 15), nonnegative multipliers turn
    (P) I12 <= 2 eta k, (Q) eta I12 + (1-eta) I13 <= 2 eta k and
    (7) k <= (1-eta) I12 + 2 I13 + (2 eta + eta^2) k into k <= (8 eta - eta^2) k."""
    for eta in [Fraction(1, 10), Fraction(1, 8), Fraction(127, 1000), Fraction(12701, 100000)]:
        cQ = 2 / (1 - eta)
        cP = (1 - 4 * eta + eta * eta) / (1 - eta)
        assert cP > 0 and cQ > 0
        assert cP + cQ * eta == 1 - eta and cQ * (1 - eta) == 2
        total = (cP + cQ) * 2 * eta + 2 * eta + eta * eta
        assert total == 8 * eta - eta * eta
        print(f"  eta={eta}: 8eta-eta^2 = {float(total):.8f} {'< 1 (contradiction)' if total < 1 else '>= 1'}")
    # threshold: 8 eta - eta^2 = 1  <=>  eta = 4 - sqrt(15); C' = 2 + 1/eta = 6 + sqrt(15)
    from decimal import Decimal, getcontext
    getcontext().prec = 40
    r15 = Decimal(15).sqrt()
    eta = 4 - r15
    print(f"  eta* = 4 - sqrt15 = {eta}; 8eta*-eta*^2 = {8*eta - eta*eta}")
    print(f"  C' = 2 + 1/eta* = {2 + 1/eta}  (6 + sqrt15 = {6 + r15});  C'/2 = {(2 + 1/eta)/2}")


if __name__ == '__main__':
    rng = np.random.default_rng(20261128)
    worst = {}
    count = 0
    for n, trials in [(1, 300), (2, 300), (3, 40)]:
        for t in range(trials):
            conc = [0.05, 0.3, 1.0, 5.0][t % 4]
            r = check(n, rng, conc)
            count += 1
            for key, v in r.items():
                worst[key] = max(worst.get(key, -np.inf), v) if not key.startswith('id') else max(worst.get(key, 0.0), abs(v))
    print(f"random tuples checked: {count} (n=1:300, n=2:300, n=3:40; Dirichlet conc 0.05/0.3/1/5)")
    for key in ['id1', 'id2', 'id3']:
        print(f"  max |identity {key}| = {worst[key]:.2e}")
    for key in ['bsg', 'boundB', 'inc_U1V1', 'inc_fib1', 'inc_U3V3', 'inc_fib3']:
        print(f"  max (lhs - rhs) for {key:9s} = {worst[key]:+.3e}   (must be <= 0)")
    print("endgame algebra (exact rationals):")
    endgame_algebra()
