#!/usr/bin/env python3
r"""Independent rigorous re-check of gemini-4-neon oscillator certificates (audit 2026-12-02).

Written from scratch by the auditor; it imports NOTHING from gemini's code
(verify_iv.py, dd_bosonic.py, fast_bosonic.py, ...).  Arithmetic: Arb ball
arithmetic via python-flint (pip install python-flint==0.9.0), plus numpy only
to produce an untrusted float64 starting point for the eigenvectors.

Pipeline
--------
1. Channel parameters are derived from the Pauli weights of the *qubit* channel
   (not typed in): Bloch multipliers lambda_X, lambda_Y, lambda_Z; the pole is
   the axis whose multiplier differs (any axis for depolarizing); transverse
   multiplier a, pole multiplier b.  The two-way LAN limit is the
   phase-insensitive Gaussian channel with power gain G = a^2/b and vacuum
   output mean N0 = (1-b)/(2b), realised as Amp_g o Loss_tau with
   g = (1+b)/(2b), tau = 2a^2/(1+b).
2. Output of D_L o Phi on the purification sum_{i,s} z_{is}|i>_R|s>/sqrt(Z):
   Loss step then amplifier step, diagonal by diagonal (r - c = s - t),
   all in Arb balls (prec bits configurable).  The R-marginal of the flag block
   is rho_R - Tr_B(retained RB) (exact; captures the whole infinite tail).
   All four (i,j) pairs are computed independently; Hermiticity of the result is
   checked (ball overlap), not assumed.
3. Block structure: connected components of the structurally-nonzero pattern
   (never assumed from a modulus).
4. Eigenvalues: float64 eigh start, Ogita-Aishima refinement in Arb midpoints
   (untrusted), then a rigorous bound derived independently:
      U exact (midpoints), D exact, G = U^T U, delta >= ||G - I||_2,
      R = M U - U D (ball), V = U P^{-1}, P = G^{1/2},
      V^T M V - D = (P D - D P) P^{-1} + V^T R P^{-1},
      ||P - I|| <= theta := delta/(1+sqrt(1-delta)),
      eps = (||R||_F + 2 theta ||D||_2) / sqrt(1 - delta),
   so by Weyl |lambda_k(M) - d_k| <= eps (both sorted).
5. Entropy of each eigenvalue interval (intersected with [0,1]) by concavity of
   -x log2 x; I_c = S(B_ret) + h(p_e) - S(RB_ret) - S(R_tail)  (bits).
6. Extra checks: Kraus completeness and first/second moments of the constructed
   bosonic channel against (G, Y) (floating point, large cutoff), and a float
   cross-check of the matrix entries against the *opposite* ordering
   Loss_{tau'} o Amp_{g'} of the same Gaussian channel.
"""

import argparse
import json
import sys
import time
from fractions import Fraction
from math import comb

import numpy as np

DEBUG = False

try:
    from flint import arb, arb_mat, ctx
except ImportError:  # pragma: no cover
    sys.exit("python-flint is required: pip install python-flint==0.9.0")


# ---------------------------------------------------------------------------
# 1. channel parameters from Pauli weights
# ---------------------------------------------------------------------------

def pauli_weights(channel, p):
    if channel == "twopauli":   # N_p = (1-p) rho + p/2 (X rho X + Z rho Z)
        return (1 - p, p / 2, Fraction(0), p / 2)
    if channel == "depol":      # D_p = (1-p) rho + p/3 (X rho X + Y rho Y + Z rho Z)
        return (1 - p, p / 3, p / 3, p / 3)
    raise ValueError(channel)


def lan_parameters(w):
    wI, wX, wY, wZ = w
    lam = {"X": wI + wX - wY - wZ, "Y": wI - wX + wY - wZ, "Z": wI - wX - wY + wZ}
    pole = None
    for P in "XYZ":
        others = [lam[Q] for Q in "XYZ" if Q != P]
        if others[0] == others[1]:
            pole = P
            break
    if pole is None:
        raise ValueError("not phase-covariant about any Pauli axis")
    b = lam[pole]
    a = [lam[Q] for Q in "XYZ" if Q != pole][0]
    if not (0 < b < 1 and a >= 0):
        raise ValueError("need 0 < b < 1, a >= 0")
    G = a * a / b
    N0 = (1 - b) / (2 * b)
    Y = 2 * N0 + 1 - G
    g = (1 + b) / (2 * b)
    tau = 2 * a * a / (1 + b)
    assert g * tau == G and g - 1 == N0 and 0 < tau <= 1 and g >= 1
    assert g * (1 - tau) + (g - 1) == Y      # Amp_g o Loss_tau has noise Y
    return dict(lam=lam, pole=pole, a=a, b=b, G=G, Y=Y, N0=N0, g=g, tau=tau)


# ---------------------------------------------------------------------------
# 2. Kraus amplitudes and output blocks in Arb
# ---------------------------------------------------------------------------

def frac_arb(f):
    return arb(f.numerator) / arb(f.denominator)


def amplitude_tables(tau, g, size, L):
    """loss[s][l] = <s-l|K_l|s>,  amp[h][k] = <h+k|B_k|h> (h+k < L)."""
    st, sl = frac_arb(tau).sqrt(), frac_arb(1 - tau).sqrt()
    ig = frac_arb(1 / g)
    sig, sk = ig.sqrt(), frac_arb(1 - 1 / g).sqrt()
    pst, psl = [arb(1)], [arb(1)]
    for _ in range(size):
        pst.append(pst[-1] * st)
        psl.append(psl[-1] * sl)
    psig, psk = [arb(1)], [arb(1)]
    for _ in range(max(size, L) + 2):
        psig.append(psig[-1] * sig)
        psk.append(psk[-1] * sk)
    loss = [[arb(comb(s, l)).sqrt() * pst[s - l] * psl[l] for l in range(s + 1)]
            for s in range(size)]
    amp = [[arb(comb(h + k, k)).sqrt() * psig[h + 1] * psk[k] for k in range(L - h)]
           if h < L else [] for h in range(size)]
    return loss, amp


def build_output(par, rows, L):
    """Return dict with RB (rank*L x rank*L arb entries + mask), rhoR, etc."""
    rank, size = len(rows), len(rows[0])
    for row in rows:
        if len(row) != size:
            raise ValueError("ragged")
        for re, im in row:
            if im != 0:
                raise ValueError("this checker handles real amplitudes only")
    z = [[re for re, _ in row] for row in rows]
    Z = sum(x * x for row in z for x in row)
    Zb = arb(Z)
    supp = [[s for s in range(size) if z[i][s] != 0] for i in range(rank)]
    loss, amp = amplitude_tables(par["tau"], par["g"], size, L)

    # rho_R exactly (rational)
    rhoR = [[Fraction(sum(z[i][s] * z[j][s] for s in range(size)), Z) for j in range(rank)]
            for i in range(rank)]

    # Loss step: for each (i,j) and diagonal d=s-t, y[(i,j,d)][a] = sum_l L_{s,l} L_{t,l} x_{st}
    ystore = {}
    for i in range(rank):
        for j in range(rank):
            for s in supp[i]:
                for t in supp[j]:
                    d = s - t
                    x = arb(z[i][s] * z[j][t]) / Zb
                    vec = ystore.setdefault((i, j, d), {})
                    for l in range(min(s, t) + 1):
                        a = s - l
                        term = loss[s][l] * loss[t][l] * x
                        vec[a] = vec[a] + term if a in vec else term

    # Amp step per d: out[r] = sum_a amp[a][r-a] amp[a-d][r-a] y[a], r < L, c = r - d < L
    n = rank * L
    RB = {}
    ds = sorted({d for (_, _, d) in ystore})
    for d in ds:
        keys = [k for k in ystore if k[2] == d]
        a_all = sorted({a for k in keys for a in ystore[k]})
        if not a_all:
            continue
        r_lo, r_hi = max(0, d), min(L - 1, L - 1 + d)
        rs = list(range(max(r_lo, a_all[0]), r_hi + 1))
        if not rs:
            continue
        # Gamma[r, a] matrix (len(rs) x len(a_all)) then multiply with Y (len(a_all) x len(keys))
        Gam = arb_mat(len(rs), len(a_all))
        for ri, r in enumerate(rs):
            c = r - d
            for ai, a in enumerate(a_all):
                if a > r:
                    break
                b = a - d
                if b < 0 or c < b:
                    continue
                Gam[ri, ai] = amp[a][r - a] * amp[b][c - b]
        Ymat = arb_mat(len(a_all), len(keys))
        for ki, k in enumerate(keys):
            for ai, a in enumerate(a_all):
                if a in ystore[k]:
                    Ymat[ai, ki] = ystore[k][a]
        Out = Gam * Ymat
        for ki, (i, j, _) in enumerate(keys):
            for ri, r in enumerate(rs):
                c = r - d
                RB[(i * L + r, j * L + c)] = Out[ri, ki]
    return dict(rank=rank, size=size, L=L, RB=RB, rhoR=rhoR, Z=Z, supp=supp)


# ---------------------------------------------------------------------------
# 3./4. blocks, eigenvalue enclosures
# ---------------------------------------------------------------------------

def components(n, keys):
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for (u, v) in keys:
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
    comp = {}
    for x in range(n):
        comp.setdefault(find(x), []).append(x)
    return list(comp.values())


def mid_float(x):
    return float(x.mid())


def _clusters(lamf, thr):
    order = sorted(range(len(lamf)), key=lambda k: lamf[k])
    groups, cur = [], [order[0]]
    for k in order[1:]:
        if abs(lamf[k] - lamf[cur[-1]]) <= thr:
            cur.append(k)
        else:
            groups.append(cur)
            cur = [k]
    groups.append(cur)
    return [g for g in groups if len(g) > 1]


def _newton_schulz(X, I3, steps=2):
    for _ in range(steps):
        X = (X * (I3 - X.transpose() * X)).mid() * arb(0.5)
        X = X.mid()
    return X


def ogita_aishima(Mmid, X, iters=10):
    """Untrusted refinement of approximate eigenvectors X (arb_mat, midpoints).
    Each sweep: Newton-Schulz re-orthonormalisation, first-order (Jacobi/Ogita-
    Aishima-type) rotation for well-separated Ritz pairs, and a scale-aware
    float64 eigh rotation inside clusters of near-equal Ritz values (so tiny
    eigenvalues are resolved at their own scale).  Output is only a witness;
    rigour comes from the residual bound in eig_enclosure."""
    n = Mmid.nrows()
    I3 = arb_mat(n, n)
    for k in range(n):
        I3[k, k] = arb(3)
    normM = sum(abs(mid_float(Mmid[k, k])) for k in range(n)) + 1e-300  # PSD: ||M|| <= tr M
    for it in range(iters):
        X = _newton_schulz(X, I3)
        S = (X.transpose() * Mmid * X).mid()
        Sf = np.array([[mid_float(S[p, q]) for q in range(n)] for p in range(n)])
        lam = [S[k, k] for k in range(n)]
        lamf = [mid_float(v) for v in lam]
        off = np.sqrt(np.sum((Sf - np.diag(np.diag(Sf))) ** 2))
        thr = 2 * off + 1e-60 * normM
        if DEBUG:
            print(f"      sweep {it}: off={off:.3e} thr={thr:.3e}")
        E = arb_mat(n, n)
        for p in range(n):
            for q in range(n):
                if p != q and abs(lamf[q] - lamf[p]) > thr:
                    E[p, q] = S[p, q] / (lam[q] - lam[p])
        X = (X + X * E.mid()).mid()
        X = _newton_schulz(X, I3)
        S = (X.transpose() * Mmid * X).mid()
        lamf = [mid_float(S[k, k]) for k in range(n)]
        for grp in _clusters(lamf, thr):
            Sc = np.array([[mid_float(S[p, q]) for q in grp] for p in grp])
            sc = np.max(np.abs(Sc))
            if sc == 0:
                continue
            _, Q = np.linalg.eigh(0.5 * (Sc + Sc.T) / sc)
            Xc = arb_mat([[X[p, q] for q in grp] for p in range(n)])
            Xc = (Xc * arb_mat([[arb(float(Q[a, b])) for b in range(len(grp))]
                                for a in range(len(grp))])).mid()
            for b, q in enumerate(grp):
                for p in range(n):
                    X[p, q] = Xc[p, b]
    return _newton_schulz(X, I3, steps=3)


def frob_upper(A):
    acc = arb(0)
    for p in range(A.nrows()):
        for q in range(A.ncols()):
            v = A[p, q]
            acc += v.abs_upper() ** 2
    return acc.sqrt().upper()


def eig_enclosure(M, iters=10):
    """M: arb_mat symmetric (balls).  Returns (list of (lo, hi) arb point bounds, eps)."""
    n = M.nrows()
    if n == 1:
        return [M[0, 0]], arb(0)
    Mmid = M.mid()
    Mf = np.array([[mid_float(Mmid[p, q]) for q in range(n)] for p in range(n)])
    Mf = 0.5 * (Mf + Mf.T)
    _, Uf = np.linalg.eigh(Mf)
    X = arb_mat([[arb(float(Uf[p, q])) for q in range(n)] for p in range(n)])
    X = ogita_aishima(Mmid, X, iters)
    U = X.mid()                                   # exact point matrix
    Dm = (U.transpose() * Mmid * U).mid()
    d = [Dm[k, k].mid() for k in range(n)]        # exact points
    Dmat = arb_mat(n, n)
    for k in range(n):
        Dmat[k, k] = d[k]
    I = arb_mat(n, n)
    for k in range(n):
        I[k, k] = arb(1)
    delta = frob_upper(U.transpose() * U - I)     # >= ||U^T U - I||_2 (rigorous)
    if not delta < 1:
        raise ArithmeticError("delta >= 1")
    Rn = frob_upper(M * U - U * Dmat)             # rigorous: M balls contain exact M
    theta = delta / (1 + (1 - delta).sqrt())
    dnorm = max(abs(x) for x in d)
    eps = ((Rn + 2 * theta * dnorm) / (1 - delta).sqrt()).upper()
    return [arb(x) for x in d], eps


def eta_bounds(lo, hi):
    """Rigorous [min, max] of -x log2 x over [lo, hi] subset [0,1]; returns arb pair."""
    ln2 = arb(2).log()

    def eta(x):
        if x == 0:
            return arb(0)
        x = arb(x)
        return -x * x.log() / ln2
    e_lo, e_hi = eta(lo), eta(hi)
    mn = e_lo.lower() if e_lo.lower() < e_hi.lower() else e_hi.lower()
    inv_e = arb(-1).exp()
    if hi < inv_e.lower():
        mx = e_hi.upper()                       # increasing on [0,1/e]
    elif lo > inv_e.upper():
        mx = e_lo.upper()                       # decreasing on [1/e,1]
    else:
        mx = (inv_e / ln2).upper()              # peak value 1/(e ln 2)
    return mn, mx


def entropy_interval(centres, eps):
    lo_sum, hi_sum = arb(0), arb(0)
    for c in centres:
        lo = (c - eps).lower()
        hi = (c + eps).upper()
        lo = arb(0) if lo < 0 else lo
        hi = arb(1) if hi > 1 else hi
        if lo > hi:
            raise ArithmeticError("eigenvalue enclosure misses [0,1]")
        mn, mx = eta_bounds(lo, hi)
        lo_sum += mn
        hi_sum += mx
    return lo_sum, hi_sum


def entropy_of_ball(x):
    lo = x.lower()
    hi = x.upper()
    lo = arb(0) if lo < 0 else lo
    hi = arb(1) if hi > 1 else hi
    return eta_bounds(lo, hi)


# ---------------------------------------------------------------------------
# 6. floating-point sanity checks of the channel
# ---------------------------------------------------------------------------

def float_channel_checks(par, size_probe=(0, 1, 5, 40), Lbig=2500):
    tau, g = float(par["tau"]), float(par["g"])
    G, Y = float(par["G"]), float(par["Y"])
    out = []
    from math import lgamma, log, exp

    def lossamp(s, l):
        return exp(0.5 * (lgamma(s + 1) - lgamma(l + 1) - lgamma(s - l + 1))
                   + 0.5 * (s - l) * log(tau) + (0.5 * l * log(1 - tau) if l else 0.0))

    def ampamp(h, k):
        return exp(0.5 * (lgamma(h + k + 1) - lgamma(h + 1) - lgamma(k + 1))
                   - 0.5 * (h + 1) * log(g) + (0.5 * k * log(1 - 1 / g) if k else 0.0))

    for s in size_probe:
        # photon number distribution of Phi(|s><s|)
        P = np.zeros(Lbig)
        for l in range(s + 1):
            w = lossamp(s, l) ** 2
            h = s - l
            for k in range(Lbig - h):
                P[h + k] += w * ampamp(h, k) ** 2
        tot = P.sum()
        mean = (np.arange(Lbig) * P).sum()
        out.append((s, tot, mean, G * s + (G + Y - 1) / 2))
    # first moment: <a> on (|s>+|s+1>)/sqrt2, exact relation <a>_out = sqrt(G) <a>_in
    s = 7
    acc = 0.0
    for l in range(s + 1):
        h = s - l                    # from |s>, lost l -> |h>; from |s+1>, lost l -> |h+1>
        c = lossamp(s, l) * lossamp(s + 1, l)
        for k in range(Lbig - h - 2):
            # <h+k| a |h+1+k>  contribution: amp(h,k) amp(h+1,k) sqrt(h+k+1)
            acc += c * ampamp(h, k) * ampamp(h + 1, k) * np.sqrt(h + k + 1)
    a_in = np.sqrt(s + 1) / 2        # Tr(a rho) = Re part, rho=(|s>+|s+1>)(..)/2 -> <s|a|s+1>/2
    out.append(("first-moment ratio", acc / 2 / a_in, np.sqrt(G)))
    return out


def reverse_order_crosscheck(par, rows, L, n_entries=40, H=1400, seed=1):
    """Float check: entries of Phi(|s><t|) via Loss_{tau'} o Amp_{g'} (other ordering)."""
    from math import lgamma, log, exp
    G, Y = float(par["G"]), float(par["Y"])
    taup = (G + 1 - Y) / 2
    gp = G / taup
    if not (0 < taup <= 1 and gp >= 1):
        return None
    tau, g = float(par["tau"]), float(par["g"])

    def la(t_, s, l):
        return exp(0.5 * (lgamma(s + 1) - lgamma(l + 1) - lgamma(s - l + 1))
                   + 0.5 * (s - l) * log(t_) + (0.5 * l * log(1 - t_) if l else 0.0))

    def aa(g_, h, k):
        return exp(0.5 * (lgamma(h + k + 1) - lgamma(h + 1) - lgamma(k + 1))
                   - 0.5 * (h + 1) * log(g_) + (0.5 * k * log(1 - 1 / g_) if k else 0.0))
    rng = np.random.default_rng(seed)
    worst = 0.0
    for _ in range(n_entries):
        s = int(rng.integers(0, 60)); t = int(rng.integers(max(0, s - 6), s + 7)); t = max(t, 0)
        d = s - t
        r = int(rng.integers(max(0, d), min(L, 80)))
        c = r - d
        if c < 0:
            continue
        # order 1: Amp_g o Loss_tau
        v1 = 0.0
        for l in range(min(s, t) + 1):
            a, b = s - l, t - l
            if r >= a and c >= b:
                v1 += la(tau, s, l) * la(tau, t, l) * aa(g, a, r - a) * aa(g, b, c - b)
        # order 2: Loss_tau' o Amp_g'
        v2 = 0.0
        for k in range(H):
            a, b = s + k, t + k
            lr, lc = a - r, b - c
            if lr < 0 or lc < 0 or lr != lc:
                continue
            v2 += aa(gp, s, k) * aa(gp, t, k) * la(taup, a, lr) * la(taup, b, lc)
        worst = max(worst, abs(v1 - v2) / max(abs(v1), 1e-300))
    return taup, gp, worst


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cert")
    ap.add_argument("--channel", choices=["twopauli", "depol"], required=True)
    ap.add_argument("--prec", type=int, default=320)
    ap.add_argument("--iters", type=int, default=10)
    ap.add_argument("--p-override", default=None,
                    help="evaluate the same state at another rational p, e.g. 2629/10000")
    ap.add_argument("--skip-float-checks", action="store_true")
    ap.add_argument("--debug", action="store_true")
    args = ap.parse_args()
    global DEBUG
    DEBUG = args.debug
    ctx.prec = args.prec
    t0 = time.time()
    cert = json.load(open(args.cert))
    p = Fraction(*cert["p"]) if args.p_override is None else Fraction(args.p_override)
    L = cert["output_levels"]
    rows = cert["amplitudes"]
    par = lan_parameters(pauli_weights(args.channel, p))
    print(f"cert={args.cert}\nchannel={args.channel} p={p} ({float(p):.10f})  L={L}  "
          f"rank={len(rows)} input_levels={len(rows[0])}")
    print(f"Bloch multipliers {dict((k, str(v)) for k, v in par['lam'].items())}; pole={par['pole']}; "
          f"a={par['a']} b={par['b']}")
    print(f"G={par['G']} ({float(par['G']):.12f})  Y={par['Y']} ({float(par['Y']):.12f})  "
          f"tau={par['tau']}  g={par['g']}")
    if not args.skip_float_checks:
        for item in float_channel_checks(par):
            print("  channel check:", item)
        print("  reverse-order (Loss o Amp) float cross-check (tau', g', worst rel diff):",
              reverse_order_crosscheck(par, rows, L))

    data = build_output(par, rows, L)
    rank = data["rank"]
    n = rank * L
    RB = data["RB"]
    print(f"built RB entries: {len(RB)} in {time.time()-t0:.1f}s")
    # Hermiticity check (computed independently for (i,j) and (j,i))
    herm_bad = 0
    for (u, v), val in RB.items():
        w = RB.get((v, u))
        if w is None or not val.overlaps(w):
            herm_bad += 1
    print(f"Hermiticity violations: {herm_bad}")
    assert herm_bad == 0

    # R_tail = rho_R - Tr_B(RB_ret)
    Rtail = arb_mat(rank, rank)
    for i in range(rank):
        for j in range(rank):
            acc = frac_arb(data["rhoR"][i][j])
            for r in range(L):
                v = RB.get((i * L + r, j * L + r))
                if v is not None:
                    acc -= v
            Rtail[i, j] = acc
    pe = arb(0)
    for i in range(rank):
        pe += Rtail[i, i]
    print(f"erasure prob p_e = {pe.str(12, radius=True)}")

    # blocks of RB and of B = Tr_R RB
    comps = components(n, RB.keys())
    Bent = {}
    for (u, v), val in RB.items():
        i, r = divmod(u, L)
        j, c = divmod(v, L)
        if i == j:
            Bent[(r, c)] = Bent[(r, c)] + val if (r, c) in Bent else val
    bcomps = components(L, Bent.keys())
    print(f"RB components sizes: {sorted(len(c) for c in comps)[-6:]} (count {len(comps)}); "
          f"B components sizes: {sorted(len(c) for c in bcomps)[-6:]} (count {len(bcomps)})")

    def block_entropy(entries, comp):
        idx = {x: k for k, x in enumerate(comp)}
        M = arb_mat(len(comp), len(comp))
        for x in comp:
            for y in comp:
                v = entries.get((x, y))
                if v is not None:
                    M[idx[x], idx[y]] = v
        # symmetrize balls: union-free; exact M is symmetric; use (M + M^T)/2 which still contains it
        M = (M + M.transpose()) * arb(0.5)
        cen, eps = eig_enclosure(M, args.iters)
        lo, hi = entropy_interval(cen, eps)
        return lo, hi, eps

    SB_lo, SB_hi, SRB_lo, SRB_hi = arb(0), arb(0), arb(0), arb(0)
    max_eps = arb(0)
    for comp in bcomps:
        lo, hi, eps = block_entropy(Bent, comp)
        SB_lo += lo; SB_hi += hi; max_eps = max_eps.max(eps)
    for comp in comps:
        lo, hi, eps = block_entropy(RB, comp)
        SRB_lo += lo; SRB_hi += hi; max_eps = max_eps.max(eps)
    Rt = (Rtail + Rtail.transpose()) * arb(0.5)
    cen, eps = eig_enclosure(Rt, args.iters)
    lo, hi = entropy_interval(cen, eps)
    SRB_lo += lo; SRB_hi += hi; max_eps = max_eps.max(eps)
    he_lo, he_hi = entropy_of_ball(pe)
    SB_lo += he_lo; SB_hi += he_hi
    Ic_lo = (SB_lo - SRB_hi).lower()
    Ic_hi = (SB_hi - SRB_lo).upper()
    print(f"max Weyl eps = {max_eps.str(4)}")
    print(f"S(B)  in [{SB_lo.str(20)}, {SB_hi.str(20)}]")
    print(f"S(RB) in [{SRB_lo.str(20)}, {SRB_hi.str(20)}]")
    print(f"I_c (bits) in [{Ic_lo.str(15)}, {Ic_hi.str(15)}]   width {(Ic_hi-Ic_lo).str(3)}")
    print(f"elapsed {time.time()-t0:.1f}s")
    print("CERTIFIED POSITIVE" if Ic_lo > 0 else ("CERTIFIED NEGATIVE" if Ic_hi < 0 else "UNDECIDED"))


if __name__ == "__main__":
    main()
