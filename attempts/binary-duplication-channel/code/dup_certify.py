#!/usr/bin/env python3
"""Certified two-sided bounds on the capacity of the geometric sticky (binary duplication) channel.

    W_p(s|r) = C(s-1, r-1) q^r p^(s-r),  s >= r >= 1,  q = 1 - p,
    C(p) = sup_P I(R;S) / E[R]   (nats internally, bits in the output).

Pipeline per p (all p are exact rationals k/den):
 1. float64 primal-dual interior point method for the truncated problem max over P on {1..Rmax};
    only used to *find* a good input law P (no rigour needed).
 2. P is rounded to exact rationals and normalised exactly.  python-flint `arb` ball arithmetic
    then certifies
       LOWER:  C(p) >= sum_{s<=T} sum_r P_r W_r(s) log(W_r(s)/Q(s)) / E_P[R].
               (Each per-output-symbol term sum_r P_r W_r(s) log(W_r(s)/Q(s)) is >= 0 by the
               log-sum inequality, so dropping s > T can only decrease the value.)
       UPPER:  C(p) <= U0 + log(1/(1-eps)),  U0 = max_{r<=R1} Dbar_r / r,
               where Dbar_r >= D(W_r || Q_P) is a rigorous upper bound including the infinite
               tail s > T (see `upper_D`), and eps = exp(-U0 (R1+1)) / (1 - exp(-U0)).
               Justification (duality, all r >= 1): with P~ = (1-eps) P + eps G, G_r =
               (1-e^{-U0}) e^{-U0 (r-R1-1)} on r > R1, and Q~ = P~ W,
                 I(P')/E_{P'}[R] <= sup_r D(W_r||Q~)/r  for every input law P'  (Topsoe/duality),
                 r <= R1:  Q~ >= (1-eps) Q_P  =>  D(W_r||Q~) <= Dbar_r + log(1/(1-eps)),
                 r >  R1:  Q~ >= eps G_r W_r  =>  D(W_r||Q~) <= log(1/(eps G_r)) <= U0 r.
 3. Output JSON lines {p, L_bits:[lo,hi], U_bits:[lo,hi], ...}.  The certified interval is
    [L_bits.lo, U_bits.hi].

Usage:  python3 dup_certify.py OUT.jsonl k1/den k2/den ...      (e.g. 1/2 9/10)
Requires numpy, scipy, python-flint (tested with python-flint 0.9.0, numpy 2.4, scipy 1.17).
"""
import sys, json, math, time
from fractions import Fraction
import numpy as np
from scipy.special import gammaln, logsumexp
import flint
from flint import arb, fmpq, ctx

ctx.prec = 192

# ----------------------------------------------------------------------------- float solver

def smax_for(p, Rmax):
    q = 1 - p
    return int(Rmax / q + 16 * math.sqrt(Rmax * p) / q + 120)

def logW(p, Rmax, Smax):
    r = np.arange(1, Rmax + 1)[:, None]; s = np.arange(1, Smax + 1)[None, :]
    with np.errstate(divide='ignore', invalid='ignore'):
        lw = gammaln(s) - gammaln(r) - gammaln(s - r + 1) + r * np.log1p(-p) + (s - r) * np.log(p)
    return np.where(s >= r, lw, -np.inf)

def Dvec_log(P, LW):
    with np.errstate(divide='ignore'):
        lP = np.log(P)
    lQ = logsumexp(lP[:, None] + LW, axis=0)
    lQ = np.where(np.isfinite(lQ), lQ, 0.0)   # outputs no allowed input can produce
    W = np.exp(LW)
    with np.errstate(invalid='ignore'):
        T = np.where(np.isfinite(LW), W * (LW - lQ[None, :]), 0.0)
    A = np.exp(LW - lQ[None, :] / 2)
    return T.sum(axis=1), A

def ipm(p, Rmax, mu_final=1e-22, P0=None, exclude=()):
    """Primal-dual interior point for max_P I(P)/E[P] on {1..Rmax} minus `exclude`.
    Perturbed KKT: D_r - C r + z_r = 0, P_r z_r = mu, sum P = 1.
    Returns P, C, viol indexed by r = 1..Rmax (excluded r get P = 0)."""
    allowed = np.array([r for r in range(1, Rmax + 1) if r not in exclude])
    LWfull = logW(p, Rmax, smax_for(p, Rmax))
    LW = LWfull[allowed - 1]
    c = allowed.astype(float); n = len(allowed)
    if P0 is None:
        P0 = np.exp(-0.03 * c)
    P0 = np.maximum(P0, 1e-12 * np.exp(-0.03 * c))
    P = P0 / P0.sum()
    D, A = Dvec_log(P, LW); C = (P @ D) / (P @ c)
    mu = 1e-3
    z = np.maximum(C * c - D, 0) + mu / P
    while True:
        for it in range(60):
            D, A = Dvec_log(P, LW)
            r1 = D - C * c + z; r2 = P * z - mu; r3 = P.sum() - 1
            J = np.zeros((2 * n + 1, 2 * n + 1))
            J[:n, :n] = -A @ A.T; J[:n, n] = -c; J[:n, n + 1:] = np.eye(n)
            J[n, :n] = 1.0
            J[n + 1:, :n] = np.diag(z); J[n + 1:, n + 1:] = np.diag(P)
            d = np.linalg.solve(J, -np.concatenate([r1, [r3], r2]))
            dP, dC, dz = d[:n], d[n], d[n + 1:]
            t = 1.0
            for v, dv in ((P, dP), (z, dz)):
                neg = dv < 0
                if np.any(neg):
                    t = min(t, 0.99 * np.min(-v[neg] / dv[neg]))
            P = P + t * dP; C = C + t * dC; z = z + t * dz
            if np.abs(r1).max() < 2e-14 and np.abs(r2).max() < 0.1 * mu and t > 0.5:
                break
        if mu <= mu_final:
            break
        mu = max(mu * 0.1, mu_final)
    D, A = Dvec_log(P, LW)
    Cr = (P @ D) / (P @ c)
    Pfull = np.zeros(Rmax); Pfull[allowed - 1] = P
    with np.errstate(divide='ignore'):
        lQ = logsumexp(np.log(Pfull)[:, None] + LWfull, axis=0)
    lQ = np.where(np.isfinite(lQ), lQ, -1e300)
    Wf = np.exp(LWfull)
    with np.errstate(invalid='ignore'):
        Dfull = np.where(np.isfinite(LWfull), Wf * (LWfull - lQ[None, :]), 0.0).sum(axis=1)
    return Pfull, Cr, Dfull - Cr * np.arange(1, Rmax + 1)

# ----------------------------------------------------------------------------- arb certification

def certify(p_frac, P_float, T=None, R1=None, exclude=(), pi_rmax=40):
    p = arb(fmpq(p_frac.numerator, p_frac.denominator))
    q = 1 - p
    pf = float(p_frac)
    # exact rational input law, pruned of negligible masses, renormalised exactly
    keep = [(i + 1, Fraction(float(x))) for i, x in enumerate(P_float) if x > 1e-30]
    tot = sum(f for _, f in keep)
    supp = [r for r, _ in keep]
    Pq = {r: f / tot for r, f in keep}
    Pa = {r: arb(fmpq(f.numerator, f.denominator)) for r, f in Pq.items()}
    ER = sum(Fraction(r) * f for r, f in Pq.items())
    ERa = arb(fmpq(ER.numerator, ER.denominator))
    Rmax = max(supp)
    if R1 is None:
        R1 = len(P_float)
    assert R1 >= Rmax and all(x <= R1 for x in exclude) and not (set(supp) & set(exclude))
    m = min(supp)
    if T is None:
        T = smax_for(pf, R1) + 200
    # log table and per-step rational factors
    logk = [arb(0)] + [arb(k).log() for k in range(1, T + 2)]
    logp = p.log(); logq = q.log()
    # Q(s) for s = 1..T
    Q = [arb(0)] * (T + 1)
    for r in supp:
        w = q ** r                       # W_r(r)
        Pr = Pa[r]
        for s in range(r, T + 1):
            Q[s] = Q[s] + Pr * w
            w = w * p * s / (s - r + 1)  # W_r(s+1) = W_r(s) p s / (s+1-r)
    logQ = [arb(0)] + [Q[s].log() for s in range(1, T + 1)]

    def rowD(r):
        """returns (head = sum_{s=r}^T W log(W/Q), mass_head, mean_head)."""
        w = q ** r
        lw = r * logq
        head = arb(0); m0 = arb(0); m1 = arb(0)
        for s in range(r, T + 1):
            head += w * (lw - logQ[s])
            m0 += w; m1 += s * w
            lw = lw + logp + logk[s] - logk[s - r + 1]
            w = w * p * s / (s - r + 1)
        return head, m0, m1

    # LOWER bound: sum over s <= T of nonnegative per-symbol terms
    I_lo = arb(0)
    for r in supp:
        head, _, _ = rowD(r)
        I_lo += Pa[r] * head
    L = I_lo / ERa
    # UPPER bound
    # Q(s) >= P_m W_m(s) >= P_m q^m p^(s-m) for s >= m  =>  -log Q(s) <= A + (s-m) B
    A = -(Pa[m] * q ** m).log()
    B = -logp
    Ur = []
    rr = [r for r in range(1, R1 + 1) if r not in exclude]
    for r in rr:
        head, m0, m1 = rowD(r)
        t0 = 1 - m0                  # sum_{s>T} W_r(s)
        t1 = r / q - m1              # sum_{s>T} s W_r(s)
        # tail: sum_{s>T} W log W <= 0 (dropped), -sum_{s>T} W log Q <= A t0 + B (t1 - t0)
        tail = A * t0 + B * (t1 - m * t0)
        Dbar = head + tail
        Ur.append(Dbar / r)
    # rigorous max: exact upper endpoints of the balls, compared exactly
    U0a = Ur[0].upper()
    for u in Ur[1:]:
        if u.upper() > U0a:
            U0a = u.upper()
    eps = (-U0a * (R1 + 1)).exp() / (1 - (-U0a).exp())
    U = U0a - (1 - eps).log()
    ln2 = arb(2).log()
    argmax = rr[int(np.argmax([float(u.mid()) for u in Ur]))]
    # cost-share bound (Lemma in the attempt file): any input P' with I(P')/E' >= L satisfies
    #   P'_r r / E' <= (U - L) / (U0 - Ur_hi(r))      [all in nats]
    pib = {}
    for r, u in zip(rr, Ur):
        if r > pi_rmax:
            break
        den = U0a - u.upper()
        pib[r] = float(((U - L) / den).upper()) if den > 0 else float('inf')
    return dict(L=L / ln2, U=U / ln2, eps=eps, T=T, R1=R1, supp_size=len(supp), ER=ERa,
                Ur=[float(u.mid()) for u in Ur], argmax=argmax, pi_bound=pib)

def fmt(x):
    return x.str(20, radius=True)

def run(pfr, Rmax=None, exclude=()):
    pf = float(pfr)
    if Rmax is None:
        # optimizer masses decay like exp(-C r); want exp(-C Rmax) ~ 1e-13 (C in nats >= 0.2)
        Cguess = 0.69 * (0.29 + 0.71 * (1 - pf) ** 1.6)
        Rmax = int(min(170, max(45, math.ceil(34 / Cguess))))
    t0 = time.time()
    P, C, viol = ipm(pf, Rmax, exclude=exclude)
    t1 = time.time()
    cert = certify(pfr, P, exclude=exclude)
    t2 = time.time()
    active = [r + 1 for r in range(Rmax) if viol[r] > -1e-10 * max(1, r + 1)]
    out = dict(p=str(pfr), Rmax=Rmax, exclude=list(exclude), C_float_bits=C / math.log(2),
               L_ball=fmt(cert['L']), U_ball=fmt(cert['U']),
               L_lo=str(cert['L'].lower()), U_hi=str(cert['U'].upper()),
               gap_bits=float(cert['U'].upper() - cert['L'].lower()),
               eps=float(cert['eps'].mid()), T=cert['T'], argmax_r=cert['argmax'],
               max_float_viol=float(viol.max()), active_support=active, pi_bound=cert['pi_bound'],
               masses={str(r + 1): float(P[r]) for r in range(Rmax) if viol[r] > -1e-10 * max(1, r + 1)},
               t_solve=round(t1 - t0, 1), t_cert=round(t2 - t1, 1))
    return out

if __name__ == '__main__':
    outf = sys.argv[1]
    # optional: "--exclude 2,5" restricts the input alphabet to Z>=1 minus that set
    args = sys.argv[2:]; exclude = ()
    if args and args[0] == '--exclude':
        exclude = tuple(int(x) for x in args[1].split(',')); args = args[2:]
    for a in args:
        num, den = a.split('/')
        res = run(Fraction(int(num), int(den)), exclude=exclude)
        print(res['p'], res['L_lo'], res['U_hi'], '%.2e' % res['gap_bits'], 'Rmax', res['Rmax'],
              'tsolve', res['t_solve'], 'tcert', res['t_cert'], flush=True)
        with open(outf, 'a') as f:
            f.write(json.dumps(res) + '\n')
