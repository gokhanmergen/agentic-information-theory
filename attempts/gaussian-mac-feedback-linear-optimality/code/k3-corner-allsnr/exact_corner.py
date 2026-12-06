"""Exact (symbolic, rational-arithmetic) proof script for
attempts/gaussian-mac-feedback-linear-optimality/2026-12-06-claude-opus-5-5-corner-all-snr.md

4-mode linear-feedback code of the 2026-11-30 attempt: modes beta, -beta (user 1), i*gamma (user 2),
-i*gamma (user 3), noise N = 1.  Write B = beta^2, G = gamma^2 (B, G > 1).
Every step below is an exact sympy identity or an exact sign argument; no floating point is
used in steps 1-6.  Step 7 prints floating-point tables for comparison with earlier attempts.
Usage:  python exact_corner.py      (sympy >= 1.12; mpmath only for step 7)"""
import itertools
import sympy as sp

B, G, s, t, q = sp.symbols('B G s t q', positive=True)
beta, gamma = sp.sqrt(B), sp.sqrt(G)
ok_all = True
def check(name, cond):
    global ok_all
    ok_all &= bool(cond)
    print(f'[{"OK" if cond else "FAIL"}] {name}')

def nonneg_shift(expr):
    """True if the numerator of expr, after B = 1+s, G = 1+t, is a nonzero polynomial with
    nonnegative coefficients and the denominator likewise (=> expr > 0 for all B, G > 1)."""
    n, d = sp.fraction(sp.cancel(sp.together(expr)))
    res = True
    for p in (n, d):
        P = sp.Poly(sp.expand(p.subs({B: 1 + s, G: 1 + t})), s, t)
        res &= all(c >= 0 for c in P.coeffs()) and not P.is_zero
    return res

# ---------- Step 1: closed form of the steady-state input covariance Q = E^T M^{-1} E ----------
lam = [beta, -beta, sp.I * gamma, -sp.I * gamma]
own = [0, 0, 1, 2]
M = sp.Matrix(4, 4, lambda p, r: 1 / (sp.conjugate(lam[p]) * lam[r] - 1))
D0 = (B + G)**2 / ((B**2 - 1) * (G**2 - 1) * (1 + B * G)**2)
P1 = (B**2 - 1) * (1 + B * G)**2 / (B + G)**2
P2 = (G**2 - 1) * (1 + B * G)**2 * (G + 1) / (4 * G * (B + G)**2)
qq = (B**2 - 1) * (G**2 - 1) * (1 + B * G) / (2 * (B + G)**2)
rr = (G**2 - 1) * (1 + B * G)**2 * (G - 1) / (4 * G * (B + G)**2)
Q = sp.Matrix([[P1, qq, qq], [qq, P2, rr], [qq, rr, P2]])
# candidate inverse: in the basis (mode1 +/- mode2)/sqrt2, (mode3 +/- mode4)/sqrt2 the matrix M is
# block diagonal; Kp = Mp^{-1}, Km = Mm^{-1} below.  Rebuild the 4x4 candidate and check M*K = I.
x2 = B * G
Mp = sp.Matrix([[2 / (B**2 - 1), -2 / (1 + x2)], [-2 / (1 + x2), 2 / (G**2 - 1)]])
Mm = sp.Matrix([[2 * B / (B**2 - 1), -2 * sp.I * beta * gamma / (1 + x2)],
                [2 * sp.I * beta * gamma / (1 + x2), 2 * G / (G**2 - 1)]])
Kp, Km = Mp.inv(), Mm.inv()
T = sp.Matrix([[1, 1, 0, 0], [1, -1, 0, 0], [0, 0, 1, 1], [0, 0, 1, -1]]) / sp.sqrt(2)
# coordinates c = (1+, 1-, 3+, 3-); K in c-basis has blocks on (1+,3+) and (1-,3-)
Kc = sp.zeros(4, 4)
for (a, b2), v in zip([(0, 0), (0, 2), (2, 0), (2, 2)], [Kp[0, 0], Kp[0, 1], Kp[1, 0], Kp[1, 1]]):
    Kc[a, b2] = v
for (a, b2), v in zip([(1, 1), (1, 3), (3, 1), (3, 3)], [Km[0, 0], Km[0, 1], Km[1, 0], Km[1, 1]]):
    Kc[a, b2] = v
K4 = T * Kc * T                       # T is symmetric orthogonal
check('M * K4 = I (closed-form inverse of the precision matrix)',
      all(sp.simplify(e) == 0 for e in (M * K4 - sp.eye(4))))
E = sp.Matrix(4, 3, lambda p, j: 1 if own[p] == j else 0)
Qc = E.T * K4 * E
check('Q = E^T M^{-1} E equals the closed form (P1, P2, q, r)',
      all(sp.simplify(e) == 0 for e in (Qc - Q)))

# ---------- Step 2: exact tightness of five cut-set constraints, for ALL B, G > 1 ----------
def uvec(Qm, S):
    Sc = [j for j in range(3) if j not in S]
    u = sp.zeros(3, 1)
    for j in S:
        u[j] = 1
    x = Qm.extract(Sc, Sc).LUsolve(Qm.extract(Sc, list(S)) * sp.ones(len(S), 1))
    for a, i in enumerate(Sc):
        u[i] = -x[a]
    return u.applyfunc(lambda e: sp.factor(sp.cancel(e)))
TIGHT = {(0,): B**2, (0, 1): B**2 * G, (0, 2): B**2 * G, (1, 2): G**2, (0, 1, 2): B**2 * G**2}
U = {}
for S, target in TIGHT.items():
    u = uvec(Q, S) if len(S) < 3 else sp.Matrix([1, 1, 1])
    U[S] = u
    check(f'1 + Var(X_S | X_Sc) = 2^(2 R_S) for S = {tuple(j + 1 for j in S)}  (target {target})',
          sp.simplify(1 + (u.T * Q * u)[0] - target) == 0)
for S in [(1,), (2,)]:
    u = uvec(Q, S)
    check(f'constraint S = {(S[0] + 1,)} is slack: 1 + Var - G > 0 for all B, G > 1',
          nonneg_shift(1 + (u.T * Q * u)[0] - G))

# ---------- Step 3: KKT rays (off-diagonal stationarity), y12 = y13 = y2 ----------
# grad f_S = u u^T / (2 ln2 (1 + u^T Q u)); multiply the rows by 2 ln2 B^2 G^2.
order = [(0,), ((0, 1), (0, 2)), (1, 2), (0, 1, 2)]           # y1, y2, y23, y123
def row(a, b):
    out = []
    for S in order:
        Ss = S if isinstance(S[0], tuple) else (S,)
        out.append(sp.cancel(sum(U[X][a] * U[X][b] * B**2 * G**2 / TIGHT[X] for X in Ss)))
    return out
r12, r13, r23 = row(0, 1), row(0, 2), row(1, 2)
check('row (1,3) equals row (1,2) under y12 = y13', all(sp.simplify(a - b) == 0 for a, b in zip(r12, r13)))
F1 = B**2 * G + B * G**2 - B * G - 1
F2 = B**2 * G + B * G**2 - B * G - B - G - 1
rays = {}
for supp in itertools.combinations(range(4), 3):
    a = [r12[i] for i in supp]; b = [r23[i] for i in supp]
    v = [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
    y = [0] * 4
    for i, sidx in enumerate(supp):
        y[sidx] = sp.factor(sp.cancel(v[i]))
    rays[supp] = y
names = ['y1', 'y2', 'y23', 'y123']
for supp, y in rays.items():
    print('   support', [names[i] for i in supp], ':', [y[i] for i in supp])
L = rays[(0, 1, 3)]
check('ray L (support y1, y2, y123): every entry > 0 for all B, G > 1',
      all(nonneg_shift(L[i]) for i in (0, 1, 3)))
check('F1 = BG(B+G-1) - 1 > 0 for all B, G > 1', nonneg_shift(F1))
Ua = [-e for e in rays[(1, 2, 3)]]                   # valid ray iff F2 >= 0
Ub = rays[(0, 1, 2)]                                  # valid ray iff F2 <= 0
check('ray Ua (support y2, y23, y123) = (positive, positive, positive * F2)',
      nonneg_shift(Ua[1]) and nonneg_shift(Ua[2]) and nonneg_shift(sp.cancel(Ua[3] / F2)))
check('ray Ub (support y1, y2, y23) = (-positive * F2, positive, positive)',
      nonneg_shift(sp.cancel(-Ub[0] / F2)) and nonneg_shift(Ub[1]) and nonneg_shift(Ub[2]))
Ymix = rays[(0, 2, 3)]
check('support (y1, y23, y123) has mixed signs (never a ray)',
      nonneg_shift(-Ymix[0]) and nonneg_shift(Ymix[2]) and nonneg_shift(-Ymix[3]))
for y in [L, Ua, Ub, Ymix]:
    check('   null vector check: r12.y = r23.y = 0',
          sp.simplify(sum(a * b for a, b in zip(r12, y))) == 0 and sp.simplify(sum(a * b for a, b in zip(r23, y))) == 0)
def wv(y):
    return (y[0] + 2 * y[1] + y[3], y[1] + y[2] + y[3])   # (w1, w2 = w3)
lamL = sp.cancel(wv(L)[1] / wv(L)[0])
H = sp.expand(4*B**3*G**3 - B**3*G**2 - B**3*G + 4*B**2*G**4 - 2*B**2*G**3 + 2*B**2*G**2
              - B*G**2 + 3*B*G - 2*G**4 + G**3 + G**2 - G + 1)
for nm, Uy in [('Ua', Ua), ('Ub', Ub)]:
    a1, a2 = wv(L); b1, b2 = wv(Uy)
    num = sp.factor(sp.cancel(b2 * a1 - a2 * b1))
    # num = w1(L) w1(U) (lam_U - lam_L); w1(L) > 0 (checked below), w1(Ua) = 2 y2 + y123 > 0 when
    # F2 >= 0, w1(Ub) = y1 + 2 y2 > 0 when F2 <= 0.  num / H is a positive rational function:
    check(f'lam({nm}) - lam(L) = (positive) * H / (w1(L) w1({nm}))', nonneg_shift(sp.cancel(num / H)))
    print('      numerator of lam_U - lam_L (times w1(L) w1(U)):', num)
check('H > 0 for all B, G > 1 (so lam_L < lam_U strictly)', nonneg_shift(H))
check('w1(L) > 0', nonneg_shift(wv(L)[0]))

# ---------- Step 4: power map, equal-power curve ----------
check('dP1/dB > 0, dP1/dG > 0, dP2/dB > 0, dP2/dG > 0 for all B, G > 1',
      all(nonneg_shift(sp.diff(Pk, v)) for Pk in (P1, P2) for v in (B, G)))
rho = sp.symbols('rho', positive=True)
check('P2/P1 = (G-1)(G+1)^2 / (4 G (B^2-1)) (independent of the factor (1+BG)/(B+G))',
      sp.simplify(P2 / P1 - (G - 1) * (G + 1)**2 / (4 * G * (B**2 - 1))) == 0)
B2curve = (G**3 + G**2 + 3 * G - 1) / (4 * G)        # B^2 on P1 = P2
check('on P1 = P2: B^2 - G = (G-1)^3 / (4G) > 0, i.e. R1* > R2* = R3*',
      sp.simplify(B2curve - G - (G - 1)**3 / (4 * G)) == 0)

# ---------- Step 5: split family (user 1 adds a Gaussian codeword of power qs) ----------
# Q_split = (1+qs) Q + diag(qs, 0, 0).  The u-vectors of the sets containing user 1 are unchanged
# and 1 + u^T Q_split u = (1+qs)(1 + u^T Q u) for them, so the stationarity rows restricted to
# {1},{12},{13},{123} are the unsplit rows times 1/(1+qs): the unique ray is L.
qs = sp.symbols('q_s', positive=True)
Qs = (1 + qs) * Q + sp.diag(qs, 0, 0)
for S in [(0,), (0, 1), (0, 2), (0, 1, 2)]:
    u = uvec(Qs, S) if len(S) < 3 else sp.Matrix([1, 1, 1])
    check(f'split: u-vector unchanged and 1+Var = (1+q)*2^(2R_S^code), S = {tuple(j + 1 for j in S)}',
          all(sp.simplify(a - b) == 0 for a, b in zip(u, U[S])) and
          sp.simplify(1 + (u.T * Qs * u)[0] - (1 + qs) * TIGHT[S]) == 0)
lamL0 = sp.simplify(lamL.subs(B, 1))
check('lam_L(B=1, G) = 0', lamL0 == 0)

print('ALL CHECKS PASSED' if ok_all else 'SOME CHECK FAILED')

# ---------- Step 6 (floating point, for comparison only) ----------
import mpmath as mp
mp.mp.dps = 30
fP1 = sp.lambdify((B, G), P1, 'mpmath'); fP2 = sp.lambdify((B, G), P2, 'mpmath')
flL = sp.lambdify((B, G), lamL, 'mpmath')
lamUa = sp.cancel(wv(Ua)[1] / wv(Ua)[0]); lamUb = sp.cancel(wv(Ub)[1] / wv(Ub)[0])
flUa = sp.lambdify((B, G), lamUa, 'mpmath'); flUb = sp.lambdify((B, G), lamUb, 'mpmath')
fF2 = sp.lambdify((B, G), F2, 'mpmath')
def solve_BG(p1, p2):
    """unique (B, G) with P1 = p1, P2 = p2: on the ratio curve B^2 = 1 + (G-1)(G+1)^2/(4 G rho),
    P1 is increasing in G (bisection)."""
    rho_ = p2 / p1
    Bof = lambda g: mp.sqrt(1 + (g - 1) * (g + 1)**2 / (4 * g * rho_))
    lo, hi = mp.mpf(1), mp.mpf(2)
    while fP1(Bof(hi), hi) < p1:
        hi *= 2
    for _ in range(200):
        mid = (lo + hi) / 2
        if fP1(Bof(mid), mid) < p1: lo = mid
        else: hi = mid
    g = (lo + hi) / 2
    return Bof(g), g
print('\nP      B*            G*            R1*            R2*=R3*        lam_L          lam_U')
for P in ['0.001', '0.01', '0.1', '0.3', '0.5', '1', '2', '3', '5', '10', '100', '1000']:
    P = mp.mpf(P); b_, g_ = solve_BG(P, P)
    lu = flUa(b_, g_) if fF2(b_, g_) >= 0 else flUb(b_, g_)
    print(f'{mp.nstr(P, 4):6s} {mp.nstr(b_, 12):13s} {mp.nstr(g_, 12):13s} {mp.nstr(mp.log(b_, 2), 12):14s} '
          f'{mp.nstr(mp.log(g_, 2) / 2, 12):14s} {mp.nstr(flL(b_, g_), 12):14s} {mp.nstr(lu, 12)}')
# switching SNR where F2 = 0 on the equal-power curve
gsw = mp.findroot(lambda g: fF2(mp.sqrt((g**3 + g**2 + 3 * g - 1) / (4 * g)), g), 1.6)
bsw = mp.sqrt((gsw**3 + gsw**2 + 3 * gsw - 1) / (4 * gsw))
print('upper ray switches support (F2 = 0) at P =', mp.nstr(fP1(bsw, gsw), 15))
print('\nsplit family at P = 1:  q/P   lam(q) = lam_L(B(q), G(q))')
for f_ in ['0.001', '0.1', '0.3', '0.6', '0.9', '0.99']:
    qv = mp.mpf(f_); b_, g_ = solve_BG((1 - qv) / (1 + qv), 1 / (1 + qv))
    print(f'   {f_:6s} {mp.nstr(flL(b_, g_), 10)}')
