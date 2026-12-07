"""Exact symbolic checks for the general-activity-probability Gaussian erasure channel.

Channel: Y = H (x + Z), H ~ Bern(p) (p = probability the symbol is NOT erased), Z ~ N(0,1).
Reference R: H ~ Bern(p), active output N(0, s), s = 1 + P  (output law of a N(0,P) input).
Log-likelihood under W_x:  L = H (m(x) + B),  m(x) = ln(s)/2 + (x^2 - P)/(2 s),
                            B = x Z / s - P (Z^2 - 1) / (2 s).

Checks (all exact, sympy; Gaussian expectations by E Z^(2k) = (2k-1)!!):
  1. L equals ln(phi(y - x) / phi_s(y)) on active outputs.
  2. mean, variance v_p(x), and E_{G ~ N(0,P)} v_p(G) = V_p (Polyanskiy-Verdu eq. (27)).
  3. third cumulant kappa_3(x) = p(1-p)(1-2p) m^3 + 3 p(1-p) m E B^2 + p E B^3,
     its x^6 coefficient p(1-p)(1-2p)/(8 s^3), and degree 4 at p = 1/2.
  4. Hermite shift E He_k(x + Z) = x^k (k = 2, 4, 6).
  5. the quartic test F = a0 + (H/p)(a2 He2 + a4 He4) has E_W F = v_p(x), E_R F = V_p, and
     Cov_W(L, F) has positive x^6 coefficient for every p in (0,1).
  6. the sextic test G = H He6 has E_W G = p x^6, E_R G = 15 p P^3,
     and Cov_W(L, G), E_W D^4 have degree 8 in x.
Run:  python3 general_p_moment_identities.py   (needs sympy)
"""
import sympy as sp

x, P, p, Zs, Gs = sp.symbols("x P p Z G", real=True)
s = 1 + P
lns = sp.log(s)


def EZ(expr, var=Zs):
    """Expectation of a polynomial in var for var ~ N(0,1)."""
    poly = sp.Poly(sp.expand(expr), var)
    out = 0
    for (k,), c in poly.terms():
        if k % 2 == 0:
            out += c * sp.factorial2(k - 1) if k > 0 else c
    return sp.simplify(out)


def EG(expr):
    """Expectation of a polynomial in G for G ~ N(0, P)."""
    return EZ(expr.subs(Gs, sp.sqrt(P) * Zs))


def EH(f):
    """Expectation over H ~ Bern(p) of f(H) (callable)."""
    return sp.expand(p * f(1) + (1 - p) * f(0))


def He(k, y):
    return sp.expand(sp.hermite_prob(k, y)) if hasattr(sp, "hermite_prob") else \
        sp.expand(2 ** (-sp.Rational(k, 2)) * sp.hermite(k, y / sp.sqrt(2)))


m = lns / 2 + (x**2 - P) / (2 * s)
B = x * Zs / s - P * (Zs**2 - 1) / (2 * s)

# 1. likelihood formula
y = x + Zs
llr = lns / 2 - (y - x) ** 2 / 2 + y**2 / (2 * s)
assert sp.simplify(sp.expand(llr - (m + B))) == 0

# 2. mean / variance
EB2 = EZ(B**2)
EB3 = EZ(B**3)
assert EZ(B) == 0
assert sp.simplify(EB2 - (x**2 / s**2 + P**2 / (2 * s**2))) == 0
meanL = EH(lambda h: h * m)
D = lambda h: h * (m + B) - meanL
vp = sp.simplify(EH(lambda h: EZ(D(h) ** 2)))
vp_claim = p * (1 - p) * m**2 + p * EB2
assert sp.simplify(vp - vp_claim) == 0
Vp = sp.simplify(EG(vp.subs(x, Gs)))
Vp_PV = p * (1 - p) * lns**2 / 4 + p * P / s - p**2 * P**2 / (2 * s**2)
assert sp.simplify(Vp - Vp_PV) == 0
Vcat = lns**2 / 16 + P * (P + 2) / (4 * s**2)
assert sp.simplify(Vp.subs(p, sp.Rational(1, 2)) - Vcat - P**2 / (8 * s**2)) == 0

# 3. third cumulant
k3 = sp.expand(EH(lambda h: EZ(D(h) ** 3)))
k3_claim = p * (1 - p) * (1 - 2 * p) * m**3 + 3 * p * (1 - p) * m * EB2 + p * EB3
assert sp.simplify(k3 - k3_claim) == 0
k3poly = sp.Poly(sp.expand(k3), x)
assert k3poly.degree() == 6
assert sp.simplify(k3poly.coeff_monomial(x**6) - p * (1 - p) * (1 - 2 * p) / (8 * s**3)) == 0
assert sp.Poly(sp.expand(k3.subs(p, sp.Rational(1, 2))), x).degree() == 4

# 4. Hermite shift
for k in (2, 4, 6):
    assert sp.simplify(EZ(He(k, x + Zs)) - x**k) == 0

# 5. quartic test
vpoly = sp.Poly(sp.expand(vp), x)
a0, a2, a4 = (vpoly.coeff_monomial(1), vpoly.coeff_monomial(x**2), vpoly.coeff_monomial(x**4))
assert vpoly.degree() == 4
F = lambda h: a0 + h / p * (a2 * He(2, x + Zs) + a4 * He(4, x + Zs))
EWF = sp.simplify(EH(lambda h: EZ(F(h))))
assert sp.simplify(EWF - vp) == 0
assert sp.simplify(EG(EWF.subs(x, Gs)) - Vp) == 0
covLF = sp.expand(EH(lambda h: EZ(D(h) * (F(h) - EWF))))
cpoly = sp.Poly(covLF, x)
assert cpoly.degree() == 6
c6 = sp.factor(sp.simplify(cpoly.coeff_monomial(x**6)))
print("Cov(L,F) x^6 coefficient:", c6)
for pv in (sp.Rational(1, 10), sp.Rational(1, 2), sp.Rational(9, 10)):
    for Pv in (sp.Rational(1, 10), 1, 10):
        assert c6.subs({p: pv, P: Pv}) > 0
a4_claim = p * (1 - p) / (4 * s**2)
assert sp.simplify(a4 - a4_claim) == 0
assert sp.simplify(c6 - (1 - p) * a4_claim / (2 * s)) == 0  # = p(1-p)^2/(8 s^3)

# 6. sextic test
Gt = lambda h: h * He(6, x + Zs)
EWG = sp.simplify(EH(lambda h: EZ(Gt(h))))
assert sp.simplify(EWG - p * x**6) == 0
assert sp.simplify(EG(EWG.subs(x, Gs)) - 15 * p * P**3) == 0
covLG = sp.expand(EH(lambda h: EZ(D(h) * (Gt(h) - EWG))))
assert sp.Poly(covLG, x).degree() == 8
k4 = sp.expand(EH(lambda h: EZ(D(h) ** 4)))
assert sp.Poly(k4, x).degree() == 8

print("v_p(x) =", sp.factor(vp_claim))
print("V_p    =", Vp_PV)
print("kappa3 x^6 coefficient =", sp.factor(k3poly.coeff_monomial(x**6)))
print("all identities verified")
