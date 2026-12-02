"""Independent sympy check of the rational identities in
attempts/perfect-hashing-four-capacity/2026-12-01-gemini-4-neon-bounds-and-constructions.md (Steps 4-6)."""
import sympy as sp
x=sp.symbols('x')
Q=x**2/12*(81/(1+8*x)+9/(11-8*x))
phi=sp.simplify((x-Q)*(1-2*x))
print("phi_sep closed form ok:", sp.simplify(phi - x*(1-x)*(11+16*x)*(1-2*x)/((1+8*x)*(11-8*x)))==0)
c1=sp.expand(216*(1+8*x)*(11-8*x)*(sp.Rational(1,216)*(17-23*x)-phi))
print("case1 identity ok:", sp.simplify(c1-(4*x-1)**2*(187+11*x+432*x*(sp.Rational(1,2)-x)))==0)
c2=sp.expand(72*(1+8*x)*(11-8*x)*(sp.Rational(5,72)-phi))
print("case2 identity ok:", sp.simplify(c2-((7-28*x)**2+6+120*x**2+720*x**3+2304*x**3*(sp.Rational(1,2)-x)))==0)
f=x*(1-x)*(1-2*x)
print("suffix case1 ok:", sp.simplify((1-x)/8-f-(1-x)/8*(4*x-1)**2)==0)
print("suffix case2 ok:", sp.simplify(sp.Rational(1,8)-f-((1-x)/8*(4*x-1)**2+x/8))==0)
L=sp.log(3,2)
w=9/(4*(3*L+1))
print("balance ok:", sp.simplify(w*L/2-(sp.Rational(5,24)*w+sp.Rational(3,8)*(1-w)))==0, sp.N(w*L/2,15))
# W_{1/4} at uniform input: mutual information = (1/2) log2 3
q=[sp.Rational(3,4)]+[sp.Rational(1,12)]*3
I=2+sum(t*sp.log(t,2) for t in q)
print("I(W_1/4) - log2(3)/2 =", sp.simplify(sp.expand_log(I-L/2,force=True)))
