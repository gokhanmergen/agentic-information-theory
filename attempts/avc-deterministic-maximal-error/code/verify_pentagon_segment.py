"""Checks for 2026-12-12-claude-opus-5-5-pentagon-segment-capacity.md.

Part 1 (exact, needs sympy): the umbrella compatibility relation F(b0,b1,b2)
  restricted to the quadric b0^2 + 4 b1 b2 = 1 factors as a perfect square whose
  second factor vanishes on the curve b1 = (1+r)^2/(2(1+3r)), b0 = r.
Part 2 (floating point): explicit umbrellas for r on a grid, orthogonality
  errors, Bessel identity, and the weighted Lovász theta (SDP, CLARABEL) against
  the pentagon-code value.
Part 3: integer blow-ups, alpha(H) and the lifted 2-letter code size.
Part 4: sanity check A-lower bound <= Marton lambda at random P.

Run:  python3 verify_pentagon_segment.py   (sympy optional; cvxpy+CLARABEL needed)
"""
import itertools
import numpy as np

# ---------------------------------------------------------------- Part 1
try:
    import sympy as sp
    b0, b1, b2, r = sp.symbols('b0 b1 b2 r', positive=True)
    a = b0*b2/((1-b0)*(1-b2))            # cos^2 phi2
    bb = (1-2*b1)/(2*(1-b1))              # cos^2 phi1
    k2 = b1*b2/((1-b1)*(1-b2))            # (c1 c2 / s1 s2)^2
    L = (1-a)*(1-bb) - k2 - a*bb
    F = sp.numer(sp.together(L**2 - 4*k2*a*bb))
    Fc = sp.factor(sp.numer(sp.together(F.subs(b2, (1-b0**2)/(4*b1)))))
    print("Part 1: F on quadric =", Fc)
    B1 = (1+r)**2/(2*(1+3*r)); B2 = (1-r)*(1+3*r)/(2*(1+r))
    print("  second factor on curve:", sp.simplify((b0**2-6*b0*b1+2*b0-2*b1+1).subs({b0: r, b1: B1})))
    print("  quadric on curve:", sp.simplify(r**2 + 4*B1*B2 - 1))
    print("  b0+b2<=1 <=> ", sp.factor(sp.together(1 - r - B2)), ">=0 ;  1/2-b1 =", sp.factor(sp.together(sp.Rational(1, 2) - B1)))
except ImportError:
    print("Part 1 skipped (no sympy)")

# ---------------------------------------------------------------- Part 2
import cvxpy as cp
E5 = [(i, (i+1) % 5) for i in range(5)]
X5 = np.arange(5)

def theta_w(w):
    X = cp.Variable((5, 5), symmetric=True); s = np.sqrt(w)
    cons = [X >> 0, cp.trace(X) == 1] + [X[i, j] == 0 for i, j in E5]
    p = cp.Problem(cp.Maximize(cp.sum(cp.multiply(np.outer(s, s), X))), cons)
    p.solve(solver=cp.CLARABEL); return p.value

def betas(r):
    return np.array([r, (1+r)**2/(2*(3*r+1)), (1-r)*(3*r+1)/(2*(1+r))])

def umbrella(r):
    B0, B1, B2 = betas(r)
    c0, c1, c2 = np.sqrt([B0, B1, B2]); s0, s1, s2 = np.sqrt([1-B0, 1-B1, 1-B2])
    p2 = np.arccos(-c0*c2/(s0*s2))
    h = 0.5*np.arccos(-c1**2/s1**2)
    best = None
    for p1 in (h, -h, np.pi-h, h-np.pi):
        for q2 in (p2, -p2):
            u = [np.array([s0, 0, c0]),
                 np.array([s1*np.cos(p1), s1*np.sin(p1), c1]),
                 np.array([s2*np.cos(q2), s2*np.sin(q2), c2]),
                 np.array([s2*np.cos(q2), -s2*np.sin(q2), c2]),
                 np.array([s1*np.cos(p1), -s1*np.sin(p1), c1])]
            err = max(abs(u[x] @ u[(x+2) % 5]) for x in range(5))
            if best is None or err < best[0]: best = (err, u)
    return best

print("\nPart 2: r, max|u_x.u_{x+2}|, max|(c.u_x)^2-beta_x|, sum beta_x beta_3x, theta(beta)")
worst = 0
for r in np.linspace(0.01, 0.99, 99):
    err, u = umbrella(r); B = betas(r); beta = np.array([B[0], B[1], B[2], B[2], B[1]])
    berr = max(abs(u[x][2]**2 - beta[x]) for x in range(5))
    code = np.sum(beta*beta[(3*X5) % 5])
    worst = max(worst, err, berr, abs(code-1))
    if abs(r*100 - round(r*100)) < 1e-9 and round(r*100) % 10 == 5:
        print(f"  r={r:.2f} orth_err={err:.1e} beta_err={berr:.1e} code={code:.15f} theta={theta_w(beta/beta.min())*beta.min():.9f}")
print("  worst error over 99 grid points:", worst)

# ---------------------------------------------------------------- Part 3
def alpha_w1(w):
    return max(w[i] + w[(i+2) % 5] for i in range(5))
print("\nPart 3: integer blow-ups H=C5[K_w-bar]")
for w in [(6, 8, 9, 9, 8), (30, 27, 25, 25, 27), (84, 64, 49, 49, 64)]:
    w = np.array(w, float)
    code = sum(w[x]*w[(3*x) % 5] for x in range(5))
    # pairs (x,3x) independent in C5^2
    S = [(x, (3*x) % 5) for x in range(5)]
    adj = lambda a_, b_: a_ == b_ or (a_-b_) % 5 in (1, 4)
    indep = all(not (adj(p[0], q[0]) and adj(p[1], q[1])) for p, q in itertools.combinations(S, 2))
    print(f"  w={w.astype(int)} |V(H)|={int(w.sum())} alpha(H)={alpha_w1(w):.0f} lifted code={code:.0f} sqrt={np.sqrt(code):.6f} theta={theta_w(w):.6f} pentagon-code independent={indep}")

# ---------------------------------------------------------------- Part 4
from scipy.optimize import minimize
def H(p):
    p = np.asarray(p); p = p[p > 0]; return -np.sum(p*np.log2(p))
def lam(P):  # Marton: lambda(P) = min_w [log2 theta(w) - sum P log2 w]
    f = lambda c: np.log2(theta_w(np.exp(np.concatenate([[0], c])))) - np.dot(P[1:], c)/np.log(2)
    return minimize(f, np.zeros(4), method='Nelder-Mead', options={'xatol': 1e-7, 'fatol': 1e-10, 'maxiter': 3000}).fun
rng = np.random.default_rng(0)
print("\nPart 4: P, lower bound 0.5 H(1-4m,m,m,m,m), Marton lambda(P), on-segment check")
for P in [np.array([0.4, 0.15, 0.15, 0.15, 0.15]), np.array([0.1, 0.225, 0.225, 0.225, 0.225])] + [rng.dirichlet(np.ones(5)*4) for _ in range(4)]:
    m = P.min(); lb = 0.5*H([1-4*m, m, m, m, m])
    print(f"  P={np.round(P,4)} LB={lb:.6f} lambda={lam(P):.6f} 0.5H(P)={0.5*H(P):.6f}")
