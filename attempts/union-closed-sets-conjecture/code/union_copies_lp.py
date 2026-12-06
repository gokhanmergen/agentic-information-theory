"""LP check of the k-copy union-law claims:
 (W) 2026-12-03-codex-wave-union-closed.md Claim 1: if nu <= q (inclusion dominance) then q is the union law of some
     coupling of k copies with marginal nu whenever k >= max_B q(B)/nu(B).
 (A) 2026-12-03-codex-attack-union-closed.md Claim 2: the Euclidean isotonic regression nu_hat of nu is attainable with
     k >= ceil(1/(2 alpha)) copies, alpha = min nu.
Feasibility LP over all joint laws on F^k (marginals nu, law of coordinatewise union = q), HiGHS.  For each random
instance we report the minimal feasible k and the claimed sufficient k.  Family: union-closed families on 2-3 points."""
import itertools, numpy as np
from scipy.optimize import linprog, minimize
rng = np.random.default_rng(11)
FAMS = {
  'square {0,1,2,12}': [0b00, 0b01, 0b10, 0b11],
  'chain3 {0,1,12}': [0b00, 0b01, 0b11],
  'V {1,2,12}': [0b01, 0b10, 0b11],
  'cube-sub {0,1,2,12,123}': [0b000, 0b001, 0b010, 0b011, 0b111],
}
def feasible(F, nu, q, k):
    m = len(F); pos = {A: i for i, A in enumerate(F)}
    tuples = list(itertools.product(range(m), repeat=k)); T = len(tuples)
    rows, rhs = [], []
    for c in range(k):
        for a in range(m):
            rows.append([1.0 if t[c] == a else 0.0 for t in tuples]); rhs.append(nu[a])
    un = [pos[np.bitwise_or.reduce([F[i] for i in t])] for t in tuples]
    for a in range(m):
        rows.append([1.0 if un[j] == a else 0.0 for j in range(T)]); rhs.append(q[a])
    r = linprog(np.zeros(T), A_eq=np.array(rows), b_eq=np.array(rhs), bounds=(0, None), method='highs')
    return r.status == 0
def random_dominating(F, nu):
    # push mass upward along random inclusion pairs (a valid transport), giving q with nu <= q
    m = len(F); P = np.zeros((m, m))
    for a in range(m):
        ups = [b for b in range(m) if F[a] | F[b] == F[b]]
        w = rng.dirichlet(np.ones(len(ups))*0.7)
        for b, wb in zip(ups, w): P[a, b] += nu[a]*wb
    return P.sum(0)
def isotonic(F, nu):
    m = len(F); cons = [{'type': 'ineq', 'fun': (lambda x, a=a, b=b: x[b] - x[a])} for a in range(m) for b in range(m)
                        if a != b and F[a] | F[b] == F[b]]
    r = minimize(lambda x: np.sum((x - nu)**2), nu, constraints=cons, method='SLSQP', options={'ftol': 1e-14, 'maxiter': 500})
    return r.x
print("(W) random dominating q: minimal feasible k vs claimed sufficient ceil(max q/nu)")
bad = 0; tot = 0
for name, F in FAMS.items():
    for _ in range(6):
        nu = rng.dirichlet(np.ones(len(F))*2); q = random_dominating(F, nu)
        kc = int(np.ceil(np.max(q/nu) - 1e-12)); kmin = next((k for k in range(1, 6) if feasible(F, nu, q, k)), None)
        tot += 1; ok = kmin is not None and kmin <= kc
        bad += (not ok) and kc <= 5
        print(f"  {name}: claimed k={kc}, minimal feasible k={kmin} {'OK' if ok or kc > 5 else 'VIOLATION'}")
print(f"  {tot} instances, {bad} violations (instances with claimed k > 5 not testable)")
print("(A) isotonic regression nu_hat: minimal feasible k vs ceil(1/(2 alpha))")
for name, F in FAMS.items():
    for _ in range(4):
        nu = rng.dirichlet(np.ones(len(F))*1.5)
        if np.min(nu) < 0.12: nu = 0.5*nu + 0.5/len(F)          # keep ceil(1/(2alpha)) small enough to test
        nh = isotonic(F, nu); nh = np.clip(nh, 0, None); nh /= nh.sum()
        kc = int(np.ceil(1/(2*np.min(nu)))); kmin = next((k for k in range(1, 6) if feasible(F, nu, nh, k)), None)
        print(f"  {name}: H gain {(-(nh*np.log(nh+1e-300)).sum() + (nu*np.log(nu)).sum()):.4f} nats; claimed k={kc}, minimal feasible k={kmin} "
              f"{'OK' if (kmin is not None and kmin <= kc) or kc > 5 else 'VIOLATION'}")
