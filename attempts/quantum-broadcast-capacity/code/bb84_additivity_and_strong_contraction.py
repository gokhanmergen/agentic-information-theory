#!/usr/bin/env python3
"""Numerical checks for attempts/quantum-broadcast-capacity/2026-12-08-claude-opus-5-5-bb84-additivity.md

BB84 semi-deterministic c-q broadcast channel: input x=(u,v) in {0,1}^2,
receiver 1 gets the basis bit u, receiver 2 gets |psi_{u,v}> (Z basis if u=0, X basis if u=1).
Gamma(N^n) = max_P [H(U^n) - S(B^n)]; C_sum = 1 + Gamma_reg, M_sum = 1 + Gamma.

Part A: n=2, exhaustive over the 4^3 assignments u^2 -> v^2 (the state of u=00 fixed to |00>
         by the local Pauli symmetry), multistart local optimisation over the law of U^2.
Part B: n=3, random-restart hill climbing over assignments u^3 -> v^3.
Part C: adversarial BFGS on the strong qubit inequality 2 S(QB) >= S(Q) + S(QX)
         and on the 2-basis conjecture of the 2026-12-05 attempt, d_Q = 1, 2, 3.
Part D: exact failure of the strong form S(B) >= (1 - 1/d) H(X) for 2-MUB channels, d >= 3.
Parts A-C are local numerical optimisation, not certificates.
Run: python3 bb84_additivity_and_strong_contraction.py   (numpy, scipy; ~3 min)
"""
import itertools, math
import numpy as np
import scipy.optimize as so

s2 = math.sqrt(0.5)
PSI = {(0, 0): np.array([1, 0.]), (0, 1): np.array([0, 1.]),
       (1, 0): np.array([s2, s2]), (1, 1): np.array([s2, -s2])}


def S_eig(M):
    e = np.linalg.eigvalsh((M + M.conj().T) / 2)
    e = e[e > 1e-15]
    return float(-np.sum(e * np.log2(e)))


def h2(p):
    return 0.0 if p <= 0 or p >= 1 else -p * math.log2(p) - (1 - p) * math.log2(1 - p)


GAMMA1 = 1 - h2((1 + s2) / 2)


def gamma_assign(n, assign, rng, restarts=6):
    us = list(itertools.product([0, 1], repeat=n))
    vecs = []
    for u in us:
        w = np.array([1.])
        for i in range(n):
            w = np.kron(w, PSI[(u[i], assign[u][i])])
        vecs.append(w)
    V = np.array(vecs)
    Gm = V @ V.T  # Gram matrix; S(sum q phi phi^T) = S(sqrt(q) Gm sqrt(q))

    def f(z):
        q = np.exp(z - z.max()); q /= q.sum(); sq = np.sqrt(q)
        H = -np.sum(q[q > 0] * np.log2(q[q > 0]))
        return -(H - S_eig(Gm * np.outer(sq, sq)))
    best = -9
    for k in range(restarts):
        z0 = np.zeros(len(us)) if k == 0 else rng.normal(size=len(us)) * 1.5
        r = so.minimize(f, z0, method='Nelder-Mead',
                        options={'maxiter': 4000, 'xatol': 1e-10, 'fatol': 1e-12})
        r = so.minimize(f, r.x, method='BFGS')
        best = max(best, -r.fun)
    return best


def part_A(rng):
    us = list(itertools.product([0, 1], repeat=2)); vs = us
    best = -9
    for choice in itertools.product(range(4), repeat=3):
        assign = {us[0]: (0, 0)}
        for k, c in enumerate(choice):
            assign[us[k + 1]] = vs[c]
        best = max(best, gamma_assign(2, assign, rng))
    print(f"A: n=2 exhaustive: max Gamma(N^2) = {best:.15f}; 2*Gamma = {2*GAMMA1:.15f}; "
          f"excess = {best - 2*GAMMA1:.2e}")


def part_B(rng, climbs=6, steps=60):
    us = list(itertools.product([0, 1], repeat=3)); vs = us
    best = -9
    for c in range(climbs):
        # climb 0 starts from the aligned (product-optimal) assignment v = 000
        assign = {u: (vs[0] if c == 0 else vs[rng.integers(8)]) for u in us}
        assign[us[0]] = (0, 0, 0)
        cur = gamma_assign(3, assign, rng, restarts=3)
        for _ in range(steps):
            u = us[1 + rng.integers(7)]; old = assign[u]
            assign[u] = vs[rng.integers(8)]
            g = gamma_assign(3, assign, rng, restarts=3)
            if g >= cur: cur = g
            else: assign[u] = old
        best = max(best, cur)
    print(f"B: n=3 hill climbing: max Gamma(N^3) found = {best:.12f}; 3*Gamma = {3*GAMMA1:.12f}; "
          f"excess = {best - 3*GAMMA1:.2e}")


P = [np.outer(PSI[k], PSI[k]) for k in [(0, 0), (0, 1), (1, 0), (1, 1)]]


def blocks(th, dq):
    k = 2 * dq * dq; As = []
    for x in range(4):
        g = th[x * k:(x + 1) * k]
        G = (g[:dq * dq] + 1j * g[dq * dq:]).reshape(dq, dq); As.append(G @ G.conj().T)
    t = sum(np.trace(A).real for A in As)
    return [A / t for A in As]


def gaps(th, dq):
    As = blocks(th, dq)
    SQB = S_eig(sum(np.kron(As[x], P[x]) for x in range(4)))
    SQ = S_eig(sum(As)); SQX = sum(S_eig(A) for A in As)
    SQY = S_eig(As[0] + As[1]) + S_eig(As[2] + As[3])
    return 2 * SQB - SQ - SQX, 2 * SQB - SQ - SQY


def part_C(rng, trials=40):
    for idx, name in [(0, 'strong 2S(QB)-S(Q)-S(QX)'), (1, '2-basis conj 2S(QB)-S(Q)-S(QY)')]:
        for dq in [1, 2, 3]:
            best = 9
            for _ in range(trials):
                r = so.minimize(lambda t: gaps(t, dq)[idx], rng.normal(size=8 * dq * dq),
                                method='BFGS', options={'maxiter': 3000})
                best = min(best, r.fun)
            print(f"C: {name}, d_Q={dq}: min over {trials} BFGS runs = {best:.3e}")


def part_D():
    for d in range(2, 9):
        lhs = math.log2(d); rhs = (1 - 1 / d) * (1 + math.log2(d))
        print(f"D: d={d}: S(B)=log2 d={lhs:.6f}, (1-1/d)H(X)={rhs:.6f}, violation={rhs-lhs:.6f}")


if __name__ == '__main__':
    rng = np.random.default_rng(20261208)
    print(f"Gamma(BB84) = 1 - h2((1+1/sqrt2)/2) = {GAMMA1:.15f}")
    part_D(); part_A(rng); part_B(rng); part_C(rng)
