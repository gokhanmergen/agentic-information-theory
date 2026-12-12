"""CGP sum-rate search on the single-letter M-ary switch MAC (attempt 2026-12-11, claude-opus-5-5).
Channel: S ~ Bern(p), Y = X1 if S=0, Y = X2 if S=1, alphabets [M].
CGP region (gemini attempt Claim 4 Step 4) with U_i = X_i, common auxiliary U0 in [K].
Objective: max t s.t. t <= A1+A2, t <= A3, t <= A4, A1, A2 >= 0 (SLSQP, random restarts).
Usage: python3 cgp_mary_switch_search.py M K p_num p_den seed restarts
"""
import numpy as np, sys
from scipy.optimize import minimize


def H(q):
    q = q[q > 1e-300]
    return -(q * np.log2(q)).sum()


def sm(z):
    e = np.exp(z - z.max(-1, keepdims=True))
    return e / e.sum(-1, keepdims=True)


def make(M, K, p):
    PS = np.array([1 - p, p])
    Yoh = np.zeros((2, M, M, M))
    for a in range(M):
        for b in range(M):
            Yoh[0, a, b, a] = 1
            Yoh[1, a, b, b] = 1

    def unpack(th):
        i = 0
        a = th[i:i + 2 * K].reshape(2, K); i += 2 * K
        b = th[i:i + 2 * K * M].reshape(2, K, M); i += 2 * K * M
        c = th[i:i + 2 * K * M].reshape(2, K, M)
        return sm(a), sm(b), sm(c)

    def joint_from(pu, p1, p2):
        J = PS[:, None, None, None] * pu[:, :, None, None] * p1[:, :, :, None] * p2[:, :, None, :]
        return J[..., None] * Yoh[:, None, :, :, :]  # s,u,v1,v2,y

    def terms_J(J5):
        def h(*keep):
            ax = tuple(i for i in range(5) if i not in keep)
            return H(J5.sum(axis=ax).ravel())
        Hu = h(1)
        I_V1V2_Y_U = h(1, 2, 3) + h(1, 4) - h(1, 2, 3, 4) - Hu
        I_V1_S_U = h(1, 2) + h(0, 1) - h(0, 1, 2) - Hu
        I_V2_S_U = h(1, 3) + h(0, 1) - h(0, 1, 3) - Hu
        I_V1_Y_UV2 = h(1, 2, 3) + h(1, 3, 4) - h(1, 2, 3, 4) - h(1, 3)
        I_V2_Y_UV1 = h(1, 2, 3) + h(1, 2, 4) - h(1, 2, 3, 4) - h(1, 2)
        I_U_Y = h(1) + h(4) - h(1, 4)
        I_U_S = h(1) + h(0) - h(0, 1)
        A3 = I_V1V2_Y_U - I_V1_S_U - I_V2_S_U
        A4 = A3 + I_U_Y - I_U_S
        A1 = I_V1_Y_UV2 - I_V1_S_U
        A2 = I_V2_Y_UV1 - I_V2_S_U
        return np.array([A1, A2, A3, A4])

    terms = lambda th: terms_J(joint_from(*unpack(th)))
    return unpack, joint_from, terms_J, terms


if __name__ == '__main__':
    M = int(sys.argv[1]); K = int(sys.argv[2]); p = float(sys.argv[3]) / float(sys.argv[4])
    rng = np.random.default_rng(int(sys.argv[5])); R = int(sys.argv[6])
    unpack, joint_from, terms_J, terms = make(M, K, p)
    nth = 2 * K + 4 * K * M
    best = -1
    for r in range(R):
        x0 = np.concatenate([rng.normal(0, 3, nth), [0.0]])
        cons = [{'type': 'ineq', 'fun': (lambda z, j=j: terms(z[:-1])[j] - (z[-1] if j >= 2 else 0))} for j in range(4)]
        cons.append({'type': 'ineq', 'fun': lambda z: terms(z[:-1])[0] + terms(z[:-1])[1] - z[-1]})
        res = minimize(lambda z: -z[-1], x0, constraints=cons, method='SLSQP',
                       options={'maxiter': 800, 'ftol': 1e-12})
        T = terms(res.x[:-1])
        val = min(T[0] + T[1], T[2], T[3]) if min(T[0], T[1]) >= -1e-9 else -1
        if val > best:
            best = val; bx = res.x
            print(r, val, T, flush=True)
    pu, p1, p2 = unpack(bx[:-1])
    np.set_printoptions(precision=4, suppress=True)
    print('best', best)
    print('P(u|s)', pu); print('P(x1|s,u)', p1); print('P(x2|s,u)', p2)
