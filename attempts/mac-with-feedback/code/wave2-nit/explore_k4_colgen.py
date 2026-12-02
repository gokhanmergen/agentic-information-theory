"""Explore higher-k strategies:
1) Inspect support sizes of kramer_k2_best, whalf_k2_best, whalf_k3_best.
2) Try column generation / structured subsets for:
   - W_{1/2} at k = 4 (Markov / 2-step-memory + count strategies + iterative gradient column generation!)
   - Kramer at k = 3 (binary-summary feedback strategies!)
"""
import itertools
import time
import numpy as np
from cl_opt_fast import optimize_cl_fast, cl_val_and_grad, _H_and_grad, super_channel


def build_W_half_3d():
    W = np.zeros((2, 2, 2))
    for x1 in range(2):
        for x2 in range(2):
            p = 0.5 * (x1 + x2)
            W[x1, x2] = [1 - p, p]
    return W


def build_W_kramer_3d():
    W = np.zeros((2, 2, 4))
    for x1 in range(2):
        for x2 in range(2):
            for n in range(2):
                W[x1, x2, x1 + x2 + n] += 0.5
    return W


def inspect_saved():
    for name in ["kramer_k2_best.npz", "whalf_k2_best.npz", "whalf_k3_best.npz"]:
        d = np.load(f"attempts/mac-with-feedback/code/wave2-nit/{name}")
        pu, P1, P2 = d["pu"], d["P1"], d["P2"]
        s1 = (P1 > 1e-4).sum(axis=1)
        s2 = (P2 > 1e-4).sum(axis=1)
        print(f"{name}: val={float(d['val']):.8f}, pu={np.round(pu, 4)}, supp1={s1.tolist()}, supp2={s2.tolist()}")


def build_V_from_strategy_list(W, k, strats1, strats2):
    """strats1: list of arrays of shape (ny^k, k) giving x_i(y^k) for each y^k."""
    ny = W.shape[2]
    ys = np.array(list(itertools.product(range(ny), repeat=k)), dtype=np.int32)  # (nyk, k)
    X1 = np.array(strats1, dtype=np.int32)  # (n1, nyk, k)
    X2 = np.array(strats2, dtype=np.int32)  # (n2, nyk, k)
    V = np.ones((len(X1), len(X2), len(ys)), dtype=np.float64)
    for i in range(k):
        V *= W[X1[:, None, :, i], X2[None, :, :, i], ys[None, None, :, i]]
    return V


def whalf_k4_all_strategies_table():
    """For W_{1/2} at k=4: there are 2^15 = 32768 strategies, 16 output sequences y^4.
    Precompute X_all of shape (32768, 16, 4) — only 2 MB!"""
    ys = list(itertools.product(range(2), repeat=4))
    # Prefix indexing:
    # step 0: bit 0 (1 prefix)
    # step 1: bits 1..2 (2 prefixes: y0 in {0,1})
    # step 2: bits 3..6 (4 prefixes: 2*y0 + y1)
    # step 3: bits 7..14 (8 prefixes: 4*y0 + 2*y1 + y2)
    ids = np.arange(1 << 15, dtype=np.int32)
    X = np.zeros((1 << 15, 16, 4), dtype=np.int8)
    for c, (y0, y1, y2, y3) in enumerate(ys):
        X[:, c, 0] = (ids >> 0) & 1
        X[:, c, 1] = (ids >> (1 + y0)) & 1
        X[:, c, 2] = (ids >> (3 + 2 * y0 + y1)) & 1
        X[:, c, 3] = (ids >> (7 + 4 * y0 + 2 * y1 + y2)) & 1
    return X, np.array(ys, dtype=np.int32)


def run_whalf_k4_colgen():
    t0 = time.time()
    W = build_W_half_3d()
    X_all, ys = whalf_k4_all_strategies_table()
    # Initial pool: all 1-step-memory (last-output) strategies:
    # x0 (2) * x1(y0) (4) * x2(y1) (4) * x3(y2) (4) = 128 strategies!
    init_ids = []
    for x0 in range(2):
        for f1 in range(4):
            for f2 in range(4):
                for f3 in range(4):
                    b = x0
                    b |= (f1 & 1) << 1
                    b |= ((f1 >> 1) & 1) << 2
                    for y0 in range(2):
                        for y1 in range(2):
                            b |= ((f2 >> y1) & 1) << (3 + 2 * y0 + y1)
                            for y2 in range(2):
                                b |= ((f3 >> y2) & 1) << (7 + 4 * y0 + 2 * y1 + y2)
                    init_ids.append(b)
    pool1 = np.array(sorted(set(init_ids)), dtype=np.int32)
    pool2 = pool1.copy()
    print(f"\n=== W_{{1/2}} k = 4 Column Generation (init pool = {len(pool1)}) ===", flush=True)

    nu = 4
    best_overall = None
    for rnd in range(6):
        V = build_V_from_strategy_list(W, 4, X_all[pool1], X_all[pool2])
        res = optimize_cl_fast(V, k=4, nu=nu, mode="sum", restarts=8 if rnd == 0 else 6,
                               seed=500 + rnd, maxiter=500)
        print(f"  round {rnd} (|S1|={len(pool1)}, |S2|={len(pool2)}): sum={res['val']:.8f} "
              f"(A1={res['A1']:.6f}, A2={res['A2']:.6f}, B={res['B']:.6f}) [{time.time()-t0:.1f}s]", flush=True)
        if best_overall is None or res["val"] > best_overall["val"]:
            best_overall = dict(res, pool1=pool1.copy(), pool2=pool2.copy())

        # Column generation: find best strategies in ALL 32768 to add!
        # Keep active strategies (prob > 1e-4) in pool1, pool2
        pu, P1, P2 = res["pu"], res["P1"], res["P2"]
        act1 = np.where(P1.max(axis=0) > 1e-4)[0]
        act2 = np.where(P2.max(axis=0) > 1e-4)[0]
        # Compute gradient of w0*(A1+A2) + w1*B w.r.t. adding a candidate strategy s1 for each u!
        # Wait: at the optimum, A1+A2 and B are nearly equal; use softmin weights at beta=5000
        beta = 5000.0
        vals = np.array([res["A1"] + res["A2"], res["B"]]) * 4.0
        m = vals.min()
        ex = np.exp(-beta * (vals - m))
        w = ex / ex.sum()
        w0, w1 = w[0], w[1]

        # Precompute current Q2[u, b, y] and py[y] using ONLY active b in act2
        V_act2 = V[:, act2, :]  # (|pool1|, |act2|, 16)
        P2_act = P2[:, act2]    # (nu, |act2|)
        Q2 = np.tensordot(P1, V_act2, axes=([1], [0]))  # (nu, |act2|, 16)
        _, dHQ2 = _H_and_grad(Q2)                       # (nu, |act2|, 16)
        py_u = np.einsum("ub,uby->uy", P2_act, Q2)
        py = pu @ py_u
        _, dHY = _H_and_grad(py)                        # (16,)

        # Evaluate ALL 32768 candidate strategies for user 1 against active user 2 strategies!
        # V_cand1: (32768, |act2|, 16)
        X2_act = X_all[pool2[act2]]  # (|act2|, 16, 4)
        V_cand1 = np.ones((32768, len(act2), 16), dtype=np.float64)
        for i in range(4):
            V_cand1 *= W[X_all[:, None, :, i], X2_act[None, :, :, i], ys[None, None, :, i]]
        HV_cand1, _ = _H_and_grad(V_cand1)  # (32768, |act2|)

        # For each u and candidate a:
        # dHc/dP1[u, a] = pu[u] * sum_b P2_act[u, b] HV_cand1[a, b]
        # dH2/dP1[u, a] = pu[u] * sum_{b, y} P2_act[u, b] dHQ2[u, b, y] V_cand1[a, b, y]
        # dH1/dP1[u, a] = pu[u] * H(sum_b P2_act[u, b] V_cand1[a, b, :])
        # dHY/dP1[u, a] = pu[u] * sum_y (sum_b P2_act[u, b] V_cand1[a, b, y]) dHY[y]
        W2_wt = P2_act[:, :, None] * dHQ2  # (nu, |act2|, 16)
        # grad_score[u, a] (ignoring pu[u] factor):
        new1 = set(pool1[act1].tolist())
        for u in range(nu):
            if pu[u] < 1e-4:
                continue
            dHc = HV_cand1 @ P2_act[u]  # (32768,)
            dH2 = np.einsum("aby,by->a", V_cand1, W2_wt[u])
            q1_u = np.einsum("aby,b->ay", V_cand1, P2_act[u])  # (32768, 16)
            dH1, _ = _H_and_grad(q1_u)
            dHY_u = q1_u @ dHY
            score = w0 * (dH2 + dH1 - 2.0 * dHc) + w1 * (dHY_u - dHc)
            top = np.argsort(score)[-25:]
            new1.update(top.tolist())

        # Symmetrically for user 2 against active user 1!
        P1_act = P1[:, act1]
        V_act1 = V[act1, :, :]
        Q1 = np.tensordot(P2, V_act1, axes=([1], [1]))  # (nu, |act1|, 16)
        _, dHQ1 = _H_and_grad(Q1)
        X1_act = X_all[pool1[act1]]
        V_cand2 = np.ones((len(act1), 32768, 16), dtype=np.float64)
        for i in range(4):
            V_cand2 *= W[X1_act[:, None, :, i], X_all[None, :, :, i], ys[None, None, :, i]]
        HV_cand2, _ = _H_and_grad(V_cand2)
        W1_wt = P1_act[:, :, None] * dHQ1
        new2 = set(pool2[act2].tolist())
        for u in range(nu):
            if pu[u] < 1e-4:
                continue
            dHc = P1_act[u] @ HV_cand2
            dH1 = np.einsum("aby,ay->b", V_cand2, W1_wt[u])
            q2_u = np.einsum("aby,a->by", V_cand2, P1_act[u])
            dH2, _ = _H_and_grad(q2_u)
            dHY_u = q2_u @ dHY
            score = w0 * (dH1 + dH2 - 2.0 * dHc) + w1 * (dHY_u - dHc)
            top = np.argsort(score)[-25:]
            new2.update(top.tolist())

        pool1 = np.array(sorted(new1), dtype=np.int32)
        pool2 = np.array(sorted(new2), dtype=np.int32)

    np.savez("attempts/mac-with-feedback/code/wave2-nit/whalf_k4_best.npz", **best_overall)
    print(f"Best W_{{1/2}} k=4 found: sum={best_overall['val']:.8f} (sym={best_overall['val']/2:.8f})")


if __name__ == "__main__":
    inspect_saved()
    run_whalf_k4_colgen()
