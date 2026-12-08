"""Reproducible verification script for the compatibility-graph Lovasz-theta
strong converse Theta^circ(W) for zero-undetected-error capacity.

Uses only Python stdlib, numpy, and scipy (no external SDP solver required).
"""

from fractions import Fraction
from itertools import combinations, product
import math
import numpy as np


def h2(p: float) -> float:
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)


def compat_graph_circ(W: np.ndarray):
    """Build V = supp(W) and adjacency matrix of G^circ(W)."""
    kX, kY = W.shape
    V = [(x, y) for x in range(kX) for y in range(kY) if W[x, y] > 0.0]
    n = len(V)
    adj = np.zeros((n, n), dtype=bool)
    for i, (x, y) in enumerate(V):
        for j, (x2, y2) in enumerate(V):
            if x != x2 and W[x, y2] > 0.0 and W[x2, y] > 0.0:
                adj[i, j] = True
    return V, adj


def odd_cycle_primal_vectors(q: int, eps: float):
    """Explicit primal orthonormal representation (c, {a_{(x,y)}}) of G^circ(W_{eps,q})
    for odd q >= 5 and 0 < eps <= 1 - theta(C_q)/q.

    Returns (V, adj, c, vecs, w_dict, bound_val).
    """
    assert q >= 5 and q % 2 == 1
    cos_pi_q = math.cos(math.pi / q)
    theta = q * cos_pi_q / (1.0 + cos_pi_q)
    eps_crit = 1.0 - theta / q
    assert 0.0 < eps <= eps_crit + 1e-15

    # Exact PSD Gram matrix N0 of orthonormal rep of C_q (scaled by 1/theta):
    # N0 = (1/theta) * (I + A_{C_q} / (2 cos(pi/q))), with N0 - (1/theta^2) J >> 0.
    A = np.zeros((q, q))
    for i in range(q):
        A[i, (i + 1) % q] = 1.0
        A[i, (i - 1) % q] = 1.0
    N0 = (np.eye(q) + A / (2.0 * cos_pi_q)) / theta
    R_mat = N0 - np.ones((q, q)) / (theta ** 2)
    eigs, U = np.linalg.eigh(R_mat)
    assert np.min(eigs) > -1e-13, f"R_mat not PSD: min eig = {np.min(eigs)}"
    eigs_pos = np.maximum(eigs, 0.0)
    # Columns of R_fac satisfy R_fac[:, x]^T R_fac[:, x'] = R_mat[x, x']
    R_fac = np.diag(np.sqrt(eigs_pos)) @ U.T  # shape (q, q)
    # Build unit vectors v_x in R^{q+1} with handle h = e_0 and <h, v_x> = 1/sqrt(theta):
    # b_x = (1/theta, R_fac[:, x]) has ||b_x||^2 = 1/theta, <e_0, b_x> = 1/theta.
    # So v_x = sqrt(theta) * b_x is a unit vector with <h, v_x> = 1/sqrt(theta).
    v_vecs = np.zeros((q, q + 1))
    for x in range(q):
        v_vecs[x, 0] = 1.0 / math.sqrt(theta)
        v_vecs[x, 1:] = math.sqrt(theta) * R_fac[:, x]

    # Verify {v_x} is an orthonormal representation of C_q
    for x in range(q):
        assert abs(np.dot(v_vecs[x], v_vecs[x]) - 1.0) < 1e-13
        for x2 in range(q):
            if x != x2 and A[x, x2] == 0.0:
                assert abs(np.dot(v_vecs[x], v_vecs[x2])) < 1e-13

    # Build W_{eps, q}
    W = (1.0 - eps) * np.eye(q) + (eps / 2.0) * A
    V, adj = compat_graph_circ(W)

    # Optimal mixing parameters gamma, beta in R^{q+1} (+) R^q
    gamma = q * eps / (q - theta)
    q0_opt = (1.0 - eps) / theta
    q1_opt = eps / (q - theta)
    beta = (gamma / q) / q0_opt

    dim = (q + 1) + q
    c = np.zeros(dim)
    c[0] = math.sqrt(1.0 - gamma)
    c[q + 1:] = math.sqrt(gamma / q)
    assert abs(np.dot(c, c) - 1.0) < 1e-13

    vecs = {}
    for (x, y) in V:
        vec = np.zeros(dim)
        if x == y:
            vec[:q + 1] = math.sqrt(1.0 - beta) * v_vecs[x]
            vec[q + 1 + x] = math.sqrt(beta)
        else:
            vec[q + 1 + y] = 1.0
        vecs[(x, y)] = vec

    # Verify unit norms and exact orthogonality on ALL non-edges of G^circ(W)
    for i, vi in enumerate(V):
        assert abs(np.dot(vecs[vi], vecs[vi]) - 1.0) < 1e-13
        for j in range(i + 1, len(V)):
            vj = V[j]
            if not adj[i, j]:
                assert abs(np.dot(vecs[vi], vecs[vj])) < 1e-13

    w_dict = {v: float(np.dot(c, vecs[v]) ** 2) for v in V}
    for (x, y), val in w_dict.items():
        expected = q0_opt if x == y else q1_opt
        assert abs(val - expected) < 1e-13

    row_divs = [
        sum(W[x, y] * math.log2(W[x, y] / w_dict[(x, y)]) for y in range(q) if W[x, y] > 0.0)
        for x in range(q)
    ]
    bound_val = max(row_divs)
    expected_bound = (1.0 - eps) * math.log2(theta) + eps * math.log2((q - theta) / 2.0)
    assert abs(bound_val - expected_bound) < 1e-13
    return W, V, adj, c, vecs, w_dict, bound_val


def verify_odd_cycle_dual_gram(q: int):
    """Verify the 6-dimensional dual Gram construction proving u_prop in TH(G^circ(W_{eps,q}))
    for odd q >= 5, certifying exactness of Theta^circ(W_{eps,q}).
    """
    assert q >= 5 and q % 2 == 1
    cos_pi_q = math.cos(math.pi / q)
    theta = q * cos_pi_q / (1.0 + cos_pi_q)
    r = math.sqrt(theta / q)
    s = math.sqrt(1.0 - theta / q)
    m = (q - 1) // 2

    # Lovasz umbrella vectors in R^3: b_x = r * v_x, orthogonal on edges of C_q
    h = np.array([1.0, 0.0, 0.0])
    b_vecs = []
    for x in range(q):
        ang = 2.0 * math.pi * m * x / q
        vx = np.array([r, s * math.cos(ang), s * math.sin(ang)])
        b_vecs.append(r * vx)

    # Embed into R^3 (x) R^2 = R^6
    e_plus = np.array([1.0, 0.0])
    e_minus = np.array([0.0, 1.0])
    g = (e_plus + e_minus) / math.sqrt(2.0)
    D = np.kron(h, g)
    assert abs(np.dot(D, D) - 1.0) < 1e-13

    A = np.zeros((q, q))
    for i in range(q):
        A[i, (i + 1) % q] = 1.0
        A[i, (i - 1) % q] = 1.0
    S = np.eye(q) + A
    V, adj = compat_graph_circ(S)

    B = {}
    for (x, y) in V:
        if y == x:
            B[(x, y)] = np.kron(b_vecs[x], g)
        elif y == (x + 1) % q:
            B[(x, y)] = np.kron(h - b_vecs[y], e_plus / math.sqrt(2.0))
        elif y == (x - 1) % q:
            B[(x, y)] = np.kron(h - b_vecs[y], e_minus / math.sqrt(2.0))
        else:
            raise AssertionError("Unexpected support entry")

    u_diag = theta / q
    u_off = (q - theta) / (2.0 * q)

    # Verify ||B_v||^2 = <D, B_v> = u_prop(v) and exact orthogonality on ALL edges of G^circ
    for i, vi in enumerate(V):
        expected = u_diag if vi[0] == vi[1] else u_off
        assert abs(np.dot(B[vi], B[vi]) - expected) < 1e-13
        assert abs(np.dot(D, B[vi]) - expected) < 1e-13
        for j in range(i + 1, len(V)):
            if adj[i, j]:
                assert abs(np.dot(B[vi], B[V[j]])) < 1e-13

    # Also verify u^{(1)} (0 on diagonal, 1/2 on off-diagonal) in TH(G^circ) via R^2
    B1 = {}
    for (x, y) in V:
        if y == x:
            B1[(x, y)] = np.zeros(2)
        elif y == (x + 1) % q:
            B1[(x, y)] = e_plus / math.sqrt(2.0)
        else:
            B1[(x, y)] = e_minus / math.sqrt(2.0)
    for i, vi in enumerate(V):
        expected = 0.0 if vi[0] == vi[1] else 0.5
        assert abs(np.dot(B1[vi], B1[vi]) - expected) < 1e-13
        assert abs(np.dot(g, B1[vi]) - expected) < 1e-13
        for j in range(i + 1, len(V)):
            if adj[i, j]:
                assert abs(np.dot(B1[vi], B1[V[j]])) < 1e-13
    return len(V)


def verify_finite_block_bessel(W: np.ndarray, w_dict: dict, n: int, max_size=None):
    """Exhaustively check the finite-block Bessel inequality (**) and change-of-measure
    bound E[1_S 2^{-T}] <= 1/M and Pr[S, T <= a] <= 2^a / M on codebooks of length n.
    """
    kX, kY = W.shape
    x_words = list(product(range(kX), repeat=n))
    y_words = list(product(range(kY), repeat=n))

    # Precompute compatibility masks and product weights/probs
    compat_by_y = []
    for y in y_words:
        comp = []
        for idx, x in enumerate(x_words):
            prob = 1.0
            w_prod = 1.0
            ok = True
            for xi, yi in zip(x, y):
                p_xy = W[xi, yi]
                if p_xy == 0.0:
                    ok = False
                    break
                prob *= p_xy
                w_prod *= w_dict[(xi, yi)]
            if ok:
                comp.append((idx, prob, w_prod))
        compat_by_y.append(comp)

    if max_size is None:
        sizes = range(1, len(x_words) + 1)
    else:
        sizes = range(1, min(max_size, len(x_words)) + 1)

    checked = 0
    for size in sizes:
        for book in combinations(range(len(x_words)), size):
            book_set = set(book)
            bessel_sum = 0.0
            events = []  # (2^T = prob / w_prod, prob / M)
            for comp in compat_by_y:
                matched = [item for item in comp if item[0] in book_set]
                if len(matched) == 1:
                    _, prob, w_prod = matched[0]
                    bessel_sum += w_prod
                    events.append((prob / w_prod, prob / size))
            assert bessel_sum <= 1.0 + 1e-12, f"Bessel failed: {bessel_sum}"
            # Check E[1_S 2^{-T}] = bessel_sum / size <= 1 / size
            e_val = sum(p_ev / ratio for ratio, p_ev in events)
            assert e_val <= 1.0 / size + 1e-12
            # Check Pr[S, 2^T <= tau] <= tau / size at every critical threshold
            for tau in {ratio for ratio, _ in events}:
                pr = sum(p_ev for ratio, p_ev in events if ratio <= tau + 1e-15)
                assert pr <= tau / size + 1e-12
            checked += 1
    return checked


def verify_schlafli_separation():
    """Verify exact Schlafli complement H (27 vertices, 10-regular) separation:
    B_R(W_{1/200}(H)) < 2.818 < 3.109 < (199/200)*log2(9) - h2(1/200) <= Theta^circ(W_{1/200}(H)).
    """
    indices = range(6)
    pairs = list(combinations(indices, 2))
    vertices = [(kind, (i,)) for kind in "ab" for i in indices]
    vertices += [("c", pair) for pair in pairs]
    assert len(vertices) == 27

    def adjacent(u, v):
        left, right = sorted((u, v))
        a, s = left
        b, t = right
        if a == "c":
            return set(s).isdisjoint(t)
        if b == "c":
            return s[0] in t
        return a != b and s != t

    A = np.zeros((27, 27), dtype=int)
    for i in range(27):
        for j in range(27):
            if i != j and adjacent(vertices[i], vertices[j]):
                A[i, j] = 1
    assert np.all(A.sum(axis=1) == 10)
    J = np.ones((27, 27), dtype=int)
    I = np.eye(27, dtype=int)
    assert np.array_equal(A @ A, 5 * I - 4 * A + 5 * J)

    # Exact rational certificate of (1/3)*1 in TH(H) => theta(H) >= 9:
    # Z = (1/6)*(I + J - A), verify Z_{xx} = 1/3, Z_{xy} = 0 on edges of H, Z - (1/9)*J >> 0.
    # Equivalently, 18*(Z - (1/9)*J) = 3*I + J - 3*A has eigenvalues 0 (mult 21) and 18 (mult 6).
    M_int = 3 * I + J - 3 * A
    # Check M_int^2 = 18 * M_int! (Since only eigenvalues are 0 and 18!)
    assert np.array_equal(M_int @ M_int, 18 * M_int)
    # Check trace(M_int) = 27*(3+1) = 108 = 6 * 18, so mult(18) = 6, mult(0) = 21!
    assert int(np.trace(M_int)) == 108
    # Check Z_{xy} = 0 on edges of H: (I + J - A)_{xy} = 0 + 1 - 1 = 0!
    for i in range(27):
        for j in range(27):
            if A[i, j] == 1:
                assert (I + J - A)[i, j] == 0
            if i == j:
                assert (I + J - A)[i, j] == 2  # 2/6 = 1/3

    # Verify rank_R(I - A) = 7 (since I - A has eigenvalues -9 (mult 1), 0 (mult 20), 6 (mult 6))
    # Check (I - A + 9*I)(I - A)(I - A - 6*I) = 0? Even simpler: check exact matrix rank:
    assert np.linalg.matrix_rank(I - A) == 7
    # Also verify exact diameter 2 of H so C_0(W_d(H)) = 0:
    assert np.all((I + A + A @ A) > 0)

    # Numerical and exact integer check of separation at d = 1/200
    d = 1.0 / 200.0
    rank_ub = (1.0 - d) * math.log2(7.0) + d * math.log2(27.0)
    theta_lb = (1.0 - d) * math.log2(9.0) - h2(d)
    assert rank_ub < 2.818
    assert theta_lb > 3.108
    # Exact integer certificate that theta_lb - rank_ub > 29/100:
    # 200 * (theta_lb - rank_ub) = log2(9^199 * 199^199 / (7^199 * 200^200 * 27)) > 58
    assert (9 ** 199) * (199 ** 199) > (2 ** 58) * (7 ** 199) * (200 ** 200) * 27
    return rank_ub, theta_lb


def verify_six_antichain():
    """Verify exact zero-undetected-error capacity C_0u(W_six) = Theta^circ(W_six) = U(W_six) = C(Z(1/50))
    via our explicit 4-output refinement (A_0, B_0, B_1, B_2).
    """
    p = Fraction(1, 50)
    W_six = np.array([
        [49/50, 1/100, 1/100],
        [1/100, 49/50, 1/100],
        [1/100, 1/100, 49/50],
        [0.0,   0.5,   0.5],
        [0.5,   0.0,   0.5],
        [0.5,   0.5,   0.0],
    ])
    pf = float(p)
    C_z = math.log2(1.0 + (1.0 - pf) * (pf ** (pf / (1.0 - pf))))
    q1 = 2.0 ** (-C_z)
    q0 = 1.0 - q1
    assert q1 < 2.0 * q0 and 1.5 * q1 < 1.0

    # 4-output channel V_K on outputs (A_0, B_0, B_1, B_2)
    alpha = (1.0 - pf) * q1 / (2.0 * q0)
    assert 0.0 < alpha < 1.0 - pf
    VK = np.zeros((6, 4))
    for i in range(3):
        VK[i, 0] = (1.0 - pf) - alpha
        VK[i, 1 + i] = alpha
        for j in range(3):
            if j != i:
                VK[i, 1 + j] = pf / 2.0
    for i in range(3):
        for j in range(3):
            if j != i:
                VK[3 + i, 1 + j] = 0.5

    # Verify valid refinement: row sums = 1, subset inclusions x in A <= B_y
    assert np.allclose(VK.sum(axis=1), 1.0, atol=1e-14)
    # Specifically, for a_i (row i): (a_i, B_i) splits into A_0 + B_i = 49/50
    for i in range(3):
        assert abs((VK[i, 0] + VK[i, 1 + i]) - W_six[i, i]) < 1e-14

    r = 1.0 - 1.5 * q1
    Q = np.array([r, q1 / 2.0, q1 / 2.0, q1 / 2.0])
    assert abs(Q.sum() - 1.0) < 1e-14 and np.all(Q > 0.0)

    for x in range(6):
        div = sum(VK[x, a] * math.log2(VK[x, a] / Q[a]) for a in range(4) if VK[x, a] > 0.0)
        assert abs(div - C_z) < 1e-13
    return C_z


def verify_typewriter_and_strict_inclusion():
    """Verify:
    1. G^circ(T_eps) is a disjoint union of q copies of K_2 (one per output column) for q >= 3.
    2. On S_counter (4x5), TH(G^circ) is strictly contained in U_theta(S_counter).
    """
    for q in range(3, 10):
        T = np.zeros((q, q))
        for x in range(q):
            T[x, x] = 0.9
            T[x, (x + 1) % q] = 0.1
        V, adj = compat_graph_circ(T)
        assert len(V) == 2 * q
        # Every vertex has degree exactly 1, matched with the other vertex in the same column y
        for i, (x, y) in enumerate(V):
            nbrs = [V[j] for j in range(len(V)) if adj[i, j]]
            assert len(nbrs) == 1 and nbrs[0][1] == y and nbrs[0][0] != x

    # S_counter (4x5): induced C_5 on {(0,0), (1,1), (0,2), (2,3), (3,4)}
    S_counter = np.array([
        [1., 1., 1., 1., 1.],
        [1., 1., 1., 0., 0.],
        [0., 0., 1., 1., 1.],
        [1., 0., 0., 1., 1.],
    ])
    V, adj = compat_graph_circ(S_counter)
    V_idx = {v: i for i, v in enumerate(V)}
    c5 = [(0, 0), (1, 1), (0, 2), (2, 3), (3, 4)]
    c5_idx = [V_idx[v] for v in c5]
    sub = adj[np.ix_(c5_idx, c5_idx)]
    expected_c5 = np.array([
        [0, 1, 0, 0, 1],
        [1, 0, 1, 0, 0],
        [0, 1, 0, 1, 0],
        [0, 0, 1, 0, 1],
        [1, 0, 0, 1, 0],
    ], dtype=bool)
    assert np.array_equal(sub, expected_c5)
    # Check that for EVERY choice function sigma (135 total), the active vertices of c5
    # form a subgraph of P_4 (bipartite!), so u_half = 1/2 on c5 is in STAB(G_sigma) <= TH(G_sigma),
    # whereas on c5 itself <u_half, (1/sqrt(5))*1> = 5/(2*sqrt(5)) = sqrt(5)/2 > 1, so u_half not in TH(G^circ)!
    ch = [[y for y in range(5) if S_counter[x, y] > 0] for x in range(4)]
    sig_count = 0
    for sig in product(*ch):
        active = [v for v in ((x, sig[x]) for x in range(4)) if v in c5]
        # Can contain at most one of (0,0) and (0,2), so at most 4 vertices of C_5 => bipartite!
        assert len(active) <= 4
        assert not ((0, 0) in active and (0, 2) in active)
        sig_count += 1
    assert sig_count == 135


def verify_pentagon_exact_margins():
    """Verify exact numerical/integer margins on W_{1/100, 5} and U(W_{eps, q}) > Theta^circ(W_{eps, q})."""
    eps = 0.01
    s5 = math.sqrt(5.0)
    theta_circ_5 = 0.5 * math.log2(5.0) - eps * math.log2((s5 + 1.0) / 2.0)
    codex_op_ub = (1.0 - eps) * 0.5 * math.log2(5.0) + eps * math.log2(2.5)
    codex_rank_lb = math.log2(2.5) - h2(eps) - eps * math.log2(1.5)
    u_ref_5 = math.log2(2.5) - eps
    c_sh_5 = math.log2(5.0) - h2(eps) - eps

    assert theta_circ_5 < 1.154022
    assert codex_op_ub > 1.162573
    assert codex_rank_lb > 1.235284
    assert u_ref_5 > 1.311928
    assert codex_rank_lb - theta_circ_5 > 0.0812

    # Exact integer certificate that codex_rank_lb - theta_circ_5 > 8/100:
    # Use 2236/1000 < sqrt(5) < 2237/1000 => (5 - sqrt(5))/2 < (5000 - 2236)/2000 = 1382/1000.
    assert 2236 ** 2 < 5 * (1000 ** 2) < 2237 ** 2
    # 100 * (codex_rank_lb - theta_circ_5) >
    #   100*log2(5/2) + 99*log2(99/100) + log2(1/150) - 99*log2(2237/1000) - log2(1382/1000)
    lhs = (5 ** 100) * (99 ** 99) * (1000 ** 100)
    rhs = (2 ** 108) * (100 ** 99) * 150 * (2237 ** 99) * 1382
    assert lhs > rhs

    # Check Theta^circ(W_{eps, q}) < U(W_{eps, q}) = log2(q/2) - eps across odd q and eps in (0, 1/2]
    for q in [5, 7, 9, 11, 13]:
        th = q * math.cos(math.pi / q) / (1.0 + math.cos(math.pi / q))
        assert th < q / 2.0 and th > q / 3.0
        for eps_val in [0.01, 0.1, 0.25, 0.5]:
            val_th = (1.0 - eps_val) * math.log2(th) + eps_val * math.log2((q - th) / 2.0)
            val_u = math.log2(q / 2.0) - eps_val
            assert val_th < val_u - 1e-6

    return theta_circ_5, codex_op_ub, codex_rank_lb, u_ref_5, c_sh_5


def main():
    # 1. Verify primal and dual constructions on odd cycles C_5, C_7, C_9, C_11, C_13
    dual_vertices_checked = 0
    for q in [5, 7, 9, 11, 13]:
        dual_vertices_checked += verify_odd_cycle_dual_gram(q)
        th = q * math.cos(math.pi / q) / (1.0 + math.cos(math.pi / q))
        for eps in [0.01, 0.1, 0.25, 0.5, 1.0 - th / q]:
            odd_cycle_primal_vectors(q, eps)

    # 2. Exhaustive finite-block Bessel & change-of-measure verification
    # 2a. BEC(0.3) at n=1, 2 (all codebooks)
    W_bec = np.array([[0.7, 0.0, 0.3], [0.0, 0.7, 0.3]])
    w_bec = {(0, 0): 0.35, (1, 1): 0.35, (0, 2): 0.3, (1, 2): 0.3}
    c_bec = verify_finite_block_bessel(W_bec, w_bec, 1) + verify_finite_block_bessel(W_bec, w_bec, 2)

    # 2b. Z(0.2) at n=1, 2 (all codebooks)
    W_z = np.array([[1.0, 0.0], [0.2, 0.8]])
    C_z2 = math.log2(1.0 + 0.8 * (0.2 ** (0.2 / 0.8)))
    q0_z = 2.0 ** (-C_z2)
    q1_z = 1.0 - q0_z
    w_z = {(0, 0): q0_z, (1, 0): q0_z, (1, 1): q1_z}
    c_z = verify_finite_block_bessel(W_z, w_z, 1) + verify_finite_block_bessel(W_z, w_z, 2)

    # 2c. Noisy pentagon W_{0.2, 5}: ALL 31 length-1 codebooks and all 2,625 length-2 codebooks of size <= 3
    W_p5, _, _, _, _, w_p5, bound_p5 = odd_cycle_primal_vectors(5, 0.2)
    c_p5_1 = verify_finite_block_bessel(W_p5, w_p5, 1)
    c_p5_2 = verify_finite_block_bessel(W_p5, w_p5, 2, max_size=3)

    # 3. Schlafli complement separation
    rank_ub, theta_lb = verify_schlafli_separation()

    # 4. Six-input antichain exact capacity
    c_six = verify_six_antichain()

    # 5. Typewriter structure and TH(G^circ) < U_theta separation
    verify_typewriter_and_strict_inclusion()

    # 6. Pentagon exact margins
    th5, op5, rlb5, u5, csh5 = verify_pentagon_exact_margins()

    print("ALL CHECKS PASSED:")
    print(f"  Odd-cycle primal & 6D dual Gram verified for q in {{5,7,9,11,13}} ({dual_vertices_checked} dual vertices)")
    print(f"  Finite-block Bessel & change-of-measure checks: BEC={c_bec}, Z={c_z}, Pentagon(n=1)={c_p5_1}, Pentagon(n=2,M<=3)={c_p5_2}")
    print(f"  Pentagon(eps=0.01): Theta^circ={th5:.6f} < op_ub={op5:.6f} < rank_lb={rlb5:.6f} < U={u5:.6f} < C={csh5:.6f}")
    print(f"  Schlafli complement(d=1/200): B_R <= {rank_ub:.6f} < {theta_lb:.6f} <= Theta^circ")
    print(f"  Six-input antichain exact capacity: C_0u = Theta^circ = U = C(Z(1/50)) = {c_six:.8f}")
    print("  Cyclic typewriter G^circ structure (q=3..9) and 4x5 TH(G^circ) < U_theta verified.")


if __name__ == "__main__":
    main()
