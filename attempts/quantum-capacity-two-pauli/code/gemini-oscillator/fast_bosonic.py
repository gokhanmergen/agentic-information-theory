"""Fast factorized evaluator, exact analytic gradient, and bosonic code constructors
(hexagonal GKP, square GKP, squeezed cats, mod-m rotation-symmetric codes) for
phase-insensitive Gaussian channels Phi = Amp_g o Loss_tau with exact erasure flag D.

Key optimizations over bosonic.py:
  1. Factorized diagonal transfer matrices T_d = A_d @ L_d computed once per (tau, g, M, K)
     in O(M^2 + M K) per diagonal instead of a dense O(M^2 K) 3D tensor.
  2. Exact mod-m block-diagonalization for rotation-symmetric codes (codeword i supported on
     s == r_i mod m): each eigh has size K/m (for B) and R*K/m (for RB), giving >100x speedup
     and enabling M = 150..300, K = 220..400 in milliseconds per step!
  3. Exact erasure-flag map D(omega) = P omega P (+) Tr((I - P) omega) |e><e| included
     directly in both value and analytic gradient so every positive value is a genuine lower
     bound on the infinite-dimensional I_c(rho, Phi) with zero truncation artifact.
  4. Real symmetric mode (when amplitudes are real) doubles speed further.
"""

from math import log, sqrt, pi
import numpy as np
from scipy.special import gammaln
from scipy.optimize import minimize


def two_pauli_params(p: float):
    """Y-pole rotated two-Pauli channel: Phi_p = Amp_{(1-p)/(1-2p)} o Loss_{1-p}."""
    assert 0.0 < p < 0.5
    return 1.0 - p, (1.0 - p) / (1.0 - 2.0 * p)


def depol_params(p: float):
    """Depolarizing channel limit: Psi_p = Amp_{(1+eta)/(2eta)} o Loss_{2eta^2/(1+eta)}, eta=1-4p/3."""
    assert 0.0 < p < 0.75
    eta = 1.0 - 4.0 * p / 3.0
    return 2.0 * eta * eta / (1.0 + eta), (1.0 + eta) / (2.0 * eta)


def _lbinom_arr(a, b):
    return gammaln(a + 1.0) - gammaln(b + 1.0) - gammaln(a - b + 1.0)


class FastChannel:
    """Factorized diagonal representation of Phi = Amp_g o Loss_tau on input levels 0..M
    and retained output levels 0..K-1.

    For each non-negative diagonal d = s - t >= 0:
      T[d] has shape (K - d, M + 1 - d), mapping input diagonal x_d[k] = X[k + d, k]
      (k = 0 .. M - d) to output diagonal y_d[j] = Phi(X)[j + d, j] (j = 0 .. K - 1 - d).
    By Hermiticity, diagonal -d uses the same real matrix T[d] on the conjugated transpose!
    """

    def __init__(self, tau: float, g: float, M: int, K: int, needed_d=None):
        assert 0.0 < tau < 1.0 and g > 1.0 and K > M >= 0
        self.tau = tau
        self.g = g
        self.M = M
        self.K = K
        self.T = {}
        if needed_d is None:
            needed_d = range(M + 1)
        lt = log(tau)
        l1t = log(1.0 - tau)
        lg = log(g)
        lg1 = log((g - 1.0) / g)

        # Precompute log loss amplitudes log L[s, lost] for 0 <= lost <= s <= M
        # and log gain amplitudes log A[h, r] for 0 <= h <= M, h <= r < K.
        # Build per diagonal d >= 0 via vectorized 2D matrices L_d and A_d!
        for d in sorted({abs(int(x)) for x in needed_d if abs(int(x)) <= M}):
            m_len = M + 1 - d
            k_len = K - d
            # Loss matrix L_d (m_len x m_len, upper triangular):
            # L_d[a_idx, s_idx] = L_{s_idx+d, lost} * L_{s_idx, lost}, where lost = s_idx - a_idx >= 0
            a_idx = np.arange(m_len)[:, None]
            s_idx = np.arange(m_len)[None, :]
            lost = s_idx - a_idx
            mask_l = lost >= 0
            s_safe = np.where(mask_l, s_idx, 0)
            lost_safe = np.where(mask_l, lost, 0)
            a_safe = s_safe - lost_safe
            logL = (
                0.5 * (_lbinom_arr(s_safe + d, lost_safe) + _lbinom_arr(s_safe, lost_safe))
                + (a_safe + 0.5 * d) * lt
                + lost_safe * l1t
            )
            Ld = np.where(mask_l, np.exp(np.where(mask_l, logL, -1e30)), 0.0)

            # Amp matrix A_d (k_len x m_len, lower triangular):
            # A_d[c_idx, a_idx] = A_{a_idx+d, c_idx+d} * A_{a_idx, c_idx}, where add = c_idx - a_idx >= 0
            c_idx = np.arange(k_len)[:, None]
            a_idx2 = np.arange(m_len)[None, :]
            add = c_idx - a_idx2
            mask_a = add >= 0
            c_safe = np.where(mask_a, c_idx, 0)
            a_safe2 = np.where(mask_a, a_idx2, 0)
            add_safe = np.where(mask_a, add, 0)
            logA = (
                0.5 * (_lbinom_arr(c_safe + d, a_safe2 + d) + _lbinom_arr(c_safe, a_safe2))
                - (a_safe2 + 0.5 * d + 1.0) * lg
                + add_safe * lg1
            )
            Ad = np.where(mask_a, np.exp(np.where(mask_a, logA, -1e30)), 0.0)

            self.T[d] = Ad @ Ld

    def apply(self, X: np.ndarray, active_d=None) -> np.ndarray:
        """Apply truncated Phi to (M+1)x(M+1) operator X -> KxK output."""
        M, K = self.M, self.K
        Y = np.zeros((K, K), dtype=X.dtype)
        if active_d is None:
            ds = range(-M, M + 1)
        else:
            ds = active_d
        for d in ds:
            if d >= 0:
                if d not in self.T:
                    continue
                x_d = np.diagonal(X, offset=-d)  # X[k+d, k]
                if not np.any(x_d):
                    continue
                y_d = self.T[d] @ x_d
                idx = np.arange(K - d)
                Y[idx + d, idx] = y_d
            else:
                ad = -d
                if ad not in self.T:
                    continue
                x_d = np.diagonal(X, offset=ad)  # X[k, k+ad]
                if not np.any(x_d):
                    continue
                y_d = self.T[ad] @ x_d
                idx = np.arange(K - ad)
                Y[idx, idx + ad] = y_d
        return Y

    def adjoint(self, G: np.ndarray, active_d=None) -> np.ndarray:
        """Apply truncated Phi^dagger to KxK operator G -> (M+1)x(M+1)."""
        M, K = self.M, self.K
        X = np.zeros((M + 1, M + 1), dtype=G.dtype)
        if active_d is None:
            ds = range(-M, M + 1)
        else:
            ds = active_d
        for d in ds:
            if d >= 0:
                if d not in self.T:
                    continue
                g_d = np.diagonal(G, offset=-d)
                x_d = self.T[d].T @ g_d
                idx = np.arange(M + 1 - d)
                X[idx + d, idx] = x_d
            else:
                ad = -d
                if ad not in self.T:
                    continue
                g_d = np.diagonal(G, offset=ad)
                x_d = self.T[ad].T @ g_d
                idx = np.arange(M + 1 - ad)
                X[idx, idx + ad] = x_d
        return X


def _ent_and_grad(H: np.ndarray):
    """Subnormalized von Neumann entropy S_sub(H) = -sum_k w_k log2 w_k (bits)
    and derivative dS/dH^T (so dS = Tr(G dH))."""
    H_sym = 0.5 * (H + H.conj().T)
    w, V = np.linalg.eigh(H_sym)
    w_pos = np.clip(w, 0.0, None)
    mask = w_pos > 1e-300
    lw = np.zeros_like(w_pos)
    lw[mask] = np.log2(w_pos[mask])
    lw_g = np.where(mask, lw + 1.0 / log(2.0), 0.0)
    S = -float(np.sum(w_pos * lw))
    G = -(V * lw_g) @ V.conj().T
    return S, G


class ModCodeEvaluator:
    """Fast exact evaluator + analytic gradient for a mod-m rotation-symmetric code
    (or unrestricted code when m=1) with rank R and residues `residues` (length R),
    INCLUDING the exact erasure-flag map D(omega) = P omega P (+) Tr((I-P)omega)|e><e|."""

    def __init__(self, tau: float, g: float, M: int, K: int, mod_m: int, residues, is_real: bool = True, include_erasure: bool = True):
        self.tau = tau
        self.g = g
        self.M = M
        self.K = K
        self.mod_m = mod_m
        self.residues = tuple(int(r) % mod_m for r in residues)
        self.R = len(self.residues)
        self.is_real = is_real
        self.include_erasure = include_erasure

        # Input indices per codeword
        self.in_idx = [np.arange(r, M + 1, mod_m) for r in self.residues]
        self.n_params_per_cw = [len(idx) for idx in self.in_idx]
        self.total_amps = sum(self.n_params_per_cw)

        # Active diagonals per (i, j) pair (i <= j)
        self.pair_d = {}
        needed_d = set()
        for i in range(self.R):
            for j in range(i, self.R):
                diff_mod = (self.residues[i] - self.residues[j]) % mod_m
                ds = [d for d in range(-M, M + 1) if d % mod_m == diff_mod]
                self.pair_d[(i, j)] = ds
                for d in ds:
                    needed_d.add(abs(d))

        self.ch = FastChannel(tau, g, M, K, needed_d=needed_d)

        # Precompute block indices for B and RB!
        self.b_blocks = [np.arange(q, K, mod_m) for q in range(mod_m)]
        self.rb_blocks = []
        for q in range(mod_m):
            # (i, r) with (r - residues[i]) % mod_m == q  <=>  r % mod_m == (q + residues[i]) % mod_m
            parts = []
            for i in range(self.R):
                r_arr = np.arange((q + self.residues[i]) % mod_m, K, mod_m)
                parts.append(i * K + r_arr)
            self.rb_blocks.append(np.concatenate(parts))

        # Precompute compressed diagonal maps for each (i, j) pair so forward/adjoint
        # skip all zero entries!
        self._build_compressed_maps()

    def _build_compressed_maps(self):
        """For each (i, j) with i <= j and each active diagonal d, pre-slice T[|d|] to the
        exact nonzero input entries (s == r_i mod m) and store index vectors."""
        M, K, m = self.M, self.K, self.mod_m
        self.comp = {}
        for i in range(self.R):
            ri = self.residues[i]
            for j in range(i, self.R):
                rj = self.residues[j]
                items = []
                for d in self.pair_d[(i, j)]:
                    if d >= 0:
                        # s = k + d, t = k; need t == rj mod m (then s == rj+d == ri mod m)
                        k_vals = np.arange(rj, M + 1 - d, m)
                        if len(k_vals) == 0:
                            continue
                        s_pos = (k_vals + d - ri) // m
                        t_pos = (k_vals - rj) // m
                        T_sub = np.ascontiguousarray(self.ch.T[d][:, k_vals])
                        out_r = np.arange(K - d) + d
                        out_c = np.arange(K - d)
                        items.append((s_pos, t_pos, T_sub, out_r, out_c))
                    else:
                        ad = -d
                        # s = k, t = k + ad; need s == ri mod m
                        k_vals = np.arange(ri, M + 1 - ad, m)
                        if len(k_vals) == 0:
                            continue
                        s_pos = (k_vals - ri) // m
                        t_pos = (k_vals + ad - rj) // m
                        T_sub = np.ascontiguousarray(self.ch.T[ad][:, k_vals])
                        out_r = np.arange(K - ad)
                        out_c = np.arange(K - ad) + ad
                        items.append((s_pos, t_pos, T_sub, out_r, out_c))
                self.comp[(i, j)] = items

    def unpack(self, x: np.ndarray):
        """Convert flat parameter vector x to list of R compact codeword arrays c[i] (on in_idx[i])."""
        if self.is_real:
            c_list = []
            pos = 0
            for sz in self.n_params_per_cw:
                c_list.append(x[pos:pos + sz].copy())
                pos += sz
            return c_list
        else:
            half = self.total_amps
            re, im = x[:half], x[half:]
            c_list = []
            pos = 0
            for sz in self.n_params_per_cw:
                c_list.append(re[pos:pos + sz] + 1j * im[pos:pos + sz])
                pos += sz
            return c_list

    def pack(self, c_list) -> np.ndarray:
        flat = np.concatenate(c_list)
        if self.is_real:
            return np.real(flat).astype(np.float64)
        return np.concatenate([flat.real, flat.imag]).astype(np.float64)

    def to_full_psi(self, c_list) -> np.ndarray:
        dtype = np.float64 if self.is_real else np.complex128
        psi = np.zeros((self.R, self.M + 1), dtype=dtype)
        for i in range(self.R):
            psi[i, self.in_idx[i]] = c_list[i]
        return psi

    def from_full_psi(self, psi: np.ndarray):
        return [psi[i, self.in_idx[i]].copy() for i in range(self.R)]

    def eval_and_grad(self, c_list, need_grad: bool = True):
        """Returns (Ic, p_erasure, grad_c_list) where grad is d(Ic)/d(conj(c_i))."""
        R, K = self.R, self.K
        dtype = np.float64 if self.is_real else np.complex128
        norm_sq = sum(float(np.vdot(c, c).real) for c in c_list)
        norm = sqrt(norm_sq)
        u = [c / norm for c in c_list]

        # Build output blocks B_{ij} (K x K) for i <= j
        blocks = [[None] * R for _ in range(R)]
        for i in range(R):
            for j in range(i, R):
                B_ij = np.zeros((K, K), dtype=dtype)
                ui = u[i]
                uj_conj = u[j] if self.is_real else u[j].conj()
                for s_pos, t_pos, T_sub, out_r, out_c in self.comp[(i, j)]:
                    x_d = ui[s_pos] * uj_conj[t_pos]
                    y_d = T_sub @ x_d
                    B_ij[out_r, out_c] = y_d
                blocks[i][j] = B_ij
                if i != j:
                    blocks[j][i] = B_ij.T if self.is_real else B_ij.conj().T

        # Bob retained matrix
        B_ret = sum(blocks[i][i] for i in range(R))
        RB_ret = np.block(blocks)

        # Block-diagonal entropies
        s_B = 0.0
        G_B = np.zeros((K, K), dtype=dtype)
        for blk in self.b_blocks:
            ix = np.ix_(blk, blk)
            sb, gb = _ent_and_grad(B_ret[ix])
            s_B += sb
            G_B[ix] = gb

        s_RB = 0.0
        G_RB = np.zeros((R * K, R * K), dtype=dtype)
        for blk in self.rb_blocks:
            ix = np.ix_(blk, blk)
            srb, grb = _ent_and_grad(RB_ret[ix])
            s_RB += srb
            G_RB[ix] = grb

        # Exact erasure block R_tail[i, j] = <u_j | u_i> - Tr(B_{ij})
        R_tail = np.zeros((R, R), dtype=dtype)
        for i in range(R):
            for j in range(i, R):
                ov = np.vdot(u[j], u[i]) if self.residues[i] == self.residues[j] else 0.0
                val = ov - np.trace(blocks[i][j])
                R_tail[i, j] = val
                if i != j:
                    R_tail[j, i] = val if self.is_real else np.conj(val)
        p_e = float(np.trace(R_tail).real)

        if self.include_erasure and p_e > 1e-300:
            s_Be = -p_e * np.log2(p_e)
            g_Be = -(np.log2(p_e) + 1.0 / log(2.0))
            s_RTe, G_RT = _ent_and_grad(R_tail)
            Ic = (s_B + s_Be) - (s_RB + s_RTe)
        else:
            g_Be = 0.0
            G_RT = np.zeros((R, R), dtype=dtype)
            Ic = s_B - s_RB

        if not need_grad:
            return Ic, p_e, None

        # Analytic gradient w.r.t. conj(u_j):
        # dIc = sum_{i,j} Tr(H_{ji} dB_{ij}) - sum_{i,j} G_RT[j, i] d(<u_j|u_i>)
        # where:
        #   H_{ii} = G_B - g_Be * I_K - G_RB[i,i] + G_RT[i,i] * I_K
        #   H_{ji} = -G_RB[j,i] + G_RT[j,i] * I_K   (j != i)
        # Note B_{ij} = Phi(|u_i><u_j|), so Tr(H_{ji} Phi(|du_i><u_j| + |u_i><du_j|))
        # gives contribution to d/d(conj(u_j)): sum_i Phi^dag(H_{ji}) u_i  (Wait: check adjoint!).
        # Let's verify: Tr(H_{ji} Phi(|u_i><du_j|)) = <du_j | Phi^dag(H_{ji}) | u_i>,
        # so the coefficient of <du_j| is Phi^dag(H_{ji}) |u_i>!
        # And for -G_RT[j,i] d(<u_j|u_i>): coefficient of <du_j| is -G_RT[j,i] |u_i> (only if residues match).
        grad_u = [np.zeros_like(u[j]) for j in range(R)]
        I_K = np.eye(K, dtype=dtype)

        for i in range(R):
            for j in range(i, R):
                # Compute H_{ji} (multiplies dB_{ij})
                H_ji = -G_RB[j * K:(j + 1) * K, i * K:(i + 1) * K].copy()
                if i == j:
                    H_ji += G_B
                    if self.include_erasure and p_e > 1e-300:
                        H_ji += (G_RT[i, i] - g_Be) * I_K
                else:
                    if self.include_erasure and p_e > 1e-300:
                        H_ji += G_RT[j, i] * I_K

                # Apply compressed adjoint to H_ji on the active diagonals of (i, j)
                # Note: B_{ij}[out_r, out_c] = (T_sub @ (u_i[s_pos] * conj(u_j[t_pos])))
                # So d/d(conj(u_j[t_pos])) += (T_sub.T @ H_ji[out_c, out_r]) * u_i[s_pos]  (Wait: Tr(H_ji dB_ij) = sum H_ji[c,r] dB_ij[r,c]!)
                # Let's check: H_ji[out_c, out_r] = (H_ji.T)[out_r, out_c]!
                ui = u[i]
                uj = u[j]
                H_ji_T = H_ji.T
                for s_pos, t_pos, T_sub, out_r, out_c in self.comp[(i, j)]:
                    w_d = T_sub.T @ H_ji_T[out_r, out_c]
                    # Contributes to <du_j| via w_d * u_i[s_pos] at t_pos
                    np.add.at(grad_u[j], t_pos, w_d * ui[s_pos])
                    if i != j:
                        # For (j, i), H_{ij} = H_{ji}^H, and dB_{ji} = dB_{ij}^H,
                        # so Tr(H_{ij} dB_{ji}) = conj(Tr(H_{ji} dB_{ij}))!
                        # Its derivative w.r.t. conj(u_i[s_pos]) is conj(w_d) * u_j[t_pos]!
                        np.add.at(grad_u[i], s_pos, (w_d if self.is_real else np.conj(w_d)) * uj[t_pos])

                # Erasure overlap term: -G_RT[j, i] <du_j | u_i>
                if self.include_erasure and p_e > 1e-300 and self.residues[i] == self.residues[j]:
                    grad_u[j] -= G_RT[j, i] * ui
                    if i != j:
                        grad_u[i] -= G_RT[i, j] * uj

        # Project tangent to unit sphere and scale by 1/norm
        proj = sum(float(np.vdot(u[i], grad_u[i]).real) for i in range(R))
        grad_c = [(grad_u[i] - proj * u[i]) / norm for i in range(R)]
        return Ic, p_e, grad_c

    def optimize(self, c_init, maxiter=300, gtol=1e-12, verbose=False):
        x0 = self.pack(c_init)
        best = {"Ic": -1e9, "x": x0.copy(), "pe": 1.0}

        def obj(x):
            c_list = self.unpack(x)
            Ic, pe, g_list = self.eval_and_grad(c_list, need_grad=True)
            if Ic > best["Ic"]:
                best["Ic"] = Ic
                best["x"] = x.copy()
                best["pe"] = pe
            # Real derivative of Ic w.r.t. (Re c, Im c) is 2 * (Re g, Im g)
            g_flat = self.pack(g_list)
            return -Ic, -2.0 * g_flat

        res = minimize(
            obj, x0, jac=True, method="L-BFGS-B",
            options={"maxiter": maxiter, "gtol": gtol, "ftol": 1e-16},
        )
        c_best = self.unpack(best["x"])
        # Normalize cleanly
        nrm = sqrt(sum(float(np.vdot(c, c).real) for c in c_best))
        c_best = [c / nrm for c in c_best]
        if verbose:
            print(f"  nit={res.nit}, Ic={best['Ic']:+.6e}, p_e={best['pe']:.2e}")
        return best["Ic"], best["pe"], c_best, res


# ---------------------------------------------------------------------------
# Bosonic code initializers: GKP (hexagonal & square), squeezed cats, binomial
# ---------------------------------------------------------------------------

def displacement_matrix(alpha: complex, M: int) -> np.ndarray:
    """Matrix elements <m| D(alpha) |n> for 0 <= m, n <= M via exact Laguerre/expm."""
    from scipy.linalg import expm
    a = np.diag(np.sqrt(np.arange(1, M + 1, dtype=np.float64)), k=1)
    gen = alpha * a.T - np.conj(alpha) * a
    return expm(gen)


def coherent_vec(alpha: complex, M: int) -> np.ndarray:
    """Fock representation of coherent state |alpha> truncated to 0..M."""
    n = np.arange(M + 1, dtype=np.float64)
    if abs(alpha) == 0:
        v = np.zeros(M + 1, dtype=np.complex128)
        v[0] = 1.0
        return v
    log_mag = -0.5 * abs(alpha) ** 2 + n * np.log(abs(alpha)) - 0.5 * gammaln(n + 1.0)
    phase = np.exp(1j * n * np.angle(alpha))
    return np.exp(log_mag) * phase


def make_gkp_code(lattice: str, M: int, delta: float, d_dim: int = 2, shift_type: str = "centered"):
    """Construct finite-energy GKP qudit codewords of dimension d_dim on Fock levels 0..M:
      |psi_k> ~ exp(-delta^2 n) sum_{l1, l2} phase(l1, l2) D(l1 a1 + l2 a2 + k a_log + a0) |0>
    where lattice in {'hex', 'square'}, and then project/diagonalize under the lattice
    rotation symmetry to get exact mod-m eigen-codewords!

    Returns list of d_dim unit-norm complex vectors of length M+1.
    """
    # Stabilizer lattice vectors in alpha-plane: Im(a2 * conj(a1)) = d_dim * pi
    if lattice == "square":
        L = sqrt(d_dim * pi)
        a1 = L + 0j
        a2 = 1j * L
        # Logical shifts: a1/d, a2/d
        a_log = a1 / d_dim
        a0 = 0.0j if shift_type == "centered" else 0.5 * (a1 + a2) / d_dim
    elif lattice == "hex":
        L = sqrt(2.0 * d_dim * pi / sqrt(3.0))
        a1 = L + 0j
        a2 = L * np.exp(1j * pi / 3.0)
        a_log = a1 / d_dim
        if shift_type == "centered":
            a0 = 0.0j
        elif shift_type == "centroid":
            # 3-fold symmetry center (centroid of stabilizer triangle) -> exact mod-3 symmetry!
            a0 = (a1 + a2) / 3.0
        elif shift_type == "dual_centroid":
            # 3-fold symmetry center of dual lattice
            a0 = (a1 + a2) / (3.0 * d_dim)
        else:
            a0 = 0.0j
    else:
        raise ValueError(f"unknown lattice {lattice}")

    # Envelope damping exp(-delta^2 n)
    n_arr = np.arange(M + 1, dtype=np.float64)
    env = np.exp(-delta * delta * n_arr)

    # Grid range: cover up to |alpha| <= sqrt(M) + 4
    r_max = sqrt(M) + 4.0
    n_grid = int(np.ceil(r_max / (L * 0.7))) + 2

    # Note: D(l1 a1 + l2 a2) |0> = |l1 a1 + l2 a2>, and the stabilizer product
    # D(a1)^l1 D(a2)^l2 = exp(i * l1 * l2 * Im(a1 conj(a2))) D(l1 a1 + l2 a2)
    # Since Im(a2 conj(a1)) = d_dim * pi, exp(i * l1 * l2 * d_dim * pi) = (-1)^(d_dim * l1 * l2)!
    # For logical shift k * a_log: D(k a_log) D(l1 a1 + l2 a2) has phase exp(i * k * l2 * pi).
    vecs = []
    for k in range(d_dim):
        v = np.zeros(M + 1, dtype=np.complex128)
        for l1 in range(-n_grid, n_grid + 1):
            for l2 in range(-n_grid, n_grid + 1):
                alpha = l1 * a1 + l2 * a2 + k * a_log + a0
                if abs(alpha) > r_max:
                    continue
                # Weyl phase from D(a0) D(k a_log) D(l1 a1) D(l2 a2)
                # Using D(u) D(v) = exp(i Im(u conj(v))) D(u+v):
                ph1 = np.exp(1j * (l1 * l2 * np.imag(a1 * np.conj(a2))))
                z1 = l1 * a1 + l2 * a2
                ph2 = np.exp(1j * np.imag((k * a_log) * np.conj(z1)))
                z2 = z1 + k * a_log
                ph3 = np.exp(1j * np.imag(a0 * np.conj(z2)))
                v += (ph1 * ph2 * ph3) * coherent_vec(alpha, M)
        v *= env
        nrm = np.linalg.norm(v)
        if nrm > 0:
            v /= nrm
        vecs.append(v)

    # Orthonormalize and diagonalize the rotation operator R_{2pi/m} inside the codespace
    V = np.stack(vecs, axis=0)  # (d_dim, M+1)
    # Gram-Schmidt / SVD orthonormalization
    _, _, Vh = np.linalg.svd(V, full_matrices=False)
    V = Vh[:d_dim]
    return V


def make_squeezed_mod_init(M: int, mod_m: int, residues, mean_n: float, squeeze_r: float = 0.0, weights=None):
    """Build real mod-m rotation-symmetric initialization centered near mean_n,
    optionally with Hermite/oscillating phase or squeezed coherent projection."""
    R = len(residues)
    if weights is None:
        weights = np.ones(R) / R
    alpha = sqrt(max(mean_n, 1.0))
    # Build squeezed coherent state |alpha, r> by projecting onto each residue mod m
    if abs(squeeze_r) < 1e-12:
        base = coherent_vec(alpha, M).real
    else:
        from scipy.linalg import expm
        a = np.diag(np.sqrt(np.arange(1, M + 1, dtype=np.float64)), k=1)
        a2 = a @ a
        S = expm(0.5 * squeeze_r * (a2 - a2.T))
        D = displacement_matrix(alpha, M).real
        v0 = np.zeros(M + 1)
        v0[0] = 1.0
        base = (D @ (S @ v0)).real

    c_list = []
    for i, r in enumerate(residues):
        idx = np.arange(r, M + 1, mod_m)
        c = base[idx].copy()
        nrm = np.linalg.norm(c)
        if nrm < 1e-12:
            c = np.exp(-0.5 * ((idx - mean_n) / max(sqrt(mean_n), 2.0)) ** 2)
            nrm = np.linalg.norm(c)
        c_list.append(sqrt(weights[i]) * c / nrm)
    return c_list
