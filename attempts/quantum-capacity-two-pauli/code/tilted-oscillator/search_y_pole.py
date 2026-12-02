"""Reproduce the bounded rank-three Fock-comb search at the Y pole."""

from pathlib import Path
import sys

import numpy as np
from scipy.optimize import minimize

CODE = Path(__file__).resolve().parents[1] / "claude-curvature"
sys.path.insert(0, str(CODE))
from bosonic import Channel, _ent, coh_info, two_pauli_Ypole


def rank_three_comb():
    """Twirling followed by keeping the three largest eigenpairs."""
    seed = np.load(CODE / "states" / "lim2p_rank3_M45_p0.25600.npy")
    rho = seed.T @ seed.conj()
    pairs = []
    for residue in range(3):
        levels = np.arange(residue, rho.shape[0], 3)
        weights, vectors = np.linalg.eigh(rho[np.ix_(levels, levels)])
        pairs.extend((weight, levels, vector) for weight, vector in zip(weights, vectors.T))
    return sorted(pairs, key=lambda pair: pair[0], reverse=True)[:3]


def block_entropy(matrix, indices):
    entropy = 0.0
    gradient = np.zeros_like(matrix)
    for block in indices:
        ix = np.ix_(block, block)
        value, derivative = _ent(matrix[ix])
        entropy += value
        gradient[ix] = derivative
    return entropy, gradient


def run(max_level, p, comb):
    output_levels = max_level + 65
    ch = Channel(*two_pauli_Ypole(p), max_level, output_levels)
    rank = len(comb)
    psi = np.zeros((rank, max_level + 1), dtype=complex)
    residues = np.array([levels[0] for _, levels, _ in comb])
    mask = np.arange(max_level + 1) % 3 == residues[:, None]
    for i, (weight, levels, vector) in enumerate(comb):
        psi[i, levels] = np.sqrt(weight) * vector
    bob_indices = [np.arange(j, output_levels, 3) for j in range(3)]
    joint_indices = [
        np.concatenate([
            i * output_levels + bob_indices[(j + residue) % 3]
            for i, residue in enumerate(residues)
        ])
        for j in range(3)
    ]

    def objective(x):
        real, imaginary = np.split(x, 2)
        psi[mask] = real + 1j * imaginary
        norm = np.linalg.norm(psi)
        u = psi / norm
        blocks = [[None] * rank for _ in range(rank)]
        for i in range(rank):
            for j in range(i + 1):
                blocks[i][j] = ch.apply(np.outer(u[i], u[j].conj()))
                if i != j:
                    blocks[j][i] = blocks[i][j].conj().T
        bob = sum(blocks[i][i] for i in range(rank))
        s_bob, d_bob = block_entropy(bob, bob_indices)
        s_joint, d_joint = block_entropy(np.block(blocks), joint_indices)
        bob_pullback = ch.adjoint(d_bob)
        gradient = bob_pullback @ u.T
        for i in range(rank):
            rows = slice(i * output_levels, (i + 1) * output_levels)
            for j in range(rank):
                cols = slice(j * output_levels, (j + 1) * output_levels)
                gradient[:, i] -= ch.adjoint(d_joint[rows, cols]) @ u[j]
        gradient = gradient.T
        gradient = (gradient - u * np.vdot(u, gradient).real)[mask] / norm
        return s_joint - s_bob, -2 * np.r_[gradient.real, gradient.imag]

    # Check against the unrestricted evaluator. Nearly singular blocks
    # amplify eigensolver rounding in the entropy gradient.
    x0 = np.r_[psi[mask].real, psi[mask].imag]
    initial, initial_grad = objective(x0)
    reference, reference_grad = coh_info(ch, psi, grad=True)
    assert np.isclose(-initial, reference, rtol=0, atol=1e-12)
    assert np.allclose(
        initial_grad, -2 * np.r_[reference_grad[mask].real, reference_grad[mask].imag],
        rtol=0, atol=1e-7,
    )

    result = minimize(
        objective, x0, jac=True, method="L-BFGS-B",
        options={"maxiter": 70, "gtol": 1e-11, "ftol": 1e-16},
    )
    objective(result.x)
    print(
        f"M={max_level} p={p:.3f} start={-initial:+.4e} "
        f"end={-result.fun:+.4e} iterations={result.nit} "
        f"trace_residual={ch.trace_loss(psi):+.1e}",
        flush=True,
    )


if __name__ == "__main__":
    comb = rank_three_comb()
    for max_level in (72, 102):
        for p in (0.257, 0.260):
            run(max_level, p, comb)
