"""Numerical check of the two-excitation branch identity (Claim 1 of
2026-12-12-claude-opus-5-5-ssw-universal-partner.md).

For a channel N on At, a pure state phi on A At T U (T = 'top', U = 'bottom', both C^d)
that is symmetric under T <-> U, tensor a qubit pair G G' in (|01>+|10>)/sqrt2 so that
T' = T G, U' = U G' (dimension D = 2d) and the side state has no |xx> component.
Encode s_xy = (|xy>+|yx>)/sqrt2 (x<y) as the two-excitation qubit string e_{xy} on D
qubits and send those qubits through A_{1/2}^{(x)D}.  The claim is

  I_c(A > B, Bsites) = 1/2 * I(A > B T')  +  1/4 * [ I(A;B) - I(A;E) ]_{rho_{A At}} .

Here I(A > X) = S(X) - S(AX).  Random N (Kraus rank 3), random symmetric phi, d = 2,
so D = 4.  Seed 20261212.  Needs numpy.  Runs in a few seconds.
"""
import itertools
import numpy as np

rng = np.random.default_rng(20261212)


def S(rho):
    w = np.linalg.eigvalsh((rho + rho.conj().T) / 2)
    w = w[w > 1e-14]
    return float(-(w * np.log2(w)).sum())


def ptrace(rho, dims, keep):
    n = len(dims)
    rho = rho.reshape(dims + dims)
    for i in sorted([i for i in range(n) if i not in keep], reverse=True):
        m = rho.ndim // 2
        rho = np.trace(rho, axis1=i, axis2=i + m)
    d = int(np.prod([dims[i] for i in keep]))
    return rho.reshape(d, d)


def rand_channel_iso(din, dout, rank):
    G = rng.normal(size=(dout * rank, din)) + 1j * rng.normal(size=(dout * rank, din))
    Q, _ = np.linalg.qr(G)
    return Q  # isometry din -> dout (x) rank   (B (x) E ordering)


dA, dAt, d = 2, 2, 2
dB, dE = 2, 3
V = rand_channel_iso(dAt, dB, dE)

# random pure phi on A At T U, symmetric under T<->U
psi = rng.normal(size=(dA, dAt, d, d)) + 1j * rng.normal(size=(dA, dAt, d, d))
psi = psi + psi.transpose(0, 1, 3, 2)
psi /= np.linalg.norm(psi)

# phi' = phi (x) (|01>+|10>)/sqrt2 on A At (T G) (U G')
D = 2 * d
gg = np.array([[0, 1], [1, 0]]) / np.sqrt(2)
phip = np.einsum("abtu,gh->abtguh", psi, gg).reshape(dA, dAt, D, D)
assert np.allclose(phip, phip.transpose(0, 1, 3, 2))
assert all(np.allclose(phip[:, :, x, x], 0) for x in range(D))

# ---- right-hand side ------------------------------------------------------------
# h = I(A > B T') for (id (x) N) phi'
Vr = V.reshape(dB, dE, dAt)
out = np.einsum("BEk,aktu->aBEtu", Vr, phip).reshape(-1)
rho = np.outer(out, out.conj())
dims = [dA, dB, dE, D, D]
h = S(ptrace(rho, dims, [1, 3])) - S(ptrace(rho, dims, [0, 1, 3]))
# g = I(A;B) - I(A;E) on the marginal rho_{A At}
g = (S(ptrace(rho, dims, [1])) - S(ptrace(rho, dims, [0, 1]))
     - S(ptrace(rho, dims, [2])) + S(ptrace(rho, dims, [0, 2])))
rhs = 0.5 * h + 0.25 * g

# ---- left-hand side: encode into two-excitation subspace of D qubits ---------------
nq = D
side = np.zeros((dA, dAt) + (2,) * nq, complex)
for x, y in itertools.combinations(range(D), 2):
    idx = [0] * nq
    idx[x] = idx[y] = 1
    side[(slice(None), slice(None)) + tuple(idx)] = np.sqrt(2) * phip[:, :, x, y]
assert np.isclose(np.linalg.norm(side), 1)
# A_{1/2} isometry: |0> -> |0>_B|0>_F ; |1> -> (|1>_B|0>_F + |0>_B|1>_F)/sqrt2
Va = np.zeros((2, 2, 2))
Va[0, 0, 0] = 1
Va[1, 0, 1] = Va[0, 1, 1] = 1 / np.sqrt(2)
state = np.einsum("BEk,ak...->aBE...", Vr, side)  # A B E q1..qD
for q in range(nq):
    # apply Va to qubit axis (3+2q) -> two axes (b_q, f_q) ; keep ordering: insert b,f
    ax = 3 + 2 * q
    state = np.moveaxis(np.tensordot(state, Va, axes=([ax], [2])), [-2, -1], [ax, ax + 1])
# axes: A B E (b1 f1) (b2 f2) ...  -> reorder to A B (b...) E (f...)
order = [0, 1] + [3 + 2 * q for q in range(nq)] + [2] + [4 + 2 * q for q in range(nq)]
state = state.transpose(order).reshape(-1)
rho2 = np.outer(state, state.conj())
dims2 = [dA, dB * 2**nq, dE * 2**nq]
lhs = S(ptrace(rho2, dims2, [1])) - S(ptrace(rho2, dims2, [0, 1]))

print(f"h = I(A>BT')           = {h:+.12f}")
print(f"g = I(A;B)-I(A;E)      = {g:+.12f}")
print(f"h/2 + g/4              = {rhs:+.12f}")
print(f"I_c(N (x) A_1/2^(x){D}) = {lhs:+.12f}")
print(f"difference             = {abs(lhs - rhs):.2e}")
assert abs(lhs - rhs) < 1e-9

# twirl: Pauli 1-design on A makes the marginal rho_{A At} = I/2 (x) rho_At, so g -> 0
P = [np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
m = np.einsum("aktu,bktu->ab", phip, phip.conj()).reshape(dA, dA)  # rho_A
tw = sum(Pk @ m @ Pk.conj().T for Pk in P) / 4
assert np.allclose(tw, np.eye(2) / 2)
print("Pauli twirl of rho_A is I/2: ok")
