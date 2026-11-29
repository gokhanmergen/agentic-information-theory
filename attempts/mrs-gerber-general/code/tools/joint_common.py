"""Joint-form core for Cycle 4, branch C4-C (own code, no repo imports).
q=3, log base 2 (bits) unless stated. Deterministic: seed 42.

Fourier parametrisation (C2-A §4.2, [proved]): every distribution P on
Z/3Z is p_j = (1 + 2r cos(theta - 2*pi*j/3))/3 with z = r e^{i theta}.
H(P) =: h(r, theta). For fixed Q symmetric, z_{P*Q} = z_P * s0.
In general H(P*Q) = h(r_P * r_Q, theta_P + theta_Q) because a
distribution on Z/3Z is determined by its Fourier coefficient z.

The joint problem min H(P*Q) s.t. H(P) >= u, H(Q) >= v reduces to
min J(theta_P, theta_Q) over [0, pi/3]^2, where r_P(theta_P) solves
h(r_P, theta_P) = u and r_Q(theta_Q) solves h(r_Q, theta_Q) = v, by
two lemmas (paper §3, §6.1; the earlier "reduces exactly by symmetry"
wording here was unjustified — see the review response,
paper/review-response/):
  - floors lemma: h(r, theta) is strictly decreasing in r (h1 < 0,
    C3-B §1.6), so the level-curve radius is unique where it exists
    (for u > 1 it exists for all theta), and moving radii up to the
    level curves cannot increase h(R, Phi); hence the entropy
    constraints are active at the optimum;
  - reduction lemma: folding each angle to [0, pi/3] leaves a sum
    case and a difference case (opposite-sign folds); the difference
    case is dominated by the sum case because fold(a+b) >= |a-b| and
    h(R, .) is strictly decreasing in the folded angle (mu < 0,
    C4-A Lemma 1). The stated symmetries alone do NOT identify the
    two cases (reflecting one distribution changes the phase).
"""
import numpy as np
from scipy.optimize import brentq

LOG2_3 = np.log2(3.0)
PI3 = np.pi / 3.0
TWO_PI3 = 2.0 * np.pi / 3.0

# Corner data (Checkpoint 3 / CYCLE4_SCOPE.md)
U1, UBAR, U2 = 1.4920, 1.55690432, 1.5848
V_CORNER = 1.1514
F_SYM = {U1: 1.554159610, UBAR: 1.575716299, U2: 1.584909668}
CORNERS = [U1, UBAR, U2]


def _xlog2x(x):
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    m = x > 0
    out[m] = x[m] * np.log2(x[m])
    return out


def H(p):
    """Entropy in bits of a distribution (array)."""
    p = np.asarray(p, dtype=float)
    return float(-_xlog2x(p).sum())


def p_of(r, theta):
    """Distribution with Fourier radius r and angle theta (scalar or array)."""
    r = np.asarray(r, dtype=float)
    theta = np.asarray(theta, dtype=float)
    j = np.arange(3)
    # shape (..., 3)
    c = np.cos(theta[..., None] - 2 * np.pi * j / 3.0)
    return (1.0 + 2.0 * r[..., None] * c) / 3.0


def h(r, theta):
    """H(P) in bits for Fourier (r, theta). Vectorised over r/theta."""
    return H(p_of(r, theta)) if np.ndim(p_of(r, theta)) == 1 else float(
        -_xlog2x(p_of(r, theta)).sum(axis=-1)
    )


def h_scalar(r, theta):
    p = np.array([(1 + 2 * r * np.cos(theta - 2 * np.pi * j / 3)) / 3
                  for j in range(3)])
    return float(-sum(x * np.log2(x) for x in p if x > 0))


def r_of_u(u, theta):
    """Radius r with h(r, theta) = u. Bracket [0, r_max(theta)] where
    r_max = -1/(2 min_j cos_j) is the largest r with all p_j >= 0
    (r_max in [1/2, 1]). At r_max one coordinate is 0 so h <= 1 < u for
    every u > 1, hence the bracket is valid for all corner/nearby u."""
    cmin = min(np.cos(theta - 2 * np.pi * j / 3) for j in range(3))
    lo, hi = 0.0, -1.0 / (2.0 * cmin)
    flo, fhi = h_scalar(lo, theta) - u, h_scalar(hi, theta) - u
    assert flo > 0 and fhi < 0, f"no bracket at u={u} theta={theta}: {flo}, {fhi}"
    return brentq(lambda r: h_scalar(r, theta) - u, lo, hi, xtol=1e-13)


def fold(theta):
    """Map any angle to its [0, pi/3] representative (period 2pi/3, even)."""
    t = np.mod(theta, TWO_PI3)
    return np.where(t > PI3, TWO_PI3 - t, t)


def J_scalar(u, v, thP, thQ):
    """Joint objective J = H(P*Q) with H(P)=u, H(Q)=v, angles thP, thQ."""
    rP = r_of_u(u, fold(thP))
    rQ = r_of_u(v, fold(thQ))
    return h_scalar(rP * rQ, thP + thQ)


def J_grid(u, v, thP, thQ):
    """Vectorised J over 1-D arrays thP (nP,) and thQ (nQ,) -> (nP, nQ)."""
    thP = np.asarray(thP, float)
    thQ = np.asarray(thQ, float)
    rP = np.array([r_of_u(u, t) for t in thP])
    rQ = np.array([r_of_u(v, t) for t in thQ])
    R = np.outer(rP, rQ)                       # (nP, nQ)
    Phi = thP[:, None] + thQ[None, :]
    return -_xlog2x(p_of(R, Phi)).sum(axis=-1)


def SC(r, theta):
    """S = sum sin_j ln p_j, C = sum cos_j ln p_j (nats). Returns (S, C)."""
    p = np.array([(1 + 2 * r * np.cos(theta - 2 * np.pi * j / 3)) / 3
                  for j in range(3)])
    s = np.array([np.sin(theta - 2 * np.pi * j / 3) for j in range(3)])
    c = np.array([np.cos(theta - 2 * np.pi * j / 3) for j in range(3)])
    return float(np.dot(s, np.log(p))), float(np.dot(c, np.log(p)))


def mu(r, theta):
    """mu(r, theta) = S/C (log-base independent)."""
    S, C = SC(r, theta)
    return S / C


def h1_h2(r, theta):
    """Partial derivatives of h (nats) w.r.t. r and theta."""
    S, C = SC(r, theta)
    return -(2.0 / 3.0) * C, (2.0 * r / 3.0) * S


def grad_J(u, v, thP, thQ):
    """Analytic gradient of J (nats/rad) via the chain rule (C2-A §5.1
    generalised to both angles)."""
    rP = r_of_u(u, fold(thP))
    rQ = r_of_u(v, fold(thQ))
    R = rP * rQ
    Phi = thP + thQ
    h1R, h2R = h1_h2(R, Phi)
    h1P, h2P = h1_h2(rP, thP)
    h1Q, h2Q = h1_h2(rQ, thQ)
    # dJ/dthP = h2(R,Phi) + h1(R,Phi) * rQ * rP'(thP); rP' = -h2P/h1P
    dP = h2R - h1R * rQ * (h2P / h1P)
    dQ = h2R - h1R * rP * (h2Q / h1Q)
    return dP, dQ


def conv3(P, Q):
    """Cyclic convolution mod 3."""
    P = np.asarray(P, float)
    Q = np.asarray(Q, float)
    return np.array([sum(P[i] * Q[(k - i) % 3] for i in range(3))
                     for k in range(3)])


def simplex_from_xy(x, y):
    """Map (x, y) in [0,1]^2 onto the 2-simplex: (x, (1-x)y, (1-x)(1-y))."""
    return np.array([x, (1 - x) * y, (1 - x) * (1 - y)])


def kkt_multipliers(P, Q):
    """KKT multipliers (alpha, lamP) and (beta, lamQ) in bits for the joint
    problem min H(P*Q) s.t. H(P) >= u, H(Q) >= v, simplex constraints.
    Solves least squares for grad_P f - alpha grad_P H(P) + lamP * 1 = 0
    (and the Q analogue). Returns (alpha, lamP, resP, beta, lamQ, resQ).
    grads in bits: dH/dP_j = -(log2 P_j + 1/ln2); the constant is absorbed
    into lam, so we use -(log2 P_j) in the least-squares system and let
    lam absorb the rest (residual is unaffected by constants along 1)."""
    R = conv3(P, Q)
    # grad_P f_j = -sum_k (log2 R_k + 1/ln2) Q_{k-j}; constant part absorbed
    gPf = np.array([-sum(np.log2(R[k]) * Q[(k - j) % 3] for k in range(3)
                        if R[k] > 0) for j in range(3)])
    gQf = np.array([-sum(np.log2(R[k]) * P[(k - j) % 3] for k in range(3)
                        if R[k] > 0) for j in range(3)])
    gPH = np.array([-np.log2(P[j]) if P[j] > 0 else 0.0 for j in range(3)])
    gQH = np.array([-np.log2(Q[j]) if Q[j] > 0 else 0.0 for j in range(3)])
    ones = np.ones(3)
    # solve [ -gPH , ones ] [alpha, lamP]^T = -gPf  (least squares)
    AP = np.column_stack([-gPH, ones])
    solP, resP, _, _ = np.linalg.lstsq(AP, -gPf, rcond=None)
    AQ = np.column_stack([-gQH, ones])
    solQ, resQ, _, _ = np.linalg.lstsq(AQ, -gQf, rcond=None)
    rP = float(np.linalg.norm(AP @ solP + gPf))
    rQ = float(np.linalg.norm(AQ @ solQ + gQf))
    return solP[0], solP[1], rP, solQ[0], solQ[1], rQ
