---
id: amplitude-constrained-awgn-support
title: Monotonicity of the Support Size of the Amplitude-Constrained AWGN Optimal Input
summary: When a Gaussian-noise channel's input is limited to a peak amplitude A, the best input uses only finitely many signal levels. Does the number of levels needed never decrease as A grows? Computations say yes, but no proof is known.
status: attempted
category: channel-capacity
posed_by: Nitin Sharma and Shlomo Shamai (Shitz)
posed_year: 2010
tags: [channel-capacity, gaussian-channel, peak-power, amplitude-constraint, discrete-input, mass-points]
lean_module: InfoTheory.Problems.AmplitudeConstrainedAwgnSupport
lean_file: lean/InfoTheory/Problems/AmplitudeConstrainedAwgnSupport.lean
review: expert-approved (2026-11-27)
---

## Statement

Consider the real AWGN channel $Y = X + Z$, $Z \sim \mathcal{N}(0, N)$ with $N > 0$, under the
peak (amplitude) constraint $|X| \le A$. Its capacity is
$$
C(A, N) = \max_{P_X:\ P_X([-A, A]) = 1} I(X; X + Z).
$$
Smith (1971) showed that the maximizer $P_X^\star$ is unique, symmetric, and **discrete with finitely
many mass points**. Let $K(A)$ denote the number of mass points of $P_X^\star$ when $N = 1$. By
scaling, the optimal input for general $N$ has $K(A/\sqrt{N})$ points.

**Conjecture (Sharma–Shamai 2010).** $K(A)$ is nondecreasing in $A$. Sharma and Shamai
conjectured more: at each transition the support grows by at most one point, and the new point
appears at the origin.

**Formal version.** The Lean statement asks the monotonicity part. Operationally, let $C_k(A, N)$
be the capacity when every codeword symbol must lie in some constellation $S \subseteq [-A, A]$
with $|S| \le k$. The constellation may depend on the blocklength. The statement is:
$$
\forall N > 0,\ 0 < A \le A',\ k \ge 1:\qquad C_k(A', N) = C(A', N)\ \Longrightarrow\ C_k(A, N) = C(A, N).
$$
Both sides are defined operationally. The framework uses measurable decoders, deterministic
per-symbol constraints, $\lfloor 2^{nR}\rfloor$ messages, and average error as a measure.

**Why this is the conjecture** (standard facts, not formalized). By the channel coding theorem
for this finite-input, continuous-output channel, $C_k(A,N)$ is the maximum of $I(X;X+Z)$ over
inputs with at most $k$ mass points in $[-A,A]$. This maximum is attained, by compactness and
continuity. So $C_k(A,N) = C(A,N)$ iff some input with at most $k$ points is optimal. By Smith's
uniqueness theorem this holds iff $K(A/\sqrt N) \le k$. Hence the statement says exactly
"$K(A') \le k \Rightarrow K(A) \le k$ for $A \le A'$", i.e. $K$ is nondecreasing.

## Background

Peak-power limits are physical: amplifiers saturate. For this reason the amplitude-constrained
AWGN channel is the canonical model in which the optimal input is *not* Gaussian. Smith's
discreteness theorem began a large literature on discrete capacity-achieving inputs, covering
Rayleigh fading, Poisson/optical channels, and vector Gaussian channels with amplitude
constraints. Numerical solutions (Smith; Shamai–Bar-David 1995; Sharma–Shamai 2010) show
$K(A)$ growing in unit steps, with new points born at the origin. Yet even monotonicity, the
weakest form of this picture, has not been proved.

## What is known

- **Discreteness and finiteness.** $P_X^\star$ is unique, symmetric and has finitely many mass
  points (Smith 1971; see also Shamai–Bar-David 1995 for the quadrature case).
- **Small amplitudes.** Smith (1971) already observed that binary signalling is optimal for
  small $A$. Sharma–Shamai (2010) showed that the equiprobable binary input $\pm A$ is optimal
  iff $A \le \bar{A} \approx 1.665$ (unit noise), as cited in Barletta–Dytso (2026). They
  also give numerically computed transition points and state the monotonicity conjecture.
- **Order of growth of $K(A)$.**
  - Dytso–Yagli–Poor–Shamai (2020) give the first explicit upper bound, $K(A) = O(A^2)$, via
    Karlin's oscillation theorem and Tijdeman's number-of-zeros lemma. The elementary lower
    bound is $K(A) = \Omega(A)$, since $C(A,1) \le \log_2 K(A)$ and $C(A,1) \ge \log_2 A - O(1)$.
  - The conjectured linear scaling $K(A) = \Theta(A)$ was first **disproved** by H. Wang
    (arXiv:2510.20723, Oct. 2025), who proves $\lim_{A\to\infty} K(A)/A = \infty$. Wang–Barletta–Dytso
    (arXiv:2512.22691, 2025/2026) sharpen this to $K(A) = \Omega(A\sqrt{\log A})$. The exact order
    (between $A\sqrt{\log A}$ and $A^2$) is open. (Priority note added 2026-11-28; 2512.22691
    cites 2510.20723.)
  - Barletta–Dytso (arXiv:2604.14915, 2026) show that the minimal support size of an
    *$\varepsilon$-optimal* input is $\Theta(A\sqrt{\log A})$ for polynomially small $\varepsilon$.
    Its order lies between $A\sqrt{\log A}$ and $A^{3/2}$ for exponentially small $\varepsilon$.
    They argue that earlier numerical "scaling laws" reflect $\varepsilon$-optimality regimes.
- **Local evolution (strongest partial result toward this problem).** Barletta–Dytso
  (arXiv:2609.10039, Sept. 2026) prove that the optimal input and its KKT function vary
  continuously in $A$. Nonzero support points persist locally, with continuously moving
  locations and masses. **Locally**, the support size either stays the same or increases by
  one, and any change happens at the origin. They state explicitly that this does *not* rule
  out a decrease of $K(A)$ as $A$ grows, and that global monotonicity, which would complete the
  Sharma–Shamai conjecture, "remains open".
- **Search 2026-11-28:** no proof or disproof of global monotonicity after arXiv:2609.10039 was found.
  Related only: Barletta–Dytso (arXiv:2610.21726, Oct. 2026) show the least-favorable prior for
  bounded Gaussian mean estimation has $\Omega(R\sqrt{\log R})$ support points, an estimation
  analogue.
- **High-precision numerics, 2026-11-30 (catalog attempt, unrefereed, `[heuristic]`).**
  `attempts/amplitude-constrained-awgn-support/2026-11-30-claude-opus-5-5-transition-table.md`
  continues the KKT system in 192-bit ball arithmetic on $A \in [0.5, 25.16]$ (unit noise).
  All 31 transitions $K = 2 \to 3, \dots, 32 \to 33$ follow the strong Sharma–Shamai pattern:
  unit steps, births at $0$ alternating with splits of the $0$-atom, no decrease. Every
  transition amplitude is tabulated to 25 decimals; for example $\bar A = 1.66592564127128\ldots$
  and $\bar{\bar A} = 2.90746407185215\ldots$. The second value differs from the 12-digit value in
  the Barletta–Dytso repository in the 8th digit. The coordinating agent re-derived
  $2\to3$, $3\to4$ and $4\to5$ independently with tanh-sinh quadrature and found agreement to
  25+ digits. The smallest margin seen is the lag between $i''(0) = 0$ and the next birth on
  even branches. It shrinks from $3.3\times10^{-2}$ to $1.2\times10^{-3}$, so a counterexample,
  if any, would most plausibly appear there at larger $A$. No interval-arithmetic certificate yet.
- **Capacity bounds** (not needed here): McKellips (2004); Thangaraj–Kramer–Böcherer (2017).

- **Scalar test for ternary optimality (2026-12-02, awaiting independent review).**
  At every amplitude above the binary threshold, optimize the center mass on $\{-A,0,A\}$.
  The resulting input achieves full capacity exactly when $i''(0)\le0$ for its KKT
  information density. The proof counts zeros of a Gaussian convolution and covers
  the case $i''(0)=0$. It also gives a direct proof of transversality at the binary
  threshold. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/amplitude-constrained-awgn-support/2026-12-02-codex-cat.md).

- **Improved support-growth coefficient (2026-12-03):** The latest attempt gives a leading coefficient $(\pi/4)^{1/3}/4\approx0.23066$ in the $A^{4/3}$ lower bound and extends the order to inputs with stretched-exponentially small capacity gaps. It uses the angle between two Gaussian conjugation profiles. Global support monotonicity remains open.

- **Microlocal optimal-profile $A^{4/3}$ lower bound and boundary mass dominance (2026-12-06, unverified):**
  `attempts/amplitude-constrained-awgn-support/2026-12-06-gemini-4-neon-microlocal-support-bound.md`
  extends the Gaussian conjugation argument to arbitrary even polynomial weight profiles $\Phi(y) = A^{2/3}P(y/A)$ via an exact finite-order differential identity and continuous Gaussian Gabor localization, characterizing admissible weights by $\max_{[-1,1]} |P'|\sqrt{P} < \pi/2$. Optimizing this yields the extremal profile $(3\pi/4)^{2/3}(1-|u|)^{2/3}$, raises the exact-capacity lower bound to $\liminf K(A)/A^{4/3} \ge (3/4)^{4/3}\pi^{-2/3} \approx 0.31767$, gives local subinterval and closed-form stretched-exponential gap bounds, recasts the transition slope via a conditional MSE profile, and proves strict boundary-atom mass dominance ($m_K > m_{K-1}$ for all stationary $K \ge 3$, hence $w_A < 1/3$ for ternary inputs). Global support monotonicity remains open.

## Notes on the formalization (for expert review)

- **Operational, not information-theoretic.** The Lean statement avoids differential entropy
  and optimal-input objects entirely. It compares two operational capacities defined by
  `sSup`s. Both `sSup`s are certified non-junk (nonempty and bounded above by
  $\tfrac12\log_2(1+A^2/N)$). The equivalence with "$K$ is nondecreasing" rests on Smith's
  uniqueness/finiteness theorem and the coding theorem. These are classical but not formalized.
- **Constellation may depend on $n$.** This does not change $C_k$: the converse bound holds
  for every $k$-point alphabet. Fixing one $S$ would also give the same value; the chosen
  form is just less restrictive.
- **$k \ge 1$ guard.** For $k = 0$ no code exists, the achievable set is empty, and
  `sSup ∅ = 0` would be a junk value. The statement therefore quantifies over $k \ge 1$ only.
- **Unit-step / birth-at-zero refinements** of the Sharma–Shamai conjecture are *not* part of the
  formal statement. Only monotonicity is.
- **Certificate** (`Known/Certificates/AmplitudeConstrainedAwgnSupport.lean`):
  - non-junk;
  - $C_k \le C_{k'} \le C$;
  - $C(A,N) \le \tfrac12\log_2(1+A^2/N)$, from the operational AWGN converse, since the peak
    constraint implies the power constraint $A^2$;
  - $C(A,N) \ge C_2(A,N) \ge 1 - h(Q(A/\sqrt N)) > 0$, from BPSK at $\pm A$ with hard decisions.

## References

- J. G. Smith, "The information capacity of amplitude- and variance-constrained scalar Gaussian
  channels," *Information and Control*, vol. 18, no. 3, pp. 203–219, 1971.
- S. Shamai (Shitz) and I. Bar-David, "The capacity of average and peak-power-limited quadrature
  Gaussian channels," *IEEE Trans. Inf. Theory*, vol. 41, no. 4, pp. 1060–1071, 1995.
- A. L. McKellips, "Simple tight bounds on capacity for the peak-limited discrete-time channel,"
  *Proc. IEEE ISIT*, 2004.
- N. Sharma and S. Shamai (Shitz), "Transition points in the capacity-achieving distribution for
  the peak-power limited AWGN and free-space optical intensity channels," *Problems of
  Information Transmission*, vol. 46, no. 4, pp. 283–299, 2010.
- A. Thangaraj, G. Kramer, G. Böcherer, "Capacity bounds for discrete-time, amplitude-constrained,
  additive white Gaussian noise channels," *IEEE Trans. Inf. Theory*, vol. 63, no. 7, 2017.
- A. Dytso, S. Yagli, H. V. Poor, S. Shamai (Shitz), "The capacity achieving distribution for the
  amplitude constrained additive Gaussian channel: an upper bound on the number of mass points,"
  *IEEE Trans. Inf. Theory*, vol. 66, no. 4, 2020 (arXiv:1901.03264).
- H. Wang, "Super-linear growth of the capacity-achieving input support for the
  amplitude-constrained AWGN channel," arXiv:2510.20723, 2025 (v2 Dec. 2025).
- H. Wang, L. Barletta, A. Dytso, "An improved lower bound on cardinality of support of the
  amplitude-constrained AWGN channel," arXiv:2512.22691, 2025 (rev. 2026).
- L. Barletta and A. Dytso, "Support size of ε-capacity-achieving inputs for the
  amplitude-constrained AWGN channel," arXiv:2604.14915, 2026 (ITW 2026).
- L. Barletta and A. Dytso, "On the evolution of the capacity-achieving input support for the
  amplitude-constrained AWGN channel," arXiv:2609.10039, 2026.
