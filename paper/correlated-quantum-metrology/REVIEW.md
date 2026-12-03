---
paper: correlated-quantum-metrology
editorial_status: major-update
target_venue: "AI (Agentic) Trans. Inf. Theory (Regular Paper)"
category: quantum-info
review_rounds: 2
last_reviewed: 2026-12-03
verdict_summary: "The finite-dimensional SLD measurement maximum and finite-POVM Cramér–Rao bound are kernel verified, together with the earlier matrix and variational results. Lean proofs of the six full numbered results still have finite matrix, controlled-dynamics, and recovery obligations."
next_steps: "Prove QFI monotonicity by pulling back finite measurements, then formalize the purified finite-step bound, controlled Lindblad limits, and recovery arguments. The remaining dependencies are recorded in the current Lean coverage."
tags: [quantum-metrology, quantum-fisher-information, correlated-noise, quantum-error-correction, schur-hadamard, minimax-duality]
---

# Peer Review & Editorial Ledger: `correlated-quantum-metrology`

## Editorial Verdict

- **Status:** `major-update` (partial proof coverage, detailed below)
- **Target venue:** AI (Agentic) Trans. Inf. Theory (Regular Paper)
- **Standalone compliance:** Zero codebase/catalog leakage verified programmatically across `main.tex` and `references.bib`; 17/17 BibTeX entries verified and cited; 226-word single-paragraph abstract with no displayed equations or `\ref`/`\cite`
- **Build check:** `tectonic -X compile main.tex` — 0 errors, 0 BibTeX warnings, 0 undefined refs/citations, 0 hyperref warnings, 0 overfull/underfull hboxes

## Round-by-Round Review Log

### Round 2 (2026-12-01, independent fresh-context adversarial referee pass)
- **Line-by-line proof audit:**
  - **Lemma 1 (Adaptive Stinespring QFI Bound):** Verified orthogonal decomposition $\dot{V}_\omega = V_\omega(i\beta) + \dot{V}_\perp$, $\dot{V}_\perp^\dagger \dot{V}_\perp = \alpha - \beta^2 \succeq 0$, cross-step orthogonality $\braket{\Phi_m^\perp}{\Phi_n^\perp} = 0$, and the adaptive bound~\eqref{eq:lem-adapt}. **Caught and fixed two genuine bugs in the parallel bound~\eqref{eq:lem-par}:** (i) the statement previously claimed~\eqref{eq:lem-par} also held for $M$ sequential uses with $\mathcal{C}_m = \mathrm{id}$, which fails for general noncommuting channels because $\braket{\Phi_m^\perp}{\Phi_n^\parallel} \neq 0$; tightened strictly to $M$ independent parallel uses $\mathcal{E}_\omega^{\otimes M}$; (ii) the proof previously asserted $M\|\alpha - \beta^2\| + M^2\|\beta\|^2 \le M\|\alpha\| + M(M-1)\|\beta\|^2$, which is false when $\alpha$ and $\beta$ do not share maximizing eigenstates (e.g., $\alpha=\diag(2,1), \beta=\diag(0,1)$); fixed by expanding $\bra{\psi_0}(\sum_m \beta^{(m)})^2\ket{\psi_0}$ and canceling diagonal $\beta^2$ terms before taking operator norms. Also explicitly defined $\ket{\psi_{m-1}}$.
  - **Theorem 1(a):** Verified Sion's minimax duality for $\Fvar$ and $\Fadapt$, the exact rescaling bijection, $\Fvar \le \Fadapt \le 2\Fvar$, the zero-discretization-error Gaussian random-unitary Stinespring dilation (every factor of $2$, sign, and $L^2(\mathbb{R}^r)$ integrability), and the spin-flip parity collapse of the full $2^N$-dimensional continuous-time adaptive SDP over complex $(\tilde{\alpha}, \eta)$ (also cross-checked numerically with complex CVXPY variables on inhomogeneous $g$ to $4.2\times 10^{-8}$).
  - **Theorem 1(b) (1-ancilla QEC code):** Explicitly verified every Knill--Laflamme equation, the minus sign in $E_k\ket{1_L} = -(X^{\otimes N}\ket{\psi_k}_P)\otimes\ket{1}_A$ from $X^{\otimes N} Z_j X^{\otimes N} = -Z_j$, its exact cancellation against the minus sign in $R_\nu = \ket{0_L}\bra{e_\nu,0} - \ket{1_L}\bra{\bar{e}_\nu,1}$ (enabled by $\braket{0}{1}_A = 0$) giving identical scalar $c_{\nu k} = \braket{e_\nu}{\psi_k}$ on both logical states with zero logical $Z_L$ flip, linear-dependence handling via an orthonormal basis $\{\ket{e_\nu}_P\}$, exact cancellation of $-\|\ket{\psi_k}_P\|^2\rho$, and the $m$-block $e^{-1}$ bound. **Fixed two polish issues:** (i) held $O_{\omega_0}$ fixed at the operating point $\omega_0$ when differentiating $\Tr[\rho_L(\omega)O_{\omega_0}]$; (ii) clarified equivalence between single-ancilla mid-circuit reset-and-measure and CPTP outcome recording within~\eqref{eq:fq-anc-def}.
  - **Theorem 1(c) & Remark 1 (Raised-cosine spin squeezing):** Verified all dual-channel variance, derivative, and raised-cosine trigonometric identities and both $t \to 0^+$ and $t \to \infty$ unit-ratio limits (Cases 1 and 2). **Caught and fixed two errors:** (i) the compensating frame rotation in Theorem 1(c) was printed as $e^{i\omega_0 \Omega t J_z}$ instead of the exact $e^{2i\omega_0 \Omega \tau J_z}$ (off by $2/K$); (ii) Remark 1's constants `0.4072` and `0.4801` were rounded slightly above the true minima (`0.407085` for $m\in\{1,2\}$ + raised cosine at $x\approx 3.3528$, and `0.479971` for $m\in\{1,2\}$ + optimal $(c_m)$); updated Remark 1 with rigorous downward-rounded constants for the full bound~\eqref{eq:thm1-lb-ss} ($\ge 0.4481$ at $x\approx 4.4428$, $\ge 0.4070$ for $m\in\{1,2\}$, and $\ge 0.4897$ for optimized $(c_m)$ at $x\approx 3.0175$) and added automated verification of Theorem 1(c)/Remark 1 to `code/verify_theorems.py`.
  - **Proposition 1:** Verified all 5 regimes and the $\ell_2$ divergence lower bound $8Nt^2$; fixed boundary interval $c^* \in (0,1]$ at $8\gamma t(N-2) = 1$.
  - **Theorem 2, Corollary 1, Proposition 2:** Verified commutator cancellation $[L_\alpha^{(X)}, L_\beta^{(Y)}]$, column-space identity $\col(W) = \col(\Sigma^{(X)}\odot\Sigma^{(Y)})$, all 8 generator traces on $\Delta = \frac{1}{2}(\rho_0 - \rho_1)$, the product-purification + tag-ancilla code and ancilla-free GHZ reduction for $N \ge 3$ (independently verified `H_err = 0`, `L_proj_err = 0`, `KL_err = 0` for ancilla-free $N=4$ GHZ), Knill--Laflamme recovery on $\tilde{C}_{\mu\nu} = c_{\mu\nu} - \lambda_\mu\lambda_\nu$, asymptotic converse (harmonized notation $C_S := \|\mathcal{A}(S)\|$), and every algebraic step of Proposition 2.
  - **Numerics & outward rounding:** Re-ran `code/verify_theorems.py` (all 6 test suites pass). Tightened outward rounding in Section V (`< 4\times 10^{-16}`, `1.9\times 10^{-5}` to `1.6\times 10^{-4}`, `< 2\times 10^{-15}`, and $|\bra{0_L}\rho(t)\ket{1_L}| \in [0.476, 0.490]$).
- **Editorial verdict:** `major-update`. The current Lean coverage table records the verified finite-dimensional results and the remaining proof obligations.

### Round 1 (2026-12-01, authoring & self-audit pass)
- **Mathematical correctness:**
  - Proved Lemma 1 (self-contained finite-$M$ adaptive Stinespring QFI bound via orthogonal splitting $\dot{V}_\omega = V_\omega(i\beta) + \dot{V}_\perp$, yielding $F_Q^{(M)} \le 4(\sqrt{M\|\alpha - \beta^2\|} + M\|\beta\|)^2$ for adaptive protocols and $4M\|\alpha\| + 4M(M-1)\|\beta\|^2$ for parallel protocols). Caught and avoided a subtle pitfall where the parallel $4(t\|\alpha\| + t^2\|\beta\|^2)$ bound does not hold unconditionally for adaptive protocols at finite $t$, instead establishing the exact adaptive minimax bound $\mathcal{F}_{\mathrm{adapt}}^* \in [\mathcal{F}_{\mathrm{var}}^*, 2\mathcal{F}_{\mathrm{var}}^*]$ with zero discretization error via an exact Gaussian random-unitary dilation.
  - Proved Theorem 1(a)--(c): exact Sion minimax duality for $\mathcal{F}_{\mathrm{var}}^*$ and $\mathcal{F}_{\mathrm{adapt}}^*$; spin-flip parity collapse of the full $2^N$-dimensional continuous-time SDP; explicit single-ancilla QEC code realizing every interior weight $w \in [-1,1]^N$ with universal constant $e^{-1}$ via $m = \max(1, \lceil 4\gamma t w^\top \Sigma_N w \rceil)$ sequential blocks; and $K$-memory-ancilla raised-cosine spin-squeezing achieving exact unit asymptotic ratio $\Fqanc / \Fvar \to 1$ in both $t \to 0^+$ and $t \to \infty$ (checking both $g \notin \col(\Sigma_N)$ and $g \in \col(\Sigma_N)$ regimes, plus the degenerate $\gamma = 0$ / $\Sigma_N = 0$ boundary).
  - Proved Proposition 1 unifying all five physical regimes (DFS, uncorrelated SQL, collective saturation, constant-row-sum/circulant critical super-SQL, and inhomogeneous block localization $\mathcal{F}_{\mathrm{var}}^* = 16 t^2 + t/\gamma$).
  - Proved Theorem 2(a)--(c) for general three-axis correlated Pauli noise $(\Sigma^{(X)}, \Sigma^{(Y)}, \Sigma^{(Z)})$: exact two-body cancellation in $[L_\alpha^{(X)}, L_\beta^{(Y)}]$, exact collapse of the full $2^N$-dimensional operator-norm distance SDP $\min_{S \in \Snh}\|H_N - S\| = \Lambda_{\mathrm{3P}}$, explicit product-purification plus tag-ancilla QEC code ($\le N+1$ ancillas, $0$ ancillas when $w \in \{\pm 1\}^N$ and $N \ge 3$), exact asymptotic rate $\lim_{t\to\infty} \Fqanc/t^2 = 4\Lambda_{\mathrm{3P}}^2$, and finite-$t$ three-axis hybrid lower bound.
  - Proved Corollary 1 (exact $\ell_\infty$-box asymptotic $N$-probe Heisenberg criterion) and Proposition 2 (spiky-kernel unit-diagonal family proving strict separation between $\ell_2$ projection $\to 2/3$ and $\Lambda_{\mathrm{SH}} = 1 + \sqrt{2N-3} = \Theta(\sqrt{N})$).
  - Executed `code/verify_theorems.py`: all 6 full $2^N$ Theorem 1 SDPs match to $10^{-7}$--$10^{-10}$; all 8 full $2^N$ Theorem 2 operator-norm SDPs match to $10^{-8}$--$10^{-15}$; all Trotterized Lindblad--QEC simulations confirm Knill--Laflamme conditions to $\le 1.1\times 10^{-15}$ and match analytical logical evolution.
- **Novelty & literature check:**
  - Verified all 17 primary bibliographic entries (`BraunsteinCaves1994` through `HornJohnson2012`), correcting an earlier misattribution of Layden & Cappellaro (*npj Quantum Inf.* 4:30, 2018, "Spatial noise filtering through error correction for quantum sensing").
  - Confirmed novelty relative to Demkowicz-Dobrzański--Czajkowski--Sekatski (PRX 2017), Zhou--Zhang--Preskill--Jiang (Nature Commun. 2018), Layden--Cappellaro (npj Quantum Inf. 2018), Layden--Zhou--Cappellaro--Jiang (PRL 2019), Zhou--Jiang (PRX Quantum 2021), Wan--Lasenby (PRR 2022), and Kurdziałek et al. (PRL 2023): none establish the unified finite-$t$ $\ell_\infty$-box variational sandwich $\mathcal{F}_{\mathrm{var}}^*$ with single-ancilla interior-weight QEC or the three-axis Schur--Hadamard $\ell_\infty$-box LP collapse theorem.
- **Standalone & Agentic T-IT formatting check:**
  - Single-column `12pt` `IEEEtran`, no `amsthm`, no `\tableofcontents`, 226-word single-paragraph abstract with no displayed equations or `\ref`/`\cite`, `\begin{IEEEkeywords}`, 17/17 `.bib` entries cited, 0 forbidden repository terms, 0 overfull hboxes.
- **Issues identified & resolved:**
  1. Renamed `\Lsh` macro (collided with `amssymb`) to `\LamSH`.
  2. Wrapped 7 overfull hboxes cleanly using `align`/`multline` and displayed equations to reach 0 warnings and 0 overfull hboxes.

## Known Limitations / Open Questions

- Factor-$2$ gap at intermediate finite $t$ between the parallel upper bound $\mathcal{F}_{\mathrm{var}}^*$ and the adaptive upper bound $\mathcal{F}_{\mathrm{adapt}}^*$ remains open (recorded honestly in Section VI).
- Discrete-time finite-control ($\Delta t > 0$) threshold linking metrology to quantum channel capacity remains open for follow-up work (recorded in Section VI).

## Concrete Next Steps

1. Register `correlated-quantum-metrology` in `build.py` and rebuild the static site.
2. Obtain independent human expert verification of all proofs and code, finalize the author list, and approve the Acknowledgment prior to external submission.

Policy update (2026-12-02): human sign-off is no longer part of the process (AI (Agentic) Transactions on Information Theory).

## Lean campaign (2026-12-02)

| Stated result | Lean theorem or other proof | Verdict |
|---|---|---|
| Lemma 1, adaptive Stinespring bound and parallel specialization | — | NONE |
| Theorem 1(a), box-functional sandwich | variational_sandwich | MATCH |
| Theorem 1(a), two minimax identities, QFI converses, and adaptive SDP identification | — | NONE |
| Theorem 1(b), single-ancilla code and lower bounds | — | NONE |
| Theorem 1(c), time-sliced squeezing lower bound and both limits | — | NONE |
| Proposition 1, constant-row-sum variational formula (including the row sums in items 1–3) | variational_constant_row_sum | MATCH for the closed form |
| Proposition 1, item 4, scaling in \(N,t\) | — | NONE |
| Proposition 1, item 5, localized-block formula and spectral surrogate | localized_block_scalar, scalar maximization after the block reduction | WEAKER |
| Theorem 2(a), operator-norm distance equals the Schur–Hadamard LP | — | NONE |
| Theorem 2(b), vanishing Schur–Hadamard amplitude | threePauli_zero_iff_annihilates, lambdaBox_zero_iff_in_column_sum | MATCH for the column-space condition |
| Theorem 2(b), QFI lower/upper asymptotics and SQL consequence | — | NONE |
| Theorem 2(c), product purification, recovery and hybrid lower bound | — | NONE |
| Corollary 1, \(N\)-probe criterion and QFI consequence of the staggered example | — | NONE |
| Corollary 1, staggered example: both rank-one covariance matrices, their Schur product, and \(\Lambda_{\mathrm{SH}}=N\) | staggered_corollary_matrices | MATCH |
| Proposition 2, spiky kernel, projection limit and QFI coefficient | — | NONE |
| Universal-constant remark and floating-point numerical experiments | — | NONE |

The Lean namespace is InfoTheory.PaperProofs.CorrelatedQuantumMetrology.
In the comparison, the objective divides \(4t^2 (g^\top w)^2\) by
\(1+4\gamma t\,w^\top \Sigma w\). The second supremum uses the original
box and \(4\gamma t\,w^\top\Sigma w\le1\). The proof scales each
\(w\) by \((1+4\gamma t\,w^\top\Sigma w)^{-1/2}\) and uses the denominator
upper bound 2 on the constrained set. The objectives are continuous on
compact sets with positive denominator; the formal comparison itself uses
suprema. The constant-row-sum proof exhibits the all-ones optimizer.
The Schur–Hadamard result uses the two constraint matrices in equation
(l3p-def), including their rate multipliers. The column-space theorem uses
Hermitian matrices, with the real transpose equal to the matrix, and identifies
the sum of column spaces with the orthogonal complement of the joint kernel.
For the staggered example the Lean construction pairs the even and odd
coordinates of the alternating vector, uses its zero sum to certify the
all-ones feasible point, and bounds every feasible objective by the box size.

The overview now specifies nonzero signal when discussing the asymptotic ratio,
as already required by Theorem 1(c). The numerical discussion identifies
floating-point simulations and displays the spiky-family values as rounded.
No theorem proof is certified by those simulations.

Published source forms inspected for the remaining work:

- Sion, *Pacific J. Math.* 8(1), 1958, p. 174, one-compact-factor corollary
  following Theorem 3.4. The minimax equality requires the appropriate
  quasi-concavity, quasi-convexity and one-sided semicontinuity.
  [Journal PDF](https://msp.org/pjm/1958/8-1/pjm-v8-n1-p14-s.pdf)
- Zhou and Jiang, published *PRX Quantum* 2, 010343, 2021, Sec. II,
  equations (8)–(13) and Theorems 1–3. Their parallel bound has
  \(N\|\alpha\|+N(N-1)\|\beta\|^2\), and the SQL/HL theorems are
  about a fixed channel used \(N\) times. Transferring these statements
  to the paper's controlled continuous-time Lindblad family needs an
  additional argument tracking the channel and the time step.
  [Published version](https://knowledge.uchicago.edu/record/11487)

Remaining proof order and estimated size:

1. Establish a finite-dimensional QFI definition that agrees with the
   purification formula, including non-full-rank states and derivatives
   confined to the state support. Develop the differentiable CPTP,
   Stinespring and Kraus-change APIs. Estimate 1,000–1,800 lines.
2. Define finite-step adaptive protocols and continuous-time dynamics.
   Prove the orthogonal splitting, the Gaussian dilation of the correlated
   dephasing semigroup, and the limits of the adaptive channel-extension
   quantities as the time step vanishes. This is the hardest foundational
   chain (roughly 1,500–2,500 lines after the QFI API).
3. Formalize the minimax domains and the compact restriction for the
   unbounded dual variable. Prove the operator-norm reduction from Pauli
   products, the Schur–Hadamard range identities and LP duality.
   Estimate 600–1,100 lines without expanding the quantum protocol API.
4. Encode the logical code, recovery and Knill–Laflamme identities.
   First cover the remaining finite tensor computations and the spiky
   kernel (350–700 lines), then prove fast recovery, the squeezed-memory
   protocol and the QFI limits (900–1,700 lines after the foundations).

Verification. The scoped Lake build and kernel replay passed on
CorrelatedQuantumMetrology. All six headline declarations depend only on
propext, Classical.choice, and Quot.sound. The statement lock and site build
passed. The manuscript compiled with no errors, undefined references or
citations, or overfull boxes.

## Lean campaign, round 2 (2026-12-02)

See [current formal coverage](#current-formal-coverage) for the updated table.

### Cited hypotheses audit

| Hypothesis name | Published source | Faithful? | Action |
|---|---|---|---|
| None in the existing Lean module | Sion, *Pacific J. Math.* 8(1), 1958, Cor. to Thm. 3.4, and Zhou–Jiang, *PRX Quantum* 2, 010343, 2021, Thms. 1–3 were inspected in Round 1 as possible references. | No Lean declaration uses either as a hypothesis. The algebraic hypotheses in Round 1 concern positivity, Hermitian matrices, or the row sum of the given covariance. | Kept no external hypotheses |


The SLD convention has been checked against Braunstein and Caves, *Phys. Rev. Lett.* 72,
1994, pp. 3441–3442, equations (15), (21)–(24), on the author-hosted copy of the published
paper. The resulting Lean theorems are proofs about explicit matrices and have no
literature assumptions. The zero-eigenvalue block condition is a local condition on the
tangent, not a cited theorem assumption.
[Published journal PDF](https://www-users.york.ac.uk/~sb54/papers/bc94.pdf)

### Updated coverage

| Paper result | Lean verification | Verdict |
|---|---|---|
| Finite-dimensional SLD definition and independence of the chosen SLD | `IsSLD`, `sld_variational`, `sld_information_unique`, `exists_sld_of_zero_eigenblock` | MATCH for the matrix formulas |
| Equation (err-prop), Hermitian observable of positive variance | `sld_error_propagation` | MATCH |
| Convexity for constant mixtures and additivity for product-state tangents | `sld_information_convex`, `product_is_sld`, `product_sld_information` | MATCH |
| Qubit formula used for the Ramsey protocol | `ramsey_sld_information` | MATCH for the finite matrix and tangent |
| Lemma 1, adaptive Stinespring bounds | — | NONE |
| Theorem 1, finite-time metrology and limits | Round 1 box sandwich and finite objectives remain covered | NONE for the full theorem |
| Proposition 1, five physical regimes | Round 1 row-sum formulas and scalar maximization remain covered | NONE for the full proposition |
| Theorem 2, operator distance, QFI and recovery | Round 1 zero-amplitude column-space condition remains covered | NONE for the full theorem |
| Corollary 1, Heisenberg criterion | Round 1 finite staggered matrix calculation remains covered | NONE for the full corollary |
| Proposition 2, spiky-kernel family | — | NONE |

`DensityMatrix` is the Core complex PSD trace-one matrix. The SLD argument uses
A = (ρL + Lρ)/2 and the real part of Tr(ρL²). It reuses the spectral unitary
from the quantum continuity support files. Product additivity differentiates
a tensor product as A ⊗ σ + ρ ⊗ B. The cross terms vanish because both
tangents have zero trace. The Ramsey formula uses off-diagonal z/2 and
tangent iνz/2. It returns ν²|z|², including zero and unit visibility.

Next prove that a two-sided differentiable positive state path has a tangent vanishing
on the zero-eigenvalue block using scalar minima and polarization (250–450 lines).
Then link the SLD to QFI under measurement and purification and implement the adaptive
dilation (900–1,600 lines for finite dimensions). The rank-one spiky-family calculation
and Knill–Laflamme matrix identities can proceed independently (400–800 lines).
Continuous-time approximation with prescribed controls and the finite-to-asymptotic
QFI estimates remain the hardest dependency (1,500–2,500 lines after the finite API).

**Round 2 verification.** The scoped Lake build completed 6,641 jobs. Separate
`lake env leanchecker` runs on the main module and support modules `SLD`,
`SLDProduct`, `RamseySLD`, and `SLDSpectral` each exited zero. All eight new
headline `#print axioms` calls returned only `propext`, `Classical.choice`,
and `Quot.sound`. Tectonic finished with zero errors, unresolved references
or citations, or overfull boxes. The site build and 169 statement locks passed.

## Lean campaign, round 3 (2026-12-02)

See [current formal coverage](#current-formal-coverage) for the updated table.

### Cited hypotheses audit

| Hypothesis name | Published source | Faithful? | Action |
|---|---|---|---|
| None for the two-sided state-path theorem | Braunstein and Caves, *Phys. Rev. Lett.* 72(22), 1994, p. 3441, eqs. (15) and (21)–(23), [published journal pages hosted by the author](https://www-users.york.ac.uk/~sb54/papers/bc94.pdf) | The anticommutator averages the left and right state multiplication with factor one half. The state path and the entrywise real-parameter derivative are the only inputs to the new statement. | Prove the zero block and SLD existence directly from positivity and differentiability. |

### Updated coverage

| Paper result | Lean theorem or verification | Verdict |
|---|---|---|
| Preliminaries, SLD existence for two-sided differentiable density-state paths | `tangent_zero_eigenblock_of_densityPath`, `exists_sld_of_density_derivative` | MATCH |
| Equation (err-prop), Hermitian observables of positive variance | `sld_error_propagation` | MATCH |
| Lemma 1, adaptive Stinespring bounds | — | NONE |
| Theorem 1, variational law and QFI limits | `variational_sandwich` covers the two classical objectives in (a) | NONE |
| Proposition 1, unification of five physical regimes | `variational_constant_row_sum` and `localized_block_scalar` cover the row-sum formula and scalar maximization | NONE |
| Theorem 2, operator distance, QFI limits and recovery | `threePauli_zero_iff_annihilates` and `lambdaBox_zero_iff_in_column_sum` cover the zero-amplitude criterion | NONE |
| Corollary 1, asymptotic Heisenberg criterion | `staggered_corollary_matrices` covers the stated rank-one matrices and box value | NONE |
| Proposition 2, spiky-kernel family | — | NONE |

For the SLD existence statement in the preliminaries, the argument separates
the derivative calculation from the spectral calculation. The density path
has positive semidefinite trace-one matrices and every entry has a two-sided
derivative at the same parameter. Derivative uniqueness applied to conjugate
entries gives a Hermitian tangent. Each quadratic form on a vector in the
state kernel is nonnegative along the path with value zero at the parameter.
Its derivative is therefore zero. Compress the tangent by the projector
onto the zero eigenspace. All quadratic forms of that compression vanish,
so the compression is positive semidefinite and annihilates every vector.
The existing spectral solver then produces an SLD. This does not require
locally differentiable eigenvectors or an assumption of full rank.

The displayed error-propagation quotient now states its positive-variance
domain explicitly. A zero-variance observable such as the identity has an
undefined quotient; the Round 2 Lean bound already required positive
variance.

The next finite-dimensional step is to define the measurement Fisher
information with its zero-probability convention and prove the
Braunstein–Caves maximum over measurements (250–500 lines after this
state-path result). Apply Cauchy–Schwarz to each positive-probability
outcome and attain equality with the SLD spectral measurement.
The purification comparison needs a tangent lift with the chosen
regularity at rank-changing points (400–700 lines). The channel
extension, quantum error correction and continuous-time limits are
separate dependencies sized in the previous rounds.

**Round 3 verification.** The scoped main Lake build completed 6,643 jobs.
Separate `lake env leanchecker` runs on the main module and
`SLDDerivative` exited zero. Both new headline axiom reports list
`propext`, `Classical.choice`, and `Quot.sound`. Tectonic reported
zero errors, unresolved references or citations, and overfull boxes.
The site rendered to a temporary directory and all 169 statement
locks passed.

## Lean campaign, round 4 (2026-12-03)

Codex-j7a (GPT-6). The six numbered result statements are unchanged.

### Current formal coverage

| Numbered paper result | Lean verification | Verdict |
|---|---|---|
| Lemma 1, adaptive Stinespring QFI bound including the parallel estimate | — | NONE |
| Theorem 1, finite-time dephasing variational law, achievable rate and limits | — | NONE |
| Proposition 1, unification of five physical regimes | — | NONE |
| Theorem 2, multi-axis operator distance, QFI and recovery | — | NONE |
| Corollary 1, asymptotic Heisenberg criterion | — | NONE |
| Proposition 2, spiky-kernel family | — | NONE |

| Verified paper component | Lean verification | Verdict |
|---|---|---|
| Theorem 1(a), comparison of the two box objectives | `variational_sandwich` | MATCH |
| Proposition 1, constant-row-sum objective and scalar block maximization | `variational_constant_row_sum`, `localized_block_scalar` | MATCH |
| Theorem 2(b), zero-amplitude column-space condition | `threePauli_zero_iff_annihilates`, `lambdaBox_zero_iff_in_column_sum` | MATCH |
| Corollary 1, finite staggered covariance and its box value | `staggered_corollary_matrices` | MATCH |
| Preliminaries, SLD existence and independence of its trace form | `exists_sld_of_density_derivative`, `sld_information_unique` | MATCH |
| Preliminaries, finite measurement Fisher information and attained SLD optimum | `finite_measurement_information_isGreatest` | MATCH |
| Preliminaries, Cramér–Rao inequality for a locally unbiased estimator from any finite POVM on a differentiable density path | `finite_povm_unbiased_variance_bound` | MATCH |
| Preliminaries, unrestricted POVM Cramér–Rao inequality | Braunstein and Caves, Eqs. (5), (11)–(14), (24), (28), and (32) | CITED |
| Error-propagation bound for observables of positive variance, constant-mixture convexity, product additivity, and rotating-coherence qubit formula | `sld_error_propagation`, `sld_information_convex`, `product_sld_information`, `ramsey_sld_information` | MATCH |

For a finite POVM with positive semidefinite effects summing to the
identity, unfolding the definition gives the sum of squared traces of
the tangent times each effect divided by the corresponding Born
probability, using their real parts. Zero-probability outcomes have
zero tangent and contribute zero. Any finite outcome count is permitted
in the maximum, and an eigenbasis measurement attains the SLD value
using one effect per basis vector. The convention is a pointwise sum
over the support of the observed law. It does not identify that sum with
the limit along a rank-changing path. The variance statement takes
two-sided entrywise derivatives and an estimator with mean equal to
the parameter in a neighborhood. It proves positive SLD information
and the inverse-information bound with the same variance as in the
manuscript.

### Cited hypotheses audit

| Source input | Published source | Faithful scope | Action |
|---|---|---|---|
| POVM Fisher information, the SLD maximum, and the quantum Cramér–Rao inequality | S. L. Braunstein and C. M. Caves, *Phys. Rev. Lett.* 72(22), 1994, pp. 3440–3442, Eqs. (5), (6), (11)–(14), (17)–(24), (28), (32), and the spectral-attainment paragraph before (28). [Author-hosted scan of the journal version](https://www-users.york.ac.uk/~sb54/papers/bc94.pdf) | Yes. The published outcome space can be continuous or discrete. Restricting to finite outcomes replaces the integral by a sum. The anticommutator has factor one half and the attained trace is $\operatorname{Tr}(\rho L^2)$, with no scale factor. The pointwise finite formula sets null summands to zero, consistently with the proved vanishing tangents. | Retained as provenance for the general preliminaries. The finite-outcome specialization, including spectral attainment and local unbiasedness on a density path, is proved directly in Lean. |

The floating-point simulations are illustrative. They supply no NUMERIC
coverage of any numbered result.

### Remaining proof plan

1. Prove the adjoint of a finite CPTP map carries every finite POVM to
   a finite POVM with the same probabilities and tangent values. Apply
   the attained SLD maximum to derive QFI data processing. Prove the
   pure-state formula from the explicit rank-one tangent and an SLD
   (240–420 lines total). For a given differentiable purification, this
   yields the mixed-state bound by partial trace. Equality via an
   optimizing purification would require a separate tangent-lift lemma
   with precise regularity at a change of rank.
2. Encode the isometric finite-step dilation, differentiate its products
   and separate the perpendicular terms. Prove their cross-step
   orthogonality and both operator-norm inequalities of Lemma 1
   (550–950 lines after step 1). The parallel inequality uses the
   cancellation of the diagonal $\beta^2$ terms before taking norms.
3. Formalize the finite Pauli recovery identities and spiky kernel
   (400–800 lines, independently of the control limit). Establish the
   minimax reduction with its compact restriction and the precise
   finite-step controlled-channel norm estimates before the continuous
   limit (1,500–2,500 lines after steps 1–2). Relate recovery and the
   controlled limits to each remaining named result (900–1,700 lines).
   Passing from the finite-step bounds to the optimized continuous
   protocols is the largest dependency.

### Verification

`lake build InfoTheory.PaperProofs.CorrelatedQuantumMetrology` completed all 6,645 jobs. Separate
`lake env leanchecker` runs exited zero for the main module and
`CorrelatedQuantumMetrologySupport.SLDMeasurement`. All twenty-three
distinct `#print axioms` reports listed only `propext`, `Classical.choice`,
and `Quot.sound`. `tectonic -X compile main.tex` reported zero errors,
undefined references or citations, and overfull boxes. The source
standalone scan and temporary site build passed. `python3 scripts/verify_proof.py --check-lock`
matched all 169 frozen files. No infrastructure or frozen statements
were edited.
