---
paper: correlated-quantum-metrology
editorial_status: t-it-ready
verified: 2026-12-05
paper_type: full-paper
human_contributors: []
target_venue: "AI (Agentic) Trans. Inf. Theory (Full Paper)"
category: quantum-info
review_rounds: 3
last_reviewed: 2026-12-05
verdict_summary: "Verified as a Full Paper (25 pages) after independent coordinator Lean 4 replay (112/112 built modules leanchecker-verified, 44 public / 450 guarded declarations standard-axioms-only, zero external premises) and fresh-context adversarial refereeing: all six numbered results match Lean definitions verbatim."
next_steps: "Verified. Zero blocking items remain."
tags: [quantum-metrology, quantum-fisher-information, correlated-noise, quantum-error-correction, schur-hadamard, minimax-duality]
---

# Peer Review & Editorial Ledger: `correlated-quantum-metrology`

## Editorial Verdict

- **Status:** `Verified as a Full Paper` (`t-it-ready`, `paper_type: full-paper`, 25 pages in 12pt single-column `IEEEtran`)
- **Target venue:** AI (Agentic) Trans. Inf. Theory (Full Paper)
- **Standalone compliance:** Zero codebase/catalog leakage verified programmatically across `main.tex` and `references.bib`; 17/17 BibTeX entries verified and cited; 226-word single-paragraph abstract with no displayed equations or `\ref`/`\cite`
- **Coordinator Lean 4 replay (2026-12-05):** `lake build InfoTheory.PaperProofs.CorrelatedQuantumMetrology` (7,037 jobs, trailing `run_cmd` axiom guard checking all 44 public + headline support declarations against `{propext, Classical.choice, Quot.sound}` passed, zero external cited premises) + independent `leanchecker` replay on all **112/112** built modules (`CorrelatedQuantumMetrology` + 111 Support modules) passed with exit code 0.
- **Build check:** `tectonic -X compile main.tex` — 0 errors, 0 BibTeX warnings, 0 undefined refs/citations, 0 hyperref warnings, 0 overfull/underfull hboxes

## Round-by-Round Review Log

### Round 3 (2026-12-05, independent fresh-context adversarial referee pass + coordinator Lean replay)
- **Lean-to-paper content match (§1.6):** Unfolded definitions across `CorrelatedQuantumMetrology.lean` and 29 key Support files (`SLD`, `StinespringTangent`, `DiagonalDephasing`, `DephasingGaugeReduction`, `RecoveryKraus/Logical/State`, `RaisedCosine`, `SqueezedOperationalMemory`, `LocalizedBlockCovariance`, `PauliDistance/CovarianceEvolution/SyndromeRecovery`, `ProductPurification`, `AncillaFreePauli`, `LindbladSuperoperator/Operational`, `SpikyCovariance/Projection/Scaling`). Confirmed **6/6 MATCH** (Lemma 1, Theorem 1, Proposition 1, Theorem 2, Corollary 1, Proposition 2); 0 `sorry`/`axiom`/`unsafe` across all 113 Lean files; Remark 1 explicitly labelled "Not formally verified".
- **Mathematical, numerical & standalone check:** Re-checked every proof line by line; independently re-ran `code/verify_theorems.py` (`ALL VERIFICATIONS PASSED`, Tables I–II and prose constants verified to printed precision); verified zero codebase leakage, 17/17 `.bib` entries cited, and honest §1.4 authorship/Acknowledgment.
- **Disposition:** Verified (`t-it-ready`) (`paper_type: full-paper`, 25 pages).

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

The paper is registered in the site catalog. The current formal coverage table and
remaining-work estimates specify the proof obligations for AI (Agentic) Transactions
on Information Theory.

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

See the [Round 6 coverage table](#lean-campaign-round-6-2026-12-03) for the current numbered results.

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

See the [Round 6 coverage table](#lean-campaign-round-6-2026-12-03) for the current numbered results.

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


## Lean campaign, round 5 (2026-12-03)

Codex-j7a (GPT-6). The six numbered result statements are unchanged.

### Round 5 formal coverage

| Numbered result | Lean declaration or outstanding part | Verdict |
|---|---|---|
| Lemma 1, adaptive Stinespring QFI bound and parallel bound | The channel monotonicity and pure-state information used in the proof are verified. The controlled isometry product and both sharp norm estimates remain. | NONE |
| Theorem 1, dephasing variational law, rates, and limits | `variational_sandwich` proves the box-objective comparison. The duals, operational upper and lower bounds, and time-sliced limits remain. | NONE |
| Proposition 1, five physical regimes | `variational_constant_row_sum` and `localized_block_scalar` prove the row-sum closed form and scalar maximization. The matrix block reduction, spectral comparison, and scaling remain. | NONE |
| Theorem 2, three-axis operator distance, QFI, and recovery | `threePauli_zero_iff_annihilates` and `lambdaBox_zero_iff_in_column_sum` prove the zero-amplitude criterion. The operator distance, recovery, and QFI bounds remain. | NONE |
| Corollary 1, asymptotic Heisenberg criterion | `staggered_corollary_matrices` proves the finite covariance and box-value calculation. The criterion and GHZ achievability use Theorem 2. | NONE |
| Proposition 2, spiky-kernel family | The explicit kernel, projection limit, and box optimum remain. The QFI coefficient uses Theorem 2. | NONE |

| Preliminaries and proof components | Verification | Verdict |
|---|---|---|
| Finite SLD existence and independence of trace form | `exists_sld_of_density_derivative`, `sld_information_unique` | MATCH |
| Attained SLD information maximum over finite POVMs and finite-POVM Cramér–Rao | `finite_measurement_information_isGreatest`, `finite_povm_unbiased_variance_bound` | MATCH |
| Cramér–Rao bound for general POVM outcome spaces | Braunstein and Caves, Eqs. (5), (6), (11)–(14), (24), (28), and (32) | CITED |
| Pullback of a finite POVM and its Fisher information through a fixed finite CPTP map | `finite_povm_kraus_pullback`, `finite_measurement_information_kraus_pullback` | MATCH |
| Fixed-channel SLD information monotonicity for differentiable density paths | `sld_information_le_of_kraus`, `sld_information_le_of_kraus_density_path` | MATCH |
| Pure-state QFI in the proof of Lemma 1, including an arbitrary tangent phase | `pure_state_sld_information`, `pure_state_path_sld_information` | MATCH |
| Positive-variance error propagation, constant-mixture convexity, product additivity, and rotating-coherence qubit formula | `sld_error_propagation`, `sld_information_convex`, `product_sld_information`, `ramsey_sld_information` | MATCH |

The channel is the finite-dimensional Kraus CPTP map with
$\sum_a K_a^\dagger K_a=I$. Pullback sends each output effect $P_i$ to
$\sum_a K_a^\dagger P_i K_a$, preserving every complex trace pairing
against the input state and tangent. Thus all Born probabilities and
their first derivatives agree, including zero-probability outcomes.
The information inequality uses an attaining output measurement and the
input measurement upper bound. It applies to fixed control operations.

For a normalized vector $v$ and tangent $w$,
the density and tangent are $|v\rangle\langle v|$ and
$A=|w\rangle\langle v|+|v\rangle\langle w|$. The explicit SLD $2A$
gives $4(\|w\|^2-|\langle v,w\rangle|^2)$. The path result derives
$\operatorname{Re}\langle v,w\rangle=0$ by differentiating local
normalization. This establishes the pure-state equality used in the
finite-step argument. Identifying the mixed protocol output by partial
trace of an explicitly constructed controlled dilation remains open.

### Cited hypotheses audit

| Hypothesis or source input | Published source | Faithful? | Action |
|---|---|---|---|
| No literature hypothesis enters the new declarations | S. L. Braunstein and C. M. Caves, “Statistical Distance and the Geometry of Quantum States,” *Phys. Rev. Lett.* 72(22), 3439–3443, 1994. Eq. (4), p. 3439, and the pure-state paragraph after Eq. (28), p. 3442. [Author-hosted journal scan](https://www-users.york.ac.uk/~sb54/papers/bc94.pdf) | Yes. The published pure-state line element is four times the squared norm of the perpendicular tangent. Dividing by the squared parameter increment yields the same QFI and phase subtraction. The article states results by equation and paragraph rather than theorem number. | Proved the exact pure-state specialization directly. The finite channel proofs also take no cited premise. |
| Quantum Cramér–Rao for general outcomes in the manuscript | Braunstein and Caves, same journal version, Eqs. (5), (6), (11)–(14), and (17), pp. 3440–3441. Eq. (24), the attainment paragraph before Eq. (28), and Eqs. (28) and (32), pp. 3441–3442. [Author-hosted journal scan](https://www-users.york.ac.uk/~sb54/papers/bc94.pdf) | Yes. In the paper's one-parameter model the source allows discrete or continuous outcomes. Eq. (11) assumes the differentiability used in Eq. (10). At one repetition and under local unbiasedness the unit-slope condition gives the variance bound in the manuscript. The maximizing information has the same normalization as the SLD form. | Kept as a citation for general outcomes. The finite theorem is proved in Lean with the local unbiasedness hypothesis. |

The floating-point simulations supply no NUMERIC coverage.

### Remaining effort by numbered result

The estimates count new Lean lines after the dependencies listed in each row.
Shared foundations are charged to the first row that needs them.

| NONE row | Estimated Lean lines | Missing infrastructure | Hardest step |
|---|---:|---|---|
| Lemma 1 | 650–1,000 | Partial trace as a Kraus channel on the product index, differentiable isometries, finite adaptive products, and tensor-compatible operator norms | Prove cross-step orthogonality for arbitrary fixed interleaved controls, then cancel the parallel diagonal $\beta^2$ terms before the norm bound. |
| Theorem 1 | 2,400–3,900 | Two finite-dimensional minimax reductions, Gaussian random-unitary dilation, controlled Lindblad limits, explicit recovery code, and time-sliced squeezing observables | Identify the full adaptive SDP with the box dual while controlling the arbitrary-step supremum and both endpoint limits. |
| Proposition 1 | 250–450 | Concrete direct-sum matrices, inverse identities on invariant subspaces, and two-parameter asymptotic comparison | Derive the exact block optimum in the original matrix domain and the spectral surrogate bound with its $N,t$ normalization. |
| Theorem 2 | 1,900–3,100 | Pauli tensor products, an operator-norm dual witness, Knill–Laflamme/QEC law, and the asymptotic controlled-channel converse beyond the dephasing case | Construct a parameter-uniform recovery and prove the exact multi-axis Heisenberg coefficient for arbitrary controls, including the zero-amplitude SQL case. |
| Corollary 1 | 160–300 | Bounded nonnegative sequence liminf under squaring, and the ancilla-free specialization of the recovery construction | Establish the two sequential limits with the same normalization and instantiate finite-time GHZ performance for the specified even-$N$ family. |
| Proposition 2 | 450–750 | Rank-one kernel under diagonal congruence, orthogonal projection onto a line, and square-root asymptotics | Derive the exact normalized Euclidean projection and box optimum for every $N\ge3$, and substitute the metrology coefficient from Theorem 2. |

**Overall remaining effort:** approximately 5,810–9,500 new Lean lines.
The controlled-channel limit and recovery theory account for most of the range.

### Verification

`lake build InfoTheory.PaperProofs.CorrelatedQuantumMetrology` completed
6,651 jobs. `lake env leanchecker InfoTheory.PaperProofs.CorrelatedQuantumMetrology`
and `lake env leanchecker InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLDChannel`
both exited zero. All 31 explicit `#print axioms` commands reported only
`propext`, `Classical.choice`, and `Quot.sound`.
`tectonic -X compile main.tex` reported zero errors, unresolved references
or citations, and overfull boxes. The source and bibliography audit, the
temporary site build, and all 169 frozen-statement locks passed. The six
numbered statements are byte-identical to the prior round.

## Lean campaign, round 6 (2026-12-03)

Codex-r6-j7a (GPT-6).

| Numbered result | Lean declaration or outstanding part | Verdict |
|---|---|---|
| Lemma 1, adaptive Stinespring and parallel bounds | Fixed-channel monotonicity and the pure-state formula are available. The controlled product and sharp norm estimates remain. | NONE |
| Theorem 1, variational law and its limits | `diagonalLindblad_apply`, `diagonalDephasingStep_hasDerivAt`, and `diagonalDephasingStep_equal_subdivision` verify the exact commuting channel step in the proof of part (a). `variational_sandwich` verifies the box-objective comparison. The adaptive bound, recovery, and limits remain. | NONE |
| Proposition 1, five physical regimes | `variational_constant_row_sum` and `localized_block_scalar` verify the row-sum closed form and scalar maximization. The block reduction and spectral comparison remain. | NONE |
| Theorem 2, three-axis distance and recovery | `threePauli_zero_iff_annihilates` and `lambdaBox_zero_iff_in_column_sum` verify the zero-amplitude criterion. The operator distance, recovery, and QFI bounds remain. | NONE |
| Corollary 1, asymptotic Heisenberg criterion | `staggered_corollary_matrices` verifies the finite covariance calculation. The criterion and finite-time achievability use Theorem 2. | NONE |
| Proposition 2, spiky-kernel family | Kernel, projection, and box optimum remain. The QFI coefficient uses Theorem 2. | NONE |

### Cited hypotheses audit

The diagonal-step and subdivision declarations have no cited hypotheses.

| Premise | Published source | Faithful? | Action |
|---|---|---|---|
| One-parameter Cramér–Rao for general POVM outcomes | Braunstein and Caves, *Phys. Rev. Lett.* 72(22), 3439–3443 (1994), Eqs. (5), (6), (11)–(14), (17), (24), (28), and (32), pp. 3440–3442. [Author-hosted journal scan](https://www-users.york.ac.uk/~sb54/papers/bc94.pdf) | Yes for the source's differentiable one-parameter model with a POVM density (discrete, continuous, or multivariate outcomes). Equation (10) differentiates the expectation. Under local unbiasedness the derivative on the right of Eq. (11) is one. With one repetition, Eq. (32) gives the manuscript normalization. | Kept as the general-outcome citation. The finite-POVM theorem is proved separately in Lean. |

In the proof of Theorem 1(a), specialize the basis to $\{-1,+1\}^N$,
set $h(s)=H_N(s)=\sum_j g_j s_j$, and set
$J(k,s)=L_k(s)=\sqrt\gamma\sum_j A_{jk}s_j$. The definition
`diagonalDephasingStep` multiplies each entry $(s,s')$ by the exponential
with phase $-i\omega\tau(h(s)-h(s'))$ and damping
$-\tau\sum_k(J(k,s)-J(k,s'))^2/2$. On the matrix unit
$|s\rangle\langle s'|$ this is the finite-step display immediately
preceding the Gaussian random-unitary representation. The generator
identity and the entrywise time derivative use the physical commutator and
summed Lindblad dissipators. Zero time gives the initial matrix. The
semigroup and equal-subdivision statements apply to uninterrupted diagonal
evolution, including each interval between controls. For the Gaussian
random-unitary representation, Mathlib's `charFun_stdGaussian` on
`EuclideanSpace ℝ K` applies at the vector with coordinates
$-\sqrt\tau\bigl(J(k,s)-J(k,s')\bigr)$. Its squared norm gives the exact
damping multiplier. The remaining analytic step is to construct the gauged
isometry in $L^2$ and justify its derivative. Interleaved controls then
require product dilation and cross-step bounds.

| Remaining result | Estimated Lean lines | Missing infrastructure and hardest step |
|---|---:|---|
| Lemma 1 | 650–1,000 | Product-index partial trace, differentiable isometries and adaptive products. Prove cross-step orthogonality with arbitrary fixed controls and cancel the parallel diagonal terms. |
| Theorem 1 | 2,320–3,800 | Gaussian random-unitary dilation, finite-dimensional minimax, recovery, and time-sliced observables. Identify the full adaptive bound with the box dual and prove both endpoint limits. |
| Proposition 1 | 250–450 | Invariant-block inverses and two-parameter asymptotics. Derive the optimal block scaling and the spectral surrogate in the same normalization. |
| Theorem 2 | 1,900–3,100 | Pauli tensors, operator-norm duality, and a Lindblad model with recovery. Construct parameter-uniform recovery and verify the exact multi-axis time coefficient for arbitrary controls. |
| Corollary 1 | 160–300 | Ordered limits and the ancilla-free recovery specialization. Prove the sequential limits with the specified even-size covariance family. |
| Proposition 2 | 450–750 | Congruence kernels, projection onto a line, and square-root limits. Compute the normalized projection and box optimum for every $N\ge3$. |

**Estimated remaining effort.** Approximately 5,730–9,400 lines, with the
controlled dilation, recovery, and multi-axis converse accounting for most
of the work.

### Verification

`lake build InfoTheory.PaperProofs.CorrelatedQuantumMetrology` completed
6,653 jobs. `lake env leanchecker` exited zero for
`InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.DiagonalDephasing`
and `InfoTheory.PaperProofs.CorrelatedQuantumMetrology`. The 36-declaration
guard passed. All five new explicit `#print axioms` reports listed exactly
`propext`, `Classical.choice`, and `Quot.sound`. Tectonic reported zero
errors, undefined references or citations, and overfull boxes. The standalone
source scan, 169-file frozen-statement lock, and temporary site build passed.

## Lean campaign, round 7 (2026-12-03)

Codex-r7-j7a (GPT-6).

| Numbered result | Lean declaration or outstanding part | Verdict |
|---|---|---|
| Lemma 1, adaptive Stinespring and parallel bounds | `stinespring_tangent_skew` differentiates the isometry identity for arbitrary Hilbert output. `stinespring_tangent_split` gives the Hermitian connection, perpendicular split, orthogonality, exact Gram identity and positivity. The controlled product, partial trace, and both norm estimates remain. | NONE |
| Theorem 1, variational law and limits | The commuting generator and step, Gaussian expectation `diagonalGaussian_randomUnitary_apply`, gauge-preserved channel `gaugedGaussian_reduced_apply`, and strong derivative `exists_gaugedGaussianIsometry_strongDerivative` verify the evolution and dilation used in part (a). The Gaussian tangent operator moments, minimax bound, recovery and limits remain. | NONE |
| Proposition 1, five physical regimes | `variational_constant_row_sum` and `localized_block_scalar` verify the row-sum and scalar closed forms. The block reduction and spectral comparison remain. | NONE |
| Theorem 2, three-axis distance and recovery | `threePauli_zero_iff_annihilates` and `lambdaBox_zero_iff_in_column_sum` verify the zero-amplitude criterion. The operator distance, recovery and QFI bounds remain. | NONE |
| Corollary 1, asymptotic Heisenberg criterion | `staggered_corollary_matrices` verifies the covariance calculation. The criterion and finite-time achievability use Theorem 2. | NONE |
| Proposition 2, spiky-kernel family | The kernel, projection and box optimum remain. The QFI coefficient uses Theorem 2. | NONE |

### Cited hypotheses audit

The Gaussian representation, gauge shift, differentiation, and isometry
tangent use no explicit literature hypothesis. The characteristic
function, product integration, and dominated convergence theorems are
kernel-proved Mathlib dependencies.

| Premise | Published source | Faithful? | Action |
|---|---|---|---|
| General-outcome one-parameter quantum Cramér–Rao | Braunstein and Caves, *Phys. Rev. Lett.* 72(22), 3439–3443 (1994), Eqs. (5), (6), (11)–(14), (17), (24), (28), and (32), pp. 3440–3442. [Author-hosted journal scan](https://www-users.york.ac.uk/~sb54/papers/bc94.pdf) | Yes for the published model with a differentiable one-parameter family and POVM density, including continuous outcomes. The locally unbiased expectation derivative in Eq. (11) is one, and Eq. (32) with one repetition gives the manuscript's normalization. | Kept in the manuscript. The finite-POVM result is independently proved in Lean. |

### Statement comparison

Set the probe index to $S=\{-1,1\}^N$ and the noise index to the columns
of $A$ in the factorization $\Sigma=AA^\top$. For each probe basis element
$s$, choose $h(s)=\sum_jg_js_j$ and
$J(k,s)=\sqrt\gamma\sum_j A_{jk}s_j$. The density in
`diagonalGaussianDensity_formula` is
$(1/\sqrt{2\pi})^{|K|}\exp(-\sum_k\xi_k^2/2)$ against product Lebesgue
measure, including rank zero. The unitary entry exponent is
$-i(\omega\tau h(s)+\sqrt\tau\sum_k\xi_kJ(k,s))$.
`diagonalGaussian_randomUnitary_apply` integrates the product of the
two unitary entries with the matrix entry, giving damping
$-\tau\sum_k(J(k,s)-J(k,s'))^2/2$ and phase
$-i\omega\tau(h(s)-h(s'))$ for every $\tau\ge0$.

`gaugedGaussianIsometry` maps finite probe vectors isometrically into
vector-valued Lebesgue $L^2$. The representative in
`gaugedGaussianIsometry_apply_ae` shifts by
$\sqrt\tau(\omega-\omega_0)\alpha$ and multiplies by the positive square root
of the shifted density. The reproduced matrix entries follow by
Lebesgue translation in `gaugedGaussian_reduced_apply`. The strong
derivative has the representative from `gaugedGaussianTangentVector`.
At $\omega_0$ its multiplier is $\sqrt\tau\langle\alpha,\xi\rangle/2 -
i\tau(h(s)-\sum_k\alpha_kJ(k,s))$, since the displacement is zero there.
For each input vector, the $L^2$ difference quotient converges by the
mean value theorem and dominated convergence, using an envelope
proportional to $\exp(-\sum_k\xi_k^2/16)$. The single bounded complex-linear
derivative in `exists_gaugedGaussianIsometry_strongDerivative` follows
from uniqueness on each input vector and finite-dimensional continuity. In Lemma 1, setting
$W=\dot V$ gives $\beta=iW^\dagger V$ and
$W_\perp=W-V(i\beta)$ in the general Hilbert-space tangent declarations.

### Remaining effort

| Result | Estimated Lean lines | Missing infrastructure and hardest step |
|---|---:|---|
| Lemma 1 | 560–900 | Product-index partial trace, finite products of strongly differentiable isometries, and QFI monotonicity from an infinite-dimensional purification. The hardest step is contracting different derivative insertions through arbitrary fixed controls and proving the sharp parallel coefficient. |
| Theorem 1 | 1,950–3,300 | Exact first and second Gaussian moments and adjoint identities for the tangent, finite-dimensional minimax, control and recovery. The hardest step is identifying the optimized adaptive bound with the box dual and proving the two endpoint limits. |
| Proposition 1 | 250–450 | Invariant-block inverses and two-parameter asymptotics. The hardest step is the spectral surrogate in the same normalization as the closed forms. |
| Theorem 2 | 1,900–3,100 | Pauli tensors, operator-norm duality, and a Lindblad model with recovery. The hardest step is constructing parameter-uniform recovery and verifying the exact multi-axis time coefficient for arbitrary controls. |
| Corollary 1 | 160–300 | Ordered limits and ancilla-free recovery. The hardest step is the sequential limits for the specified even-size covariance family. |
| Proposition 2 | 450–750 | Congruence kernels, projection onto a line, and square-root limits. The hardest step is computing the normalized projection and box optimum uniformly for $N\ge3$. |

**Estimated remaining effort.** Approximately 5,270–8,800 Lean lines.
The controlled metrology converse, recovery, and multi-axis theorem
are the largest remaining tasks.

### Verification

`lake build InfoTheory.PaperProofs.CorrelatedQuantumMetrology` passed
6,815 jobs. `lake env leanchecker` exited zero for the umbrella
`InfoTheory.PaperProofs.CorrelatedQuantumMetrology` and for each of
`InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.GaussianChannel`,
`InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.GaussianGauge`, and
`InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringTangent`.
The 51-declaration guard passed. All 15 explicit `#print axioms`
reports listed exactly `propext`, `Classical.choice`, and `Quot.sound`.
The single formal-verification remark now describes the scope of the
Gaussian dilation and tangent proofs. The numbered statements are
unchanged. `tectonic -X compile main.tex` reported zero errors, unresolved
references or citations, and overfull boxes. The source and bibliography
audit, temporary site build, and all 169 frozen-statement locks passed.

The bounded-operator follow-up adds
`InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.GaussianTangentOperator`.
`lake build InfoTheory.PaperProofs.CorrelatedQuantumMetrology` passed
6,817 jobs, and `lake env leanchecker` exited zero on the new module
and the umbrella. The 52-declaration guard and the explicit axiom
report for `exists_gaugedGaussianIsometry_strongDerivative` passed.
The refreshed `main.pdf` reproduces the formal-verification remark.
The 169-file lock, Tectonic, bibliography, source, and temporary site
checks passed.

## Lean campaign, round 8 (2026-12-03)

Codex-r8-j7a (GPT-6).

| Numbered result | Lean declaration or outstanding part | Verdict |
|---|---|---|
| Lemma 1, adaptive Stinespring and parallel bounds | `strongIsometry_hasDerivAt_apply`, `isometricProtocolState_hasDerivAt`, and `adaptiveStinespring_purified_information_le` verify the strong product rule, perpendicular and parallel insertion estimates, and the purified adaptive coefficient. The fixed-control tensor identities are in `StinespringTensor`. The finite-output QFI comparison and the sharp independent parallel estimate remain. | NONE |
| Theorem 1, variational law and limits | The previous exact Gaussian dilation now has exact operator moments in `gaugedGaussian_adjoint_moments`. The physical spin norm is `norm_spinDiagonal_eq_sum_abs`. The adaptive and parallel QFI transfer, minimax optimization, recovery, and endpoint limits remain. | NONE |
| Proposition 1, five physical regimes | `variational_constant_row_sum` and `localized_block_scalar` verify the row-sum and scalar reductions. The block reduction and spectral comparison remain. | NONE |
| Theorem 2, three-axis distance and recovery | `threePauli_zero_iff_annihilates` and `lambdaBox_zero_iff_in_column_sum` verify the zero-amplitude criterion. The operator distance, recovery, and QFI bounds remain. | NONE |
| Corollary 1, asymptotic Heisenberg criterion | `staggered_corollary_matrices` verifies the covariance calculation. The criterion and finite-time achievability use Theorem 2. | NONE |
| Proposition 2, spiky-kernel family | The kernel, projection, and box optimum remain. The QFI coefficient uses Theorem 2. | NONE |

### Cited hypotheses audit

The new declarations have no literature hypotheses. Gaussian moments and
finite product integration are derived from kernel-proved Mathlib results.

| Premise | Published source | Faithful? | Action |
|---|---|---|---|
| General-outcome one-parameter quantum Cramér–Rao | Braunstein and Caves, *Phys. Rev. Lett.* 72(22), 3439–3443 (1994), Eqs. (5), (6), (11)–(14), (17), (24), (28), and (32), pp. 3440–3442. [Author-hosted journal scan](https://www-users.york.ac.uk/~sb54/papers/bc94.pdf) | Yes in the published differentiable one-parameter model with POVM density. Equation (11) uses the derivative of the expectation, which is one for local unbiasedness. Equation (32) with one repetition has the manuscript normalization. | Kept for general outcomes. The finite-outcome theorem is proved in Lean. |

### Statement comparison

For `integral_diagonalGaussian_linear` and
`integral_diagonalGaussian_linear_sq`, unfolding the measure and density
gives the same finite product of standard one-dimensional Gaussians used
for the dilation. The weighted linear mean is zero, and the weighted
second moment is exactly $\sum_k\alpha_k^2$. The moment proof includes the
zero-rank case and proves integrability before interchanging sums and
Lebesgue integrals. For the bounded operator $W=\dot V_{\omega_0}$ from
Round 7, `gaugedGaussian_adjoint_moments` evaluates $W^\dagger W$,
$iW^\dagger V$, and $W^\dagger W-(iW^\dagger V)^2$. Their diagonal entries
are respectively
$\frac{\tau}{4}\sum_k\alpha_k^2+\tau^2\tilde h_s^2$,
$-\tau\tilde h_s$, and $\frac{\tau}{4}\sum_k\alpha_k^2$. Here
$\tilde h_s=h(s)-\sum_k\alpha_kJ(k,s)$, as in Theorem 1(a).
The spin norm theorem uses all sign vectors, represented by Boolean
coordinates, and chooses each sign to agree with the corresponding
coefficient.

The product rule for a strongly differentiable isometry path uses its
per-vector derivatives and the norm-preserving property. Each successive
derivative insertion is the previous insertion propagated by an isometry
plus the new local tangent applied to the pre-step unit vector.
The perpendicular recursion has zero cross term at every step. It gives
squared norm at most $M a$ for
$a\ge\|\alpha_{\rm op}-\beta_{\rm op}^2\|$. The parallel recursion has norm
at most $M b$ for $b\ge\|\beta_{\rm op}\|$. Therefore the purified-state
information expression is bounded by $4(\sqrt{M a}+M b)^2$. Tensoring the
local interaction with identity on a carried Hilbert register and
composing with a fixed isometric control preserves the tested
differentiation, orthogonality, and norm inequalities on the algebraic
tensor product. The infinite-environment marginal relation and
identification with finite-output SLD information still need separate
Lean statements. The sharper estimate for independent parallel uses
still requires cancellation of the diagonal $\beta^2$ terms.

### Remaining effort

| Result | Estimated Lean lines | Missing infrastructure and hardest step |
|---|---:|---|
| Lemma 1 | 300–600 | Finite-output marginal of a pure Hilbert vector, compatibility with purifications of intermediate channels, and the independent-use tensor argument. The hardest step is closing the QFI comparison for arbitrary carried environments and preserving the sharp parallel coefficient. |
| Theorem 1 | 1,550–2,750 | Marginal QFI transfer, convex duality and minimax, concrete recovery protocols, and endpoint estimates. The hardest step is connecting the optimized controlled bound and the recovery construction to the same box functional. |
| Proposition 1 | 250–450 | Invariant-block inversion and joint scaling estimates. The hardest step is the normalized spectral comparison across the five regimes. |
| Theorem 2 | 1,900–3,100 | Multi-axis Pauli tensors, operator-norm duality, and controlled recovery. The hardest step is proving a uniform recovery construction and the exact multi-axis coefficient. |
| Corollary 1 | 160–300 | Ordered limits and the ancilla-free recovery specialization. The hardest step is the limit in the stated even-size covariance family. |
| Proposition 2 | 450–750 | Congruence kernels, projection onto a line, and the box optimum. The hardest step is the normalized projection and optimum for every $N\ge3$. |

**Estimated remaining effort.** Approximately 4,610–7,950 Lean lines.
Controlled QFI transfer, recovery, and the multi-axis converse dominate.

### Verification

`lake build InfoTheory.PaperProofs.CorrelatedQuantumMetrology` passed
6,827 jobs. `lake env leanchecker` exited zero on
`InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.GaussianMoments`,
`InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.GaussianOperatorMoments`,
`InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.ControlledTangent`,
`InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringTensor`,
and the `InfoTheory.PaperProofs.CorrelatedQuantumMetrology` umbrella.
Each Lean invocation ran through the shared concurrency gate.
The 76-declaration guard passed. The 24 explicit `#print axioms`
reports found only `propext`, `Classical.choice`, and `Quot.sound`.
The numbered statements were preserved. The single verification remark
and the regenerated PDF identify the operator moments and purified bound.
`tectonic -X compile main.tex` reported zero errors, undefined
references or citations, and overfull boxes. The source and bibliography
audit, temporary site build, and all 169 frozen-statement locks passed.

## Lean campaign, round 9 (2026-12-03)

Codex-r9-j7a (GPT-6).

| Numbered result | Lean declaration or outstanding part | Verdict |
|---|---|---|
| Lemma 1, adaptive Stinespring and parallel bounds | `purificationMarginal_path_information_le` compares SLD information to the exact pure-state information. `stinespringProtocolOutput_information_le` proves the adaptive bound for a finite retained system, arbitrary mixed input, arbitrary Hilbert noise, and fixed finite CPTP controls. `parallelStinespring_marginal_information_le` proves the sharp independent-parallel coefficient for a normalized entangled input and fixed finite-output row isometry. The adaptive probe-only coefficients under explicit retained noiseless ancilla extension, and identification of the parallel physical tensor channel on an arbitrary mixed input, still need an end-to-end theorem. | NONE |
| Theorem 1, variational law and limits | `gaugedGaussian_adjoint_moments` verifies the step moments. `diagonalGauge_infimum_eq` proves exact parity reduction of the full diagonal gauge infimum to real translations. The physical Gaussian circuit specialization, both minimax identities, full recovery, squeezed interrogation, and endpoint limits remain. | NONE |
| Proposition 1, five physical regimes | `variational_constant_row_sum` and `localized_block_scalar` verify the row-sum and scalar reductions. The invariant-block reduction and spectral comparison remain. | NONE |
| Theorem 2, three-axis distance and recovery | `threePauli_zero_iff_annihilates` and `lambdaBox_zero_iff_in_column_sum` verify the zero-amplitude criterion. The operator distance, physical recovery, and QFI bounds remain. | NONE |
| Corollary 1, asymptotic Heisenberg criterion | `staggered_corollary_matrices` verifies the covariance calculation. The stated criterion and achievability use Theorem 2. | NONE |
| Proposition 2, spiky-kernel family | The normalized projection and box optimum remain. The QFI coefficient uses Theorem 2. | NONE |

### Cited hypotheses audit

| Premise | Published source | Faithful? | Action |
|---|---|---|---|
| General-outcome one-parameter quantum Cramér–Rao bound | Braunstein and Caves, *Phys. Rev. Lett.* 72(22), 3439–3443 (1994), Eqs. (5), (6), (11)–(14), (17), (24), (28), and (32), pp. 3440–3442. [Author-hosted journal scan](https://www-users.york.ac.uk/~sb54/papers/bc94.pdf) | Yes for the differentiable one-parameter POVM-density model. Equation (11) imposes the local expectation derivative. Equation (32) at one repetition gives the stated normalization. | Retained for general outcomes. The finite-outcome result is proved in Lean. |
| Round 9 finite-output, tensor, and gauge-parity theorems | No published theorem supplied as a hypothesis. | The hypotheses are the explicit state, isometry, differentiability, norm, and parity assumptions checked below. | Proved in Lean. |

### Statement comparison and manuscript corrections

For the marginal, unfolding the Gram matrix gives
`purificationCross u u i j = ⟪u j, u i⟫`. This is the partial trace of the
purification over its possibly infinite-dimensional Hilbert register.
For a unit-norm path with derivative $w$, the derivative matrix is the
sum of the two cross-Gram matrices. The SLD information is bounded by
$4(\|w\|^2-|\langle u,w\rangle|^2)$, including singular output states.
The adaptive recursion begins at the matrix square-root purification.
The exact matrix action of each lifted Stinespring map and fixed CPTP
control holds for every prior carried purification, including entangled
ones. The information coefficient is $4(\sqrt{M\|\alpha-\beta^2\|}+M\|\beta\|)^2$
for that finite retained-system protocol.

The independent parallel path has $M=m+1$ tensor factors in
`ParallelPower`. On the actual strongly differentiated tensor
isometry, the diagonal contribution is $M\|\dot V^\dagger\dot V\|$.
Cross contractions on distinct factors contribute at most
$M(M-1)\|i\dot V^\dagger V\|^2$. Passing to any fixed finite-output
Gram matrix gives four times this sum. The mixed-input, finite
noiseless-ancilla tensor-channel wrapper is still outstanding.

In the dephasing gauge comparison, $h$ and all $J_k$ are odd under a common
map on the finite spin configurations. For every real shift $h_0$,
complex displacement $\tilde\alpha$, and Hermitian mixing matrix $\eta$,
the maximum gauge Gram value dominates $\|\Re\tilde\alpha\|_2^2$.
Averaging the connection at opposite spins controls its maximum absolute
value by the odd part. The reduced parameter is
$a=-2\Re\tilde\alpha$, and each real $a$ is realized by
$h_0=0$, $\eta=0$, and $\tilde\alpha=-a/2$. Thus the two infima agree.
The identification with the full continuous-time channel-extension
optimization still uses the analytic steps in the remaining-work plan.

Theorem 1(b) now explicitly chooses a maximizing weight $w$ before claiming
the global $e^{-1}\mathcal F^*_{\mathrm{var}}$ lower bound. The individual
protocol can give zero at $w=0$ while the optimum is positive. Both
absolute Ramsey response identities now use $|\Omega|$ since negative
$g^\top w$ is allowed. The arbitrary-memory response also uses
$|\langle J_x\rangle|$. The QFI lower bounds already square these
responses and their constants are unchanged.

### Remaining effort

| Result | Estimated Lean lines | Missing infrastructure and hardest step |
|---|---:|---|
| Lemma 1 | 140–300 | Canonical basis reshuffling of the retained noiseless ancilla, the probe operator norm invariance under identity extension, and the mixed parallel input wrapper. The hardest step is identifying the physical partial trace after tensoring the channel, including the folded finite matrix basis. |
| Theorem 1 | 1,450–2,650 | Identify the Gaussian $L^2$ dilation in finite-output rows and specialize the bounds. Prove both minimax identities, build CPTP recovery and its projected semigroup limit, then prove the raised-cosine variances and squeeze both endpoint ratios. The hardest step is the operational recovery limit, including convergence of the local frequency derivative. |
| Proposition 1 | 250–450 | Prove invariant-block inversion and joint scaling estimates. The hardest step is the normalized spectral comparison across the five regimes. |
| Theorem 2 | 1,900–3,100 | Formalize multi-axis Pauli tensors, prove the operator-distance duality, and construct uniform controlled recovery. The hardest step is the exact multi-axis coefficient from the Pauli trace calculations and physical recovery. |
| Corollary 1 | 160–300 | Transfer Theorem 2 to the ordered limits and the ancilla-free recovery specialization. The hardest step is the limit in the stated even-size covariance family. |
| Proposition 2 | 450–750 | Formalize the congruence kernel, line projection, box optimum, and asymptotics. The hardest step is the normalized projection and optimum for every $N\ge3$. |

**Estimated remaining effort.** Approximately 4,350–7,550 Lean lines.
The next dependencies are the noiseless-ancilla matrix identification
and Gaussian physical-output specialization. Recovery and the multi-axis
converse dominate the overall estimate.

### Verification

`lake build InfoTheory.PaperProofs.CorrelatedQuantumMetrology` completed
6,839 jobs. `lake env leanchecker` exited zero for the umbrella and the
five `CorrelatedQuantumMetrologySupport` modules `StinespringMarginal`,
`StinespringRows`, `StinespringProtocol`, `StinespringParallel`, and
`DephasingGaugeReduction`. Each Lean invocation used the machine-wide
concurrency gate. The 101-declaration guard passed, and explicit
`#print axioms` reports on the same 101 declarations used only
`propext`, `Classical.choice`, and `Quot.sound`.
`tectonic -X compile main.tex` reported no errors, unresolved references
or citations, or overfull boxes. All 17 bibliography entries are cited,
and the source contains no repository terminology. The regenerated PDF,
isolated `python3 build.py`, and all 169 frozen-statement locks passed.

## Lean campaign, continuation (2026-12-03)

Codex-quantum (GPT-6).

| Numbered result | Lean declaration or outstanding part | Verdict |
|---|---|---|
| Lemma 1, adaptive Stinespring and parallel bounds | `stinespringMUseAdaptive_information_le` and `parallelChannelWithAncilla_information_le`. The former uses exactly $M$ interactions and $M-1$ fixed CPTP controls on the joint probe and retained ancilla. The latter applies to the independent tensor channel on an arbitrary mixed entangled input. | MATCH |
| Theorem 1, variational law and limits | The diagonal Gaussian dilation, operator moments, gauge parity infimum, and comparison of the box objectives are verified. The two physical Gaussian gauge-wise bounds, variational duality, recovery, squeezed interrogation, and endpoint limits remain. | NONE |
| Proposition 1, five physical regimes | The row-sum and scalar reductions are verified. The invariant-block reduction and normalized spectral comparison remain. | NONE |
| Theorem 2, three-axis distance and recovery | The zero-amplitude criterion is verified. The operator-norm distance, uniform physical recovery, and QFI bounds remain. | NONE |
| Corollary 1, asymptotic Heisenberg criterion | The staggered covariance calculation is verified. The criterion and achievability depend on Theorem 2. | NONE |
| Proposition 2, spiky-kernel family | The kernel, normalized projection and box optimum remain. The QFI coefficient depends on Theorem 2. | NONE |

### Statement comparison

Both Lemma 1 theorems use entrywise two-sided real derivatives of the output
density matrix and give a bound for every SLD with the manuscript's trace
normalization. In the adaptive theorem the ancilla index selects a probe
matrix block. `stinespringAncilla_marginalMap` gives the action of the
same probe channel on every block, including off-diagonal ancilla blocks.
The Gram and connection operators are conjugates of pointwise block
operators, so their norms are bounded by the original probe norms.
The initial state is any density matrix on the product dimension, and
only the $M-1$ stated controls follow an interaction. Thus the bound
is $4(\sqrt{M\|\alpha-\beta^2\|}+M\|\beta\|)^2$.

In the parallel theorem the physical matrix coefficients multiply over
the independent sites, proved by `parallelPhysical_marginalMap_withAncilla`
through the actual tensor isometry and its retained rows. The number
of probe factors is $M=m+1$ and `parallelProbeDimension_eq_pow` gives
dimension $d^M$. The output is that product channel applied to each
ancilla block of an arbitrary mixed input. The derivative norm yields
$4M\|\alpha\|+4M(M-1)\|\beta\|^2$. The coordinate row representation
comes from the isometric equivalence with the usual Hilbert-space
Stinespring tensor. It allows an arbitrary complete Hilbert noise register.

The recovery proof's convergence assertion now specifies compact frequency
intervals. Its first-order expansion and remainder estimate are local in
frequency. The stated operational frequency-by-frequency bound is unchanged.

### Cited hypotheses audit

| Premise | Published source | Faithful? | Action |
|---|---|---|---|
| General-outcome one-parameter quantum Cramér–Rao | Braunstein and Caves, *Phys. Rev. Lett.* 72(22), 3439–3443 (1994), Eqs. (5), (6), (11)–(14), (17), (24), (28), and (32), pp. 3440–3442. [Author-hosted journal scan](https://www-users.york.ac.uk/~sb54/papers/bc94.pdf) | Yes in the differentiable POVM-density model. Equations (11) and (32) give the local expectation derivative and one-repetition normalization. | Retained for general outcomes. The finite-measurement case is proved. |
| Adaptive and parallel physical Stinespring bounds | No literature premise. | The assumptions are the displayed strong derivative, finite retained registers, and fixed CPTP controls. | Proved. |

### Remaining effort

| Result | Estimated Lean lines | Missing infrastructure and hardest step |
|---|---:|---|
| Theorem 1 | 1,450–2,650 | Specialize the physical Lemma 1 bounds to Gaussian dephasing, evaluate the two duals, and prove the differentiated projected semigroup limit for a constructed recovery. The derivative limit and spin-squeezing construction dominate. |
| Proposition 1 | 250–450 | Invariant-block inversion and joint scaling estimates. The normalized spectral comparison across the five regimes remains the hardest step. |
| Theorem 2 | 1,900–3,100 | Multi-axis Pauli tensors, operator-distance duality, and uniform physical recovery. The exact coefficient depends on the operator-norm dual and recovery construction. |
| Corollary 1 | 160–300 | Ordered limits and the ancilla-free specialization of Theorem 2. |
| Proposition 2 | 450–750 | Congruence kernel, line projection, box optimum, and their asymptotics in every dimension $N\ge3$. |

**Estimated remaining effort.** Approximately 4,210–7,250 Lean lines, with
the Gaussian specialization and the finite-dimensional duals next.

### Verification

`lake build InfoTheory.PaperProofs.CorrelatedQuantumMetrology` passed
6,843 jobs. `lake env leanchecker` exited zero on the umbrella and on
`CorrelatedQuantumMetrologySupport.StinespringProtocol`,
`.StinespringAncilla`, and `.StinespringPhysicalParallel`. All 109 explicit
`#print axioms` reports and the 109-declaration guard were standard-only.
The Lean invocations ran through the shared machine-wide gate.
`tectonic -X compile main.tex` had no errors, unresolved references
or citations, or overfull boxes. The source, bibliography, isolated
site build and all 169 frozen-statement locks passed.

### Physical Gaussian bounds and Ramsey rounding

The continuation establishes `gaugedGaussianRows_marginalMap` and
`gaugedGaussianRows_channelWithAncilla`, identifying the actual Gaussian
matrix channel on every retained block. `gaugedGaussianProtocol_eq_diagonalControlledOutput`
then identifies every controlled step. The frequency derivatives have
the original Gaussian operator moments because the coordinate
`Lp` row map is an isometry. `norm_shiftedSpinGaussianSignal` uses all
spin configurations in any chosen order and gives the exact norm
of the shifted Hamiltonian.

| Numbered result | Current Lean coverage | Verdict |
|---|---|---|
| Lemma 1 | `stinespringMUseAdaptive_information_le`, `parallelChannelWithAncilla_information_le`. | MATCH |
| Theorem 1 | `spinGaussianAdaptive_information_le` and `spinGaussianSingleInterrogation_information_le` prove the gauge-wise physical converses. `ramseyBlockCount_information_lower_bound` proves the exact ceiling choice in the Ramsey calculation. The full dual optimization, code and recovery, spin-squeezing lower bound, and endpoint limits remain. | NONE |
| Proposition 1 | Row-sum and scalar reductions verified. Invariant-block reduction and spectral comparison remain. | NONE |
| Theorem 2 | Zero-amplitude criterion verified. Operator distance, physical recovery and QFI bounds remain. | NONE |
| Corollary 1 | Staggered covariance verified. The criterion and achievability use Theorem 2. | NONE |
| Proposition 2 | Congruence kernel, line projection, box optimum and QFI coefficient remain. | NONE |

The adaptive bound controls the SLD information of each finite retained
output at total time $t=M\tau$, for arbitrary parameter-independent CPTP
controls and arbitrary mixed input, by
$(\sqrt{t\sum_k\alpha_k^2}+2t\sum_i|g_i-\sqrt\gamma(A\alpha)_i|)^2$.
The single-interrogation bound is
$t\sum_k\alpha_k^2+4t^2(\sum_i|g_i-\sqrt\gamma(A\alpha)_i|)^2$.
The Ramsey theorem takes $x=4\Gamma t\ge0$ and the exact
$m=\max(1,\lceil x\rceil)$, and proves
$4\Omega^2t^2 e^{-x/m}/m\ge e^{-1}4\Omega^2t^2/(1+x)$.
No additional published assumption enters these declarations. The
general-outcome Braunstein–Caves citation remains as audited above.

**Updated remaining effort.** Theorem 1 is approximately 1,200–2,250
Lean lines. The total is approximately 3,960–6,850. The next dependencies
are the two attained box-dual identities and the physical tagged CPTP
recovery. The frequency derivative through repeated recovery and the
raised-cosine memory-state calculation remain the hardest steps of
Theorem 1.

`lake build InfoTheory.PaperProofs.CorrelatedQuantumMetrology` completed
6,849 jobs. `lake env leanchecker` exited zero for the umbrella and for
`CorrelatedQuantumMetrologySupport.GaussianProtocol`,
`.SpinGaussianBounds`, and `.RamseyBlocks`, each through the shared
gate. All 119 explicit axiom reports and the guard were standard-only.
Tectonic recorded zero errors, undefined references or citations, and
overfull boxes. The 17-entry bibliography, source, isolated site build,
and all 169 frozen-statement locks passed.

### Attained box duals and differentiated physical recovery

| Numbered result | Current Lean coverage | Verdict |
|---|---|---|
| Lemma 1 | `stinespringMUseAdaptive_information_le`, `parallelChannelWithAncilla_information_le`. | MATCH |
| Theorem 1 | Part (a) is matched by `adaptive_spinDual_isLeast`, `variational_spinDual_isLeast`, `variational_sandwich`, `spinGaussianAdaptive_information_le_box`, `spinGaussianSingleInterrogation_information_le_box`, and `spinGaussian_fullGauge_infimum_eq_box`. Part (b) has the exact single-tag product weights, CPTP reflection, logical diagonals and coherence, and differentiated recovery limit. The operational Ramsey bound and all of part (c) remain. | NONE |
| Proposition 1 | Row-sum and scalar reductions verified. Invariant-block reduction and spectral comparison remain. | NONE |
| Theorem 2 | Zero-amplitude criterion verified. Operator distance, multi-axis recovery and QFI bounds remain. | NONE |
| Corollary 1 | Staggered covariance verified. The criterion and achievability use Theorem 2. | NONE |
| Proposition 2 | Congruence kernel, line projection, box optimum and QFI coefficient remain. | NONE |

`constraintDual_attained_support` proves the needed finite-dimensional
minimization by norm-preserving Hahn–Banach extension from the
constraint kernel. The max product and ℓ² product yield respectively
the sum and the root-sum-square of the two dual norms. The primal graph
uses the exact coefficient $2\sqrt{\gamma t}A^\top w$. Normalizing
its squared support gives the same two box functionals, with
$\Sigma_N=AA^\top$, including the zero-weight branch and the precise
rescaling by $\sqrt{1+4\gamma t\,w^\top\Sigma_Nw}$. The upper bounds
hold for each allowed finite protocol, hence for its optimum. The exact
full gauge infimum uses all scalar shifts, complex displacements and
Hermitian mixing matrices. No Sion premise enters the proofs.

The recovery `reflectionRecoveryControl` uses one retained tag bit.
After the conditional mirror it applies the reflection about the
unmirrored probe vector on the second branch, then discards and
re-encodes the probe. This fixes the code vector and changes the sign
of the orthogonal error directions, implementing the same residual-sign
cancellation as the Kraus construction in the paper.
`reflectionRecoveryControl_iterate_encoded` identifies each finite
physical recovery cycle. `reflectionLogicalStep_diag` preserves both
logical populations. `reflectionLogicalStep_iterate_offdiag` gives the
power of the exact finite coherence multiplier. Its first-order
coefficient is $-2i\omega\Omega-2\Gamma$ because the jump second moments
cancel, leaving the sum of the squares of the jump means.
`recoveredCoherence_derivative_power_limit` matches the
frequency derivative of the same logical coherence limit at each fixed
operating point. The uniform rate in the text remains to be formalized.
The product code checks give the exact projected signal and jumps even
at deterministic boundary coordinates. No new published hypotheses
enter these results.

**Updated remaining effort.** Theorem 1 is approximately 800–1,500 Lean
lines. The total is approximately 3,560–6,100. The next dependency is
decoding the physical output to transfer the limiting Ramsey information
as an operational lower bound, then the finite-memory raised-cosine
bound and the two endpoint ratios.

**Verification.** `lake build InfoTheory.PaperProofs.CorrelatedQuantumMetrology`
completed 6,865 jobs. Gated `lake env leanchecker` exited zero for the
umbrella and the seven support modules `VariationalMinimax`,
`SpinVariationalDual`, `RecoveryCoherence`, `RecoveryKraus`,
`RecoveryLogical`, `SpinProductCode`, and `SLDLimit`. All 153 explicit
axiom reports and the umbrella guard were standard-only. Tectonic, the
isolated site build, and all 169 frozen-statement locks passed.

### Operational single-block Ramsey bound and the short-time ratio

| Numbered result | Current Lean coverage | Verdict |
|---|---|---|
| Lemma 1 | `stinespringMUseAdaptive_information_le`, `parallelChannelWithAncilla_information_le`. | MATCH |
| Theorem 1 | Part (a) is matched, including `spinGaussianAdaptiveInformation_le` on the operational supremum. Part (b) has the physical single-tag recovery and `spinGaussianAdaptiveInformation_ramsey`, the exact one-block lower bound. Part (c) has `spinGaussianAdaptiveInformation_short_time` and the three `raisedCosine` coefficient identities. The independent-block protocol, the operational squeezed-memory bound, and the long-time ratio remain. | NONE |
| Proposition 1 | Row-sum and scalar reductions verified. Invariant-block reduction and spectral comparison remain. | NONE |
| Theorem 2 | Zero-amplitude criterion verified. Operator distance, multi-axis recovery and QFI bounds remain. | NONE |
| Corollary 1 | Staggered covariance verified. The criterion and achievability use Theorem 2. | NONE |
| Proposition 2 | Congruence kernel, line projection, box optimum and QFI coefficient remain. | NONE |

`reflectionPhysicalRamseyPath_eq_controlledOutput` realizes every
finite member of the subdivided Ramsey family with the same physical
channel used in the converse, a fixed tagged initial state, and exactly
one reflection control between consecutive interrogations. The
operational value set constrains the final control to identity and
ranges over every finite ancilla size and density matrix. The decoder
is a fixed CPTP map. It sends the retained density path and its tangent
to the corresponding qubit path and tangent, so QFI data processing
and the entrywise lower semicontinuity lemma lift the exact limiting
qubit coefficient to the retained physical optimum.

The spin specialization realizes every box weight, with signal
$g^\top w$, dephasing $\gamma w^\top AA^\top w$, and coefficient
$4t^2(g^\top w)^2e^{-4\gamma t w^\top AA^\top w}$. Taking the
coordinatewise sign of $g$ squeezes the adaptive/variational ratio
between $e^{-4\Gamma t}$ and $1+4\Gamma t$ for $t>0$, giving the
one-sided short-time limit. `raisedCosine_sum_sq`,
`raisedCosine_neighbor_sum`, and `raisedCosineVariance_lt` establish
the exact coefficient normalization, exact overlap, and strict
variance bound in the memory argument. Their grid index is $j=m+L$,
with the additional zero coefficient at $j=0$. No new cited
hypotheses enter these proofs.

**Updated remaining effort.** Theorem 1 needs approximately 850–1,650
Lean lines. The total is approximately 3,600–6,250. The immediate
step is a spectator-preserving Kraus extension and active-slot
selection on a finite register, then the exact reset-and-store
iteration and additive Ramsey limit for an arbitrary number of
blocks. The largest remaining dependency is the raised-cosine Dicke
state in a physical memory tensor product, with explicit collective
spin transitions, first and second tangent moments, and its
operational transfer. The final long-time argument uses the Gram
nullspace and range cases of the attained dual.

**Verification.** `lake build InfoTheory.PaperProofs.CorrelatedQuantumMetrology`
completed 6,873 jobs. Gated `lake env leanchecker` exited zero for the
umbrella and for support modules `RecoveryCoherence`, `RecoveryLogical`,
`SLDChannel`, `RaisedCosine`, `RecoveryDecode`, `RecoveryRamsey`, and
`RecoveryState`. The 180 explicit axiom reports and the umbrella guard
were standard-only. Tectonic reported no errors, undefined references or
citations, or overfull lines. The 17-entry bibliography, isolated site
build, and all 169 frozen-statement locks passed.

### Spectator controls and product output information

| Numbered result | Current Lean coverage | Verdict |
|---|---|---|
| Lemma 1 | `stinespringMUseAdaptive_information_le`, `parallelChannelWithAncilla_information_le`. | MATCH |
| Theorem 1 | Part (a), the single-block operational lower bound in part (b), the short-time ratio, and the finite raised-cosine coefficient identities in part (c) are verified. `controlWithSpectators_apply_blocks`, `physicalControlWithSpectators_apply_product`, `diagonalDephasingWithAncilla_apply_product`, and `repeatedPhysicalInformation` now verify the spectator operations and exact independent-product information used by the multiple-block argument. The operational schedule, squeezed-memory lower bound, and long-time ratio remain. | NONE |
| Proposition 1 | Row-sum and scalar reductions verified. Invariant-block reduction and spectral comparison remain. | NONE |
| Theorem 2 | Zero-amplitude criterion verified. Operator distance, multi-axis recovery and QFI bounds remain. | NONE |
| Corollary 1 | Staggered covariance verified. The criterion and achievability use Theorem 2. | NONE |
| Proposition 2 | Congruence kernel, line projection, box optimum and QFI coefficient remain. | NONE |

The spectator extension is a fixed CPTP map whose Kraus operators are
exactly identity on spectator memory tensor the selected control. The
block formula also holds when the spectator is entangled with the
selected subsystem. The dephasing and control product formulas use the
same ancilla-first numbering as the physical channel. Exact Kraus
composition and basis permutation give fixed operations for an
inter-interrogation interval. The product-rule derivative and the
sum of local SLDs give exactly $m$ times the one-copy information for
any $m$ independent copies, including singular states and the empty
register convention used by the induction. No literature premise
was added.

**Updated remaining effort.** Theorem 1 needs approximately 700–1,450
Lean lines, and the paper as a whole approximately 3,450–6,050. First
construct the single finite schedule that successively exchanges the
active probe and tag with each prepared slot, preserving equal slice
length and the absence of a final control. The independent output
induction and the checked product information then give the Ramsey
coefficient for every positive block count. Combine it with the
verified scalar rounding bound. The harder dependency is the
entangled-memory schedule and the physical Dicke-state moment
calculation, followed by the long-time range and nullspace limits.

**Verification.** `lake build InfoTheory.PaperProofs.CorrelatedQuantumMetrology`
completed 6,875 jobs. Gated `lake env leanchecker` passed individually
for `CorrelatedQuantumMetrologySupport.RecoveryMemory` and the umbrella.
All 191 explicit axiom probes and the guard were standard-only. The
isolated site build and all 169 frozen-statement locks passed.

### Operational repetition and the universal Ramsey bound

| Numbered result | Current Lean coverage | Verdict |
|---|---|---|
| Lemma 1 | `stinespringMUseAdaptive_information_le`, `parallelChannelWithAncilla_information_le`. | MATCH |
| Theorem 1 | Part (a) is verified, including both attained box duals and the exact full gauge value. Part (b) has the single-tag code and recovery, `spinVariational_exists_maximizer`, `spinGaussianAdaptiveInformation_ramseyBlocks`, `spinGaussianAdaptiveInformation_ge_variational`, and `spinGaussianAdaptiveInformation_unscaled_bounds`. Part (c) has the attained integer-block branch, the short-time ratio, and the finite raised-cosine coefficient identities. The squeezed-memory information lower bound and the long-time limit remain. | NONE |
| Proposition 1 | Row-sum and scalar reductions verified. Invariant-block reduction and spectral comparison remain. | NONE |
| Theorem 2 | Zero-amplitude criterion verified. Operator distance, multi-axis recovery and QFI bounds remain. | NONE |
| Corollary 1 | Staggered covariance verified. The criterion and achievability use Theorem 2. | NONE |
| Proposition 2 | Congruence kernel, line projection, box optimum and QFI coefficient remain. | NONE |

`exists_serial_dephasing_schedule` takes any two finite schedules with
the same step duration and constructs one finite control sequence and
initial density matrix. A fixed permutation transfers the first
output to spectator memory as the second block enters the active
probe register. The final control in the combined schedule is
identity. The output is the tensor product of the two independent
outputs up to this fixed basis numbering. Product differentiation and
SLD additivity give `dephasingAdaptiveInformationValues_mul_mem` for
every positive block count. The code during each block uses the one
noiseless tag qubit. The formal repetition retains the completed
outputs in finite quantum memory, which is allowed in the operational
supremum in the manuscript.

The resulting lower bound has exactly the phase exponent
$-4\gamma t w^\top AA^\top w/b$ and prefactor
$4t^2(g^\top w)^2/b$ for every positive integer $b$. Compactness
supplies a maximizing box weight. The integer block objective attains
its maximum since its tail is bounded by $1/b$ and the one-block
value is positive. The ceiling choice gives the $e^{-1}$ bound, and
the two denominators give the stated unscaled upper constant $8$.
No literature premise was added. No numbered statements changed.

**Updated remaining effort.** Theorem 1 needs approximately 650–1,350
Lean lines. The total is approximately 3,400–5,950. The next dependency
is applying the reflection recovery to each entangled memory slot
and taking the state and frequency-derivative limits of the exact
finite tensor dephasing. The hardest remaining step is constructing
the normalized raised-cosine Dicke state in the physical memory basis
and evaluating its collective spin moments. The long-time proof then
uses the two Gram range and nullspace cases of the attained dual.

**Verification.** `lake build InfoTheory.PaperProofs.CorrelatedQuantumMetrology`
completed 6,877 jobs. Gated `lake env leanchecker` exited zero for the
umbrella and `RamseyBlocks`, `RecoveryMemory`, `RecoveryState`, and
`RecoverySchedule`. All 203 explicit axiom reports and the guard
were standard-only. Tectonic reported no errors, undefined references
or citations, or overfull lines. The citation crosscheck, isolated
site build, and all 169 frozen-statement locks passed.

### Finite memory spin moments and Dicke shells

| Numbered result | Current Lean coverage | Verdict |
|---|---|---|
| Lemma 1 | `stinespringMUseAdaptive_information_le`, `parallelChannelWithAncilla_information_le`. | MATCH |
| Theorem 1 | Parts (a) and (b), the attained integer-block branch and the short-time ratio are verified. Part (c) now has the exact finite logical-memory moments, the centered-observable QFI reduction, the dephasing variance increment limit, the raised-cosine coefficient identities, and Dicke shell normalization. The operational entangled-memory implementation, raised-cosine Dicke expectation, squeezed-memory lower branch and long-time ratio remain. | NONE |
| Proposition 1 | Row-sum and scalar reductions verified. Invariant-block reduction and spectral comparison remain. | NONE |
| Theorem 2 | Zero-amplitude criterion verified. Operator distance, multi-axis recovery and QFI bounds remain. | NONE |
| Corollary 1 | Staggered covariance verified. The criterion and achievability use Theorem 2. | NONE |
| Proposition 2 | Congruence kernel, line projection, box optimum and QFI coefficient remain. | NONE |

`logicalMemoryDecay_trace_Jy` and `logicalMemoryDecay_trace_Jy_sq`
prove the collective Y mean and second moment directly from the
one- and two-coordinate spin transitions. The exact site-square
correction is $(1-\eta^2)K/4$ for trace-one states. The rotating-frame
frequency derivative gives $2\tau\Omega\eta\langle J_x\rangle$.
Applying the proved error-propagation inequality to that derivative
and the exact second moment yields the finite logical-memory lower
bound of the squeezed-state argument whenever the variance is
positive. This is a statement about the exact logical channel.
The memory-slot physical transfer remains to be connected to the
operational supremum. The separate scalar limit is
$K(e^{x/K}-1)\to x$ for every real $x$.

The Y-basis tensor rotation is unitary. The number of basis labels
with $k$ positive Y modes is exactly $\binom{K}{k}$, and the uniformly
normalized shells form an orthonormal family. No literature premise
was added.

**Updated remaining effort.** Theorem 1 needs approximately 500–1,050
Lean lines. The total is approximately 3,250–5,650. The next lemma
applies the tagged encoder, diagonal dephasing, and decoder to each
spectator block of an entangled memory. Iterating over selected slots
then gives exactly the logical frequency path and tangent constructed
here. The central Dicke transition amplitude uses the number of
edges between adjacent shells. Combining that transition with the
finite spin and raised-cosine formulas gives the squeezed lower
branch. The long-time ratio uses the two Gram range and nullspace
cases of the attained dual.

**Verification.** `lake build InfoTheory.PaperProofs.CorrelatedQuantumMetrology`
completed 6,881 jobs. Gated `lake env leanchecker` exited zero for the
umbrella and `RecoveryState`, `SqueezedSpinMoments`, and `SqueezedDicke`.
The guard and all 220 explicit axiom reports were standard-only.
Tectonic reported no errors, undefined references or citations, or
overfull lines. The citation crosscheck, isolated site build, and
all 169 frozen-statement locks passed.

### Entangled memory schedules and the normalized ladder limit

| Numbered result | Current Lean coverage | Verdict |
|---|---|
| Lemma 1 | `stinespringMUseAdaptive_information_le`, `parallelChannelWithAncilla_information_le`. | MATCH |
| Theorem 1 | Parts (a), (b), the attained integer-block branch, and the short-time ratio are verified. Part (c) now has the exact independent logical-memory moments and finite QFI reduction, the physical entangled-memory schedule and selected-slot attenuation, the Y-basis operator identities, and the normalized raised-cosine ladder limit. The final product state and tangent transfer, the raised-cosine Dicke expectation, the operational squeezed lower branch and the long-time ratio remain. | NONE |
| Proposition 1 | Row-sum and scalar reductions verified. Invariant-block reduction and spectral comparison remain. | NONE |
| Theorem 2 | Zero-amplitude criterion verified. Operator distance, multi-axis recovery and QFI bounds remain. | NONE |
| Corollary 1 | Staggered covariance verified. The criterion and achievability use Theorem 2. | NONE |
| Proposition 2 | Congruence kernel, line projection, box optimum and QFI coefficient remain. | NONE |

`reflectionEntangledMemoryStep_apply` treats every off-diagonal
spectator block independently and gives exactly the one-qubit coherence
multiplier, its conjugate, or the unchanged diagonal entry.
`reflectionMemorySchedule_decoded` constructs a finite schedule of
fixed CPTP controls for any nonempty slot list and any positive number
of equal-duration slices per slot. The joined controls decode and
change the active tag basis at slot boundaries while retaining the
entangled spectator memory. `reflectionMemorySchedule_final` proves
that the last control is identity. A fixed final decoder recovers the
fold of the logical slot maps, so it can serve as a QFI readout.

The finite Y-basis rotation intertwines the local X flip and
diagonalizes the local Y observable. The collective Y eigenvalue is
half the signed site count. The normalized neighboring scalar
transition converges to one at every fixed displacement. With the
theorem's exact trigonometric amplitudes, the weighted transition
converges to $\cos(\pi/(2L))$ at every positive width $L$. No literature
premise was added.

**Updated remaining effort.** Theorem 1 needs approximately 420–950
Lean lines. The total is approximately 3,170–5,550. The next step
identifies the exact coefficient product for the bit-string basis
and takes its finite product state and derivative limits, then
transfers the measured spin response to the operational supremum.
The raised-cosine Dicke expectation uses the cardinality of upward
edges between adjacent shells. The long-time comparison splits the
attained dual into its Gram range and nullspace cases.

**Verification.** `lake build InfoTheory.PaperProofs.CorrelatedQuantumMetrology`
completed 6,889 jobs. Gated `lake env leanchecker` exited zero for the
umbrella and `RecoverySchedule`, `RecoveryEntangledMemory`,
`RecoveryEntangledSchedule`, `SqueezedDicke`, `SqueezedDickeOperators`,
and `RaisedCosineLimit`. The guard and all 236 explicit axiom reports
were standard-only. The isolated site build and all 169
frozen-statement locks passed.

### Exact protected-memory product and operational variational transfer

| Numbered result | Current Lean coverage | Verdict |
|---|---|---|
| Lemma 1 | `stinespringMUseAdaptive_information_le`, `parallelChannelWithAncilla_information_le`. | MATCH |
| Theorem 1 | Parts (a) and (b), the attained integer-block branch, and the short-time ratio are verified. Part (c) has the exact physical bit-string product, its differentiated logical limit, the operational bound for every Hermitian variational trial on that limit, and the exact binomial Dicke ladder coefficient. The optimized raised-cosine trial and long-time ratio remain. | NONE |
| Proposition 1 | Row-sum and scalar reductions verified. Invariant-block reduction and spectral comparison remain. | NONE |
| Theorem 2 | Zero-amplitude criterion verified. Operator distance, multi-axis recovery and QFI bounds remain. | NONE |
| Corollary 1 | Staggered covariance verified. The criterion and achievability use Theorem 2. | NONE |
| Proposition 2 | Congruence kernel, line projection, box optimum and QFI coefficient remain. | NONE |

`reflectionMemorySchedule_apply_logical` identifies the physical
finite output in the original bit-string basis. The selected logical
bit occupies the active tag and the remaining finite dimensions are
retained as noiseless spectators. Repeating each slot contributes its
correct conjugate coherence power to every bit-string matrix entry.
The entrywise product and its derivative converge to the same
frequency-rotating logical dephasing matrix from the finite spin
moments. The exact exponent and attenuation are identified for every
frequency, including the stated coefficient $-2\Gamma\tau$ per
changed bit.

`squeezedMemoryObjective_le_adaptiveSup` takes any normalized
positive semidefinite memory input and any fixed Hermitian observable.
It proves that its limiting variational objective is bounded by the
operational supremum at the same frequency and total physical time.
The argument pulls the decoder through the finite tangent, applies
SLD data processing to the retained physical output, and passes the
fixed observable through the entrywise state and derivative limits.
This transfer requires no rank condition on the limiting state.

The exact collective X ladder coefficient between shells $k$ and
$k+1$ is $\sqrt{(K-k)(k+1)}/2$ in both directions, and nonadjacent
shell entries vanish. The coefficient uses the adjacent binomial
shell sizes and the number of eligible one-site flips. No literature
premise was added.

**Updated remaining effort.** Theorem 1 needs approximately 330–760
Lean lines, and the paper as a whole approximately 3,080–5,360. The
remaining squeezed-branch calculation evaluates the X tridiagonal
matrix in the prepared cosine envelope, evaluates the Y second
moment in the same state, and optimizes the Hermitian trial. The
long-time ratio then uses Gram range and nullspace gauge choices.

**Verification.** `lake build InfoTheory.PaperProofs.CorrelatedQuantumMetrology`
completed 6,897 jobs. Gated `lake env leanchecker` exited zero for the
umbrella and `SLD`, `SLDLimit`, `RecoverySchedule`,
`SqueezedPhysicalMemory`, `SqueezedMemoryLimit`,
`SqueezedOperationalMemory`, and `SqueezedDickeLadder`. All 254
explicit axiom reports and the guard were standard-only. The
isolated site build and all 169 frozen-statement locks passed.

### Complete correlated-dephasing theorem

| Numbered result | Lean statement or verified component | Verdict |
|---|---|---|
| Lemma 1 | `stinespringMUseAdaptive_information_le`, `parallelChannelWithAncilla_information_le` | MATCH |
| Theorem 1(a–c) | (a) `variational_spinDual_isLeast`, `adaptive_spinDual_isLeast`, `variational_sandwich`, `spinGaussianParallelInformation_le`, `spinGaussianAdaptiveInformation_le`, `spinGaussian_fullGauge_infimum_eq_box`. (b) `reflectionRecoveryControl_iterate_encoded`, `reflectionEntangledMemoryStep_iterate_apply`, `finiteMemorySlotFactor_tendsto`, `spinProductProbe_projectedSignal`, `spinProductProbe_projectedJump`, `spinVariational_exists_maximizer`, `spinGaussianAdaptiveInformation_ramseyBlocks`, `spinGaussianAdaptiveInformation_ge_variational`, `spinGaussianAdaptiveInformation_unscaled_bounds`. (c) `raisedCosineMemoryState_X_normalized`, `raisedCosineMemoryState_Jy_variance_eq`, `raisedCosineVariance_lt`, `ramseyBlocks_exists_maximizer`, `spinGaussianAdaptiveInformation_squeezed_and_ramsey`, `spinGaussianAdaptiveInformation_short_time`, `spinGaussianAdaptiveInformation_long_time`. | MATCH |
| Proposition 1 | `variational_constant_row_sum` and `localized_block_scalar`; invariant-block reduction and spectral comparison remain. | NONE |
| Theorem 2 | `lambdaBox_zero_iff_in_column_sum` verifies the zero-amplitude criterion. Operator distance, multi-axis recovery, and operational QFI remain. | NONE |
| Corollary 1 | `staggered_corollary_matrices`; the criterion and achievability still need Theorem 2. | NONE |
| Proposition 2 | The congruence kernel, limiting line projection, box optimum, and operational coefficient remain. | NONE |

The operational information value quantifies over every positive equal
subdivision, finite retained noiseless ancilla dimension, normalized
positive input, and fixed CPTP intermediate controls. The last control
is the identity. The parallel definition uses one physical interrogation
with the same unrestricted inputs. Each admissible value uses the SLD at
the frequency in the theorem. An arbitrary finite set of noise columns
represents the factor $A$, and the box and noise functions have
denominator $1+4\gamma t\,w^\top AA^\top w$. The unscaled variant is
separate. The recovered one-qubit step uses a tag qubit, preserves both
diagonals, and converges on both conjugate off-diagonals with their
frequency derivatives. Thus the recovery comparison holds on arbitrary
initial logical matrices.

The squeezed branch uses normalized states on $K=2J$ memory qubits.
The $Y$-axis rotation and binomial Dicke normalization place the state
in the symmetric physical subspace. The exact neighboring $X$ entries
give the $\cos(\pi/(2L))$ limit. Its $Y$ second moment is the stated
cosine-weighted sum, reindexed by $j=m+L$ with the vanishing endpoint
included. Retaining only the second moment in the variational trial gives
the exact same lower bound. The denominator increment
$K(\exp(x/K)-1)\to x$ and the same-time finite schedules give the
squeezed branch for every integer $L\ge 2$. The Ramsey branch is attained
over positive integers. For the long-time limit, the nullspace argument
gives a positive quadratic leading coefficient when the signal is outside
the Gram range. In the Gram range an attained box direction reaches the
linear coefficient, and the cosine fraction tends to one by first taking
the time to infinity at fixed width, then increasing the width.

**Manuscript corrections.** Proposition 1, items 2 and 3 now use
asymptotic equivalence because both quantities grow linearly in time.
In item 5, the proof now applies global sign symmetry to make the
collective-block sum nonnegative before setting the first two weights
to one. With a negative sum that substitution need not maximize the
numerator. The proposition retains the same formulas and optimizers.

#### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| None in this package | No literature statement enters either theorem as a premise. | The two dual formulas, recovery, finite moment identities, and ratio limits are proved in Lean. | No cited or numeric row added. |

**Remaining effort.** Approximately 2,750–4,600 Lean lines. Proposition 1
needs 350–650 lines for reduction to the two invariant blocks and the
spectral comparison. Theorem 2 needs 1,600–2,700 lines for the finite Pauli
projection and optimal distance, product purification and syndrome
recovery, and the general differentiated controlled semigroup. Its
hardest dependency is the operational converse with the correct
infinitesimal Kraus gauge and uniform remainder. Corollary 1 needs 180–350
lines after Theorem 2 for the liminf equivalence and the staggered
optimum. Proposition 2 needs 620–900 lines for the congruence kernel,
asymptotic overlap/projection, clipped box optimum, and substitution of
Theorem 2.

**Verification.** `lake build InfoTheory.PaperProofs.CorrelatedQuantumMetrology`
completed 6,909 jobs. Individual gated `lake env leanchecker` calls exited
zero for the umbrella and `SqueezedAchievability`,
`SqueezedOperationalSpin`, `SqueezedRaisedCosineState`,
`SqueezedRaisedCosineX`, `DephasingLongTimeGeometry`, and
`DephasingLongTimeRatio` (under the
`InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport` prefix).
All 278 explicit `#print axioms` reports and the umbrella guard passed.
Tectonic reported no errors, undefined references or citations, or
overfull boxes. The isolated site build and all 169 frozen-statement
locks passed.

### Exact multi-axis Lindblad-span distance

| Numbered result | Lean statement or verified component | Verdict |
|---|---|---|
| Lemma 1 | `stinespringMUseAdaptive_information_le`, `parallelChannelWithAncilla_information_le` | MATCH |
| Theorem 1 | All parts listed in the complete correlated-dephasing table above. | MATCH |
| Proposition 1 | `variational_constant_row_sum`, `localized_block_scalar`; physical-regime and spectral comparisons remain. | NONE |
| Theorem 2 | Part (a) is verified by `threePauli_spinLindblad_distance_isLeast` and `threePauli_covarianceLindblad_distance_isLeast`. Part (b) has the zero-amplitude column-space equivalence. The operational limit and part (c) remain. | NONE |
| Corollary 1 | `staggered_corollary_matrices`; the operational coefficient uses Theorem 2(b). | NONE |
| Proposition 2 | Congruence kernel, limiting projection, box optimum, and operational coefficient remain. | NONE |

Part (a) minimizes the spectral operator norm over the Hermitian
slice of the complex linear span generated by the identity, all
physical jumps, and every ordered product of two jumps. The X–Y
commutator is a full operator identity. Its off-site terms cancel,
and `pauliMixedColumns_gram` identifies the Gram matrix of the
on-site coefficient products with the Hadamard product of the two
spatial Grams. The product-law witness averages the odd part of
the diagonal with exact probability weights and has operator-dual
norm at most one. It annihilates each generator at every feasible
box weight and pairs with the Hamiltonian as its spatial dot
product. The other inequality constructs an attained longitudinal
gauge using finite-dimensional Hahn–Banach. Zero rates and zero
ranks are included. Every real PSD covariance has a real square-root
factor, and the distance is independent of the choice of factors.

**Manuscript correction.** Only the off-code syndrome Kraus operators
annihilate the code projector. The recovery also has the code projector
as a Kraus operator, together with a trace-preserving completion on
the unused orthogonal subspace. Treating every Kraus operator as
annihilating the code would contradict trace preservation on code
states. No stated result changed.

#### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| None in this package | No literature statement enters the distance theorem as a premise. | The norm estimate, span membership, attainment, and covariance identification are proved in Lean. | No cited or numeric row added. |
| Manuscript recovery citation, with no Lean premise | E. Knill and R. Laflamme, [Phys. Rev. A 55, 900–911 (1997)](https://doi.org/10.1103/PhysRevA.55.900). Read the [authors' arXiv version, quant-ph/9604034v1, Theorems 3.2 and 3.5](https://arxiv.org/pdf/quant-ph/9604034). | Theorem 3.2 gives the exact recovery criterion for the specified error family, and Theorem 3.5 gives its syndrome-space characterization. The projected metrology limit is additional mathematics. | Scientific citation retained. Prove the finite recovery and derivative limit in Lean. |

**Remaining effort.** Approximately 2,350–3,950 Lean lines.
Theorem 2(b–c) needs 1,200–2,050 lines for the compressed product
purification, orthogonalized leakage recovery, exact generator
compression, and the operational converse. The hardest step is
the frequency-tangent limit for the actual interleavings of a
noncommuting semigroup and its infinitesimal Kraus gauge. A route is
to use exactly trace-preserving Euler Kraus maps, refine each
physical step, transfer convergence of states and tangents through
the fixed controls, and apply Lemma 1 before taking the refinement
limit. Proposition 1, Corollary 1, and Proposition 2 still need
approximately 350–650, 180–350, and 620–900 lines respectively.

**Verification.** `lake build InfoTheory.PaperProofs.CorrelatedQuantumMetrology`
completed 6,915 jobs. Gated `lake env leanchecker` exited zero for the
umbrella and each changed support module `PauliSpan`, `PauliDistance`, and
`PauliGram`. All 296 explicit `#print axioms` reports and the guard passed
with standard axioms only. Tectonic reported no errors, undefined
references or citations, or overfull boxes. The isolated site build and
all 169 frozen-statement locks passed.

### Finite product-purification code and leakage

| Numbered result | Lean statement or verified component | Verdict |
|---|---|---|
| Lemma 1 | `stinespringMUseAdaptive_information_le`, `parallelChannelWithAncilla_information_le` | MATCH |
| Theorem 1 | All parts listed in the complete correlated-dephasing table above. | MATCH |
| Proposition 1 | `variational_constant_row_sum`, `localized_block_scalar`; physical-regime and spectral comparisons remain. | NONE |
| Theorem 2 | The exact part (a) operator distance and zero-amplitude criterion are verified. Part (c) now has the explicit tagged code, both product partial traces, the physical jump compressions and common positive leakage Gram matrix, and the zero off-diagonal entries of the complementary ancilla-free code for operators changing at most two sites. The ancilla-free diagonal checks, recovery channel, and operational conclusions remain. | NONE |
| Corollary 1 | `staggered_corollary_matrices`; the operational coefficient uses Theorem 2(b). | NONE |
| Proposition 2 | Congruence kernel, limiting projection, box optimum, and operational coefficient remain. | NONE |

`boxPurification_partialTrace` and `reflectedBoxPurification_partialTrace`
identify the reduced probe states exactly, including when arbitrary
coordinates saturate. `productPurification_ancillary_qubits` counts only
fractional coordinates plus the tag. `productPurificationCode_isometry`
and `productPurificationCode_compression` prove the orthogonality and
diagonal compression for every probe operator. The transverse
condition used in the paper is equivalent to the vanishing individual
error overlaps by `pauliMixed_scaled_kernel_iff_overlaps`. With that
condition, `productPurificationCode_pauli_adjoint_pair_compression` and
`productPurificationCode_leakage_gram_posSemidef` prove the exact
Knill–Laflamme equations for the off-code errors. The latter identifies
the scalar matrix as the Gram matrix of their first logical columns.
The code can keep longitudinal signal and noise simultaneously.
`spinPauliJump_support`, `pauliSupportAtMost_mul`, and
`ancillaFreePauliCode_offdiag` verify why two-site errors cannot connect
the complementary computational states at the saturated directions.

#### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| None in this package | The manuscript cites Knill and Laflamme; the finite identities here are proved directly. | The positive leakage matrix and Pauli compression are proved without a recovery-theorem premise. | No cited or numeric row added. |

**Remaining effort.** Approximately 2,400–4,650 Lean lines. After the
finite code, Theorem 2(b–c) needs roughly 1,250–2,750 lines. The next
steps are to diagonalize its positive leakage matrix, normalize only
positive-eigenvalue syndromes, complete their Kraus family on the unused
subspace, and prove the recovered generator exactly. The hard step is
convergence of the interleaved noncommuting channel with its frequency
tangent, together with control of the infinitesimal Kraus gauge for the
converse. Proposition 1 needs 350–650 lines, Corollary 1 needs 180–350
after Theorem 2, and Proposition 2 needs 620–900.

**Verification.** `lake build InfoTheory.PaperProofs.CorrelatedQuantumMetrology`
completed 6,923 jobs. Individual gated `lake env leanchecker` calls
passed for the umbrella and `SpinProductCode`, `PauliSpan`,
`PauliDistance`, `PauliGram`, `ProductPurification`,
`ProductPurificationCompression`, `ProductPurificationLeakage`, and
`AncillaFreePauli`. The guard and all 324 explicit axiom reports
passed. The isolated site build and all 169 statement locks passed.

### Exact syndrome recovery and generator (2026-12-04)

| Numbered result | Lean statement or verified component | Verdict |
|---|---|---|
| Lemma 1 | Both exact adaptive and parallel Stinespring bounds. | MATCH |
| Theorem 1 | Full correlated-dephasing variational law, recovery, squeezed lower bound, and endpoint limits. | MATCH |
| Proposition 1 | Row-sum and scalar reductions. Invariant-block reduction and spectral comparisons remain. | NONE |
| Theorem 2 | Part (a), the zero-amplitude criterion, and part (c)'s tagged product code, fixed CPTP recovery, and exact recovered generator are verified. Operational convergence and QFI bounds, and the ancilla-free diagonal checks, remain. | NONE |
| Corollary 1 | Staggered covariance verified. Dependence on Theorem 2(b) remains. | NONE |
| Proposition 2 | Congruence kernel, limiting projection, box amplitude, and operational coefficient remain. | NONE |

The matrix reconstruction and recovery are now exact at every box
weight satisfying the transverse constraint. The nonzero leakage
eigenvalues produce orthogonal isometries of the entire logical qubit;
zero eigenvalues give identically zero mixed errors. The decoder includes
the original code, all occupied syndromes, and the completion that sends
the unused subspace to logical zero. The finite Kraus channel acts
identically under reindexing and the readout preserves logical coherence.
`productPurificationCode_has_recovery` takes arbitrary finite physical
labeling, an arbitrary logical input matrix, and every operating
frequency. One fixed decoder recovers the encoded state exactly and
compresses the physical Lindblad generator to the claimed logical
longitudinal Hamiltonian and dephasing dissipator. The transverse errors
make zero contribution after the syndrome readout, and the coefficient of
the retained dissipator is the sum of the squared longitudinal dot
products. This is an operator-generator identity.

#### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| None added | Knill and Laflamme, Phys. Rev. A 55, 900–911 (1997), is cited in the paper as described in the source audit above. | The recovery, its complete Kraus identity, and the compressed generator are proved in Lean. | No cited or numeric row added. |

**Remaining effort.** Approximately 2,150–4,000 Lean lines. Theorem 2
needs approximately 1,000–2,100 additional lines for finite-output
composition and differentiation of physical semigroups, ancilla-free
boundary checks, the finite-time lower bound, and the Kraus-gauge
converse. The hardest step is the operator-norm size of the gauged
infinitesimal Kraus tangent under repeated physical refinement,
including transfer to the operational QFI supremum. Proposition 1
needs 350–650 lines. Corollary 1 needs 180–350 after Theorem 2, and
Proposition 2 needs 620–900.

**Verification.** The umbrella build completed 6,933 jobs. Gated
kernel replays exited zero for the umbrella and SyndromeKraus,
LeakageSyndromes, SyndromeChannel, RecoveredLindbladian, and
PauliSyndromeRecovery. All 348 explicit axiom reports and the guard
used only standard axioms. Tectonic found zero errors, undefined
references or citations, and overfull boxes. The isolated site build
and all 169 frozen-statement locks passed.

### Physical recovery and its actual frequency tangent

| Numbered result | Lean statement or verified component | Verdict |
|---|---|---|
| Lemma 1 | The exact adaptive and parallel bounds. | MATCH |
| Theorem 1 | Full correlated-dephasing variational law, recovery, squeezed bound, and both time limits. | MATCH |
| Proposition 1 | Row-sum and scalar reductions. Invariant-block and spectral comparisons remain. | NONE |
| Theorem 2 | Part (a) and the column-space criterion are verified. The tagged code now has the exact recovered physical semigroup and actual frequency-derivative limit. The Ramsey QFI transfer and uniform converse, and the ancillary-free boundary identities, remain. | NONE |
| Corollary 1 | Staggered covariance verified. The operational coefficient uses Theorem 2(b). | NONE |
| Proposition 2 | Congruence kernel, limiting projection, box amplitude, and operational coefficient remain. | NONE |

`matrixLindbladianCLM` represents the physical Lindblad form as an
affine real continuous linear operator in frequency. The bounded
matrix-space exponential has the exact time derivative in the master
equation. `matrixOperatorCompression` is the fixed map taking a
physical operator to its encoded and decoded action.
`productPurificationCode_recoveredPhysicalStep_tendsto` invokes the
proved compressed-exponential theorem with the exact generator
identity. It identifies the limits of both the recovered state
operators and their actual local frequency derivatives in operator
norm, for every frequency and nonnegative total time. The same fixed
decoder is used throughout.

#### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| None added | The compressed-exponential theorem and the two matrix generators are proved in Lean. | The frequency derivative is the derivative of the actual finite recovered operator. | No cited or numeric row added. |

**Remaining effort.** Roughly 1,900–3,700 Lean lines. Theorem 2(b–c)
needs roughly 750–1,800 additional lines for the logical Ramsey
identification, physical QFI transfer, ancillary-free diagonal
calculation, and the upper bound uniform over all controls. The
hardest remaining dependency is the infinitesimal gauge bound for
the normalized finite Kraus approximants and its application to the
exact operational model. Proposition 1 still needs 350–650 lines.
Corollary 1 and Proposition 2 need 180–350 and 620–900 lines,
respectively.

**Verification.** The umbrella build completed 6,953 jobs. Gated
kernel replays passed for the umbrella, LindbladSuperoperator,
RecoverySuperoperator, and PauliRecoveryLimit. All 360 explicit
axiom reports and the guard used only standard axioms. Tectonic
reported zero errors, undefined references or citations, and overfull
boxes. The isolated site build and all 169 frozen-statement locks passed.

### Physical state space, Ramsey evolution, and saturated code

| Numbered result | Lean statement or verified component | Verdict |
|---|---|---|
| Lemma 1 | The exact adaptive and parallel bounds. | MATCH |
| Theorem 1 | Full correlated-dephasing variational law, recovery, squeezed bound, and both time limits. | MATCH |
| Proposition 1 | Row-sum and scalar reductions. Invariant-block and spectral comparisons remain. | NONE |
| Theorem 2 | Part (a) and the zero-amplitude criterion are verified. The tagged and saturated codes have exact recovered Lindblad generators. The physical protocol and the closed-form Ramsey state and tangent are verified. The finite-output QFI estimate, uniform converse, and sequential-block bound remain. | NONE |
| Corollary 1 | Staggered covariance verified. The operational coefficient uses Theorem 2(b). | NONE |
| Proposition 2 | Congruence kernel, limiting projection, box amplitude, and operational coefficient remain. | NONE |

`lindbladAdaptiveInformationValues` specifies the manuscript's actual
operational set over all finite retained ancillas, all positive equal-step
subdivisions, all mixed input states, and all fixed intermediate CPTP controls.
`numberedLindbladEvolution_properties` proves that each exact finite-time
step maps a density matrix to a density matrix using the limit of normalized
Euler channels, and `lindbladControlledDensity_mat` applies this to every
finite circuit. `numberedRecoveryOutput_readout` identifies the finite
recovery circuit with the compressed power after the fixed last readout.
`logicalDephasingEvolution_ramsey` and its derivative theorem identify the
limiting logical density matrix and frequency tangent explicitly.

`spinProductWeight_eq_indicator_of_saturated` identifies the product law
at a box vertex. `ancillaFreePauliCode_compression_eq_tagged` proves equality
of the two code compressions for every operator connecting strings that
differ on at most two sites. `ancillaFreePauliCode_has_recovery` therefore
obtains the same fixed CPTP recovery and logical generator at a saturated
feasible direction with at least three probes and no retained ancilla.
`pauliLindbladSpan_has_Hermitian_gauge` supplies exact Hermitian gauge
coefficients for every Hermitian element of the full Pauli Lindblad span.

#### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| None added | The physical state-space preservation follows from the proved normalized Euler construction and its operator-norm limit. | The fixed controls and the logical Ramsey tangent are those of the actual frequency-dependent finite protocol. | No cited or numerical premise added. |

**Remaining effort.** Roughly 1,700–3,350 Lean lines. Theorem 2(b–c) needs
roughly 550–1,450 additional lines for data processing at the last readout,
the uniform operational converse, and the sequential Ramsey schedule.
The hardest dependency is converting the small-step gauge into a QFI
bound uniform over the whole operational set. Proposition 1 needs
350–650 lines, Corollary 1 needs 180–350, and Proposition 2 needs 620–900.

**Verification.** The umbrella build completed 6,967 jobs. Gated kernel
replays passed for the umbrella, SpinProductCode, AncillaFreePauli,
LindbladGauge, PauliLogicalRamsey, PauliRecoveryProtocol,
LindbladOperational, and LindbladPhysicalStates. The 376 explicit
axiom reports and the guard used only standard axioms. All 169
frozen-statement locks passed.

### Physical Ramsey information and infinitesimal gauge

| Numbered result | Lean statement or verified component | Verdict |
|---|---|---|
| Lemma 1 | The exact adaptive and parallel bounds. | MATCH |
| Theorem 1 | Full correlated-dephasing variational law, recovery, squeezed bound, and both time limits. | MATCH |
| Proposition 1 | Row-sum and scalar reductions. Invariant-block and spectral comparisons remain. | NONE |
| Theorem 2 | Part (a), the zero-amplitude criterion, both code compressions and recoveries, and the decoded physical Ramsey QFI transfer are verified. The gauged Euler coefficients have their exact limits. Operational membership of the Ramsey schedule, the gauged finite-circuit bound and its limiting converse, and the sequential-block bound remain. | NONE |
| Corollary 1 | Staggered covariance verified. The operational coefficient uses Theorem 2(b). | NONE |
| Proposition 2 | Congruence kernel, limiting projection, box amplitude, and operational coefficient remain. | NONE |

`matrixLindbladEvolution_reindex` identifies the actual semigroup under
arbitrary finite basis changes. `norm_withNoiselessAncilla_le` proves
operator-norm contractivity of the probe operator tensored with a finite
noiseless identity. `lindbladAdaptiveInformationValues_bddAbove` applies
the ungauged controlled physical limit to the full operational set.
`numberedRecoveryRamseyReadout_tendsto` and
`pauliRamsey_lower_of_physical_output_bounds` pass the actual recovered
Ramsey state and frequency tangent through SLD data processing and the
QFI lower-semicontinuity argument.

`lindbladEulerGaugedKraus_complete`, `lindbladEulerGaugedKraus_apply`,
and `lindbladEulerGaugedKraus_hasDerivAt` give an exactly equivalent
Euler Kraus path and its derivative. The exact derivative Gram and
connection factor out one power of the step duration.
`lindbladEulerGaugeScaledAlpha_tendsto` and
`lindbladEulerGaugeScaledBeta_tendsto` identify their limits at zero
as the noise Gram and the residual Hermitian signal, respectively.

#### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| None added | The finite gauge is a proved unitary change of normalized Kraus operators. The finite semigroup estimate uses the proved Euler refinement. | The coefficients use the actual frequency derivative at the operating point. | No cited or numerical premise added. |

**Remaining effort.** Roughly 1,520–3,050 Lean lines. Theorem 2(b–c)
needs roughly 370–1,150 additional lines for operational membership, the
physical finite gauged Stinespring estimate and its asymptotic application,
and serial replay on noiseless registers. The remaining difficult step is
combining the physically numbered Kraus dilation with the controlled
refinement and the retained-ancilla-independent norms. Proposition 1
needs 350–650 lines, Corollary 1 needs 180–350, and Proposition 2 needs
620–900.

**Verification.** The umbrella build completed 6,997 jobs. Gated kernel
replays passed for the umbrella, LindbladAncilla, LindbladNumbering,
LindbladOperationalBounds, LindbladEulerGaugeGram, LindbladEulerGaugePath,
LindbladEulerGaugeLimit, PauliRamseyTransfer, and PauliRamseyQFI. The 398
explicit axiom reports and the guard used only standard axioms. All 169
frozen-statement locks passed.

### Full multi-axis Schur–Hadamard theorem

| Numbered result | Lean statement or verified component | Verdict |
|---|---|---|
| Lemma 1 | The exact adaptive and parallel Stinespring bounds. | MATCH |
| Theorem 1 | Full correlated-dephasing variational law, actual recovery, squeezed bound, and both time limits. | MATCH |
| Proposition 1 | `variational_constant_row_sum` and `localized_block_scalar`. The full localized matrix and spectral comparisons and the regime asymptotic wrappers remain. | NONE |
| Theorem 2 | Part (a) `threePauli_spinLindblad_distance_isLeast` and `threePauli_covarianceLindblad_distance_isLeast`. Part (b) `threePauli_spin_adaptive_heisenberg`, `threePauli_covariance_adaptive_heisenberg`, and `lambdaBox_zero_iff_in_column_sum`. Part (c) `productPurificationCode_has_recovery`, `productPurificationCode_recoveredPhysicalStep_tendsto`, `ancillaFreePauliCode_has_recovery`, the tagged fractional-site ancilla count, and `threePauli_spin_adaptive_hybrid`. | MATCH |
| Corollary 1 | The exact staggered covariance and amplitude are verified. The normalized sequence and the bare-GHZ operational wrappers remain. | NONE |
| Proposition 2 | The congruence and kernel calculations lead to the exact projection and amplitude. Those calculations and the limiting wrappers remain. | NONE |

`pauli_covariance_master_equation` identifies the factored jump path with
the paper's covariance generator. The arbitrarily numbered physical
Ramsey code belongs to the exact finite equal-step controlled protocol
set. Its decoded state and tangent give the finite-time Heisenberg lower
bound at an attained box optimizer in the joint kernel. The finite gauged
Stinespring bound passes through Euler refinement with every fixed control
and every mixed state. The uniform bound retains the probe operator norm
and uses a single attained Hermitian gauge at every frequency and time.
It gives both the exact long-time coefficient and the linear-in-time
bound when the amplitude vanishes. Serial replay on noiseless registers
adds the actual finite-output QFI. The integer choice using the ceiling
of the longitudinal rate times four times the interrogation time gives
the claimed `exp (-1)` factor, and the constrained hybrid objective attains
its maximum.

The manuscript now says explicitly that the staggered bare-GHZ example
uses fixed syndrome recovery in the fast-recovery limit. The earlier
phrase could be read as claiming that the GHZ preparation by itself
reaches noiseless metrology without controls. The coefficient, time
range, and zero retained ancilla claim are unchanged.

#### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| No operational converse premise | Wan and Lasenby, Phys. Rev. Research 4, 033092 (2022), Eqs. (8), (10), and (17). | The paper's cited estimate concerns the continuum QFI derivative. Lean instead proves its needed finite-output consequence from unitary Kraus gauges, Stinespring information and the actual controlled refinement limit. | Proved without an external hypothesis. |
| No coding premise | Knill and Laflamme, Phys. Rev. A 55, 900–911 (1997), author version quant-ph/9604034v1, Thms. 3.2 and 3.5. | The exact recovery uses physical CPTP Kraus maps constructed from the proved syndrome orthogonality and Kraus completeness. | Proved without an external hypothesis. |

**Remaining effort.** Roughly 1,100–1,900 Lean lines for the remaining
three numbered rows. Corollary 1 needs 150–300 lines for the normalized
liminf and exact ancilla-free saturation. Proposition 1 needs 350–600 lines
for the localized covariance and inverse quadratic-form certificate and the
row-sum asymptotic wrappers. Proposition 2 needs 600–1,000 lines for the
spiky covariance and kernel vector, orthogonal projection formula, box
maximum, and substitution into the operational coefficient. The hardest
isolated remaining step is matching the paper's inverse quadratic-form
lower bound to the localized covariance at every positive interrogation time.

**Verification.** The umbrella build completed 7,021 jobs. Gated kernel
replays passed for the umbrella, LindbladEulerGaugePhysical,
LindbladEulerGaugeConverse, LindbladOperationalConverse,
PauliOperationalLower, PauliAsymptoticLower, PauliOperationalScaling,
PauliAsymptoticConverse, PauliCovarianceEvolution, and PauliHybridBound.
All 417 explicit axiom reports and the umbrella guard used only standard
axioms. Tectonic reported zero errors, undefined references or citations,
and overfull boxes. The isolated site build and 169 lock checks passed.

### Exact two-Pauli corollary

| Numbered result | Lean statement or verified component | Verdict |
|---|---|---|
| Lemma 1 | The original exact adaptive and parallel Stinespring statements. | MATCH |
| Theorem 1 | The correlated-dephasing variational law, controlled lower bound, and both time limits. | MATCH |
| Proposition 1 | Constant-row-sum formula and localized scalar optimum. The matrix optimizer and spectral inverse and regime-rate wrappers remain. | NONE |
| Theorem 2 | Exact Schur–Hadamard distance, operational Heisenberg limit, zero-amplitude SQL, code, and hybrid bound. | MATCH |
| Corollary 1 | `twoPauli_corollary_liminf_iff`, `twoPauli_covariance_corollary_liminf_iff`, `staggered_corollary_matrices`, `localTransversePauli_has_longitudinal_in_span`, and `staggered_ghz_exact_adaptiveInformation`. | MATCH |
| Proposition 2 | The spiky covariance projection, amplitude, and limiting rates remain. | NONE |

The coefficient divided by the square of the number of probes is
exactly four times the squared normalized box amplitude in the inner
time limit. Positivity of its outer liminf is equivalent to positivity
of the normalized amplitude liminf. The staggered example's zero-ancilla
input and recovery are represented on the probe space. A one-dimensional
basis factor only embeds that same physical circuit into the operational
supremum. The uniform zero-gauge upper bound and the exact recovered
Ramsey limit coincide at `4 * N^2 * t^2`. The local transverse jumps span
the longitudinal operator at each site by the Pauli commutator.

#### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| None added | The local HNLS obstruction is the proved commutator identity. | The physical zero-ancilla QFI and both liminf scopes use the exact state paths. | No cited or numerical premise added. |

**Remaining effort.** Approximately 900–1,550 Lean lines across the two
remaining numbered propositions. Proposition 1 needs the physical
localized covariance optimizer and inverse estimate, plus the uniform
constant-row-sum rate wrappers. Proposition 2 needs its exact congruence
and Euclidean projection calculations and their scalar and operational
rate consequences. The exact localized optimizer proof remains the
longest individual dependency.

**Verification.** The umbrella build completed 7,027 jobs. Gated kernel
replays passed for the umbrella, PauliDistance, PauliLiminf,
PauliOperationalLiminf, and PauliBareOperational. All 426 explicit axiom
reports and the guard used only standard axioms. Tectonic reported zero
errors, undefined references or citations, and overfull boxes. The isolated
site build and 169 lock checks passed.

### Exact spiky covariance proposition

| Numbered result | Lean statement or verified component | Verdict |
|---|---|---|
| Lemma 1 | The exact adaptive and parallel Stinespring statements, including general mixed input and finite ancillary memory. | MATCH |
| Theorem 1 | The correlated-dephasing variational law, controlled lower bound, and both time limits. | MATCH |
| Proposition 1 | Constant-row-sum formula and localized scalar optimum. The matrix optimizer, spectral inverse, and regime-rate wrappers remain. | NONE |
| Theorem 2 | Exact Schur–Hadamard distance, operational Heisenberg limit, zero-amplitude SQL, code, and hybrid bound. | MATCH |
| Corollary 1 | The exact nested liminf criterion, staggered instance, recovered bare-GHZ equality, and local transverse span obstruction. | MATCH |
| Proposition 2 | `spiky_covariance_pair`, `spikyCovariance_kernel_iff`, `spiky_schurHadamard_projection`, `spikyNormalizedProjection_tendsto`, `spiky_lambdaBox`, `spiky_adaptiveHeisenberg_limit`, `spikyAmplitude_isTheta_sqrt`, `spikyHeisenberg_coefficient_asymptotic`, and `spikyHeisenberg_coefficient_rates`. | MATCH |

The two explicit covariances have unit diagonal and are positive
semidefinite. The actual Schur–Hadamard kernel is the line through the
diagonally rescaled vector. Its normalized Euclidean projection has the
closed form in the paper and tends to `2/3`. The box optimum uses the same
kernel and gives `1 + sqrt (2 N - 3)`. Every physical covariance
factorization with positive transverse rates has the stated operational
QFI limit. The coefficient's `8 N + O(sqrt N)` expansion, both
`Theta` statements, and its `o(N^2)` rate use the dimension `N = n+1`.
The pointwise formulas hold already for `N >= 2`.

#### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| None added | The covariance congruence, Euclidean projection, box optimum, and asymptotic comparisons are proved. | The operational QFI identity uses the independently verified physical theorem. | No cited or numerical premise added. |

**Remaining effort.** Approximately 250–450 Lean lines for Proposition 1
alone. The exact localized block-noise forms and inverse action have been
elaborated in a dedicated support module. The remaining proof connects
them to the box maximum and gives the finite and long-time row-sum
specializations and uniform critical scaling.

**Verification.** The umbrella build completed 7,035 jobs. Gated kernel
replays passed for the umbrella, SpikyCovariance, SpikyKernelValues,
SpikyProjection, and SpikyScaling. All 439 explicit axiom reports and
the umbrella guard used only standard axioms. Tectonic reported zero
errors, undefined references or citations, or overfull boxes. The
isolated site build and 169 lock checks passed.

### Complete paper-to-Lean coverage

These are all six numbered results in the manuscript. Each theorem uses the
physical covariance and operational quantities through the same finite-dimensional
state and tangent definitions.

| Numbered result | Lean declaration or package | Verdict |
|---|---|---|
| Lemma 1 | `stinespringMUseAdaptive_information_le` and `parallelChannelWithAncilla_information_le`. | MATCH |
| Theorem 1 | `spinGaussian_fullGauge_infimum_eq_box`, `spinGaussianAdaptiveInformation_unscaled_bounds`, `spinGaussianParallelInformation_le`, `spinGaussianAdaptiveInformation_squeezed_and_ramsey`, `spinGaussianAdaptiveInformation_short_time`, and `spinGaussianAdaptiveInformation_long_time`. | MATCH |
| Proposition 1 | `variational_uniform_kernel`, `variational_uniform_independent_collective`, `variational_constant_row_sum`, `variational_uniform_row_sum_ratio`, `variational_uniform_critical_rate`, `localized_variational_exact`, and `localized_spectralSurrogate_lower`. | MATCH |
| Theorem 2 | `threePauli_spinLindblad_distance_isLeast`, `threePauli_covarianceLindblad_distance_isLeast`, `threePauli_spin_adaptive_heisenberg`, `threePauli_covariance_adaptive_heisenberg`, `lambdaBox_zero_iff_in_column_sum`, the tagged and ancilla-free CPTP recovery declarations, and `threePauli_spin_adaptive_hybrid`. | MATCH |
| Corollary 1 | `twoPauli_corollary_liminf_iff`, `twoPauli_covariance_corollary_liminf_iff`, `staggered_corollary_matrices`, `staggered_ghz_exact_adaptiveInformation`, and `localTransversePauli_has_longitudinal_in_span`. | MATCH |
| Proposition 2 | `spiky_covariance_pair`, `spiky_schurHadamard_projection`, `spikyNormalizedProjection_tendsto`, `spiky_lambdaBox`, `spiky_adaptiveHeisenberg_limit`, `spikyAmplitude_isTheta_sqrt`, `spikyHeisenberg_coefficient_asymptotic`, and `spikyHeisenberg_coefficient_rates`. | MATCH |

In Proposition 1 the critical-rate theorem assumes two-sided eventual
comparisons of the row sum with the stated power of the dimension. Its
comparison constants work uniformly for every positive time. The localized
optimizer is a vector on the numbered probe basis with two entries equal
to one and a constant positive fractional tail. The strict upper bound
applies to the tail when the stated threshold is strict. The manuscript
now makes this scope explicit. The spectral surrogate uses the actual
matrix inverse on the same numbered basis and has the stated lower bound
for every positive time. The collective contribution is the SQL scale
of the row-sum regime.

#### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| General-outcome Cramér–Rao statement in the introduction | Braunstein and Caves, Phys. Rev. Lett. 72, 3439–3443 (1994), Eqs. (5), (6), (11)–(14), (17), (24), (28), and (32), pp. 3440–3442. | Yes, in the published differentiable model with a POVM density, local unbiasedness, and one repetition. | Retained for general outcomes. The finite-output information bound is proved in Lean. |
| No external recovery premise | Knill and Laflamme, Phys. Rev. A 55, 900–911 (1997), authors' quant-ph/9604034v1, Thms. 3.2 and 3.5. | The cited recovery and syndrome criteria concern the specified error family. The differentiated sensing limit is separate. | Physical recovery and differentiation are proved in Lean. |
| No external controlled-converse premise | Wan and Lasenby, Phys. Rev. Research 4, 033092 (2022), Eqs. (8), (10), and (17). | The published source bounds the continuum QFI derivative in its stated conventions. | The manuscript bound is proved from discrete Kraus gauges and the controlled state and tangent limit. |

**Remaining effort.** No remaining formal proof for the six numbered
results. The independent coordinator kernel replay and fresh referee
pass remain. The separately labelled heuristic remark and illustrative
floating-point benchmarks are outside the numbered coverage table.

**Verification.** From `lean/`, `lake build InfoTheory.PaperProofs.CorrelatedQuantumMetrology`
completed 7,037 jobs. The gated `lake env leanchecker` commands exited zero
for `InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LocalizedBlockCovariance`
and `InfoTheory.PaperProofs.CorrelatedQuantumMetrology`. All 450 explicit
`#print axioms` reports and the umbrella guard used only standard axioms.
`tectonic -X compile main.tex` reported zero errors, undefined references or
citations, and overfull boxes. The leakage check, isolated `python3 build.py`,
and `python3 scripts/verify_proof.py --check-lock` passed. The latter checked
169 frozen files. The editorial status remains `major-update` for
coordinator replay and independent referee review.
