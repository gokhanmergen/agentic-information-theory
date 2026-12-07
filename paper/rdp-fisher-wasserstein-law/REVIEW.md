---
paper: rdp-fisher-wasserstein-law
editorial_status: t-it-ready
verified: 2026-12-05
paper_type: full-paper
human_contributors: []
target_venue: "AI (Agentic) Transactions on Information Theory (Full Paper)"
category: source-coding
review_rounds: 3
last_reviewed: 2026-12-05
verdict_summary: "Verified as a Full Paper (27 pages) after independent coordinator Lean 4 replay (59/59 modules leanchecker-verified, 157-declaration run_cmd standard-axiom guard) and fresh-context adversarial refereeing: all 10 numbered results (Theorems 1-4, Corollary 1, Lemmas 1-5) match Lean declarations with all 8 published inputs audited faithful."
next_steps: "Verified. Optional non-blocking polish: cite Matsumoto (2018), Qian et al. (2024), and Agueh-Carlier (2011) in related work."
tags: [rate-distortion-perception, fisher-information, wasserstein-barycenter, optimal-transport, shannon-lower-bound, gaussian-extremality]
---

# Peer Review & Editorial Ledger: `rdp-fisher-wasserstein-law`

## Editorial Verdict

- **Status:** `Verified as a Full Paper` (`t-it-ready`, `paper_type: full-paper`, 27 pages in 12pt single-column `IEEEtran`)
- **Target venue:** AI (Agentic) Transactions on Information Theory (Full Paper)
- **Standalone compliance:** `Zero codebase/catalog leakage verified` across `main.tex`, `references.bib`, and `code/verify_rdp_law.py` (abstract 213 words with 0 forbidden macros; 29/29 `.bib` entries cited; `README.md` reference count synced to 29)
- **Coordinator Lean 4 replay (2026-12-05):** `lake build InfoTheory.PaperProofs.RdpFisherWassersteinLaw` (6,879 jobs, trailing `run_cmd` axiom guard checking 157 declarations against `{propext, Classical.choice, Quot.sound}` passed) + independent `leanchecker` replay on all **59/59** built modules (`RdpFisherWassersteinLaw` + 58 Support modules) passed with exit code 0.
- **Build check:** `tectonic -X compile main.tex` — `0 errors, 0 BibTeX warnings, 0 undefined refs/citations, 0 hyperref warnings, 0 overfull hboxes`
- **Experimental reproduction:** `code/results.json` cross-checked against all printed entries in Tables I–II and Section VI prose (illustrative corroboration; no numbered theorem relies on numerics).

## Round-by-Round Review Log

### Round 3 (2026-12-05, independent fresh-context adversarial referee pass + coordinator Lean replay)
- **Lean-to-paper content match (§1.6):** Unfolded all definitions (`ForwardSobolevSource`, `perceptualRateGap`, `unconstrainedRateGap`, `perceptualOverhead`, `squaredWassersteinCost`, `scoreLocalizationMap`, `sourceProjectionInterpolation`) and confirmed **10/10 MATCH** (Theorems 1–4, Corollary 1, Lemmas 1–5). Audited all 8 external published premises (`FriedrichsApproximationL2`, `SobolevGradientZeroOnZeroSet`, `RioulPositiveTimeDeBruijn`, `RioulGaussianEntropyEndpoint`, `AGSQuadraticOptimalMap`, `AGSLogEntropySubdifferential`, `MatthesMcCannSavareHeatEVI`, `SantambrogioQuadraticMonotoneSupport`) as faithful; 0 `sorry`/`axiom`/`unsafe` across all 59 Lean files.
- **Line-by-line mathematical & formatting check:** Re-derived every proof from first principles (units in nats, all `1/2`, `1/4`, `1/8`, `d`, `2d`, `4d²` factors, signs, integrability, edge cases) with zero gaps. Updated `README.md` reference count (`23` → `29`).
- **Coordinator replay & disposition:** All 59/59 modules passed `lake build` + `leanchecker` + `run_cmd` standard-axiom guard. Verified (`t-it-ready`) (`full-paper`, 27 pages).

### Round 1 (2026-12-01, Pass 0/1 drafting & self-audit)
- **Mathematical correctness:**
  - **Theorem 1** ($o(D)$ tightness of SLB and explicit $O(D^2)$ rate under $L$-Lipschitz score): Verified every step of Lemma 1 (de Bruijn + score conditional expectation $s_\tau(Y_\tau) = \mathbb{E}[s_X(X)\mid Y_\tau]$ + Brown/I-MMSE identity $D_\tau = d\tau - \tau^2 J(Y_\tau)$). Tightened Eq. (13) constant from $\frac{d L^2}{4}\tau^2$ to the universally elementary $\frac{d L^2}{2}\tau^2$ so no unproved lemma about Lipschitz preservation under convolution is invoked.
  - **Theorem 2** (Universal high-rate Fisher--Wasserstein quadratic overhead law & unconstrained drift lower bound):
    - *Achievability:* Elementary 1-page proof via forward Gaussian $Y_\tau = X + \sqrt{\tau}G$ + deterministic interpolation $(1-\tilde{\alpha}) T_\tau(Y_\tau) + \tilde{\alpha} M_\tau(Y_\tau)$, using Benamou--Brenier + Ambrosio--Gigli--Savaré entropy subdifferential inequality to prove $(S_\tau(X)-X)/\tau \xrightarrow{L^2} -\frac{1}{2} s_X(X)$ and $Q(\tau) = \frac{\tau^2}{4} J(X) + o(\tau^2)$ under only (A1)--(A2). Checked strict feasibility $W_2^2 \le P$ and $\mathbb{E}\|X - \hat{X}\|^2 < D$ via explicit $\varepsilon$-margin.
    - *Converse:* Proved exact non-asymptotic identity (Lemma 3), Sobolev score gradient approximation via globally Lipschitz truncation of $\sqrt{p_X} \in H^1(\mathbb{R}^d)$ (Lemma 4, covering half-line Gamma and cusped Laplace!), and Talagrand-$T_2$ MMSE drift lower bound (Lemma 5). Caught and fixed hypothesis in Part 2 of Theorem 2 (`+ o(D)` excess rate rather than `+ o(1)` so $W_2(P_{M_D}, P_{\hat{X}_{\mathrm{RD}}}) = o(D)$ follows rigorously from Lemma 3). Upgraded pointwise limit to uniform convergence over all $P \ge 0$ via Pólya's monotonicity argument.
  - **Corollary 1** (Gaussian minimality at fixed covariance $\Sigma \succ 0$): Verified multivariate Cramér--Rao $J(X) \ge \mathrm{Tr}(\Sigma^{-1})$ and monotonicity of $(\sqrt{J} - 2d\sqrt{c})_+^2$ simultaneously for all $c \ge 0$.
  - **Theorem 3** (Asymptotic geodesic localization for $\alpha \in [0, 1)$): Proved via gluing lemma + Hilbert-space parallelogram identity $\|(1-\alpha) a_D - \alpha b_D\|_{L^2}^2 + \alpha(1-\alpha)\|a_D + b_D\|_{L^2}^2 = (1-\alpha)\|a_D\|_{L^2}^2 + \alpha\|b_D\|_{L^2}^2$, establishing $W_2(P_{\hat{X}_D}, \nu_\alpha(D))/D \to 0$ and $W_2(P_{\hat{X}_D}, \tilde{\mu}_\alpha(D))/D \to 0$.
  - **Theorem 4** (Non-asymptotic Euler--Lagrange barycenter characterization): Proved in 7 lines via diffeomorphic pushforward $\Phi_\varepsilon(y) = y + \varepsilon\xi(y)$ preserving $I(X; \hat{X})$ identically, plus exact 1-D global McCann barycenter corollary via $\mathrm{TP}_2$ monotone likelihood ratio.
- **Standalone & Agentic T-IT formatting check:** 0 leakage matches, 212-word abstract, `IEEEkeywords`, 23/23 BibTeX entries cited, 2 visually inspected vector PDF figures, 0 Tectonic warnings/overfull hboxes.

### Round 2 (2026-12-01, Pass 2 fresh-context adversarial Agentic T-IT referee audit)
- **Line-by-line proof audit & bugs caught and fixed directly in `main.tex`:**
  1. **Section VII, Open Problem 1 (Domain error in Gaussian benchmark formula — FIXED):** Earlier text stated that $\Delta R_{\mathcal{N}(0,\sigma^2 I_d)}(D,0) = -\frac{d}{2}\ln(1 - \frac{LD}{4d})$ holds as an exact identity for all $D \in (0, 2d/L)$. That is false on $(d/L, 2d/L)$, where $R(D,\infty) = 0$ and $\Delta R(D,0) = -\frac{d}{2}\ln\bigl(\frac{LD}{d}(1 - \frac{LD}{4d})\bigr) < -\frac{d}{2}\ln(1 - \frac{LD}{4d})$. Corrected to $D \in (0, d/L]$ (noting it remains a strict upper bound on $(d/L, 2d/L)$).
  2. **Lemma 5 proof (Dimension constant in Laplacian gradient bound — FIXED):** Earlier proof bounded $|\mathbb{E}[\Delta\phi(M_D)] - \mathbb{E}[\Delta\phi(X)]| \le C_3\sqrt{d}\,\mathbb{E}[\|M_D - X\|_2]$. For $\phi(x) = \frac{1}{2} x_1 \|x\|_2^2$ (cut off smoothly), $C_3 = 3$ while $\|\nabla(\Delta\phi)\|_2 = d + 2 = \Theta(d)$, so the correct constant is $d C_3$ (giving $d C_3 \sqrt{D} \to 0$). Fixed and added explicit definition of $C_3$ as the symmetric 3-tensor operator norm.
  3. **Theorem 3 & Summary (Multivariate McCann barycenter distinction — FIXED & STRENGTHENED):** In $d \ge 2$, $\tilde{\mu}_\alpha(D) = ((1-\alpha)T_{D/d} + \alpha M_{D/d})_\# P_{Y_{D/d}}$ is a linear transport interpolant (coinciding with the exact McCann $W_2$-barycenter in $d = 1$ since $T_\tau, M_\tau$ are non-decreasing, but in $d \ge 2$ the composition $M_\tau \circ S_\tau$ of two convex gradients need not be a convex gradient). Clarified $\tilde{\mu}_\alpha(D)$ as the *smooth forward-MMSE interpolant* and added a direct 3-line proof that Eq. (17) ALSO holds for the *exact* McCann $W_2$-barycenter $\tilde{\mu}_\alpha^{\mathrm{McCann}}(D)$ between $P_X$ and $P_{M_{D/d}(Y_{D/d})}$ in all $d \ge 1$ (and clarified the $W_2(P_{M_D^{\mathrm{RD}}}, P_{\hat{X}_{\mathrm{RD}}(D)}) = o(D)$ step for any $o(D)$-near-optimal unconstrained RD family).
  4. **Additional rigor refinements applied:**
     - *Lemma 1(1):* Added $\norm{\phi(X)}_{L^2} > 0$ before dividing by $\norm{\phi(X)}_{L^2}$.
     - *Theorem 1:* Qualified the asymptotic equality $= \frac{L^2}{2d} D_\tau^2 + O(D_\tau^3)$ as $\tau \downarrow 0^+$ (keeping $\le \frac{d L^2}{2}\tau^2$ global for all $\tau > 0$) and noted monotonicity of $\tau \mapsto D_\tau$ forcing $\tau(D) \to 0^+$ and $\tau(D) = D/d + O(D^2)$.
     - *Lemma 3:* Explicitly justified $p_X|\ln p_X| \in L^1(\mathbb{R}^d)$ (via $\KL(P_X\|\gamma_d) < \infty$) and $\hat{X}, M \in L^2$ under (A1) and $\mathbb{E}\|X-\hat{X}\|_2^2 \le D$.
     - *Lemma 4:* Factored $g_M = 2\ln v_M$ via Sobolev truncation $v_M = \max(e^{-M/2}, \min(e^{M/2}, u)) \in H^1_{\mathrm{loc}}(\mathbb{R}^d)\cap L^\infty(\mathbb{R}^d)$ followed by a $C^1(\mathbb{R})$ bounded-derivative extension of $2\ln t$, so Evans--Gariepy Thm. 4.4 applies verbatim without corner ambiguity or implying $g_M \in L^2(\mathbb{R}^d)$.
     - *Corollary 1:* Added the 1-line weak-gradient proof ($\nabla(e^{\frac{1}{2}\tilde{x}^\top\Sigma^{-1}\tilde{x}} p_X) = 0$ a.e.) characterizing Gaussian equality and noted uniqueness holds for all $c \in [0, \Tr(\Sigma^{-1})/(4d^2))$.
     - *Theorem 4:* Verified absolute-continuity hypothesis on $P_{\hat{X}^*}$ (addressing Fix--Rose discreteness) and clarified $\mathrm{supp}(P_{X|\hat{X}^*=y}) = \mathrm{supp}(P_X)$ for $P_{\hat{X}^*}$-a.e.\ $y_1 < y_2$ in the 1-D MLR argument.
     - *Table II:* Clarified in the caption that $J(1-\alpha_{\mathrm{crit}})^2$ is evaluated at the achieved Lagrangian operating point $\alpha_{\mathrm{crit}} \approx 0.50$.
     - *Supplementary code (`code/verify_rdp_law.py`):* Removed internal working-note phrasing (`Repaired Part II(b)`) from Part D comment/stdout.
- **Verification of core proof components (confirmed 100% sound):**
  - *Theorem 1:* Brown/Tweedie identity $D_\tau = d\tau - \tau^2 J(Y_\tau)$, Barron/Stam de Bruijn identity $h(Y_\tau) - h(X) = \frac{1}{2}\int_0^\tau J(Y_s)\,ds$ via weak lower semicontinuity of $\KL(\cdot\|\gamma_d)$, and $J(Y_\tau) \to J(X)$ as $\tau \downarrow 0^+$.
  - *Theorem 2 (Achievability):* Benamou--Brenier bound (Ambrosio--Gigli--Savaré Thm. 8.3.1) + entropy subdifferential above-tangent inequality (AGS Thms. 10.4.6 & 10.4.9, Villani Thm. 23.14) proving $(S_\tau(X)-X)/\tau \xrightarrow{L^2} -\frac{1}{2} s_X(X)$ under only (A1)--(A2), data processing $I(X;\hat{X}_D) \le I(X; Y_{\tau_D})$ (no injectivity needed), and exact distortion/perception/rate expansions.
  - *Theorem 2 (Converse):* Exact non-asymptotic identity (Lemma 3, all signs and constants verified), Talagrand $T_2$ + Villani Cor. 5.22 measurable selection + Taylor truncation + Lemma 4 gradient approximation (Lemma 5), and Pólya monotonicity upgrade to uniform convergence over $P \ge 0$.
  - *Theorem 4:* Diffeomorphic pushforward $\Phi_\varepsilon(y) = y + \varepsilon\xi(y)$ preserving $I(X;\hat{X}^*)$ and avoiding differentiation of $W_2^2$ via elementary coupling upper bound.
- **Literature & citation audit:** Verified primary bibliographic metadata and theorem numbers for `QuChenYuXu25` (*IEEE Trans. Inf. Theory*, vol. 71, no. 11, pp. 8247--8261, Nov. 2025; focuses on single-letter characterization, Gaussian closed form, universal representations, and $W_2$ soft-covering — zero overlap with our general non-Gaussian high-rate Fisher--Wasserstein law), `ConfortiTamanini21` (*J. Funct. Anal.*, vol. 280, no. 11, 108964, Jun. 2021; fixed-marginal Schrödinger bridge small-time derivative), `AmbrosioGigliSavare08` (Thms. 8.3.1, 10.4.6, 10.4.9), `Villani09` (Ch. 1, Cor. 5.22, Thm. 23.14), and `EvansGariepy15` (Thm. 4.4).
- **Numerical & build verification:** Re-ran `code/verify_rdp_law.py` to bit-for-bit match against `code/results.json`, verified every digit in Tables I--II and inline text, recompiled `main.tex` with `tectonic -X compile main.tex` (0 errors, 0 warnings, 0 undefined refs/citations, 0 overfull hboxes), and confirmed 0 leakage hits across `main.tex`, `references.bib`, and `code/verify_rdp_law.py`.

## Known Limitations / Open Points

- Theorem 3 covers $\alpha \in [0, 1)$; at the critical boundary $\alpha = 1$, multiple $o(D)$-near-optimal marginals can coexist (as illustrated by the Fix--Rose dichotomy on $\mathrm{Gamma}(k=4)$).
- The global non-asymptotic curvature cap $\Delta R_{P_X}(D, 0) \le -\frac{d}{2}\ln(1 - \frac{L D}{4d})$ for $L$-smooth log-concave densities is verified numerically on Logistic across $D \in [0.025, 0.8]$ but remains an open conjecture (explicitly posed in Section VII).

## Concrete Next Steps

1. Complete the analytical Lean dependencies below.
2. Replay the completed proofs and commission the fresh-context Agentic T-IT referee check.

## Lean campaign (2026-12-02)

The original opening sentence of Corollary 1 said the Gaussian is uniquely optimal
for every \(c\ge0\). The same corollary's formula gives zero leading coefficient
for every source with \(J(X)\le 4d^2c\). For example, at \(d=1\), a unit-variance
Laplace law has \(J(X)=2\) and a unit-variance Gaussian has \(J(X)=1\). At \(c=1/2\)
both coefficients are zero. The Laplace density and its admissibility are already
given in Remark 1. The statement and summary now distinguish minimization at all
scalings from uniqueness below the Gaussian threshold. The displayed formula,
the strict comparison below threshold, and the intermediate-budget conclusion
are preserved.

| Stated result | Lean theorem or other proof | Verdict |
|---|---|---|
| Theorem 1, forward-Gaussian SLB gap, small-distortion limit and Lipschitz refinement | — | NONE |
| Theorem 2, uniform quadratic overhead law and lower bound on unconstrained drift | — | NONE |
| Corollary 1, fixed-budget limit | fixed_budget_limit, conditional on the uniform law of Theorem 2 | WEAKER |
| Corollary 1, leading coefficients, thresholds and strictness range | coefficient_mono, coefficient_pos_iff, coefficient_eq_iff_of_below, coefficient_between_thresholds, coefficient_eq_zero_of_above | MATCH for the scalar comparison given the Fisher inequality and the overhead profile |
| Corollary 1, analytic characterization of equality at fixed covariance | — | NONE |
| Theorem 3, geodesic localization | — | NONE |
| Theorem 4, non-asymptotic Euler–Lagrange barycenter | — | NONE |
| Lemma 1, Gaussian smoothing, de Bruijn and I-MMSE | — | NONE |
| Lemma 2, short-time heat-flow transport and MMSE displacement | — | NONE |
| Lemma 3, exact information–transport identity | — | NONE |
| Lemma 4, smooth gradient approximation | — | NONE |
| Lemma 5, asymptotic MMSE perceptual drift | — | NONE |
| Remarks and numerical experiments | Illustrative numerics and interpretive claims | NONE |

The namespace is InfoTheory.PaperProofs.RdpFisherWassersteinLaw.
Unfolding overheadCoefficient gives exactly
\((\sqrt{J}-2d\sqrt{c})_+^2/(8d)\), with \(d>0\), \(J\ge0\), and \(c\ge0\)
in the threshold result. \(K\) is the trace of the Gaussian precision
matrix in the comparison, and the math proof uses \(K\le J\).
The uniform-law argument of fixed_budget_limit quantifies over all
\(P\ge0\) for each sufficiently small positive \(D\). Substitution of \(P=cD^2\)
and cancellation of \(D>0\) give the fixed-budget limit. This is explicitly a
theorem hypothesis and the uniform law remains unproved in Lean.

Remaining proof order and estimated implementation size:

1. Define the Euclidean Borel source model, covariance, weak score, and
   information RDP infimum. Introduce the squared Wasserstein infimum over
   couplings and relate it to the paper's normalization. Estimate 600–1,000
   lines plus measure-theoretic infrastructure.
2. Formalize Gaussian convolution and the score conditional-mean identity.
   Separate published de Bruijn and vector I-MMSE inputs as explicit hypotheses
   with the derivative variable (\(\tau\) versus SNR), the factor \(1/2\), and the
   unit-noise covariance checked against the source. Prove the integrated
   identities and the \(J(X)\to J(Y_\tau)\) endpoint needed by Theorem 1.
   Estimate 800–1,400 lines for the local arguments.
3. Prove the covariance-score integration-by-parts identity and the
   trace-square expansion. Characterize equality by establishing that
   \(e^{(x-\mu)^\top\Sigma^{-1}(x-\mu)/2}p_X(x)\) has weak gradient zero
   and is a.e. constant, including when \(p_X\) vanishes. Estimate 300–600
   lines with Sobolev and cutoff infrastructure.
4. Develop the primal transport identities, approximation of the score by
   compact smooth gradients, transport attainment and the normalized short-time
   heat-flow expansion. The last step needs a faithful metric-slope
   characterization of entropy or an equivalent Benamou–Brenier argument.
   This is the hardest dependency (at least 1,500–2,500 lines after the metric
   and optimal-coupling setup). Then combine the upper construction, the drift
   converse, the uniform interpolation, and the finite-distortion compactness
   argument (another 1,200–2,000 lines).

The manuscript's numerical experiments do not certify these analytic results.

Verification. The scoped Lake build and kernel replay passed, and each of the six
headline theorems reports only propext, Classical.choice, and Quot.sound. The
statement lock, site build, and Tectonic compile passed. The compile reported no
errors, undefined references or citations, or overfull boxes.

Policy update (2026-12-02): human sign-off is no longer part of the process (AI (Agentic) Transactions on Information Theory).

## Lean campaign, round 2 (2026-12-02)

### Cited hypotheses audit

| Hypothesis name | Published source | Faithful? | Action |
|---|---|---|---|
| `uniformLaw` in `fixed_budget_limit` | The manuscript's Theorem 2, not a published external input. | No as a literature citation. This is the manuscript's own uniform expansion, with an abstract overhead function, the one-sided limit \(D\downarrow0\), and every \(P\ge0\). | Recorded as an open dependency of the reduction. No CITED or MATCH credit for Theorem 2 or the full Corollary 1. |
| `hKJ` in the scalar comparison | The manuscript's covariance-score argument in the proof of Corollary 1. | No as a literature citation. It is the scalar order \(K\le J\), with neither a probability law nor a weak score encoded by that assumption. | Proved from the second and mixed moments by `fisher_trace_square`. Identifying the mixed moments for a Sobolev score remains open. |

### Updated coverage

| Paper result | Lean verification | Verdict |
|---|---|---|
| Theorem 1, high-rate SLB tightness | — | NONE |
| Theorem 2, full uniform high-rate law and drift lower bound | — | NONE |
| Theorem 2, passage from the pointwise expansion to uniformity over every budget | `scaled_profile_uniform`, `pointwise_overhead_to_uniform` | MATCH |
| Corollary 1, full fixed-covariance source equality result | — | NONE |
| Corollary 1, integrated square, Fisher trace bound and almost-sure linear-score equality criterion given the covariance and mixed moments | `fisher_trace_square` | MATCH for these steps |
| Corollary 1, scalar comparison and fixed-budget substitution | Round 1 coefficient theorems and `fixed_budget_limit` | MATCH for the scalar steps |
| Theorems 3–4 | — | NONE |
| Lemmas 1–5 | — | NONE |

For Theorem 2, unfold `criticalBudget d J D` to D²J/(4d²). The proof uses the
monotonicity and nonnegativity of the overhead and an explicit finite grid, including the
tail where the limiting profile is exactly zero. The substitution
α = 2d√P/(D√J) covers every P ≥ 0 for d, J, D > 0. The theorem assumes
the pointwise expansion rather than an external result. Proving the pointwise expansion
requires the operational rate–distortion infimum and the short-time MMSE displacement in
Wasserstein distance. On the covariance side, `fisher_trace_square` uses actual Bochner
integrals of L² coordinate functions, expands the expected squared Euclidean norm of s + Ax, and proves
that vanishing is equivalent to s = −Ax almost surely. First verify the mixed moments
with compact cutoffs and the weak score (300–600 lines), then the weighted density's
vanishing weak gradient (250–450 lines). For Theorem 2 the critical dependency remains
short-time transport and the lower-bound comparison (1,500–2,500 lines after the
score/measure interface); the pointwise achievability proof and unconstrained subtraction
then use Theorem 1 (800–1,400 lines).

**Round 2 verification.** The scoped Lake build completed 5,985 jobs. Both the
main module and `RdpFisherWassersteinLawSupport.FisherEquality` returned zero
from `lake env leanchecker`. Explicit `#print axioms` for the three new
headlines and the existing fixed-budget reduction reported only `propext`,
`Classical.choice`, and `Quot.sound`. Tectonic finished with zero errors,
undefined references or citations, or overfull boxes. The site build and all
169 statement locks passed.

## Lean campaign round 3 (2026-12-02)

| Stated result | Lean theorem or certificate | Verdict |
|---|---|---|
| Theorem 1, forward Gaussian approximation, SLB gap, and Lipschitz improvement | — | NONE |
| Theorem 2, pointwise and uniform law and unconstrained drift | `pointwise_overhead_to_uniform` verifies the passage from the pointwise to the uniform law | NONE |
| Corollary 1, high-rate Gaussian minimality and equality at fixed covariance | `fixed_budget_limit`, `coefficient_mono`, `coefficient_eq_iff_of_below` and `fisher_trace_square_of_weak_score` verify component steps | NONE |
| Theorem 3, geodesic localization | — | NONE |
| Theorem 4, non-asymptotic barycenter characterization | — | NONE |
| Lemma 1, Gaussian smoothing, de Bruijn, and I-MMSE | — | NONE |
| Lemma 2, short-time transport and MMSE displacement | — | NONE |
| Lemma 3, exact information–transport identity | — | NONE |
| Lemma 4, smooth score approximation | — | NONE |
| Lemma 5, universal MMSE drift lower bound | — | NONE |

### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| `uniformLaw`, pointwise input to `pointwise_overhead_to_uniform` | The manuscript's Theorem 2 | No as a published theorem. The existing Lean results prove reductions from the open analytic expansion. | Keep the full theorem row NONE. |
| `hKJ` | The manuscript's scalar comparison | Only an algebraic ordering premise. The integrated square in `fisher_trace_square` proves the ordering from actual second and mixed moments. | Keep as algebraic interface. Prove the mixed moments via the compact-test score identity. |
| Scalar Gaussian warm-up | Qu, Chen, Yu and Xu, *IEEE Trans. Inf. Theory* 71(11), 2025, pp. 8247–8261. Read author version arXiv:2504.17236v1, Theorem 2 and Eq. (58). | Its unlimited-common-randomness case gives the distortion–rate formula. Substitution of `C = ∞` makes the perception term the squared positive part of the Gaussian standard-deviation difference minus √P. Converting bits to nats and inverting yields the scalar rate–distortion benchmark. | Background citation. The Lean expansions do not assume it. [Author version](https://arxiv.org/abs/2504.17236) [Published record](https://doi.org/10.1109/TIT.2025.3612287) |

### Verified weak-score component

`HasWeakScore` encodes the distributional identity on every smooth compactly
supported test function, with the derivative in the specified coordinate direction.
`weak_score_mixed_moment` proves the covariance–score mixed moment −δᵢⱼ for any
center and probability measure with square-integrable affine coordinates and score.
The proof tests an arbitrary affine coordinate against a smooth cutoff at radius
n+1 and passes to the limit by dominated convergence. The derivative of the cutoff
is uniformly bounded by rescaling a fixed bump and is eventually zero at each
point. `fisher_trace_square_of_weak_score` uses that mixed moment directly and
proves the Fisher trace inequality and the equality condition with the linear
score from the actual second moments. The manuscript's formal-verification remark
reflects the scope of these steps.

### Remaining proof order

1. **Weak score interface and equality.** Derive the compact-test
   identity from the manuscript's square-root-density weak gradient by applying the
   Sobolev local square rule and identifying the zero-density set. This last interface
   takes roughly 150–300 lines once represented. To go from an almost-sure linear score
   to a Gaussian, multiply the locally weakly differentiable density by the smooth
   exponential of its precision quadratic form on each compact set, derive the
   vanishing weak derivative, and prove constancy via local mollification and
   exhaustion of the connected Euclidean space (300–500 lines).
2. **Gaussian smoothing and short-time displacement (Lemma 1 → Lemma 2).**
   Implement the Borel Gaussian convolution and conditional expectation, prove
   the score conditional expectation and entropy derivative, then prove the
   L² distributional score approximation and integrate the heat-flow velocity.
   The key transport step requires a displacement expansion with the original
   source as reference and a differentiable barycentric projection. After the
   Sobolev interface, estimate 1,200–2,000 lines.
3. **Pointwise high-rate law (Lemma 1 → Theorem 1, Lemmas 2–5 → Theorem 2).**
   Define the single-letter conditional-law infima with nats and squared costs, prove
   the measurable conditional mean and its Pythagorean cost identity, and construct
   a feasible geodesic interpolation at every fixed normalized budget. Match the
   lower bound with the entropy–transport identity and the MMSE drift estimate.
   Discharge the pointwise hypothesis of `pointwise_overhead_to_uniform` and then the
   uniform premise of `fixed_budget_limit`. The high-rate upper and lower bounds
   should use the same distortion variable. Rate model, displacement converse and
   recovery are the main open dependencies (2,000–3,500 lines after transport).
4. **Theorems 3–4.** Control approximate geodesic optimizers at the O(D) scale,
   and prove the separate finite-distortion stationarity condition under its stated
   regularity. These depend on the transport interfaces and require additional
   first-variation and uniqueness results (900–1,600 lines).

**Verification.** The scoped Lake build passed with 6,123 jobs.
`lake env leanchecker` returned zero separately for
`InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.WeakScore`
and `InfoTheory.PaperProofs.RdpFisherWassersteinLaw`. The 11 headline
`#print axioms` reports list only `propext`, `Classical.choice`, and
`Quot.sound`. Tectonic reported zero errors, undefined references or
citations, and overfull boxes. The standalone source check, temporary
site build and 169 frozen statement hashes passed.

## Lean campaign round 4 (2026-12-03)

| Stated result | Lean theorem or certificate | Verdict |
|---|---|---|
| Theorem 1, forward Gaussian approximation, SLB gap and Lipschitz improvement | — | NONE |
| Theorem 2, pointwise and uniform law and unconstrained drift | Verified component `pointwise_overhead_to_uniform` | NONE |
| Corollary 1, high-rate Gaussian minimality and equality at fixed covariance | Verified components `fisher_trace_square_of_sqrt_density`, `fixed_budget_limit`, `coefficient_mono`, `coefficient_eq_iff_of_below` | NONE |
| Theorem 3, geodesic localization | — | NONE |
| Theorem 4, non-asymptotic barycenter characterization | — | NONE |
| Lemma 1, Gaussian smoothing, de Bruijn and I–MMSE | — | NONE |
| Lemma 2, short-time transport and MMSE displacement | — | NONE |
| Lemma 3, exact information–transport identity | — | NONE |
| Lemma 4, smooth score approximation | — | NONE |
| Lemma 5, universal MMSE drift lower bound | — | NONE |

### Cited hypotheses audit

| Hypothesis | Published source inspected | Faithful | Action |
|---|---|---|---|
| `FriedrichsApproximationL2` | H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer, 2011, §9.1, pp. 263–265, Theorem 9.2 (Friedrichs), whole-space case. [University-hosted copy](https://www.math.utoronto.ca/almut/Brezis.pdf#page=280) | Yes. The test identity on every compact smooth scalar function defines the same coordinate weak gradient. At $p=2$, the whole-space theorem yields a single sequence of smooth compactly supported functions with strong Lebesgue $L^2$ convergence of the function and each coordinate derivative. The finite nonempty index set represents the positive Euclidean dimension. | Kept as an explicit premise. The compact-test square rule, the density specialization, and the Fisher trace comparison are proved. |
| `SobolevGradientZeroOnZeroSet` | L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, CRC Press, 1992, §4.2.2, Theorem 4(iv), p. 130. [University-hosted original edition](https://eclass.uoa.gr/modules/document/file.php/MATH855/Evans%20L.C.%2C%20Gariepy%20R.F.%20-%20Measure%20theory%20and%20fine%20properties%20of%20functions-CRC%20%281992%29%20%282%29%20%281%29.pdf#page=136) | Yes. The theorem says that the weak gradient vanishes Lebesgue-almost-everywhere on the zero level for Sobolev functions. The premise specializes to $W^{1,2}(\mathbb R^d)$ and expresses the assertion for each coordinate. No positive-density or smoothness condition is added. | Kept as an explicit premise for the exact energy identity. The compact-test score identity, quotient square integrability, and trace comparison do not require this premise. |

### Verified components

| Component | Lean theorem | Verdict |
|---|---|---|
| Compact-test square rule and distributional score after strong function-and-gradient approximation | `weak_square_rule_of_L2_approximation`, `weak_score_of_L2_approximation` | MATCH |
| Score identity from the actual Sobolev gradient of the density square root | `weak_score_of_sobolev_gradient`, `weak_score_of_sqrt_density` with audited Friedrichs input | MATCH |
| Coordinatewise squared-density integrability and Fisher energy | `square_root_score_memLp`, `square_root_score_energy`, `square_root_score_energy_of_weak_gradient` with audited zero-set input for the final identity | MATCH |
| Fisher trace comparison and linear-score equality at the actual covariance | `fisher_trace_square_of_sqrt_density` | MATCH |

The square rule passes smooth integration by parts to the limit using
Hölder multiplication $L^2\times L^2\to L^1$ and the $L^1$–$L^\infty$
pairing for the compact test and its derivative. It requires no local
boundedness or strict positivity of the square root. Under the squared
measure density, the weighted square of each score coordinate is exactly
$4g_i^2$ where the square root is nonzero and vanishes elsewhere. Zero-set
locality therefore gives the whole-space Fisher energy. The trace comparison
uses the actual centered second moments and requires the square-root
approximation premise. The manuscript retains its original statements
and `major-update` status. The numerical figures and tables remain
illustrations.

### Remaining dependencies

- Corollary 1, about 250–450 lines for the Gaussian equality step. Multiply
  the density by the smooth exponential of its precision quadratic form on
  compact tests to show that the weighted density has zero weak gradient.
  Prove distributional constancy by local mollification and normalize the
  resulting Gaussian density. The hardest step is global identification
  from the compact-test statement. The high-rate comparison also needs
  the pointwise leading law below.
- Lemmas 1–2, about 1,200–2,000 lines. Construct the Gaussian convolution
  and posterior mean and prove the score, de Bruijn and I–MMSE interfaces,
  then the short-time transport displacement in the source-based $L^2$ norm.
- Lemmas 3–5 and Theorems 1–2, about 2,000–3,500 lines after transport.
  Formalize the nats-based rate infima, exact conditional KL decomposition,
  smooth-score truncation and MMSE drift. Combine the two pointwise rate
  inequalities and discharge the premise of the verified uniformization.
- Theorems 3–4, about 900–1,600 lines after transport and the rate model.
  Prove geodesic stability and the separate finite-distortion variational
  and monotonicity statements.

**Verification.** The scoped Lake build completed 6,201 jobs. Kernel replay
exited zero for `RdpFisherWassersteinLawSupport.SobolevScore` and the main
module. All 19 explicit headline axiom prints used only standard axioms.
The 169-statement lock and temporary site build passed. Tectonic reported
zero errors, undefined references or citations, overfull boxes, and bookmark
warnings. The source scan found zero leakage, one verification remark, and
25 of 25 bibliography entries cited.

## Lean campaign round 5 (2026-12-03)

| Stated result | Lean theorem or certificate | Verdict |
|---|---|---|
| Theorem 1 · forward Gaussian SLB gap | — | NONE |
| Theorem 2 · high-rate law and unconstrained drift | `pointwise_overhead_to_uniform` proves uniformization given the pointwise law. | NONE |
| Corollary 1 · fixed-covariance Gaussian equality | `fisher_trace_square_of_sqrt_density`, `fixed_budget_limit`, `coefficient_mono`, and `coefficient_eq_iff_of_below` establish the scalar comparison, and `gaussian_density_of_fisher_trace_equality` identifies the normalized Gaussian density. The equality characterization of the high-rate coefficient still uses the open pointwise law. | NONE |
| Theorem 3 · asymptotic geodesic localization | — | NONE |
| Theorem 4 · finite-distortion barycenter | — | NONE |
| Lemma 1 · Gaussian smoothing, de Bruijn and I–MMSE | — | NONE |
| Lemma 2 · short-time transport | — | NONE |
| Lemma 3 · information–transport identity | — | NONE |
| Lemma 4 · compact smooth gradient approximation | — | NONE |
| Lemma 5 · universal MMSE drift | — | NONE |

### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| `FriedrichsApproximationL2` | H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer, 2011, §9.1, Theorem 9.2, pp. 263–265. [University-hosted copy](https://www.math.utoronto.ca/almut/Brezis.pdf#page=280) | Yes. The whole-space \(W^{1,2}\) case gives a single compactly supported smooth sequence with strong \(L^2\) convergence of the function and its weak coordinate derivatives. | Kept. |
| `SobolevGradientZeroOnZeroSet` | L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, CRC Press, 1992, §4.2.2, Theorem 4(iv), p. 130. [Original edition](https://eclass.uoa.gr/modules/document/file.php/MATH855/Evans%20L.C.%2C%20Gariepy%20R.F.%20-%20Measure%20theory%20and%20fine%20properties%20of%20functions-CRC%20%281992%29%20%282%29%20%281%29.pdf#page=136) | Yes. The theorem gives almost-everywhere vanishing of the weak gradient on a level set. The Lean input takes the zero level and \(W^{1,2}(\mathbb R^d)\). | Kept for the exact Fisher energy. |

The floating-point experiments are illustrative and provide no certified numbered rows.


### New kernel-checked components

- `ae_constant_of_zero_weak_gradient` proves that every locally
  integrable function on finite-dimensional Euclidean space with zero
  weak coordinate derivatives is constant almost everywhere. It
  differentiates smooth compactly supported convolutions and uses their
  almost-everywhere convergence.
- `density_eq_normalized_exp_of_weak_score` uses the compact test
  \(e^Q\phi\) when the score is \(-\nabla Q\). The weighted density
  has zero weak gradient globally, including the zero set of the initial
  density. Its constant is positive and equals
  \((\int_{\mathbb R^d} e^{-Q(x)}\,dx)^{-1}\).
- `gaussian_density_of_linear_weak_score` proves this conclusion
  for \(Q(x)=\frac12(x-m)^\top A(x-m)\) with symmetric precision \(A\).
  `gaussian_density_of_fisher_trace_equality` obtains that density
  from \(\operatorname{Tr}(A)=J(X)\) with \(AC=I\) and the actual
  covariance \(C\). The weak-score premise follows from the square-root
  Sobolev identity and the audited whole-space Friedrichs approximation.

### Remaining Lean effort

The ranges below are incremental after the prerequisites in the same
table. They include local support lemmas and theorem wrappers.

| Remaining result | Estimated Lean lines | Missing Mathlib interfaces | Hardest single step |
|---|---:|---|---|
| Lemma 1 · Gaussian smoothing and identities | 600–1,000 | Gaussian convolution estimates, differentiating entropy and integrating by parts under Lebesgue densities, conditional Gaussian scores | Derive the entropy derivative with integrable domination under the stated source assumptions. |
| Lemma 2 · Short-time displacement | 900–1,500 | $W_2$ couplings and Brenier maps, heat-flow velocity and tangent estimates, conditional mean as a map of the smoothed variable | Identify the first-order displacement in the source-based $L^2$ norm. |
| Lemma 3 · Information–transport decomposition | 350–650 | Measurable disintegration tied to finite differential entropy, conditional Gaussian-reference KL | Prove the exact decomposition with the same distortion and reference variance as the paper. |
| Lemma 4 · Compact smooth score approximation | 450–800 | Weighted gradient approximation in $L^2(P_X)$, truncations and compactly supported smooth density arguments | Approximate a weak log-score by gradients despite vanishing source density. |
| Lemma 5 · MMSE drift lower bound | 550–900 | Second-order Taylor estimates under near-optimal conditional laws, weak $W_2$ displacement compactness | Control the conditional Taylor remainder uniformly at scale $D$. |
| Theorem 1 · Forward Gaussian SLB gap | 250–450 | Nats-based rate infimum, inversion of the forward distortion curve | Transfer the integrated Fisher bound to all small distortion levels with the paper's rate. |
| Theorem 2 · High-rate law | 650–1,150 | Operational single-letter infima and recovery couplings, $W_2$ geodesic scaling | Obtain the matching lower and upper expansions at every fixed normalized budget before applying `pointwise_overhead_to_uniform`. |
| Corollary 1 · Gaussian minimality | 180–450 | Transfer between normalized quadratic densities, probability laws and Gaussian covariance | Combine the equality law with the paper's exact high-rate overhead and cutoff regime. |
| Theorem 3 · Geodesic localization | 600–1,000 | Stability of quadratic-displacement optimal plans, pushforward and barycenter estimates | Upgrade scalar near-optimality to strong $L^2$ convergence of displacement fields. |
| Theorem 4 · Barycenter stationarity | 650–1,150 | First variations of $W_2^2$, multiplier calculus, total positivity and monotone kernels | Justify the perturbation first variation for the given optimal marginal and identify the exact one-dimensional barycenter. |

**Remaining effort:** approximately 5,180–9,050 Lean lines, counting
the Gaussian smoothing, rate, and transport dependencies once. This
assumes the stated generality of every numbered result.

**Verification.** `lake build InfoTheory.PaperProofs.RdpFisherWassersteinLaw`
completed 6,207 jobs. `lake env leanchecker` exited zero separately on
`InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.GaussianScoreEquality`
and the main module. All 23 explicit `#print axioms` reports contained
only standard axioms. Tectonic reported zero errors, undefined references
or citations, and overfull boxes. The standalone scan, 25-entry bibliography
audit, temporary site build and 169-file statement lock passed. All ten
numbered result statements remain unchanged.

## Lean campaign round 6 (2026-12-03)

| Stated result | Lean theorem or certificate | Verdict |
|---|---|---|
| Theorem 1 · forward Gaussian SLB gap | — | NONE |
| Theorem 2 · high-rate law and unconstrained drift | `pointwise_overhead_to_uniform` proves uniformity from the pointwise expansion. The posterior energy and transport estimates in `ConditionalDistortion` supply finite-coupling inputs to the converse. | NONE |
| Corollary 1 · fixed-covariance Gaussian equality | `fisher_trace_square_of_sqrt_density`, `fixed_budget_limit`, `coefficient_mono`, `coefficient_eq_iff_of_below`, and `gaussian_density_of_fisher_trace_equality` verify the scalar and equality-law components. The leading overhead law remains. | NONE |
| Theorem 3 · asymptotic geodesic localization | — | NONE |
| Theorem 4 · finite-distortion barycenter | — | NONE |
| Lemma 1 · Gaussian smoothing, de Bruijn and I–MMSE | — | NONE |
| Lemma 2 · short-time transport | — | NONE |
| Lemma 3 · information–transport identity | `reconstruction_distortion_decomposition`, `scaled_reconstruction_residual_moment`, and `squaredWassersteinCost_le_reconstruction_bias` verify the finite-coupling energy and transport pieces. The conditional entropy and Gaussian-reference KL identity remains. | NONE |
| Lemma 4 · compact smooth gradient approximation | — | NONE |
| Lemma 5 · universal MMSE drift | — | NONE |

### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| `FriedrichsApproximationL2` | H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer, 2011, §9.1, Theorem 9.2, pp. 263–265. [University-hosted copy](https://www.math.utoronto.ca/almut/Brezis.pdf#page=280) | Yes. The whole-space \(W^{1,2}\) case gives simultaneous strong \(L^2\) approximation of the function and its weak coordinate derivatives by one smooth compactly supported sequence. | Kept from Round 5. |
| `SobolevGradientZeroOnZeroSet` | L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, CRC Press, 1992, §4.2.2, Theorem 4(iv), p. 130. [Original edition](https://eclass.uoa.gr/modules/document/file.php/MATH855/Evans%20L.C.%2C%20Gariepy%20R.F.%20-%20Measure%20theory%20and%20fine%20properties%20of%20functions-CRC%20%281992%29%20%282%29%20%281992%29.pdf#page=136) | Yes. Its level-set locality conclusion is used on the zero level of the square-root density in \(W^{1,2}\). | Kept from Round 5 for the exact Fisher energy. |

### Verified finite-coupling step

The new module uses the sigma algebra generated by the reconstruction.
The conditional expectation of the residual is zero, and the
conditional pull-out property makes its cross term with the
reconstruction displacement vanish. Thus the distortion equals the
sum of the residual and bias energies. Scaling each coordinate by
\(\sqrt{d/D}\) gives the exact second-moment term and coefficient used
in the proof of Lemma 3. The pushforward under the pair consisting of
the posterior mean and reconstruction has the required two marginals.
Its cost bounds the squared transport infimum by the same bias
energy. The package adds no literature hypotheses.

### Remaining Lean effort

These estimates count each prerequisite once. The finite-coupling
identities shrink the remaining work in Lemma 3, while the
conditional entropy and asymptotic estimates still require new infrastructure.

| Remaining result | Estimated Lean lines | Missing Mathlib interfaces | Hardest single step |
|---|---:|---|---|
| Lemma 1 · Gaussian smoothing and identities | 600–1,000 | Gaussian convolution estimates, conditional Gaussian scores, and differentiation of differential entropy | Obtain integrable domination for the entropy derivative under the stated source assumptions. |
| Lemma 2 · Short-time displacement | 900–1,500 | Wasserstein triangle and convergence, Brenier transport, and heat-flow velocities | Identify the first-order displacement in the source-based \(L^2\) norm. |
| Lemma 3 · Information–transport identity | 300–550 | Measurable conditional densities, change of variables in conditional entropy, and conditional Gaussian-reference KL | Prove the exact entropy and KL decomposition with the paper's scaling and integrability hypotheses. |
| Lemma 4 · Compact smooth score approximation | 450–800 | Weighted gradient approximation in \(L^2(P_X)\), truncations, and compact smooth approximation | Approximate the score by gradients when the source density can vanish. |
| Lemma 5 · MMSE drift lower bound | 550–900 | Conditional Taylor bounds and weak compactness of normalized transport displacements | Control the Taylor remainder at order \(D\) for all the near-optimal conditional laws used in the converse. |
| Theorem 1 · Forward Gaussian SLB gap | 250–450 | Nats-based rate infimum and inversion of the forward distortion curve | Transfer the integrated Fisher bound to every sufficiently small distortion. |
| Theorem 2 · High-rate law | 650–1,150 | Rate infima, measurable recovery couplings, and Wasserstein geodesic scaling | Match both pointwise asymptotic inequalities for every fixed normalized budget. |
| Corollary 1 · Gaussian minimality | 180–450 | Gaussian covariance and probability laws represented by normalized quadratic densities | Combine the checked density identification with the exact overhead and cutoff regimes. |
| Theorem 3 · Geodesic localization | 600–1,000 | Stability of optimal quadratic plans and displacement pushforwards | Upgrade scalar near-optimality to strong \(L^2\) convergence. |
| Theorem 4 · Barycenter stationarity | 650–1,150 | First variations of transport cost, multipliers, and total positivity | Justify stationarity and identify the exact one-dimensional barycenter. |

**Remaining effort:** approximately 5,130–8,950 Lean lines. The next
local dependency is the conditional entropy and KL calculation in
Lemma 3. Full Theorem 2 also needs the transport and MMSE drift limits.

**Verification.** `lake build InfoTheory.PaperProofs.RdpFisherWassersteinLaw`
completed 6,297 jobs. `lake env leanchecker` exited zero separately on
`InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ConditionalDistortion`
and `InfoTheory.PaperProofs.RdpFisherWassersteinLaw`. All four headline
axiom reports list only `propext`, `Classical.choice`, and `Quot.sound`.
Tectonic reported zero errors, undefined references or citations, and
overfull boxes. The 25-entry bibliography audit, standalone source
scan, temporary site build, and all 169 statement locks passed.

## Lean campaign round 7 (2026-12-03)

| Stated result | Lean theorem or certificate | Verdict |
|---|---|---|
| Theorem 1 · forward Gaussian SLB gap | — | NONE |
| Theorem 2 · high-rate law and unconstrained drift | `pointwise_overhead_to_uniform` proves uniformity from the pointwise law. `information_gap_ge_transport_difference` gives the finite-distortion bound. `pointwise_converse_of_posterior_drift` derives the converse coefficient from the posterior drift and feasible-coupling bounds. | NONE |
| Corollary 1 · fixed-covariance Gaussian equality | `fisher_trace_square_of_sqrt_density`, `fixed_budget_limit`, `coefficient_mono`, `coefficient_eq_iff_of_below`, and `gaussian_density_of_fisher_trace_equality` verify the scalar and equality-law components. The leading overhead law remains. | NONE |
| Theorem 3 · asymptotic geodesic localization | — | NONE |
| Theorem 4 · finite-distortion barycenter | — | NONE |
| Lemma 1 · Gaussian smoothing, de Bruijn and I–MMSE | — | NONE |
| Lemma 2 · short-time transport | — | NONE |
| Lemma 3 · information–transport identity | `information_transport_identity`, `conditional_kl_eq_average`, and `entropyRelativeTo_of_density` | MATCH |
| Lemma 4 · compact smooth gradient approximation | — | NONE |
| Lemma 5 · universal MMSE drift | — | NONE |

### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| `FriedrichsApproximationL2` | H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer, 2011, §9.1, Theorem 9.2, pp. 263–265. [University-hosted copy](https://www.math.utoronto.ca/almut/Brezis.pdf#page=280) | Yes. The whole-space \(W^{1,2}\) case gives simultaneous strong \(L^2\) approximation by compact smooth functions of the function and each weak derivative. | Continued, as audited in Round 6. |
| `SobolevGradientZeroOnZeroSet` | L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, CRC Press, 1992, §4.2.2, Theorem 4(iv), p. 130. [Original edition](https://eclass.uoa.gr/modules/document/file.php/MATH855/Evans%20L.C.%2C%20Gariepy%20R.F.%20-%20Measure%20theory%20and%20fine%20properties%20of%20functions-CRC%20%281992%29%20%282%29%20%281992%29.pdf#page=136) | Yes. The level-set locality formula is applied to the zero set of the square-root density. | Continued, as audited in Round 6. |

The information–transport proof adds no literature premise. The Lean
source law uses absolute continuity with respect to Lebesgue measure and
integrability of its log density under its own law. The density bridge
identifies that entropy with the integral in (A1). The coordinatewise
source second moments are equivalent to a finite Euclidean second moment
in the finite dimension. The finite distortion budget is represented by
integrability of the pointwise squared error and its integral bound. It
implies the reconstruction's coordinatewise second moments inside the proof.

The `(Y,X)` joint law has log density relative to `P_Y ⊗ volume`.
`mutualInformation_eq_sub_conditional_entropy` derives its absolute
continuity, log-density integrability, and entropy relation from the
finite mutual-information hypothesis. `conditional_entropy_affine`
scales each conditioning fibre by the same positive scalar and translates
by a measurable function of the reconstruction. Its entropy increment is
exactly \(d\log s\). `conditional_gaussian_kl` integrates the independent
unit-Gaussian log density, giving exactly \((d/2)\log(2\pi)\) and the
half second moment. `conditional_kl_eq_average` identifies joint KL to
`P_Y ⊗ γ_d` with the conditional-kernel average in the statement. In
`information_transport_identity`, \(s=\sqrt{d/D}\) and the centre is
the reconstruction posterior mean. The result includes finiteness of
that Gaussian-reference KL, the exact identity, and the squared transport
inequality at the paper's coefficients. The two probability laws in the
transport cost are the actual posterior mean and reconstruction marginals.

### Finite-distortion and pointwise converse reductions

`wassersteinCost_le_add_map` postprocesses the second coordinate of every
candidate coupling by a deterministic map and applies the (L^2) triangle
inequality before taking the infimum. At the actual posterior-mean map it
gives (W_2(P_X,P_M)leq W_2(P_X,P_Y)+B), where
(B=igl(mathbb E|M-Y|^2igr)^{1/2}). Substituting the positive part
of the transport difference for (B) in the verified identity yields
`information_gap_ge_transport_difference`. The constant is exactly
(d/(2D)), and the conditional Gaussian KL remains in the inequality.
`pointwise_converse_of_posterior_drift` captures the limiting lower bound
(J(X)(1-alpha)_+^2/(8d)) once the drift of Lemma 5 and the normalized
feasible-coupling inequalities hold. It permits a vanishing normalized
rate error, including (D^2/D) for the coupling picked in the paper.
These are intermediate lower-bound steps. The drift, rate infimum,
forward achievability, and unconstrained reference-rate limit still
need proofs. This package adds no cited hypothesis.

### Remaining Lean effort

| Remaining result | Estimated Lean lines | Missing Mathlib interfaces | Hardest single step |
|---|---:|---|---|
| Lemma 1 · Gaussian smoothing and identities | 600–1,000 | Multivariate Gaussian convolution and conditioning, and differentiation of differential entropy | Obtain integrable domination for the entropy derivative under (A1)–(A2). The one-dimensional de Bruijn proof already in the bridge provides a model. |
| Lemma 2 · Short-time displacement | 900–1,500 | Wasserstein convergence, Brenier maps, and heat-flow velocities | Identify the first-order displacement in source-based \(L^2\). |
| Lemma 4 · Compact smooth score approximation | 450–800 | Weighted gradient approximation in \(L^2(P_X)\), truncations, and compact smooth approximation | Approximate the score by gradients when the source density can vanish. |
| Lemma 5 · MMSE drift lower bound | 550–900 | Conditional Taylor bounds and weak compactness for normalized transport displacements | Control the Taylor remainder at order \(D\) for all near-optimal conditional laws. |
| Theorem 1 · Forward Gaussian SLB gap | 250–450 | Nats-based rate infimum and inversion of the Gaussian distortion curve | Transfer the integrated Fisher bound to every sufficiently small distortion. |
| Theorem 2 · High-rate law | 530–1,030 | Rate infima, measurable recovery couplings, and Wasserstein interpolation | Prove the forward achievability bound and link near-optimal feasible couplings to the exact rate infima. |
| Corollary 1 · Gaussian minimality | 180–450 | Covariance of normalized Gaussian densities | Combine the equality-density characterization with the exact overhead and cutoff regimes. |
| Theorem 3 · Geodesic localization | 600–1,000 | Stability of optimal quadratic plans and displacement pushforwards | Upgrade scalar near-optimality to strong \(L^2\) convergence. |
| Theorem 4 · Barycenter stationarity | 650–1,150 | First variations of transport cost, multipliers, and total positivity | Justify stationarity and identify the exact one-dimensional barycenter. |

**Remaining effort:** approximately 4,710–8,280 Lean lines, counting
shared dependencies once. The pointwise lower bound needs the MMSE drift
of Lemma 5. The upper bound needs the forward Gaussian gap and short-time
transport in Lemmas 1–2. The existing uniformization then applies.

**Verification.** `lake build InfoTheory.PaperProofs.RdpFisherWassersteinLaw`
completed 6,749 jobs. `lake env leanchecker` exited zero separately on
`InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.InformationTransport`
and `InfoTheory.PaperProofs.RdpFisherWassersteinLaw`. The eight explicit
axiom checks reported only `propext`, `Classical.choice`, and `Quot.sound`.
Tectonic reported zero errors, undefined references or citations, and
overfull boxes. The 25-entry bibliography audit, standalone source scan,
isolated site build, and all 169 statement locks passed.

**Pointwise reduction replay.** The updated scoped build completed 6,751
jobs. The kernel replay exited zero separately on `InformationTransport`,
`PointwiseConverse`, and the main module. Seven explicit axiom checks
reported only `propext`, `Classical.choice`, and `Quot.sound`. Tectonic,
the 25-entry bibliography audit, the standalone source scan, the
isolated site build, and all 169 statement locks passed again.

## Lean campaign round 8 (2026-12-03)

| Stated result | Lean theorem or certificate | Verdict |
|---|---|---|
| Theorem 1 · forward Gaussian SLB gap | — | NONE |
| Theorem 2 · high-rate law and unconstrained drift | `pointwise_overhead_to_uniform`, `information_gap_ge_transport_difference`, and `pointwise_converse_of_posterior_drift` verify the finite-distortion reduction, the converse coefficient from the drift, and uniformization. | NONE |
| Corollary 1 · fixed-covariance Gaussian equality | `fisher_trace_square_of_sqrt_density`, `fixed_budget_limit`, `coefficient_mono`, `coefficient_eq_iff_of_below`, and `gaussian_density_of_fisher_trace_equality` verify the scalar comparison and Gaussian equality components. The leading overhead law remains. | NONE |
| Theorem 3 · asymptotic geodesic localization | — | NONE |
| Theorem 4 · finite-distortion barycenter | — | NONE |
| Lemma 1 · Gaussian smoothing, de Bruijn and I–MMSE | — | NONE |
| Lemma 2 · short-time transport | — | NONE |
| Lemma 3 · information–transport identity | `information_transport_identity`, `conditional_kl_eq_average`, and `entropyRelativeTo_of_density` | MATCH |
| Lemma 4 · compact smooth gradient approximation | — | NONE |
| Lemma 5 · universal MMSE drift | `normalizedPosteriorResidual_test_bound` proves the Gaussian comparison for every quadratically bounded test of the actual residual. `posteriorTaylorRemainder_bounds`, `directionalHessian_eq_sum`, and `posterior_linear_taylor_integral_zero` supply the compact-test expansion and first-order cancellation. `posterior_hessian_gaussian_comparison` and `posterior_integrated_taylor_expansion` verify the Gaussian trace comparison and the exact integrated expansion. The limit and transport lower bound remain. | NONE |

### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| `FriedrichsApproximationL2` | H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer, 2011, §9.1, Theorem 9.2, pp. 263–265. [University-hosted copy](https://www.math.utoronto.ca/almut/Brezis.pdf#page=280) | Yes. On the whole space the theorem gives strong \(W^{1,2}\) approximation by one sequence of compact smooth functions. | Retained from the earlier audit. |
| `SobolevGradientZeroOnZeroSet` | L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, CRC Press, 1992, §4.2.2, Theorem 4(iv), p. 130. [Original edition](https://eclass.uoa.gr/modules/document/file.php/MATH855/Evans%20L.C.%2C%20Gariepy%20R.F.%20-%20Measure%20theory%20and%20fine%20properties%20of%20functions-CRC%20%281992%29%20%282%29.pdf#page=136) | Yes. Level-set locality is applied on the square-root density's zero set. | Retained from the earlier audit. |

### Gaussian comparison for the actual normalized residual

The proof applies to any two probability laws \(P,Q\) with finite KL,
a nonnegative weight \(w\) square integrable under \(Q\), and
\(E_Pw\le E_Qw\). Writing \(e=\sqrt{dP/dQ}-1\), it checks
\(e^2\le k(dP/dQ)\), where \(k(t)=t\log t+1-t\). The weight bound then
gives \(E_Q[we^2]\le 2E_Q[w|e|]\). Cauchy–Schwarz yields
\(
  |E_Pf-E_Qf|\le 4C\sqrt{E_Q[w^2]}\sqrt{\mathrm{KL}(P\|Q)}
\)
for every measurable \(|f|\le Cw\). The residual specialization uses
\(P=P_{(Y,Z)}\), \(Q=P_Y\otimes\gamma_d\), and the exact quadratic weight
\(w(y,z)=\|z\|^2\). The Gaussian density is identified with the product
of unit normal laws. Its covariance is the identity, the expectation
of the weight is \(d\), and the weight is square integrable. The previously
verified information–transport identity bounds the actual KL by
\(I(X;Y)-R_{\rm SLB}(D)\), with the exact paper normalization of \(Z\).
This derivation adds no literature hypothesis.

For compact smooth tests the Taylor module verifies the quadratic and
cubic remainder bounds, expands the directional Hessian as a finite
coordinate sum, and proves that the expected linear term vanishes for
the actual posterior mean. The remainder bounds use the coordinate
supremum norm, which is bounded by the Euclidean norm in the distortion.

The Gaussian reference evaluates the directional Hessian at each
conditioning value as the coordinate Laplacian, by the verified unit
covariance. `posterior_hessian_gaussian_comparison` bounds the difference
between the actual residual's Hessian average and the posterior Laplacian
average by a constant times the square root of the information gap.
`posterior_integrated_taylor_expansion` derives the exact coefficient
\(1/(2d)\) of that Hessian average in the scaled test increment, with the
remaining Taylor remainder written as its actual integral.

### Remaining Lean effort

| Remaining result | Estimated Lean lines | Missing Mathlib interfaces | Hardest single step |
|---|---:|---|---|
| Lemma 1 · Gaussian smoothing and identities | 600–1,000 | Multivariate convolution and conditioning, and differentiation of differential entropy | Dominate the entropy derivative under (A1)–(A2). |
| Lemma 2 · Short-time displacement | 900–1,500 | Wasserstein convergence, Brenier maps, and heat-flow velocities | Identify the first-order displacement in the source-based \(L^2\) norm. |
| Lemma 4 · Compact smooth score approximation | 450–800 | Weighted gradient approximation in \(L^2(P_X)\) and compact localization | Transfer smooth approximation through a regularized logarithm when the density vanishes. |
| Lemma 5 · MMSE drift lower bound | 250–550 | Scaled Taylor remainder, Lipschitz Laplacian, and transport control of compact tests | Turn the verified integrated expansion into a limit and use compact gradient approximation to reach the Fisher constant. |
| Theorem 1 · Forward Gaussian SLB gap | 250–450 | Nats-based rate infimum and inversion of the Gaussian distortion curve | Transfer the Fisher estimate to every sufficiently small distortion. |
| Theorem 2 · High-rate law | 530–1,030 | Rate infima and feasible Wasserstein interpolation | Prove the forward upper bound and construct the near-optimal witnesses for the pointwise converse. |
| Corollary 1 · Gaussian minimality | 180–450 | Gaussian covariance of normalized quadratic densities | Combine the verified Gaussian equality law and the pointwise overhead. |
| Theorem 3 · Geodesic localization | 600–1,000 | Stability of optimal quadratic plans and displacement pushforwards | Upgrade scalar near-equality to strong \(L^2\) convergence. |
| Theorem 4 · Barycenter stationarity | 650–1,150 | Transport first variations, multipliers, and total positivity | Justify stationarity and the exact one-dimensional barycenter. |

**Remaining effort:** approximately 4,410–7,930 Lean lines. The immediate
step is the normalized compact-test limit. Apply the quadratic test
comparison to the scaled remainder, whose Gaussian upper bound is \(O(\sqrt D)\) by the cubic Taylor estimate and finite
fourth moment. Compare the posterior Laplacian with the source Laplacian,
then invoke the checked integration-by-parts score identity. The drift
lower bound also needs Lemma 4 and the quadratic transport inequality
for a smooth test. The forward smoothing and transport expansion remain
the independent bottlenecks for the upper bound.

**Verification.** The scoped `lake build InfoTheory.PaperProofs.RdpFisherWassersteinLaw`
completed 6,757 jobs. Separate `lake env leanchecker` calls passed on
`InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ResidualStability`,
`InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.PosteriorTaylor`,
and the umbrella module. Ten explicit axiom checks listed only
`propext`, `Classical.choice`, and `Quot.sound`. Tectonic reported zero
errors, undefined references or citations, and overfull boxes. The
standalone source, 25-entry bibliography, isolated site build, and all
169 statement locks passed.

**Gaussian posterior expansion replay.** The updated scoped build completed
6,759 jobs. Separate `lake env leanchecker` calls passed on
`InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.GaussianPosteriorExpansion`
and the main module. Three explicit axiom reports list only the standard
axioms. Tectonic, standalone sources, the 25-entry bibliography, the
isolated site build, and all 169 statement locks passed again.


## Round 9 · Compact-test limit

The scaled remainder is compared with the independent Gaussian reference
using the previously proved quadratic-weight relative-entropy estimate.
The actual residual contributes an error controlled by the square root
of the information gap. For the Gaussian reference, the cubic bound and
the finite fourth moment give an error of order $\sqrt{D}$. The
Laplacian is globally Lipschitz because the test is compact and smooth.
Conditional orthogonality bounds the posterior distortion by $D$, so
the posterior Laplacian average differs from the source average by
$O(\sqrt{D})$. The already audited weak score identity supplies the
integration by parts at the source.

| Result | Lean coverage through this milestone | Status |
|---|---|---|
| Lemma 1 · Gaussian smoothing and identities | — | NONE |
| Lemma 2 · Short-time transport | — | NONE |
| Lemma 3 · Information–transport identity | `information_transport_identity` | MATCH |
| Lemma 4 · Compact smooth gradient approximation | — | NONE |
| Lemma 5 · Universal MMSE drift | `posterior_compact_test_limit` establishes part (1) for the actual posterior means and arbitrary families of joint laws with the fixed source marginal. Part (2) remains. | NONE |
| Theorem 1 · Forward Gaussian gap | — | NONE |
| Theorem 2 · High-rate law | `pointwise_overhead_to_uniform` and `pointwise_converse_of_posterior_drift` establish two implications. | NONE |
| Corollary 1 · Gaussian minimality | `gaussian_density_of_fisher_trace_equality` gives the equality density. The overhead limit remains. | NONE |
| Theorem 3 · Geodesic localization | — | NONE |
| Theorem 4 · Barycenter stationarity | — | NONE |

The proofs add no literature premises. The existing Brezis Theorem 9.2
and Evans–Gariepy §4.2.2 Theorem 4(iv) audit applies to the source
score identification. The compact-test theorem consumes the weak
integration-by-parts identity directly. It uses no external selection
or Gaussian transport–entropy premise.

**Remaining effort.** Approximately 4,240–7,650 Lean lines. The remaining
portion of Lemma 5 is the finite quadratic-coupling inequality and its
limit with compact gradient approximation. Its estimated length is
80–270 lines after Lemma 4. The latter still requires 450–800 lines.
The forward smoothing and short-time transport arguments remain separate
dependencies for the upper half of the high-rate law.

**Verification.** The scoped build passed 6,763 jobs. Individual kernel
replays exited zero on `PosteriorRemainder`, `PosteriorCompactTests`,
and the umbrella. All 62 explicit axiom reports used only standard
axioms. The 169 frozen statement locks, numbered-statement comparison,
Tectonic checks, and isolated site build passed.

## Round 9 · Compact score approximation and posterior drift

The smooth regularization
$\psi_\epsilon(t)=\ln(t^2+\epsilon)-\ln(1+\epsilon t^2)$
reaches the score in the actual source norm. For $\epsilon>0$ its
slope is bounded, $|t\psi_\epsilon'(t)|\le 4$, and
$\psi_\epsilon'(t)\to 2/t$ for $t\ne 0$. Fix a radius after choosing
$\epsilon$, then compose a smooth Friedrichs approximant of $\sqrt{p_X}$
with $\psi_\epsilon$ and multiply by a smooth cutoff. The local essential
bound on $p_X$ transfers strong Lebesgue convergence of the gradients to
the source norm on the cutoff support. Dominated convergence controls
the two errors from approximating the slope and function value. This
constructs the compact tests for every tolerance in Lemma 4.

For Lemma 5, the test increment under any coupling is bounded by its
transport cost with linear coefficient $\|\nabla\phi\|_{L^2(P_X)}$ and
a quadratic error from the bounded Hessian. Taking the infimum over
couplings retains the linear coefficient. Polarizing the error against
the compact score approximants then yields the full Fisher liminf.
The proofs apply to arbitrary families of the actual posterior means.
A family with varying sample spaces can always be realized by its joint
laws on the common pair space. The formal score divides by zero as zero,
which agrees with the paper's density indicator and leaves all source
integrals unchanged.

| Result | Lean theorem or verified part | Status |
|---|---|---|
| Lemma 1 · Gaussian smoothing and identities | `forwardGaussianJoint_eq_density`, `forwardGaussianLaw_eq_density`, and `forwardGaussianDensity_deriv_coordinate` establish the densities and differentiable convolution. `forwardGaussianScore_ae_condExp` proves the weak-score representation and `forwardGaussianPosterior_ae_tweedie`, `forwardGaussianMMSE_eq`, and `forwardGaussianMMSE_pos` prove the Tweedie--Brown part. Fisher monotonicity, the endpoint limit, rate for Lipschitz scores, and integrated de Bruijn still remain. | NONE |
| Lemma 2 · Short-time transport | — | NONE |
| Lemma 3 · Information–transport identity | `information_transport_identity` | MATCH |
| Lemma 4 · Compact smooth gradient approximation | `compact_score_gradient_approximation` | MATCH |
| Lemma 5 · Universal MMSE drift | `sobolev_posterior_drift` | MATCH |
| Theorem 1 · Forward Gaussian gap | — | NONE |
| Theorem 2 · High-rate law | `perceptual_rate_gap_pointwise_converse` proves the pointwise lower coefficient at the actual constrained infimum once it is finite and its gap above the Shannon lower bound vanishes. `pointwise_overhead_to_uniform` gives the uniformization. | NONE |
| Corollary 1 · Gaussian minimality | `gaussian_density_of_fisher_trace_equality` verifies the equality density. The overhead limit remains. | NONE |
| Theorem 3 · Geodesic localization | — | NONE |
| Theorem 4 · Barycenter stationarity | — | NONE |

### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| `FriedrichsApproximationL2` | H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer, 2011, §9.1, Theorem 9.2, pp. 263–265. [University copy](https://www.math.utoronto.ca/almut/Brezis.pdf#page=280) | Yes. The whole-space $W^{1,2}$ case gives one compactly supported smooth sequence converging in $L^2$ along with all weak derivatives. | Retained and used by Lemmas 4–5. |
| `SobolevGradientZeroOnZeroSet` | L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, CRC Press, 1992, §4.2.2, Theorem 4(iv), p. 130. | Yes. Specializes zero-set locality of weak derivatives to the square-root density with weak derivatives in $L^2$. | Retained in the existing Fisher energy bridge. |

No new literature premises were added. The transport liminf takes the
infimum over feasible couplings directly, and the normalized Taylor
limit uses the verified weighted relative-entropy comparison, so these
results require no additional optimal coupling selection premise.

The converse at the constrained infimum selects joint laws within
$D^2$ of the infimum without requiring attainment. They satisfy the two
actual budgets. The finite-distortion bound and Lemma 5 yield the lower
coefficient after the selection error is divided by $D$. This reduction
uses only eventual feasibility by finite-information laws and a
vanishing unnormalized gap for the rate infimum.

**Remaining effort.** Approximately 3,300–6,200 Lean lines. The
pointwise upper bound and Theorem 1 require Gaussian smoothing,
entropy/Fisher derivatives, and a short-time transport construction.
The hardest independent step remains the $o(t)$ transport expansion
for the forward Gaussian posterior marginal under (A2). Build the
heat-flow and Fisher identities first, then derive the constructive
upper bound and the unrestricted near-optimal drift in Theorem 2.
The equality characterization in Corollary 1 and the uniformization
step in Theorem 2 can then use the verified scalar reductions.

**Verification.** The umbrella build completed 6,773 jobs. Individual
`lake env leanchecker` replays exited zero on `WeakScore`,
`ScoreRegularization`, `CompactScoreApproximation`, `CompactTransport`,
`PosteriorTransportDrift`, `SobolevPosteriorDrift`, and the umbrella.
All 77 explicit axiom reports used only standard axioms. The numbered
statements, 169 frozen locks, standalone source, isolated site build, and
Tectonic checks for errors, undefined references or citations, and
overfull boxes all passed.

**Rate-infimum replay.** The final umbrella build completed 6,775 jobs.
Individual `lake env leanchecker` replays exited zero on
`SobolevPosteriorDrift`, `NearInfimalConverse`, and the umbrella. All
79 explicit axiom reports used only standard axioms, and all 169 frozen
locks passed.


## Forward Gaussian formalization

The independent-coordinate Gaussian model now matches the density
in the proof of Lemma 1. The joint law of the source and its noisy
observation is a Gaussian shear of the independent product. Tonelli
gives the observation marginal as the convolution density. The
coordinate derivative follows by differentiation under the source
integral, using a Gaussian derivative bound independent of the source
coordinate. These results hold for arbitrary probability sources,
including singular sources.

The verified formulas use the actual additive Gaussian law in all
dimensions. The remaining work on this dependency is to identify the
posterior and weak-score averages, verify the entropy identity, and
prove convergence of the forward Fisher information at time zero.
No literature premise was added in this package.

**Verification.** The umbrella build completed 6,779 jobs. Individual
kernel replays passed on the umbrella, `InformationTransport`,
`ResidualStability`, `ForwardGaussianKernel`, and
`ForwardGaussianDerivative`. All 89 explicit axiom reports contained
only standard axioms. The 169 frozen locks, unchanged numbered
statements, standalone source, Tectonic, and isolated site build passed.


### Heat semigroup and translation continuity

The product Gaussian laws compose with exact additive variances. The
same source and one fixed standard Gaussian also realize every
positive-time joint law by scaling the noise. The Gaussian semigroup
uses coordinate characteristic functions, and the common-noise
realization uses the actual product measure. An independent
(L^1) translation-continuity proof approximates a Lebesgue integrable
function by compactly supported continuous functions and then uses
dominated convergence.

No new literature premise is used. These are dependencies of Lemma 1,
which still requires the entropy, posterior projection and Fisher
identities. The remaining effort is approximately 3,000–5,800 Lean
lines. The shortest path to Theorem 1 is the posterior projection and
finite-time entropy bound. The transport step needed for Theorem 2 is
to identify the first-order Gaussian posterior displacement in the
paper's squared Wasserstein metric.

The umbrella build completed 6,785 jobs. Separate kernel replays
passed on the umbrella, `ForwardGaussianSemigroup`, and
`ForwardGaussianL1`. The explicit axiom reports used only standard
axioms, and all 169 frozen locks passed.


### Gaussian posterior and channel information

The Bayes formula is identified with the conditional expectation by
integrating against every measurable test set of the actual
observation. Differentiating its actual density gives the pointwise
Tweedie formula, and the posterior projection identity yields the
Brown distortion formula. The positive-time error is strictly
positive for absolutely continuous sources in positive dimension,
because a posterior graph of zero distortion has Lebesgue-null fibers
and hence joint probability zero. Smooth cutoffs extend the weak
score identity to the translated Gaussian kernel. This proves the
actual smoothed-score conditional projection.

Jensen's inequality bounds the output log-density from below by an
integrable quadratic. The Gaussian kernel determines the conditional
entropy exactly, and the relative-entropy chain rule gives the
finite forward-channel mutual information. All identities use the
variance of the Gaussian noise and nats, including the
(d/2\) factor in the Gaussian entropy. No new literature premise
was added.

**Remaining effort.** Approximately 2,800–5,500 Lean lines. The
shortest remaining path to Theorem 1 is to complete Fisher contraction
and the initial-time limit, then integrate the entropy derivative and
calibrate the Gaussian witness to arbitrary distortion. The first-order
Wasserstein displacement needed by Theorem 2 is independent of the
finite-time channel information calculation.

**Verification.** The umbrella build completed 6,791 jobs.
Individual kernel replays passed on the umbrella,
`ForwardGaussianBayes`, `ForwardGaussianEntropy`, and
`ForwardGaussianSourceScore`. The 107 explicit axiom reports used
only standard axioms. All 169 frozen locks, the numbered-statement
comparison, the standalone source scan, the isolated site build,
and Tectonic checks passed.


### Complete Gaussian smoothing and unconstrained Shannon bound

Lemma 1 and Theorem 1 now have complete Lean statements. The
conditional projection of the weak score loses no energy in the
zero-variance limit. This follows by approximating the source score
by bounded continuous tests on the original source law and using a
common independent standard Gaussian to realize all positive noise
variances. Smoothing the positive-time weak score again and using
the additive-variance law gives monotonicity. Orthogonality yields
the stated Lipschitz error bound with the factor $dL^2t$.

The positive-time entropy derivative and endpoint come from the
two audited Rioul inputs. Lean integrates the derivative using the
proved Fisher bound and recovers the exact entropy difference.
The forward posterior witness yields the finite-time gap. Choosing
a Gaussian variance with a small slack in its quadratic distortion
correction proves the $o(D)$ conclusion for every small distortion
without needing an inverse MMSE function. The Lipschitz case includes
the stated $dL^2t^2/2$ bound and its $O(D_t^3)$ conversion.

The manuscript now justifies strict MMSE positivity by absolute
continuity of the joint Gaussian-channel law and the zero Lebesgue
measure of a reconstruction graph. Theorem 4 now calls the
exponential of the negative quadratic cost the Gibbs kernel. These
clarifications preserve the stated mathematical claims.

| Result | Lean theorem or verified part | Status |
|---|---|---|
| Lemma 1 · Gaussian smoothing and identities | `forwardGaussian_smoothing_paper` | MATCH |
| Lemma 2 · Short-time transport | — | NONE |
| Lemma 3 · Information–transport identity | `information_transport_identity` | MATCH |
| Lemma 4 · Compact smooth gradient approximation | `compact_score_gradient_approximation` | MATCH |
| Lemma 5 · Universal MMSE drift | `sobolev_posterior_drift` | MATCH |
| Theorem 1 · Forward Gaussian gap | `forwardGaussian_slb_paper` | MATCH |
| Theorem 2 · High-rate law | `perceptual_rate_gap_pointwise_converse` proves the pointwise lower coefficient at the actual constrained infimum once it is finite and its gap above the Shannon lower bound vanishes. `pointwise_overhead_to_uniform` gives the uniformization. | NONE |
| Corollary 1 · Gaussian minimality | `gaussian_density_of_fisher_trace_equality` verifies the equality density. The overhead limit remains. | NONE |
| Theorem 3 · Geodesic localization | — | NONE |
| Theorem 4 · Barycenter stationarity | — | NONE |

#### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| `FriedrichsApproximationL2` | H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer, 2011, §9.1, Theorem 9.2, pp. 263–265. [University copy](https://www.math.utoronto.ca/almut/Brezis.pdf#page=280) | Yes. The whole-space $W^{1,2}$ case gives one compactly supported smooth sequence converging in $L^2$ along with all weak derivatives. | Retained and used by Lemmas 1, 4–5 and Theorem 1. |
| `SobolevGradientZeroOnZeroSet` | L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, CRC Press, 1992, §4.2.2, Theorem 4(iv), p. 130. | Yes. Specializes zero-set locality of weak derivatives to the square-root density with weak derivatives in $L^2$. | Retained in the existing Fisher energy bridge. |
| `RioulPositiveTimeDeBruijn` | O. Rioul, “Information Theoretic Proofs of Entropy Power Inequalities,” IEEE Trans. Inf. Theory, 57(1), 2011, Eq. (41b), p. 40. [Published author copy](https://perso.telecom-paristech.fr/rioul/publis/201101rioul.pdf#page=8) | Yes. The independent standard Gaussian has covariance $I_d$, so at variance $t>0$ the derivative for nats is $J(Y_t)/2$. The finite second moment and entropy assumptions are supplied by (A1). | Kept for the positive-time entropy derivative. |
| `RioulGaussianEntropyEndpoint` | Rioul, same article, Lemma 3, Eq. (52), p. 43, and Lemma 1 for the entropy representation of the mutual information. [Published author copy](https://perso.telecom-paristech.fr/rioul/publis/201101rioul.pdf#page=11) | Yes. The independent standard Gaussian meets the second-law moment and entropy assumptions. The entropy difference $h(X+\sqrt{t}G)-h(X)$ is this mutual information. Only its convergence to zero is assumed. | Kept for the zero-time entropy endpoint. |

**Remaining effort.** Approximately 2,200–4,600 Lean lines. Lemma 2
requires the optimal heat transport displacement, its score limit
along a transporting map, and the exact posterior transport bias.
Theorem 2 then needs calibrated constrained witnesses and the
unrestricted near-optimal drift, followed by the existing uniform
comparison. Corollary 1 needs the high-rate coefficients combined
with the verified covariance and linear-score equality proofs.
Theorems 3 and 4 still require the optimal-transport localization
and variation arguments. The hardest remaining step is the passage
from the displacement of the optimal heat map to the squared
posterior transport bias under (A1)–(A2).

**Verification.** `lake build InfoTheory.PaperProofs.RdpFisherWassersteinLaw`
completed 6,815 jobs. Individual `lake env leanchecker` replays passed
on the umbrella and support modules `ForwardGaussianPaperStatements`,
`ForwardGaussianDeBruijn`, `ForwardGaussianFisherControl`,
`ForwardGaussianFisherLimit`, `ForwardGaussianWeakScore`,
`ForwardGaussianSLB`, `ForwardGaussianRate`, `ForwardGaussianWitness`,
`NearInfimalConverse`, and `ForwardGaussianEntropy`. All 121
`#print axioms` reports used only standard axioms, and all 169 frozen
locks matched. Tectonic reported zero errors, undefined citations or
references, and overfull boxes. The standalone-source and isolated
site checks passed.


### Short-time transport and the uniform perceptual rate

Both components of Theorem 2 now have Lean counterparts. The first
component proves the exact pointwise limits for the actual rate
infima and then invokes the existing uniformization. Feasibility at
zero perception and monotonicity in the perception budget supply the
shape hypotheses for the actual overhead. The perfect-perception
coefficient and the uniform zero coefficient above threshold follow
from the same bound. The second component uses the proved
unconstrained $o(D)$ gap and the kernel-checked transport difference
to transfer the posterior drift liminf to the reconstruction law.

Lemma 2 uses the audited heat evolution variational inequality
to bound the squared heat displacement by $t^2J/4$. The manuscript
uses a finite-time continuity-equation bound for the same step.
Combining the heat estimate with the entropy subdifferential and
the derived entropy increment proves the exact limit of the forward
optimal displacement. Compact and uniformly continuous tests give
strong convergence of the smoothed score pulled back by the map.
The posterior identity and the inverse transport recover the other
two limits, including $Q(t)/t^2\to J/4$.

The constraint witness uses the actual Gaussian model and its
interpolating reconstruction. The variance calibration proves
eventual distortion and perception feasibility with independent
positive slack. Perfect perception is enforced exactly by the
return map. The lower side uses the existing near-infimal converse
with changes of variables checked at the same squared budget.

| Result | Lean theorem or verified part | Status |
|---|---|---|
| Lemma 1 · Gaussian smoothing and identities | `forwardGaussian_smoothing_paper` | MATCH |
| Lemma 2 · Short-time transport | `exists_forwardGaussian_optimal_maps` and `forwardGaussian_transport_paper` | MATCH |
| Lemma 3 · Information–transport identity | `information_transport_identity` | MATCH |
| Lemma 4 · Compact smooth gradient approximation | `compact_score_gradient_approximation` | MATCH |
| Lemma 5 · Universal MMSE drift | `sobolev_posterior_drift` | MATCH |
| Theorem 1 · Forward Gaussian gap | `forwardGaussian_slb_paper` | MATCH |
| Theorem 2 · High-rate law | `universal_fisher_wasserstein_overhead`, `universal_fisher_wasserstein_endpoints`, and `near_optimal_unconstrained_drift` | MATCH |
| Corollary 1 · Gaussian minimality | `gaussian_density_of_fisher_trace_equality` verifies the equality density. The overhead limit remains. | NONE |
| Theorem 3 · Geodesic localization | — | NONE |
| Theorem 4 · Barycenter stationarity | — | NONE |

#### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| `FriedrichsApproximationL2` | H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer, 2011, §9.1, Theorem 9.2, pp. 263–265. [University copy](https://www.math.utoronto.ca/almut/Brezis.pdf#page=280) | Yes. The whole-space $W^{1,2}$ case gives one compactly supported smooth sequence converging in $L^2$ along with all weak derivatives. | Retained and used by Lemmas 1, 4–5 and Theorem 1. |
| `SobolevGradientZeroOnZeroSet` | L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, CRC Press, 1992, §4.2.2, Theorem 4(iv), p. 130. | Yes. Specializes zero-set locality of weak derivatives to the square-root density with weak derivatives in $L^2$. | Retained in the existing Fisher energy bridge. |
| `RioulPositiveTimeDeBruijn` | O. Rioul, “Information Theoretic Proofs of Entropy Power Inequalities,” IEEE Trans. Inf. Theory, 57(1), 2011, Eq. (41b), p. 40. [Published author copy](https://perso.telecom-paristech.fr/rioul/publis/201101rioul.pdf#page=8) | Yes. The independent standard Gaussian has covariance $I_d$, so at variance $t>0$ the derivative for nats is $J(Y_t)/2$. The finite second moment and entropy assumptions are supplied by (A1). | Kept for the positive-time entropy derivative. |
| `RioulGaussianEntropyEndpoint` | Rioul, same article, Lemma 3, Eq. (52), p. 43, and Lemma 1 for the entropy representation of the mutual information. [Published author copy](https://perso.telecom-paristech.fr/rioul/publis/201101rioul.pdf#page=11) | Yes. The independent standard Gaussian meets the second-law moment and entropy assumptions. The entropy difference $h(X+\sqrt{t}G)-h(X)$ is this mutual information. Only its convergence to zero is assumed. | Kept for the zero-time entropy endpoint. |
| `AGSQuadraticOptimalMap` | L. Ambrosio, N. Gigli and G. Savaré, *Gradient Flows*, Birkhäuser, first edition, 2005, Theorem 6.2.4, pp. 140–141, with Remark 6.1.6. [First edition](https://www2.stat.duke.edu/~sayan/ambrosio.pdf#page=149) | Yes. The quadratic-cost clause gives existence and uniqueness of the minimizing plan induced by a Borel map for an absolutely continuous initial law. Finite second moments imply the cited cost-integrability conditions. The reverse map and its almost-everywhere inverse relation are derived. | Kept for the optimal map. |
| `AGSLogEntropySubdifferential` | Ambrosio, Gigli and Savaré, same edition, Theorem 10.4.6(b), pp. 261–262, and the equivalent characterization in Eq. (10.1.7), p. 231. [First edition](https://www2.stat.duke.edu/~sayan/ambrosio.pdf#page=270) | Yes. For logarithmic entropy the pressure $L_F(p)$ is $p$. The stated weak gradient $ps$ and $s\in L^2(p\,dx)$ are the source hypotheses. The convexity parameter is zero. The Lean application derives the weak gradient of the actual density from its Sobolev square root. | Kept for the entropy pairing with the optimal displacement. |
| `MatthesMcCannSavareHeatEVI` | D. Matthes, R. J. McCann and G. Savaré, “A Family of Nonlinear Fourth Order Equations of Gradient Flow Type,” Commun. Partial Differ. Equ., 34(11), 2009, Theorem 2.4 and Remark 2.2, Eqs. (2.17)–(2.21). [Author copy](https://www.math.utoronto.ca/mccann/papers/MattesMcCannSavare.pdf#page=12) | Yes. At $\alpha=1/2$ and $\lambda=0$ the flow evolves with half the negative entropy and solves $\partial_t p=(1/2)\Delta p$, with Gaussian variance $t$. The Lean statement uses their right upper derivative inequality with finite-entropy comparison laws. | Kept for the heat-flow derivative bound. |


#### Remaining effort

| Result | Lean lines | Infrastructure still needed | Hardest step |
|---|---:|---|---|
| Corollary 1 | 200–400 | Smooth multivariate Gaussian density with arbitrary positive definite covariance and its source-regularity wrapper | Identify the Gaussian reference as an (A1)–(A3) source with exact Fisher trace and centered covariance. |
| Theorem 3 | 700–1,400 | Comparing displacement fields in a common source law and deriving exact interpolant localization | Lift the compact-test drift to strong convergence of optimal transport fields, then use the sharp near-optimal distortion and perception budgets simultaneously. |
| Theorem 4 | 450–850 | Kernel posterior under the exponential tilt, one-dimensional monotone transport, and barycentric interpolation | Derive strict posterior monotonicity from the likelihood-ratio condition and verify the resulting comonotone plan. |

**Remaining effort.** Approximately 1,350–2,650 Lean lines.

#### Verification

`lake build InfoTheory.PaperProofs.RdpFisherWassersteinLaw` completed
successfully (6,833 jobs). `lake env leanchecker` exited zero separately
for the umbrella and all twelve changed support modules
(`ForwardGaussianFisherControl`, `ForwardGaussianFisherLimit`,
`PosteriorTransportDrift`, `ForwardGaussianBudgetLimit`,
`ForwardGaussianDisplacement`, `ForwardGaussianPointwiseRate`,
`ForwardGaussianRDPWitness`, `ForwardGaussianTransport`,
`ForwardGaussianTransportBias`, `ForwardGaussianTransportScore`,
`ForwardGaussianTransportTests`, and `NearOptimalRateDrift`).
The umbrella's axiom guard passed and 133 separate `#print axioms`
reports listed only `propext`, `Classical.choice`, and `Quot.sound`.
`python3 scripts/verify_proof.py --check-lock` passed (169 files).
`tectonic -X compile main.tex --keep-logs` exited zero with no errors,
undefined references or citations, or overfull boxes. An isolated
`python3 build.py` run passed.

### Fixed-covariance comparison and Lagrangian stationarity

The Gaussian comparator is now an actual probability measure. Its
positive definite precision gives an integrable quadratic envelope,
finite moments and finite entropy. The smooth square root has its
distributional gradient, reflection fixes its mean, and the weak-score
mixed moment determines its covariance. The full Gaussian comparison
uses the two actual constrained rates at the same budget. It includes
the equality criterion below the Gaussian threshold and the separation
between the two thresholds. The strictly positive limit of the
normalized overhead gives the asserted `Θ(D)` behavior.

For the stationarity equation, a deterministic update to the weighted
posterior mean and source-return map cannot increase mutual information.
Conditional orthogonality and the original optimal coupling bound the
new quadratic terms. Completing the square shows that a minimizer
must already equal this deterministic update. The proof includes
zero perception multiplier and does not divide by that multiplier.

The proof of Theorem 3 previously attributed
$I(X;Y_{D/d}) - R_{\mathrm{SLB}}(D) = o(D)$ to Theorem 1. The actual
first-order gap at this variance is $D J(X)/(2d) + o(D)$. The revised
manuscript uses the short-time forward transport to get the compact-test
limits and the sharp cost upper bound for the smooth endpoint. These
identify the smooth endpoint's optimal displacement in $L^2$ and
recover the asserted McCann comparison. The numbered statement is
unchanged. The formalization of this localization remains in progress.

| Result | Lean theorem or verified part | Status |
|---|---|---|
| Lemma 1 · Gaussian smoothing and identities | `forwardGaussian_smoothing_paper` | MATCH |
| Lemma 2 · Short-time transport | `exists_forwardGaussian_optimal_maps`, `forwardGaussian_transport_paper` | MATCH |
| Lemma 3 · Information–transport identity | `information_transport_identity` | MATCH |
| Lemma 4 · Compact smooth gradient approximation | `compact_score_gradient_approximation` | MATCH |
| Lemma 5 · Universal MMSE drift | `sobolev_posterior_drift` | MATCH |
| Theorem 1 · Forward Gaussian gap | `forwardGaussian_slb_paper` | MATCH |
| Theorem 2 · High-rate law | `universal_fisher_wasserstein_overhead`, `universal_fisher_wasserstein_endpoints`, `near_optimal_unconstrained_drift` | MATCH |
| Corollary 1 · Gaussian minimality | `gaussian_minimal_high_rate_overhead`, with the constructed reference in `gaussianReference_regular` | MATCH |
| Theorem 3 · Geodesic localization | No complete Lean theorem yet | NONE |
| Theorem 4 · Barycenter stationarity | `rdp_lagrangian_barycenter_stationarity` proves the arbitrary-dimensional equation. The scalar Gibbs and exact McCann conclusion remains. | NONE |

#### Cited hypotheses audit

The seven entries in the preceding audit remain unchanged. This
checkpoint introduces no cited premise. The fixed-covariance proof
reuses the audited inputs of the high-rate law and verifies the
Gaussian reference directly. The stationarity equation uses the
optimal return map already quantified in Theorem 4.

#### Remaining effort

| Result | Lean lines | Infrastructure still needed | Hardest step |
|---|---:|---|---|
| Theorem 3 | 700–1,400 | Compact-test pairing and Hilbert energy transfer on optimal maps from a common source | Combine the near-optimal bias and perception bounds for every constrained family, and identify the optimal smooth and unconstrained displacements at the same scale. |
| Theorem 4 | 230–430 | Actual regular conditional law and order of one-dimensional optimal plans | Turn the almost-everywhere Gibbs likelihood ratios into a strictly increasing posterior version on a full-measure set, then identify the exact interpolating marginal. |

**Remaining effort.** Approximately 930–1,830 Lean lines.

#### Verification

`lake build InfoTheory.PaperProofs.RdpFisherWassersteinLaw` completed
successfully (6,837 jobs). `lake env leanchecker` exited zero separately
for the umbrella and the support modules `GaussianReferenceSource`,
`GaussianScoreEquality`, and `RdpBarycenterStationarity`. The axiom
guard passed, and all 136 `#print axioms` reports listed only
`propext`, `Classical.choice`, and `Quot.sound`.
The frozen-statement check passed for 169 files. Tectonic compiled
`main.tex` with zero errors, undefined references or citations, and
overfull boxes. An isolated site build also passed.

### Exact one-dimensional Gibbs barycenter

The scalar part of Theorem 4 is now formalized. The hypothesis uses the
actual regular conditional source law of the reconstruction. Its common
support and the almost-everywhere pairwise ratio are the conditions in the
manuscript. Fubini's theorem chooses a reference posterior. Lean proves that
positive exponential tilts invert and compose, and that positive-slope
tilting strictly increases the finite first moment of a non-degenerate
law. The reference posterior therefore gives strict monotonicity on a
single set of full reconstruction measure. A separate proof verifies
monotonicity of the support of the resulting posterior and transport
coupling. Its true quadratic optimality and the stationarity equation
yield the exact interpolating law.

The earlier wording of Theorem 4 implied strict monotonicity at every
real reproduction point, although the conditional distribution is
defined up to null sets and its Gibbs ratio holds almost everywhere.
The revised statement explicitly specifies a strictly increasing
version on a set of full reconstruction measure. The exact
interpolation conclusion is unchanged.

| Result | Lean theorem or verified part | Status |
|---|---|---|
| Lemma 1 · Gaussian smoothing and identities | `forwardGaussian_smoothing_paper` | MATCH |
| Lemma 2 · Short-time transport | `exists_forwardGaussian_optimal_maps`, `forwardGaussian_transport_paper` | MATCH |
| Lemma 3 · Information–transport identity | `information_transport_identity` | MATCH |
| Lemma 4 · Compact smooth gradient approximation | `compact_score_gradient_approximation` | MATCH |
| Lemma 5 · Universal MMSE drift | `sobolev_posterior_drift` | MATCH |
| Theorem 1 · Forward Gaussian gap | `forwardGaussian_slb_paper` | MATCH |
| Theorem 2 · High-rate law | `universal_fisher_wasserstein_overhead`, `universal_fisher_wasserstein_endpoints`, `near_optimal_unconstrained_drift` | MATCH |
| Corollary 1 · Gaussian minimality | `gaussian_minimal_high_rate_overhead`, `gaussianReference_regular` | MATCH |
| Theorem 3 · Geodesic localization | No complete Lean theorem yet | NONE |
| Theorem 4 · Barycenter stationarity | `rdp_lagrangian_barycenter_stationarity`, `rdp_scalar_gibbs_barycenter` | MATCH |

#### Cited hypotheses audit

The prior seven audited inputs are unchanged. This proof adds only the
following published characterization.

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| `SantambrogioQuadraticMonotoneSupport` | F. Santambrogio, *Optimal Transport for Applied Mathematicians*, Birkhäuser, 2015, Lemma 2.8 and Theorem 2.9, condition (2.2), doi:10.1007/978-3-319-20828-2. [Author copy, pp. 56–57](https://math.univ-lyon1.fr/~santambrogio/OTAM-cvgmt.pdf) | Yes. Strict convexity holds for the squared cost. The same finite optimal value is explicit. The comparison is on the topological support of the actual probability plan, with the real line reindexed by the one-coordinate product. | Kept. Monotonicity of the actual Gibbs posterior and the monotone support of the constructed plan are proved in Lean. |

**Remaining effort.** Theorem 3 is the only open row. Approximately
700–1,400 lines of Lean including the transport-field support undergoing
validation. The hardest remaining assembly uses both actual quadratic
budgets to identify the normalized reproduction field and then
applies the same compact-test identification to the two endpoint
optimal maps.

#### Verification

`lake build InfoTheory.PaperProofs.RdpFisherWassersteinLaw` passed
(6,853 jobs). Independent `lake env leanchecker` invocations passed for
the umbrella and `RdpOneDimensionalBarycenter`,
`RdpOneDimensionalTransport`, and `RdpPosteriorTilt`. The umbrella
guard passed and the 141 `#print axioms` reports listed only the three
standard axioms. The frozen-statement check passed for 169 files.
Tectonic reported zero errors, undefined references or citations, and
overfull boxes. The isolated site build passed.

### Geodesic localization and final numbered-result coverage

Theorem 3 now matches the actual finite-information rate and the
quadratic-cost perception budget. The proof transports the posterior
mean through a source-to-reproduction optimal map. This gives the
actual posterior law with the actual conditional bias cost from
Lemma 3. The two sharp cost bounds and the compact-test drift from
Lemma 5 identify the constrained reproduction field in the common
source's real Hilbert space. The score field and the smooth
forward-MMSE interpolant have the same strong limit. The optimal map
to the smooth MMSE marginal has the same compact-test limits and
no greater transport energy, which identifies the exact McCann
interpolant. For the additional unconstrained family, the assumed
sharp drift and its $o(D)$ rate gap give the full score field, and
multiplying it by the interpolation weight gives the same limit.
Each marginal comparison uses the quadratic cost of a common-source
coupling and gives the stated $o(D)$ Wasserstein distance.

The Fix–Rose discussion now distinguishes the scalar discreteness
theorem from the vector support result. The published Rose article
is the author's journal copy, IEEE Trans. Inf. Theory, 40(6), 1994,
Theorem 3 on p. 1943 and Section V on pp. 1946–1947.
[Published author copy](https://web.ece.ucsb.edu/publications/rose/pubs/pub50-T-IT94.pdf#page=5)
The experiments describe proximity at the plotted resolution and
over the tested distortions. They no longer attribute exact smoothness
of an optimal marginal to an active perception constraint. The remark
at the critical budget now states the $o(D)$ rate overhead for the
infimum from Theorem 2. The earlier claim that the uncalibrated
posterior at variance $D/d$ itself gives that rate is false even for
a non-degenerate scalar Gaussian, where the posterior is an invertible
linear transformation of the observation and its gap has a positive
term of order $D$. These corrections preserve every numbered claim.

| Result | Lean theorem or verified part | Status |
|---|---|---|
| Lemma 1 · Gaussian smoothing and identities | `forwardGaussian_smoothing_paper` | MATCH |
| Lemma 2 · Short-time transport | `exists_forwardGaussian_optimal_maps`, `forwardGaussian_transport_paper` | MATCH |
| Lemma 3 · Information–transport identity | `information_transport_identity` | MATCH |
| Lemma 4 · Compact smooth gradient approximation | `compact_score_gradient_approximation` | MATCH |
| Lemma 5 · Universal MMSE drift | `sobolev_posterior_drift` | MATCH |
| Theorem 1 · Forward Gaussian gap | `forwardGaussian_slb_paper` | MATCH |
| Theorem 2 · High-rate law | `universal_fisher_wasserstein_overhead`, `universal_fisher_wasserstein_endpoints`, `near_optimal_unconstrained_drift` | MATCH |
| Corollary 1 · Gaussian minimality | `gaussian_minimal_high_rate_overhead`, `gaussianReference_regular` | MATCH |
| Theorem 3 · Geodesic localization | `geodesic_localization_paper`, `geodesic_localization_unconstrained_reference` | MATCH |
| Theorem 4 · Barycenter stationarity | `rdp_lagrangian_barycenter_stationarity`, `rdp_scalar_gibbs_barycenter` | MATCH |

#### Cited hypotheses audit

The seven earlier audited inputs and
`SantambrogioQuadraticMonotoneSupport` remain as specified in the
preceding audits. Theorem 3 introduces no cited premise. Its
quadratic optimal maps use the previously audited Ambrosio–Gigli–Savaré
Theorem 6.2.4. The paper's statement is for the information rate infimum.
The proof encodes that same feasible-set infimum after subtracting the
source's Shannon lower bound, which cancels from every near-optimal
rate difference. The experiments are non-certifying illustrations.
No numbered result depends on numerical evidence.

**Remaining effort.** No numbered result remains open in Lean. The
independent coordinator replay and fresh referee pass remain pending.

#### Verification

`lake build InfoTheory.PaperProofs.RdpFisherWassersteinLaw` completed
successfully (6,879 jobs). `lake env leanchecker` exited zero
separately for the umbrella and the twelve changed support modules
`CompactTransport`, `RdpLocalizationCoordinates`,
`RdpLocalizationCoupling`, `RdpLocalizationFamilies`,
`RdpLocalizationHilbert`, `RdpLocalizationInterpolation`,
`RdpLocalizationPosteriorBudget`, `RdpLocalizationRdpField`,
`RdpLocalizationScore`, `RdpLocalizationSmoothEndpoint`,
`RdpLocalizationTargets`, and `RdpLocalizationTestPairing`.
The umbrella guard passed and all 157 separate `#print axioms`
reports listed only `propext`, `Classical.choice`, and `Quot.sound`.
`python3 scripts/verify_proof.py --check-lock` passed for 169 files.
`tectonic -X compile main.tex --keep-logs` passed with zero errors,
undefined references or citations, and overfull boxes. The
manuscript has one formal verification remark, all 29 bibliography
entries are cited, and the isolated site build passed.
