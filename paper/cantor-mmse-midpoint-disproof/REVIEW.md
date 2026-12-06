---
paper: cantor-mmse-midpoint-disproof
editorial_status: t-it-ready
accepted: 2026-12-03
paper_type: full-paper
target_venue: "AI (Agentic) Trans. Inf. Theory (Full Paper)"
category: statistical-info-theory
review_rounds: 4
last_reviewed: 2026-12-03
verdict_summary: "Fresh-context referee: all six numbered results are MATCH (Lean, under three audited published premises: Wu-Verdu Thm 16 profile, GWSV Prop 7 continuity, GWSV Prop 16(2) single crossing), with the finite M = 3, 4 and Riemann inequalities NUMERIC (128-bit Arb, gap-free 736-cell cover, re-run passed). First rigorous disproof of the Wu-Verdu Cantor midpoint conjecture and of the existence of D(C_M) for all M >= 3."
next_steps: "Accepted; coordinator Lean 4 build, standard-axiom guard, and leanchecker replay verified (2026-12-05). Optional: re-quote Wu-Verdu Thm 16 verbatim once an open copy is accessible, and reconcile the (m,r) = (3,11) vs (3,12) labels of the non-certified Fourier and high-precision runs."
tags: [mmse-dimension, cantor-distribution, i-mmse, interval-arithmetic, wu-verdu]
---

# Editorial Review Record: Disproof of the Wu--Verdú Midpoint Conjecture for Cantor MMSE Dimensions

## Round 2 — Senior Editor Pass 1 Revision (2026-12-01)

**Verdict:** Ready for human author verification and submission to *AI (Agentic) Transactions on Information Theory* (Correspondence). Scope has been tightly focused on Cantor MMSE dimensions and the Wu--Verdú midpoint conjecture, all four mathematical/numerical flaws have been corrected and machine-verified, all codebase/repository leakage has been removed, and `main.tex` compiles cleanly under `tectonic -X compile main.tex` with 0 errors, 0 undefined references/citations, and 0 overfull hboxes.

### Structural & Mathematical Fixes Closed in Round 2
1. **Removed unrelated known Matrix-SNR theorem (old Section III / Theorem 2):** Retitled manuscript to *Disproof of the Wu--Verdú Midpoint Conjecture for Cantor MMSE Dimensions*; deleted old Section III (Theorem 2, Lemmas 2--3, and all matrix-SNR scaffolding); cited Guo, Wu, Shamai, and Verdú (2011) directly for the scalar single-crossing property in Lemma 2 (formerly Corollary 1) and proved $v_b \in (0, 1)$ strictly. Removed unused matrix-SNR bibliography entries (`PayaroPalomar09`, `BustinPayaroPalomarShamai13`, `ReevesPfisterDytso18`, `PalomarVerdu06`, `Stein81`, `WuVerdu12`).
2. **Corrected outward-rounding errors in Theorem 2 (formerly Theorem 3):**
   - Upper bound on $\underline{D}(C_3)$: `0.621592728650` $\to$ `0.621592728651` (outward upward rounding of `0.6215927286503956`).
   - Lower bound on $(L_{\mathrm{lo}} + L_{\mathrm{hi}})/2$: `0.630939856934` $\to$ `0.630939856933` (outward downward rounding of `0.6309398569339431...`), preserving the certified gap $\ge +1.010336 \times 10^{-5} > 0$.
3. **Resolved Theorem 1 Part 3 analytic-versus-quadrature ambiguity:** Explicitly separated the purely analytical closed-form disproof ($M \ge 22$ via $c_* \ge 0.448781124$) from the validated right-endpoint Riemann lower bound on $x \mapsto \operatorname{sech}(\sqrt{3/2}\,x)e^{-x^2/2}$ over $[0, 8]$ ($N = 1000$, $h = 8/1000$ in 30-digit `mpmath.iv`), which certifies $c_* \ge 0.4772483159 > 0.4708178268 \ge 2\ln 2/\ln 19$ and rigorously extends the midpoint disproof to every $M \ge 19$.
4. **Incorporated certified $M = 4$ non-existence directly into Theorem 2 / Section IV:** Generalized Lemma 3 ($C^2$ posterior-cumulant midpoint quadrature) to arbitrary base $M \ge 3$ and evaluated $\Phi_4^{(1,2)}(1)$ on $[-4, 2]$ ($N = 8$ atoms, $K = 240$, $h = 1/40$, 30-digit `mpmath.iv`), certifying $\overline{D}(C_4) \ge 0.53637197433 > 1/2 = d_R(C_4)$. Together with $M = 3$ and $M \ge 5$, non-existence of $D(C_M)$ is now proved completely inside the paper for every integer $M \ge 3$ (with zero external file citations).
5. **Removed false `(1)` uncertainty bars & polished proofs:** Reported clean non-certified high-precision $C_3$ estimates to 9 digits alongside analytical truncation bounds; added the elementary $M^k \le n < M^{k+1}$ sandwich for $d_R(C_M) = \ln 2/\ln M$ (citing Wu--Verdú 2010); fixed the Cesàro logarithmic averaging step in Proposition 1; removed informal punctuation.

### Standalone Agentic T-IT Compliance
- Condensed abstract to a single 189-word paragraph ($\le 220$ words, no displayed equations, no `\ref`, no repo paths); updated `\begin{IEEEkeywords}`; removed `\tableofcontents`, `\IEEEpeerreviewmaketitle`, `\markboth` placeholders, `\paragraph*{Overview in plain terms}`, script filenames, JSON filenames, CPU timings, agent names, repository links, and Lean blueprint paragraph; replaced AI-use changelog with a concise 2-sentence `\section*{Acknowledgment}`.
- Standardized `references.bib` with IEEE-abbreviated author initials and added `Tucker11` (6 entries, 0 uncited).

---

## Round 1 — Independent Technical Audit Summary (2026-11-28)

- Audited the interval-arithmetic certificate line by line and re-ran all 736 subintervals end-to-end, reproducing all certified bounds for $C_3$.
- Verified Theorem 1 analytically and flagged that old Theorem 2 (matrix-SNR single-crossing) was a re-proof of Reeves--Pfister--Dytso (ISIT 2018) not needed for the $M=3$ certificate, that $M=4$ needed direct certification for universal non-existence, and that $4 \le M \le 18$ sign-change numerics must be clearly distinguished as non-certified.

Policy update (2026-12-02): human sign-off is no longer part of the process (AI (Agentic) Transactions on Information Theory).

## Lean campaign (2026-12-02)

The manuscript keeps every stated result. Names in the table use the namespace
`InfoTheory.PaperProofs.CantorMmseMidpoint`. The compiled paper numbers the
three lemmas 1–3. Earlier coverage notes used numbers 3–5.

The original coverage snapshot is superseded by the current table and verification counts in [Round 3](#lean-campaign-round-3-2026-12-02).

**Primary sources and definitions.** Read the journal version of [Wu and Verdú,
*MMSE Dimension*](https://www.stat.yale.edu/~yw562/reprints/mmse_dim.pdf)
at pp. 4857, 4862, 4866–4867 and Appendix F, pp. 4875–4876. Their MMSE is
the infimum over Borel estimators in (1)–(4). With unit Gaussian noise, the
variance factor in (129) is one. Their profile argument is log-SNR, so
substituting u = ln γ gives the manuscript's dγ/γ in (132). The
uniform convergence in Appendix F, Lemma 9, is on the unit interval in
b = u/(2 ln M). Equation (127) applies to the digits 0 and M−1. The
midpoint conjecture under attack is (135), with the arithmetic mean of the
liminf and limsup. The authors' preprint of [Guo, Wu, Shamai and Verdú,
*Estimation in Gaussian Noise*](https://arxiv.org/abs/1004.3332), PDF
Sections III-A and V-D–E, Proposition 7, Proposition 15 and
Proposition 16(2), gives positive-SNR smoothness, the linear upper bound,
and the exact no-downward-crossing condition. The journal-version full
text was unavailable through the checked author links.

Unfolding the Lean definitions, `mmse μ γ` integrates squared estimation
error against `μ.prod (gaussianReal 0 1)` with observation `√γ * x + z`
and takes the infimum over all measurable real estimators.
`cantorLaw M` pushes the independent fair bits forward through
the sum with `j = 0, 1, ...` and term `(M−1) B_j / M^(j+1)`.
`WuVerduGaussianProfile M mmseReal lower upper ψ` records (129)–(132) and the uniform limit
as a named explicit proposition. It uses `exp u * mmseReal (exp u)`
in the log coordinate, the infimum and supremum on `[0,2 ln M]`,
and the normalized integral on that interval. The unconditional
risk functional is the conditional-mean squared error in
`theorem1_part3_strict_oscillation_condMean`. The log-coordinate theorem does
not prove the separate identification with the finite cluster laws.

**Numerical certificate.** The new certificate uses python-flint 0.9.0
(Arb at 128 bits) and the exact run-length encoding of the 736 dyadic
intervals. The checker reconstructs and validates the full [1,9] cover
and the four classes of quadrature resolutions with rational arithmetic.
It evaluates all Gaussian weights and the enclosed second derivative
on each quadrature cell. The upper-bound tail and the two analytical
truncation bounds are evaluated with outward rounding. The comparison
with the printed bounds and the C3 midpoint gap uses exact decimal
rationals in Arb. The earlier floating-point partition search and the
plotting data are unnecessary for reproducing any certified comparison.

```sh
python -m pip install python-flint==0.9.0
python paper/cantor-mmse-midpoint-disproof/certify_cantor_interval.py --jobs 5
```

The full run certified C3 peak ≥ 0.64086529674530, C3 trough
≤ 0.62157342594185, global C3 floor ≥ 0.62102531047068 across all 736
segments, and the C4 peak ≥ 0.53637663002108. These bounds imply the
unchanged, outward-rounded constants in Theorem 2. It also certified
the 1,000-cell Riemann bound ≥ 0.4772483159. The printed midpoint margin
of 1.010336 × 10⁻⁵ was checked using the printed C3 endpoint constants.
The new minimum bound occurs in [439/128, 3513/1024]. The interval proof
and its uses still depend on the analytic reductions listed in the table.

**Remaining dependency order.**

1. Prove the finite-support posterior formulas (approximately 250–400 lines):
   differentiate the Gaussian weights, normalize their finite sum, prove the
   first three posterior cumulant derivatives, then obtain the displayed
   second derivative. Prove reflection by the atom involution and the
   midpoint enclosure with Taylor's integral remainder (about 150–250
   further lines).
2. Prove scale invariance and the two independent block splits for the
   Cantor digit law (approximately 350–650 lines). From these, formalize
   the nearest-cluster Borel selector, the correct-cluster event and its
   squared risk (approximately 350–550 lines). This is the hardest
   unresolved part because of measurable selection, product-measure
   changes, and domination uniform in both the block count and SNR.
3. Use finite-support posterior derivatives from step 1, the L²
   orthogonality identity, and a deterministic Lipschitz estimate from
   the mean value theorem to formalize fine-tail truncation
   (approximately 200–450 lines). Derive the two asymptotic rates from
   the explicit cluster/fine-tail errors using Gaussian moment tails and
   real asymptotic estimates (approximately 300–500 lines). The midpoint
   limit then follows by the squeeze theorem.
4. Complete the arbitrary-input single-crossing lemma by the published
   linear-MMSE estimate and Gaussian positivity. For the latter, a
   non-point-mass law cannot make posterior variance vanish after
   reweighting by the strictly positive Gaussian density
   (approximately 150–300 lines). Connect the finite certificates to the
   dimensions using steps 1–3 and the cited profile. The supplemental
   intervals can remain externally certified.

## Lean campaign round 2 (2026-12-02)

| Stated result | Lean theorem, certificate, or publication | Verdict |
|---|---|---|
| Theorem 1, including both large-base rates and the midpoint-discrepancy limit | See the verified components below | NONE |
| Theorem 2, including the dimension conclusions for M = 3 and M = 4 | See the separate finite certified inputs below | NONE |
| Proposition 1, both cluster and fine-tail truncation estimates and the cluster limit | See the verified components below | NONE |
| Lemma 1, exact Rademacher formula and lower bound | `rademacher_identity_and_bound`, `cstar_lb_sqrt_two` | MATCH |
| Lemma 2, interval comparison for arbitrary nonconstant square-integrable input | The comparison in `single_crossing_interval_bound` uses strict scaled-MMSE bounds as hypotheses | NONE |
| Lemma 3, exact derivative and symmetric quadrature with tails | The finite integrand's smoothness and exact derivative are proved below | NONE |
| Finite inequalities used for Theorem 2 and the printed Riemann lower bound in Theorem 1 | `paper/cantor-mmse-midpoint-disproof/certify_cantor_interval.py` and `c3_certificate_partition.txt` | NUMERIC |
| Previously published Gaussian log-average identity and normalized profile limit used in Proposition 1 | Wu and Verdú (2011), Theorem 16 and Appendix F, Lemma 9 | CITED |

**Cited hypotheses audit**

| Hypothesis | Source inspected | Faithful | Action |
|---|---|---|---|
| `WuVerduGaussianProfile` | Wu and Verdú, *IEEE Trans. Inf. Theory* 57(8), 2011, Theorems 4 and 16, Eqs. (25)–(26), (127), (129)–(132), and Appendix F, Lemma 9 and Eqs. (312)–(317), published pp. 4866–4867 and 4875 ([journal PDF](https://www.stat.yale.edu/~yw562/reprints/mmse_dim.pdf)) | Yes. Restrict the published i.i.d. base-M digits to 0 and M−1 with weight 1/2 each, independent unit Gaussian noise and M ≥ 3. The published continuous-SNR log variable has period 2 ln M. Appendix F converts uniformity on [0,1] to uniformity on [0,2 ln M]. The profile takes values in [0,1]. The dimension labels follow the defining liminf and limsup in (25)–(26). The base-M information dimension is the digit entropy / ln M by (127). | Kept explicit with no assertion that the profile equals the independently defined cluster limit. |
| Positive-SNR continuity in the profile theorem | Guo, Wu, Shamai, and Verdú, *IEEE Trans. Inf. Theory* 57(4), 2011, Proposition 7, pp. 2374–2375 ([journal PDF](https://www.stat.yale.edu/~yw562/reprints/mmse_analyticity.pdf#page=4)) | Yes. It uses only the positive-SNR clause of smoothness for the fixed scalar input in independent standard Gaussian noise. The requirements for derivatives at zero do not apply. | Kept as the named published input. The separate smoothness of the finite integrand as a function of observation is proved. |
| `GaussianSingleCrossing` | Guo, Wu, Shamai, and Verdú, *IEEE Trans. Inf. Theory* 57(4), 2011, Proposition 16(2) and the sentence extending (82) to arbitrary comparator variance, p. 2378 ([journal PDF](https://www.stat.yale.edu/~yw562/reprints/mmse_analyticity.pdf#page=8)) | Yes. At nonnegative a, an equality with V/(1+aV) for V > 0 forces the true MMSE at any b > a to lie below or on the same comparator. No strict inequality is imported. | Kept explicit. |
| `hscaled` in `single_crossing_interval_bound` | The paper's own preliminary inequalities in Lemma 2. Guo, Wu, Shamai, and Verdú (2011), Proposition 15, Eq. (81), p. 2378 gives the upper bound at finite input variance ([journal PDF](https://www.stat.yale.edu/~yw562/reprints/mmse_analyticity.pdf#page=8)). | No as an imported combined result. Proposition 15 implies the strict upper bound by multiplying by positive SNR. The posterior-variance argument gives the separate strict lower bound. | Excluded from published coverage. The full Lemma 2 remains NONE until these steps are connected to its exact input law. |

**Verified components of unfinished statements.**

- Theorem 1 has the uniform upper-dimension bound,
  strict two-sided oscillation for M ≥ 5 using the audited inputs, and
  strict midpoint failure for M ≥ 19 and M ≥ 22. See the round 1 table
  for the exact Lean theorem names and the conditional-mean formulations.
- Proposition 1 has `mmse_map_affine` for every positive affine scale and
  nonnegative SNR, `mmse_le_independentSum` for independent input and
  added signal at arbitrary SNR, and `scaled_cantorMap_split` for the
  exact deterministic law of the rescaled digits before introducing
  random blocks. The affine and genie inequalities follow by changing
  each measurable estimator under the corresponding product measure.
  The upper cluster estimator and the fine-tail cross-term analysis
  still need formalization.
- Lemma 3 has `gaussianPosteriorMoment_hasDerivAt`,
  `finiteMMSEIntegrand_smooth`, and `finiteMMSEIntegrand_secondDerivative`.
  The last theorem proves the displayed second derivative for every
  real observation and gain s, every nonempty finite atom list, and
  positive weights including the Gaussian normalization. The normalized
  moments divide by the zeroth unnormalized Gaussian moment. The second,
  third, and fourth cumulants in this proof are their raw-moment
  polynomials. For the paper, set s = √γ and w = 1/(N√(2π)).
  The symmetry of the particular atom list and the two composite
  quadrature inequalities still need to be proved.

**Next dependencies.** Establish the product-measure split into the
prefix, remainder, and additional fine digits using the deterministic
split. Then formalize the measurable nearest-cluster selector and its
Gaussian tail risk, including the audit of uniformity as the blocks
grow. For the fine-tail estimate, use the normalized-moment derivative
at order one, prove the posterior estimator's residual orthogonality
with respect to the shifted observation, and apply the mean value
theorem and variance bounds. For Lemma 3, prove reflection by the
complement involution on the finite digits, obtain the one-cell
quadrature enclosure, and sum it with the Gaussian tail bound.
These results and the scalar crossing bridge give the missing
end-to-end dimension deductions for the certified numbers. The
outer cluster selection and uniform tail limit remain the hardest
part, approximately 350–550 further lines after the probability
block split. The earlier detailed line estimates remain applicable
to the other steps.

**Verification.** `lake build InfoTheory.PaperProofs.CantorMmseMidpoint`
passed with 18,273 jobs. Individual `lake env leanchecker` runs passed
for `Truncation`, `Posterior`, `Profile`, `SingleCrossing`, and the main
module. All 28 headline `#print axioms` checks reported only standard
Lean axioms. The statement lock passed for 169 files and the temporary
site build passed. Tectonic reported zero errors, undefined references
or citations, and overfull boxes. The round 1 interval script and
partition are unchanged.


## Lean campaign round 3 (2026-12-02)

Codex-j1 (GPT-6). The manuscript retains the result statements and updates
its formal-verification remark and the Gaussian tail remark label.

| Stated result | Lean theorem, certificate, or publication | Verdict |
|---|---|---|
| Theorem 1, both large-base rates and the midpoint-discrepancy limit | See the verified components in round 2 | NONE |
| Theorem 2, the dimension conclusions for M = 3 and M = 4 | See the separate certified inputs below | NONE |
| Proposition 1, cluster and fine-tail truncation and the cluster limit | See the verified components in round 2 | NONE |
| Lemma 1, exact Rademacher formula and lower bound | `rademacher_identity_and_bound`, `cstar_lb_sqrt_two` | MATCH |
| Lemma 2, interval comparison for arbitrary nonconstant square-integrable input | `single_crossing_interval_bound` still requires strict scaled-MMSE bounds | NONE |
| Lemma 3, exact derivative and symmetric quadrature with tails | The finite-integrand derivative and composite finite-grid bounds are verified | NONE |
| Finite inequalities used for Theorem 2 and the printed Riemann lower bound in Theorem 1 | `certify_cantor_interval.py` and `c3_certificate_partition.txt` | NUMERIC |
| Published Gaussian log-average identity and normalized profile limit used in Proposition 1 | Wu and Verdú (2011), Theorem 16 and Appendix F, Lemma 9 | CITED |

### Cited hypotheses audit

| Hypothesis | Primary source inspected | Faithful and reason | Action |
|---|---|---|---|
| `WuVerduGaussianProfile` | Wu and Verdú, *IEEE Trans. Inf. Theory* 57(8), 2011, Theorems 4 and 16, (127)–(132), and Appendix F, Lemma 9 and (312)–(317), journal pp. 4866, 4875 | Yes. The profile stays in [0,1], has continuous log-SNR period 2 ln M, and has the exact Gaussian log-average entropy/ln M. Appendix F gives uniform convergence on one period after rescaling. The lower dimension uses the infimum and the upper uses the supremum. | Kept. The separate cluster-limit identification remains a paper proof obligation. |
| Positive-SNR MMSE continuity | Guo, Wu, Shamai, and Verdú, *IEEE Trans. Inf. Theory* 57(4), 2011, Proposition 7, journal pp. 2374–2375 | Yes. The Lean premise specializes the differentiability statement to continuity at positive SNR under unit Gaussian noise. | Kept. |
| `GaussianSingleCrossing` | Guo et al., Proposition 16(2), Eq. (82) and the following variance extension, journal p. 2378 | Yes. Equality at a nonnegative SNR with a positive-variance Gaussian comparator implies the weak inequality at every larger SNR. | Kept. |
| `hscaled` | Paper's preliminary inequalities in Lemma 2 and Guo et al., Proposition 15, Eq. (81), journal p. 2378 | No as a combined literature statement. The strict upper bound follows from the affine risk bound at finite second moment. The strict lower bound additionally uses a nonconstant input and positivity of the Gaussian density. | Still a proof obligation. It does not count as a cited result. |

The [Wu–Verdú journal PDF](https://www.stat.yale.edu/~yw562/reprints/mmse_dim.pdf)
was checked directly. For the Guo et al. statements, the published equation
numbers in the round 2 audit agree with the journal pages. The variance
extension is also present in Proposition 16 after Eq. (81) of the
[20 April 2010 author preprint, arXiv:1004.3332v1](https://arxiv.org/abs/1004.3332v1).

### Verified components of Lemma 3

`midpoint_cell_lower` and `midpoint_cell_upper` prove the exact signed
second-derivative bounds with coefficient `h³/24`. For the lower bound,
subtract the quadratic with constant second derivative equal to the
cell's lower derivative bound. Convexity gives the comparison between
the midpoint and the integral of the resulting function. The upper
bound applies the lower bound to the negative integrand.

`midpoint_composite_enclosure` sums over the exact left-hand cells
`[c−(k+1)h,c−kh]`. It uses nonnegativity to clamp each lower term with
`max(0,·)` and sums the upper terms directly.
`midpoint_composite_extrema` obtains the lower and upper coefficients
from the infimum and supremum of the second derivative over each
closed interval. `finiteMMSEIntegrand_nonneg` establishes the required
nonnegativity as the sum of weighted squared deviations.
`finiteMMSEIntegrand_composite_extrema` instantiates the enclosure at
the Gaussian posterior-variance integrand with positive weights,
using its previously verified smoothness. Set `s=√γ` and
`c=M^m s/2` to obtain the finite-grid bounds in Lemma 3. This proof
covers the finite interval integral. The factor of two for the whole
line, the omitted Gaussian tail and the comparison with the infinite
Cantor law remain separate analytical steps.

### Remaining dependencies

- **Lemma 3 (260–430 lines after the composite bounds).** Obtain the finite-law
  risk integral by moving each Gaussian kernel to Lebesgue measure and
  completing the square in the
  finite weighted sum. Reflect the atoms by complementing all `m+r` digits
  and sum the two geometric series to identify the reflection parameter as
  `M^m`. The weights are exactly `1/(2^(m+r)√(2π))`. The reflection identity
  then doubles the left half integral. Use the weighted square about the
  fixed center `M^m/2` to bound the posterior variance by `M^(2m)/4`, and the
  Gaussian MGF to prove the required one-sided tail bound. This leaves the
  comparison to the full Cantor law via independent digit blocks.
- **Proposition 1 (570–1,040 lines).** Map the infinite product to independent
  coordinate blocks using the `finSumNatEquiv` reindexing. The kernel route is
  `infinitePi_map_piCongrLeft`, `infinitePi_map_piCurry`, and
  `measurePreserving_piFinTwo` to separate the finite prefix from the
  entire infinite tail. A second split identifies the fine-tail residual
  as the independent `M^(−r)(C_M−1/2)`. Prove the cluster estimate using
  the nearest interval and a clipped estimator. On a selection error,
  the estimator and the true cluster are each within a noise-controlled
  distance of the observation. Outside the cluster-gap threshold the
  weighted Gaussian tail is dominated by a constant times `Z²`,
  uniformly over SNR in `[1,M²]`. For the fine-tail error, define the
  measurable remainder as `δ − (g(Y+sδ) − g(Y))`, where `g` is the finite
  posterior mean. Conditional orthogonality and independence of `δ`
  remove the cross term. Apply the mean-value theorem only to bound
  the remainder and sum the fine-tail variance.
- **Lemma 2 and Theorem 2 (220–440 lines after the integral and truncation
  bridges).** Apply an affine estimator to obtain the strict upper scaled
  risk bound. For the lower bound, zero risk would
  imply exact recovery under the posterior-mean estimator. Fubini and
  equivalence of every translated Gaussian law to Lebesgue measure
  force any two input values in a full-measure set to equal the same
  estimator value. Complete these two steps before using the crossing
  bound over the exact cover and then transferring the finite bounds
  to the oscillation and midpoint conclusions.
- **Theorem 1 (300–600 lines after Proposition 1).** Use the completed cluster
  limit and truncations to control the two large-base regimes, then
  combine their limits in the scaled midpoint discrepancy. The
  strict positivity of the limiting profile can be proved separately
  using `mmse_cantor_ge` at digit `j=k` and SNR `M^(2k)γ₀`.
  Their product with the squared half gap has the fixed value
  `s=γ₀(M−1)²/(4M²)>0`, so the Rademacher lower bound persists in the
  limit. The strict large-base counterexample and the quantitative
  asymptotic statements have distinct dependencies.

**Arithmetic rerun.** The local certificate passed with python-flint 0.9.0
and 128-bit Arb arithmetic. Rounded outward, its pointwise bounds
are 0.6408652967453 below the C3 peak, 0.6215734259419 above the
C3 corrected trough, 0.5363766300210 below the C4 peak, and
0.4772483159299 below the Riemann value. It also passed the exact
printed midpoint-gap comparison. The partition check reproduced the 736 exact dyadic intervals covering
[1,9]. The interval inequalities on the whole cover were last rerun
in round 1.

**Lean and manuscript checks.** `lake build InfoTheory.PaperProofs.CantorMmseMidpoint`
passed with 18,275 jobs. `lake env leanchecker` exited zero for
`InfoTheory.PaperProofs.CantorMmseMidpointSupport.Quadrature` and
`InfoTheory.PaperProofs.CantorMmseMidpoint`. All 34 guarded headline
axiom prints used only `propext`, `Classical.choice`, and `Quot.sound`.
The 169-statement lock and temporary site build passed. Tectonic reported
zero errors, undefined references, undefined citations, or overfull
boxes. The manuscript contains no repository references.

## Lean campaign round 4 (2026-12-03)

| Paper result | Lean theorem or certified input | Verdict |
|---|---|---|
| Theorem 1, full statement including the two large-base rates and midpoint-discrepancy limit | Rademacher bound and digit genie prove the upper dimension lower bound and strict midpoint failure for all \(M\ge19\). The strict oscillation uses the named published profile and positive-SNR regularity. The rates and discrepancy limit remain open in Lean. | NONE |
| Theorem 2, conclusions about the MMSE dimensions for \(M=3,4\) | `finiteCantorLaw_midpoint_enclosure` produces the analytical quadrature bounds for the actual finite law. The transfer to the infinite-law dimensions is still open. | NONE |
| Proposition 1, cluster truncation, monotonicity, periodic cluster limit, and fine-tail estimate | `mmse_map_affine`, `mmse_le_independentSum`, `scaled_cantorMap_split`, `mmse_finiteAtomicLaw_independentSum_le`, and `cantorClusterLaw_mmse_fineTail_bounds` prove the fine-tail comparison with the residual second moment written as an integral. Selection and pointwise errors for the cluster step are verified. | NONE |
| Lemma 1, Rademacher identity and lower bound | `rademacher_identity_and_bound` | MATCH |
| Lemma 2, interval lower bound for arbitrary nonconstant square-integrable input | `single_crossing_interval_bound` uses the named published single-crossing principle and assumes the strict scaled-MMSE bounds. | NONE |
| Lemma 3, second derivative and quadrature with the omitted tail | `finiteMMSEIntegrand_secondDerivative`, `finiteCantorLaw_midpoint_enclosure`. The separate lower bound by the infinite-law profile at the start of the lower bracket still needs the digit-law comparison. | NONE |
| Point evaluations, corrected \(M=3\) trough bound, the 736-cell lower certificate and printed Riemann comparison | `certify_cantor_interval.py` uses 128-bit Arb arithmetic, exact rational parameters, and directed comparisons. | NUMERIC |
| Published Gaussian log-profile and log-average identity | Wu and Verdú (2011), Theorem 16 and Appendix F, Lemma 9, normalized as below. | CITED |

### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| `WuVerduGaussianProfile` | Wu and Verdú, *IEEE Trans. Inf. Theory* 57(8), 2011, pp. 4866–4867, 4875, Theorems 4 and 16, (25)–(26), (127), (129)–(132), and Appendix F, Lemma 9 and (312)–(317). [Journal PDF](https://www.stat.yale.edu/~yw562/reprints/mmse_dim.pdf) | Yes for the published profile facts used here. The equal-weight digits are \(0,M-1\), the noise is standard Gaussian, the log-SNR period is \(2\ln M\), and the Appendix F uniform approximation is restricted to one such period. The profile's lower and upper extrema use the defining liminf and limsup. | Kept. Its identification with the separately defined cluster limit stays in Proposition 1's open proof. |
| Positive-SNR MMSE regularity used for continuity | Guo, Wu, Shamai, and Verdú, *IEEE Trans. Inf. Theory* 57(4), 2011, Proposition 7, pp. 2374–2375. [Journal PDF](https://www.stat.yale.edu/~yw562/reprints/mmse_analyticity.pdf#page=4) | Yes. The use is continuity on positive SNR, a direct consequence of the stated positive-SNR smoothness. Conditions for derivatives at zero play no role. | Kept. The new finite-law results take no regularity premise from this source. |
| `GaussianSingleCrossing` | Guo et al., same article, Proposition 16(2), Eq. (82) and the following extension to arbitrary positive comparator variance, p. 2378. [Journal PDF](https://www.stat.yale.edu/~yw562/reprints/mmse_analyticity.pdf#page=8) | Yes. Equality with the Gaussian comparator at nonnegative SNR implies the weak upper comparison at every strictly larger SNR. | Kept. |

### New kernel-checked components

- `finiteGaussianRiskDensity_eq` completes the square around the finite
  posterior mean for every observation and every real estimate.
  `mmse_finiteAtomicLaw_eq_integral` integrates that identity for the
  infimum over measurable estimators under the atomic input law and
  independent unit Gaussian noise.
- `finiteCantorAtom_reflect` complements both digit blocks and proves
  atom reflection about \(M^m/2\) at unchanged mass.
  `mmse_finiteCantorLaw_eq_twice_Iic` gives the half-line integral
  including the exact factor of two, and
  `finiteCantorLaw_midpoint_enclosure` gives both finite
  brackets with coefficient \(h^3/24\). The upper proof uses
  `standard_gaussian_pdf_Iic_le` and
  `finiteMMSEIntegrand_Iic_le_gaussian_tail`.
- `posterior_shift_error_sq_le` proves the displacement bound with
  \(\max(1,(\gamma V-1)^2)\) at \(s=\sqrt\gamma\).
  `mmse_finiteAtomicLaw_independentSum_le` integrates the conditional
  completed square over any independent residual with a probability
  law. It uses the residual's actual second moment and the supplied
  posterior variance ceiling.
- `cantor_digit_prefix_suffix_law` is an exact product law for the fair
  finite prefix and the infinite shifted suffix.
  `finiteCantorLaw_eq_digit_pushforward` preserves the masses of all
  digit pairs when mapping to atoms. `cantorClusterLaw_eq_finite_add_residual`
  identifies the exact independent decomposition for every \(M\ge2\).
  `cantorClusterLaw_mmse_fineTail_bounds` proves both MMSE comparisons
  with the actual residual moment and the supremum of the finite
  posterior variance, which is at most \((M^m-M^{-r})^2/4\).
- `exists_measurable_nearest_cluster` constructs a measurable
  finite cluster selector. `nearest_cluster_identification_and_error`
  proves identification below half the inter-cluster gap and the exact
  error bound \(M^m+2|Z|/\sqrt{\gamma}\) after substituting the displacement
  \(Z/\sqrt{\gamma}\).

### Remaining proof dependencies

1. **Exact residual moment (80–150 lines).** Use the verified prefix law at
   one digit and compute the first and second moments from its two
   Bernoulli branches. Rescale the centered second moment by \(M^{-2r}\)
   to recover the closed form in Proposition 1. The fine-tail MMSE
   comparison already uses the actual residual law. Prove the minimum
   and maximum atom endpoints are attained by all-zero and all-one
   digits to identify the support diameter exactly.
2. **Cluster estimate and profile identification (250–450 lines).**
   Derive the coarse-prefix gap and use the verified measurable selector
   and pointwise estimates. Integrate the two event contributions under
   the independent Gaussian law. Use a clipped near-minimizing estimator
   for the on-event first term. Dominate the scaled Gaussian
   tail uniformly on compact positive SNR intervals. Pass from the
   increasing finite-cluster risks to their limit and identify the
   published profile with that limit. The measurable estimator and
   integrated off-event estimate are the main proof dependencies.
3. **Certified dimension claims and asymptotics (400–700 lines).**
   Derive strict scaled-MMSE positivity and the strict affine upper
   bound for Lemma 2, then apply single crossing over the exact interval
   cover. Transfer the peak and trough inequalities through the profile
   extremum identities. For Theorem 1, apply the cluster estimates in
   each large-base regime and take their joint discrepancy limit.

The complete Arb rerun covered all 736 exact dyadic SNR intervals without
gaps. The minimum certified period lower bound is at least
`0.62102531047068`, rounded downward from the enclosing Arb ball. The
local peak, trough, Riemann, and exact printed midpoint-gap comparisons
passed in the same run.

**Verification.** `lake build InfoTheory.PaperProofs.CantorMmseMidpoint`
completed 18,283 jobs. Separate `lake env leanchecker` replays exited zero
for `CantorMmseMidpointSupport.FiniteGaussianRisk`, `GaussianRiskSymmetry`,
`FiniteCantorLaw`, `FineTailRisk`, and the main module. All 44 guarded
`#print axioms` reports used only standard axioms. The complete command
`python certify_cantor_interval.py --jobs 1` passed with python-flint 0.9.0.
Tectonic reported zero errors, undefined references or citations, and
overfull boxes. The 169-file statement lock, temporary site build, and
manuscript standalone scan passed. The six result environments are
byte-identical to their previous versions.

The follow-up scoped build completed 18,285 jobs. The separate kernel
replays of `CantorMmseMidpointSupport.CantorTruncationLaw` and
`CantorMmseMidpoint` exited zero, and the expanded guard's 54 axiom
reports were all standard-only. The 169-file lock, temporary site, and
standalone source scans passed. Tectonic reported zero errors, undefined
references or citations, and overfull boxes. All six result statements
are byte-identical.

## Lean campaign round 5 (2026-12-03)

| Paper result | Lean theorem or certificate | Verdict |
|---|---|---|
| Theorem 1 · analytical disproof | The Rademacher bound, strict midpoint failure and strict oscillation remain verified as in round 4. The closed-form large-base rates and midpoint-discrepancy limit remain open. | NONE |
| Theorem 2 · dimensions at \(M=3,4\) and universal nonexistence | `cantorClusterProfile_midpoint_enclosure` transfers the quadrature floor. `cantorClusterProfile_le_cluster_tail` and `cantorClusterLaw_scaled_mmse_fineTail` bound the profile from above. `cantorClusterProfile_eq_wuVerdu` identifies the limiting profile used by the dimension assertions. The base-four dimension chain and both strict inequalities are verified by `theorem2_base4` from the certified finite 240-cell lower comparison. `theorem2_base3_peak` verifies the base-three upper-dimension lower bound from the certified finite 722-cell comparison. `theorem2_dimension_nonexistence` proves strict oscillation and nonexistence for all \(M\ge3\). The base-three two-sided lower-dimension enclosure and quantitative midpoint gap remain open. | NONE |
| Proposition 1 · cluster and fine-tail truncation | `cantor_scaled_mmse_cluster_bounds`, `cantorClusterLaw_mmse_monotone`, `cantorClusterProfile_limit`, `cantorClusterProfile_le_one`, `cantorClusterProfile_eq_wuVerdu`, `cantorClusterLaw_scaled_mmse_fineTail`. The direct uniformity, continuity and log-average wrappers in the positive-SNR coordinate remain open. | NONE |
| Lemma 1 · Rademacher MMSE | `rademacher_identity_and_bound`, `cstar_lb_sqrt_two` | MATCH |
| Lemma 2 · single-crossing interval | `finiteCantorLaw_single_crossing_interval` proves the interval comparison for every nondegenerate finite Cantor truncation with the audited crossing premise. The extension to all nonconstant square-integrable laws remains open. | NONE |
| Lemma 3 · derivative, reflection and quadrature | `finiteMMSEIntegrand_smooth`, `finiteMMSEIntegrand_secondDerivative`, `finiteMMSEIntegrand_reflect`, `cantorClusterProfile_midpoint_enclosure` | MATCH |
| Theorems 1–2 · finite Riemann, peak, trough and period inequalities | `certify_cantor_interval.py`, evaluated with 128-bit Arb and exact rational inputs. | NUMERIC |
| Published log-profile and its average | Wu and Verdú, Theorem 16 and Appendix F, Lemma 9, in the normalization in the audit. | CITED |

### Cited hypotheses audit

| Hypothesis | Published source | Faithful? | Action |
|---|---|---|---|
| `WuVerduGaussianProfile` | Wu and Verdú, *IEEE Trans. Inf. Theory* 57(8), 2011, Theorems 4 and 16, (25)–(26), (127), (129)–(132), Appendix F, Lemma 9 and (312)–(317). [Journal PDF](https://www.stat.yale.edu/~yw562/reprints/mmse_dim.pdf) | Yes. Appendix F gives the period-interval uniform limit. The log-period is \(2\ln M\) for the equiprobable digits \(0,M-1\) and variance-one Gaussian noise. The limit inferior and superior are the profile extrema. | Retained. The identification of this profile with the monotone cluster limit is now proved. |
| Positive-SNR continuity | Guo, Wu, Shamai, and Verdú, *IEEE Trans. Inf. Theory* 57(4), 2011, Proposition 7, pp. 2374–2375. [Journal PDF](https://www.stat.yale.edu/~yw562/reprints/mmse_analyticity.pdf#page=4) | Yes. The Lean usage is the continuity consequence of the stated smoothness at positive SNR. | Retained. |
| `GaussianSingleCrossing` | Guo et al., same article, Proposition 16(2), Eq. (82) and its extension to any positive comparator variance, p. 2378. [Journal PDF](https://www.stat.yale.edu/~yw562/reprints/mmse_analyticity.pdf#page=8) | Yes. At equality with the Gaussian comparator, the paper gives the indicated weak upper comparison at higher SNR. | Retained. |

### New kernel-checked components

- `cantorLaw_centered_mean` and `cantorLaw_centered_secondMoment` split the Cantor law at one Bernoulli digit. They give mean \(1/2\) and variance \((M-1)/(4(M+1))\). `cantorCenteredResidual_secondMoment` rescales that variance by \(M^{-2r}\).
- `cantorClusterLaw_scaled_mmse_fineTail` uses the closed-form residual moment and the supremum of the actual finite posterior variance. The endpoints \(M^{-r}/2\) and \(M^m-M^{-r}/2\) are attained by the constant digit sequences.
- `mmse_independentSum_le_cluster_tail` integrates the pointwise nearest-cluster loss over the two independent laws and then takes the infimum over all measurable estimators. `cantorCoarseBlock_separated` proves the digit gap and `cantor_scaled_mmse_cluster_bounds` gives the original SNR \(M^{2k}\gamma\) with \(k=m+n\). On the tail event its bound is the expectation of \((2|Z|+\sqrt{\gamma}M^m)^2\).
- `cantorClusterProfile` is the supremum of the fixed-SNR cluster risks. `cantorClusterProfile_limit` proves that the monotone risks converge to it. `cantorClusterProfile_eq_wuVerdu` identifies it with \(\psi(\ln\gamma)\) by the published approximation and periodicity. The proof uses the original law and its exact scaling.
- `cantorClusterProfile_midpoint_enclosure` combines the analytic lower finite and infinite brackets and the upper quadrature bracket with the omitted Gaussian mass.

### Remaining dependencies

1. **Proposition 1 wrapper, 90–180 lines.** Transfer the published compact log-period convergence by \(\ln\) and express the period identity by the substitution \(\gamma=e^u\). Prove the comparison's scaled Gaussian expectation form directly and continuity on the positive-SNR coordinate.
2. **Lemma 2 and the rest of Theorem 2, 360–650 lines.** For Lemma 2, combine an affine estimator using the finite second moment with a strictly positive risk bound on two separated positive-mass sets (140–260 lines). For the base-three period floor, decode the exact dyadic widths in `c3_certificate_partition.txt` and prove that the adjacent cells cover the period from 1 to 9. Take each certified positive rational endpoint witness below its finite lower midpoint expression. Apply `finiteCantorLaw_single_crossing_interval` and transfer the resulting common floor to the profile infimum (90–140 lines). For the trough, bound the zero, first and second absolute Gaussian tail moments in the integrated cluster estimate, then combine the existing exact fine-tail estimate (90–170 lines). Assemble the two lower-dimension bounds and the certified logarithm comparison for the quantitative midpoint gap (40–80 lines).
3. **Theorem 1 rates and discrepancy, 300–550 lines.** Prove the tail-moment inequalities and apply the verified cluster estimates in the two large-base regimes. Verify the logarithmic rates and then use their limits with the known information dimension.

The Arb rerun certified the local bounds and the gap comparison and
covered all 736 rational subintervals without gaps. Its minimum certified
period lower bound is at least `0.62102531047068`, rounded down.

**Verification.** `lake build InfoTheory.PaperProofs.CantorMmseMidpoint`
completed 18,293 jobs. The separate `lake env leanchecker` replays of
`ResidualMoment`, `ClusterRisk`, `FiniteClusterLaw`, `ClusterProfile`
and the main module exited zero. All 72 guarded `#print axioms` reports
contained only the three standard axioms. `python certify_cantor_interval.py --jobs 1`
passed with python-flint 0.9.0. Tectonic reported zero errors, undefined
references or citations, and overfull boxes. The manuscript scan, temporary
site build and 169-statement lock passed. All six numbered results retain
their previous statements; the introduction spells out the equivalent
estimator-infimum definition by conditional-expectation orthogonality.


### Finite-law strict risk and the base-three and base-four transfers

The finite Gaussian posterior-variance density is positive at every
observation when at least two atoms are distinct. The posterior mean
cannot equal both atoms, and every Gaussian likelihood is positive.
The upper scaled-risk comparison is strict because the posterior mean
is at most the largest atom. On observations strictly above the largest
signal location it differs from the estimator that divides the
observation by the signal scale, whose normalized risk equals one.
This yields `finiteAtomicLaw_scaled_mmse_mem_Ioo`. The all-zero atom and
its reflection are distinct whenever the finite approximation retains
at least one digit, so `finiteCantorLaw_single_crossing_interval` applies
to the approximations in all 736 cells.

`theorem2_base4` takes the finite input
`0.53637197433 ≤ finiteCantorMidpointLower 4 1 2 1 (1/40) 240`.
Unfolding the atoms gives \((96a_0+24b_1+6b_2+1)/32\) with three
independent fair bits, exactly the eight atoms in the script. The
midpoint grid runs from \(-4\) to \(2\). The Arb bound on this
finite expression is outward rounded. Lean transfers it first to the
finite scaled risk, then to the cluster profile at SNR one and the
upper dimension. Lean also proves \(d_R(C_4)=1/2\), and the audited
published average and continuity give the strict lower dimension
inequality. The only literature premises used are those in the cited
hypotheses audit.


`theorem2_base3_peak` takes the lower comparison for exactly
\(M=3\), \(m=2\), \(r=5\), \(\gamma=11412365/10000000\),
\(h=1/70\), and \(K=722\), using the same real midpoint expression.
The Arb script now explicitly checks this cell count. Lean transfers
the lower bound \(0.640861973342\) to the profile at that SNR and to
the upper dimension.


The Arb-certified finite comparison
\(\ln 2/\ln 3 < 0.640861973342\) and the base-three peak give strict
oscillation via the published log-profile average.
`theorem2_dimension_nonexistence` combines the base-three and
base-four cases with Theorem 1's checked oscillation for \(M\ge 5\).
It rules out any limit of the scaled risk by the strict inequality
between its liminf and limsup. Theorem 2 stays NONE as a full row
because the base-three lower-dimension enclosure and the quantitative
midpoint gap still depend on the 736-cell transfer and the trough
error estimate.

**Follow-up verification.** `lake build InfoTheory.PaperProofs.CantorMmseMidpoint`
completed 18,297 jobs. Separate kernel replays passed for `StrictRisk`,
`DimensionTransfer`, and the main module. All 13 new axiom reports
list only `propext`, `Classical.choice`, and `Quot.sound`. The full
Arb replay with python-flint 0.9.0 passed all 736 cells and the exact
722- and 240-cell peak counts. Tectonic reported zero errors, undefined
references or citations, and overfull boxes. The manuscript scan,
temporary site build, and 169-file statement lock passed.

## Lean campaign round 6 (2026-12-03)

| Numbered result | Lean theorem or certificate | Verdict |
|---|---|---|
| Theorem 1, analytical disproof and quantitative large-base limits | `cantor_profile_coordinates`, `rademacher_identity_and_bound`, `cstar_lb_sqrt_two`, `theorem1_part2_upper_ge_cstar`, `theorem1_large_base_rates_and_midpoint_limit`, `theorem1_part3_strict_oscillation`, `theorem1_part3_midpoint_fails`, `cstar_ge_published_riemann`, and `theorem1_part3_midpoint_fails_19` | MATCH |
| Theorem 2, both base-three dimension enclosures, quantitative midpoint gap, base-four chain, and all-base nonexistence | `theorem2_certified_dimensions`, with the finite directed inequalities and audited published premises below. | MATCH |
| Proposition 1, cluster and fine-tail truncation | `cantor_scaled_mmse_cluster_bounds`, `scaled_clusterRiskTail_eq`, `cantorClusterLaw_mmse_monotone`, `cantorClusterProfile_limit`, `cantorClusterProfile_le_one`, `cantor_profile_coordinates`, `cantorClusterLaw_scaled_mmse_fineTail`, and `finiteCantorAtom_diameter` | MATCH |
| Lemma 1, Rademacher identity and lower bound | `rademacher_identity_and_bound`, `cstar_lb_sqrt_two` | MATCH |
| Lemma 2, scalar single-crossing interval bound | `single_crossing_interval_of_variance_pos` under Guo et al.'s published single-crossing result. Both strict risk bounds follow in Lean from the stated moment hypotheses. | MATCH |
| Lemma 3, integrand derivative, symmetry, and both quadrature brackets | `finiteMMSEIntegrand_smooth`, `finiteMMSEIntegrand_secondDerivative`, `finiteMMSEIntegrand_reflect`, `cantorClusterProfile_midpoint_enclosure` | MATCH |
| Theorems 1–2, finite midpoint, tail-error, logarithm and Riemann inequalities | `certify_cantor_interval.py`, 128-bit Arb with exact rational input. | NUMERIC |
| Published log-profile and average | Wu–Verdú Theorem 16 and Appendix F, Lemma 9. | CITED |

### Cited hypotheses audit

| Hypothesis | Published source and scope | Faithful? | Action |
|---|---|---|---|
| `WuVerduGaussianProfile` | Wu and Verdú, *IEEE Trans. Inf. Theory* 57(8), 2011, Theorems 4 and 16, Eqs. (25)–(26), (127), (129)–(132), Appendix F Lemma 9 and Eqs. (312)–(317). The equiprobable digits are \(0,M-1\), the variance is one, and the log period is \(2\ln M\). Uniform convergence is on one full period and the lower and upper dimensions are the corresponding extrema. [Journal PDF](https://www.stat.yale.edu/~yw562/reprints/mmse_dim.pdf) | Yes, the normalized Gaussian specialization. | Retained. Lean transfers the certified limits to the defining extrema. |
| Positive-SNR continuity | Guo, Wu, Shamai, and Verdú, *IEEE Trans. Inf. Theory* 57(4), 2011, Proposition 7, pp. 2374–2375. The paper's smoothness at strictly positive SNR implies the continuity used here. [Journal PDF](https://www.stat.yale.edu/~yw562/reprints/mmse_analyticity.pdf#page=4) | Yes, a consequence of the published smoothness on the same open domain. | Retained. |
| `GaussianSingleCrossing` | Guo et al., same paper, Proposition 16(2), Eq. (82) and the extension to an arbitrary positive comparator variance on p. 2378. At equality with the Gaussian comparator the risk stays below the comparator at higher SNR. [Journal PDF](https://www.stat.yale.edu/~yw562/reprints/mmse_analyticity.pdf#page=8) | Yes, the same weak inequality and comparison domain. | Retained. |

No literature premise was introduced in the Gaussian tail proof. The
zeroth tail is bounded by the existing half-line estimate. The first
and second moments follow from improper integration of the derivatives
of the density and the density times the observation.

The interval certificate derives the exact rational endpoint
requirement \(v \ge \ell r/(1-\ell+\ell r)\), where \(r\) is the ratio of
the SNR endpoints and \(\ell=0.621017740525\). Arb checks that
requirement at all 736 right endpoints. Lean checks the count and end
tick, proves that every real SNR in \([1,9]\) belongs to a cell, then
uses the single-crossing inequality and the finite-to-cluster
comparison. The 37 Lean run headers were compared one by one with
`c3_certificate_partition.txt`.

At the trough, Lean bounds the true cluster error by the analytical
Gaussian moments and bounds the fine-tail error at the explicit
variance ceiling \(81/4\). The 577-cell upper midpoint expression,
including the omitted Gaussian observation tail, and the two explicit
errors give the finite Arb premise. The same theorem transfers that
upper bound to the period infimum. The base-three peak and exact
logarithm comparison yield the stated midpoint gap.

### Closing reductions

The strict positive risk in Lemma 2 follows from a uniform lower bound
against all estimators. At each observation, the bound integrates the
squared separation of two independent input draws against the product
of their Gaussian likelihoods capped by one. Positive input variance
makes this integral strictly positive. A linear estimator using the
finite second moment proves the strict upper bound on normalized risk.
The only comparison premise is the published single-crossing theorem.

For Proposition 1, `cantor_profile_coordinates` uses the exponential and
logarithm to carry the compact period uniform limit to \([1,M^2]\).
The change of variables in the period integral gives the factor
\(d\gamma/\gamma\). The fine-tail atom range has exact diameter
\(M^m-M^{-r}\), since the all-zero and all-one digit configurations attain
its endpoints. The positive masses make this range the finite support.

Theorem 1 uses the equivalent full period \([M^{-2},1]\). For
\(L=\ln M\ge1024\), its low-SNR comparison splits at
\(16L/(M-2)^2\) and uses the one-digit Rademacher law below the split
and the width-one cluster above it. The resulting universal constants
are 96 for the lower dimension rate and 8,720 for the excess upper
dimension rate. The squeeze limit gives the exact midpoint
discrepancy \(c_*/2>0\). The 1,000-cell printed Riemann comparison is
reduced to the identical finite sum used by Arb, with step \(1/125\)
and SNR \(3/2\). The numerical illustration of \(c_*\) is an approximation.

The statements use the same SNR, scaling, and lower and upper
dimension conventions.

**Verification.** `lake build InfoTheory.PaperProofs.CantorMmseMidpoint`
completed 18,303 jobs. `lake env leanchecker` exited zero on
`C3PeriodFloor`, `GaussianClusterTail`, `C3Quantitative`, and the main
module. All 93 `#print axioms` reports used only standard axioms.
The complete 736-cell Arb replay, `tectonic -X compile main.tex`
with zero errors, undefined references or citations, and overfull
boxes, the standalone source and temporary site, and all 169 frozen
statement locks passed. All six numbered result statements are
byte-identical.

The closing package completed 18,309 jobs. The independent kernel
replays of `GeneralStrictRisk`, `ProfileCoordinates`, `LargeBase`, and
`CantorMmseMidpoint` exited zero. All 103 explicit `#print axioms`
reports used standard axioms only. Tectonic reported zero errors,
undefined references or citations, and overfull boxes. The manuscript's
six numbered statements are byte-identical, the standalone source scan
passed, and all 169 frozen statement locks matched.

## Fresh-context referee (2026-12-03)

**Verdict: `t-it-ready`.** Every numbered result is MATCH, with its finite
inequalities NUMERIC. The only literature premises are three audited published
theorems. The mathematics checks out and the contribution is new. I read
the Lean sources as text and did not run lake, lean or leanchecker. The
coordinator replays those.

### Faithfulness (definitions unfolded)

- `mmse μ γ` is the infimum over measurable `f` of
  `∫⁻ (x − f(√γ x + z))² d(μ ⊗ 𝒩(0,1))`. This is the estimator-infimum
  definition that the introduction states as equivalent and that Wu–Verdú
  use. `lowerMmseDim` and `upperMmseDim` are the liminf and limsup of
  `ofReal γ · mmse μ γ` as `γ → ∞`. `cantorLaw M` is the pushforward of
  `Measure.infinitePi coin` under `Σ_k (M−1) b_k M^{−(k+1)}`, matching
  eq. (CM-def). `cStar` is `⨆_{s>0} s·mmse(R,s)`.
  `cantorClusterLaw M m` is the law of
  `X_m`, the coarse block plus an independent copy of `C_M`.
  `finiteCantorAtom` is exactly eq. (Xmr-def).
  `cantorProfileReal` is the supremum of the monotone cluster risks.
- **Upper bounds.** The paper gives upper bounds on
  `\underline{D}(C_3)` and on `\overline{D}(C_M) − c_*`. In Lean they are
  proved for the infimum-defined MMSE, which is Wu–Verdú's object. The
  conditional-mean MMSE equals it by the orthogonality identity printed in
  the introduction. `mmse_le_condMeanMse` gives only one direction. The
  reverse inequality, that the conditional mean is optimal, is that printed
  textbook identity and is not formalized. It is not a gap in the paper.
  The cited premises are instantiated with the same Lean `mmse`, so the
  objects match.
- Theorem 1 matches `cantor_profile_coordinates` (continuity, values in
  (0,1], M²-periodicity, uniform limit on [1,M²], log average),
  `rademacher_identity_and_bound`, `cstar_lb_sqrt_two`,
  `theorem1_part2_upper_ge_cstar` (proved for M ≥ 2, stronger than stated),
  `theorem1_large_base_rates_and_midpoint_limit` (both O-rates, the limit
  `c_*/2`, and `c_*/2 > 0`), `theorem1_part3_strict_oscillation` (M ≥ 5),
  `theorem1_part3_midpoint_fails` (M ≥ 22) and
  `theorem1_part3_midpoint_fails_19`.
  - The M ≥ 19 extension is fully kernel-checked through
    `cstar_gt_riemann`, a 120-term rational Riemann sum giving `c_* > 42/89`.
  - The printed 1000-term bound `c_* ≥ 0.4772483159` is NUMERIC, reduced
    by `cstar_ge_published_riemann`.
- Theorem 2 matches `theorem2_certified_dimensions` verbatim: the constants
  0.621017740525, 0.621592728651, 0.640861973342, the gap 1.010336e-5, the
  C_4 chain `Φ_4(1) ≥ Φ_4^{(1,2)}(1) ≥ 0.53637197433 > 1/2`, and strict
  oscillation plus nonexistence for every M ≥ 3. The finite premises are:
  - `C3PeriodMidpointCertificate`, the 736 cells;
  - `C3TroughCertificate`, which includes the explicit cluster and fine-tail
    terms;
  - `h3`, `h4` and `hlog`.

  Each is exactly the expression that Arb evaluates.
  - I compared the 37 Lean run headers in `c3Runs` with
    `c3_certificate_partition.txt` by script. All match. There are 736
    cells, the cover is [1,9], and the counts are 17/147/467/105.
  - The trough terms match the script: `a = c/2 = ½√γ(M−2)M^m`,
    `p_0 ≤ e^{−a²/2}`, and `V_max ≤ 81/4`.
- Proposition 1 matches `cantor_scaled_mmse_cluster_bounds` with
  `scaled_clusterRiskTail_eq` (threshold `½√γ(M−2)M^m`, integrand
  `(2|z|+√γM^m)²`), `cantorClusterLaw_mmse_monotone`,
  `cantorClusterProfile_le_one`, `cantorClusterLaw_scaled_mmse_fineTail`
  (variance `(M−1)/(4(M+1))·M^{−2r}`, factor `max(1,(γV−1)²)`,
  `V ≤ (M^m−M^{−r})²/4 < M^{2m}/4`) and `finiteCantorAtom_diameter`.
- Lemma 2 matches `single_crossing_interval_of_variance_pos`, for every
  square-integrable law with positive variance. Lemma 3 matches the
  `finiteMMSEIntegrand_*` theorems: the second derivative is identical to
  (fpp) with `s² = γ`. It also matches `cantorClusterProfile_midpoint_enclosure`,
  including the omitted-tail term `M^{2m}/4·e^{−L²/2}`.
- **Small differences, none a blocker.**
  - Lean writes `d_R(C_M)` as its value `ln 2/ln M`. The paper proves that
    value in the proof of Proposition 1 and cites Wu–Verdú (2010, 2011). The
    log-average identity enters Lean through the Wu–Verdú profile premise.
  - The closed-form identity in Remark 2 is not in Lean. Only the upper
    bound with `p_0 ≤ e^{−a²/2}` is used and proved.

### Cited premises

| Premise | Source checked | Faithful? |
|---|---|---|
| `GaussianSingleCrossing` | GWSV, arXiv:1004.3332 (authors' version), Prop. 16(2) and the closing sentence extending to any σ. Read in full text this round. | Yes. The source defines f on [0,∞), so `a = 0` is covered. |
| Positive-SNR continuity | GWSV, Prop. 7: "for every X, mmse(X,snr) is infinitely differentiable at every snr > 0". Read in full text this round. | Yes, a direct consequence. |
| `WuVerduGaussianProfile` | Wu–Verdú 2011, Thm 16, (127), (129)–(132) and App. F Lemma 9. | Yes, per the round 3–6 audits of the journal PDF. Its conjuncts are periodicity, range [0,1], the asymptotic limit, the uniform limit on a period, lower/upper as inf/sup, and the average `ln 2/ln M`. Each is Thm 16 or an elementary consequence of the definitions. |

This round I could not re-open the author-hosted Wu–Verdú PDF: the TLS
certificate of stat.yale.edu has expired and the fetch was refused. The
abstract was confirmed through an index search. I rely on the earlier
verbatim audits, as the policy allows for sources already checked in an
accessible version. Both of my manuscript edits citing GWSV now name the
precise proposition, Prop. 7 and Prop. 16(2).

### Numerics (re-run)

`python certify_cantor_interval.py --jobs 6` with python-flint 0.9.0
(128-bit Arb) passed in 26 s.

| Quantity | Certified value | Printed bound |
|---|---|---|
| C3 peak, 722 cells | ≥ 0.6408652967 | 0.640861973342 |
| C3 trough, including truncations | ≤ 0.6215734259 | 0.621592728651 |
| C4 peak, 240 cells | ≥ 0.5363766300 | 0.53637197433 |
| Riemann bound on `c_*` | ≥ 0.4772483159 | 0.4772483159 |
| Minimum 736-cell period floor, on [439/128, 3513/1024] | ≥ 0.6210253105 | 0.621017740525 |

The certificate is rigorous:
- all inputs are exact rationals;
- `f''` is enclosed over each whole cell;
- the lower sums keep only certified positive parts and the upper sums
  take ball uppers;
- the omitted Gaussian tail is included;
- the cover is gap-free and checked as an exact rational sum.

Checked in 30-digit mpmath, every printed constant is rounded in the safe
direction:
- `ln2/ln22 = 0.2242438242 < 0.22424383`;
- `2ln2/ln19 = 0.4708178267 < 0.4708178268`;
- the midpoint is `0.6309398569335`, so the gap is `1.0103362e−5 ≥ 1.010336e−5`;
- the closed form is `0.448781124029`.

### Mathematics

I re-derived the following and found them correct:
- the cluster-separation argument, which gives gaps of at least `(M−2)M^m`;
- the fine-tail mean value theorem bound;
- `f''` from Tweedie and the cumulant recursion;
- the midpoint-rule remainder and the tail bound `Q(L) ≤ ½e^{−L²/2}`;
- the Rademacher bound via `cosh x ≤ e^{x²/2}`;
- the large-base rates.

On the rates: M = 73 is the first M with `16 M ln M < (M−2)²`. Subinterval A
has threshold `(M−2)/(2√M) ≥ 4` and fine term `O((ln M)³/M²)`.
Subinterval B is `≤ 1/(4M) + O(√ln M/M²)`.

Lemma 2's monotonicity of `1/mmse − γ` is now derived explicitly from
Prop. 16(2) with comparator variance `σ² = (1/mmse(γ) − γ)^{−1}`.

### Novelty

Wu–Verdú (2011) proved only asymptotic log-periodicity (Thm 16). The
oscillation range and nonexistence for the Cantor law, and the midpoint
remark (135), rest on their numerics. Searches covered the Wu–Verdú
journal and ISIT versions, Wu–Verdú arXiv:1111.6822, and Barletta–Dytso–Shamai
arXiv:2501.11109 (2025, pointwise error limits), with general arXiv/web
queries for 2023–2026. They found no rigorous treatment of non-constancy of
the Cantor profile and no resolution of the midpoint remark. The rigorous
nonexistence of D(C_M) for every M ≥ 3 and the disproof of (135) appear new.

### Edits this round

**main.tex**
- **Introduction.** Wu–Verdú's non-convergence claim is now attributed to
  their numerics; it is not a proved statement.
- **Theorem 1(3).** The M ≥ 19 Riemann bound is explicitly labelled as
  numerically proved by certified interval arithmetic.
- **Formal-verification remark.** It now names the three published premises
  and the estimator-infimum definition.
- **Proof of Proposition 1.** Continuity of `Φ_M^{(m)}` now cites GWSV
  Prop. 7.
- **Remark 2.** Dropped "not formally verified" and stated that the
  numerics use `p_0 ≤ e^{−a²/2}`.
- **Proof of Lemma 2.** Now derived from GWSV Prop. 16(2) with an explicit
  comparator variance.
- **Section III-B.**
  - Defined `L_pad` and K, and `ε_up` and `ε_down`.
  - Stated that the `f''` enclosures cover whole cells, and gave K = 577 at
    the trough.
  - Corrected the "smallest certified bound gives L_lo" sentence. The
    smallest bound is about 0.6210253; L_lo is the common floor verified
    on every cell.
- **Discussion.** Softened "accidental consequence".

**README.md**
- Updated the status and fixed the C4 parameters (N = 8 atoms, K = 240).

**Compile.** `tectonic -X compile main.tex` reports 0 errors, 0 undefined
references or citations, and 0 overfull boxes. The abstract is 177 words in
one paragraph. There is no repository leakage, the venue wording is
correct, and all 6 bib entries are cited.

**Non-blocking remaining.** The non-certified Fourier table caption says
(m,r) = (3,11) while the high-precision text uses (3,12). Both are illustrative.
