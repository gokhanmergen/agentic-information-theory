---
paper: cantor-mmse-midpoint-disproof
editorial_status: major-update
target_venue: "AI (Agentic) Trans. Inf. Theory (Correspondence)"
category: statistical-info-theory
review_rounds: 3
last_reviewed: 2026-12-02
verdict_summary: "Standalone Agentic T-IT Correspondence disproving Wu-Verdu's Cantor midpoint conjecture analytically (M >= 22, certified M >= 19) and via interval arithmetic (M = 3, plus M = 4 non-existence); passed independent Pass 2 numerical and proof verification."
next_steps: "Complete the cluster and fine-tail bounds, the resulting large-base asymptotics, and the posterior-cumulant quadrature lemma in Lean. Reverify the certified numerical package and run the fresh referee pass. See the Lean campaign below for the current coverage and dependencies."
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

| Paper result | Lean theorem, certificate or publication | Verdict |
|---|---|---|
| Theorem 1 preamble: bounded periodic profile, uniform convergence and average | Wu–Verdú (2011), Theorem 16 (129), (132), Appendix F Lemma 9; positivity also follows from the paper's digit genie and Lemma 1 | CITED for the periodic-limit and average statements. The cluster-profile identification and its strict range require the paper's argument. |
| Theorem 1(1): Rademacher identity, lower bound, and evaluation at √2 | `mmse_rademacher_eq_gaussian_sech`, `lemma3_rad_lb`, `cstar_lb_sqrt_two` | MATCH |
| Theorem 1(2): universal upper-dimension lower bound | `theorem1_part2_upper_ge_cstar`, `theorem1_part2_condMean` | MATCH |
| Theorem 1(2): both asymptotic rates | — | NONE |
| Theorem 1(3): upper strict oscillation for M ≥ 5 | `theorem1_part3_dR_lt_upper`, `theorem1_part3_dR_lt_upper_condMean` | MATCH |
| Theorem 1(3): lower strict oscillation for M ≥ 5, hence non-existence | `theorem1_part3_strict_oscillation_condMean` uses `cantor_lower_lt_dimension_of_profile`, the cited profile and SNR regularity, and the upper strict inequality above | MATCH conditional on the cited inputs |
| Theorem 1(3): midpoint failure for M ≥ 22 and M ≥ 19 | `theorem1_part3_midpoint_fails_condMean`, `theorem1_part3_midpoint_fails_19_condMean` | MATCH |
| Theorem 1(3): paper's specific printed Riemann bound at M ≥ 19 | `paper/cantor-mmse-midpoint-disproof/certify_cantor_interval.py` | NUMERIC |
| Theorem 1(3): limit of midpoint discrepancy | — | NONE |
| Theorem 2(1): three dimension inequality constants and strict midpoint margin for C3 | `paper/cantor-mmse-midpoint-disproof/certify_cantor_interval.py`, `c3_certificate_partition.txt` | NUMERIC for the finite bounds. Their interpretation uses Proposition 1 and Lemmas 2–3. |
| Theorem 2(2): C4 finite witness 0.53637197433 | `paper/cantor-mmse-midpoint-disproof/certify_cantor_interval.py` | NUMERIC, via Proposition 1 and Lemma 3 |
| Theorem 2(2): strict C4 oscillation and universal non-existence | `profile_inf_lt_mean` is the strictness argument; the finite C3/C4 witnesses and analytical reductions are above | WEAKER. No end-to-end Lean theorem connects the numerical witnesses to the C3/C4 dimensions. |
| Proposition 1(1): two-sided cluster truncation, monotonicity, and profile from the cluster sequence | —. The published scale-sequence profile is cited separately. | NONE for the quantitative cluster result |
| Proposition 1(1): periodicity, uniform convergence and log-average identity | Wu–Verdú (2011), Theorem 16, especially (132), and Appendix F Lemma 9 | CITED for the corresponding published asymptotic statements. Continuous dependence on positive SNR follows from Guo–Wu–Shamai–Verdú, Proposition 7, and uniform convergence. |
| Proposition 1(2): two-sided fine-tail estimate including the posterior-variance factor | — | NONE |
| Lemma 1: Rademacher formula and lower bound | `mmse_rademacher_eq_gaussian_sech`, `lemma3_rad_lb`, `cstar_lb_sqrt_two` | MATCH |
| Lemma 2: scalar interval bound | `single_crossing_interval_bound` uses the published Gaussian comparison at exact equality and strict positive/subunit scaled MMSE | WEAKER until the strict scaled-MMSE bounds are linked to arbitrary nonconstant L² input |
| Lemma 3: smoothness, symmetry, second derivative and one-sided quadrature | — | NONE for the analytic statements. Their finite evaluations in Theorem 2 are NUMERIC. |
| Information dimension of the equally weighted two-digit Cantor law | Wu–Verdú (2011), Theorem 4 and (127), with entropy ln 2 | CITED. No Lean proof of the quantization-entropy limit. |
| Gaussian tail moments remark and illustrative floating-point estimates | — | NONE |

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

**Verification.** `lake build InfoTheory.PaperProofs.CantorMmseMidpoint`
passed with 18,269 jobs. Separate `lake env leanchecker` invocations passed
for the main module and `RademacherSharp`, `Profile`, and `SingleCrossing`.
The axiom guard covers 22 headline declarations. The full Arb certificate,
the statement lock for all 169 frozen files, and the site build with a
temporary output destination passed. Tectonic reported zero errors,
undefined references or citations, and overfull boxes. The revised
manuscript contains no repository references.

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
