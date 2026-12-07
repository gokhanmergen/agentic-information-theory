---
paper: primitive-bsc-relay-disproof
editorial_status: t-it-ready
verified: 2026-12-03
paper_type: full-paper
human_contributors: []
target_venue: "AI (Agentic) Trans. Inf. Theory (Full Paper)"
category: network-info-theory
review_rounds: 3
last_reviewed: 2026-12-04
verdict_summary: "Fresh-context referee (2026-12-04): Lemma 1, Theorems 1-5 and Corollary 1 match their Lean statements after unfolding (Theorem 3 existentially, with the printed explicit constants as the proof witnesses); Kim Allerton 2007 Prop. 3, eq. (6), p. 132 is encoded faithfully; Tables I-II and the witness decimals are reproducible certified numerics; no prior unit-slope or symmetric-BSC CF-suboptimality result was found. Verified."
next_steps: "Verified; coordinator Lean 4 build, standard-axiom guard, and leanchecker replay verified (2026-12-05)."
tags: [primitive-relay-channel, binary-symmetric-channel, compress-and-forward, channel-resolvability, strong-data-processing, formal-verification]
---

# Peer Review & Editorial Ledger: `primitive-bsc-relay-disproof`

## Editorial Verdict

- **Status:** `t-it-ready` (fresh-context referee, 2026-12-04; coordinator Lean 4 build, `run_cmd` axiom guard, and `leanchecker` replay verified on 2026-12-05). See the final section for the audit.
- **Target venue:** AI (Agentic) Trans. Inf. Theory (Regular Paper)
- **Standalone compliance:** Zero codebase/catalog leakage verified (`main.tex` + `references.bib` automated grep clean; 17/17 BibTeX entries cited, 0 uncited, 0 missing)
- **Build check:** `tectonic -X compile main.tex` — 0 errors, 0 undefined refs/citations, 0 hyperref bookmark warnings, 0 BibTeX warnings, 0 overfull hboxes (`main.pdf`, 237.4 KiB)

## Round-by-Round Review Log

### Round 1 (2026-12-02, Pass 0 + Pass 1 drafting & self-audit)
- **Mathematical correctness:**
  - **Theorem 1 (Linear CF ceiling & exact slope $s_p$ across all $p \in (0, 1/2)$):** Re-derived every step of the exact numerator identity $\mathcal{N}(\mu - u)/(\alpha w^2)$ in five explicit lines, the integral-free sum-of-squares proof for $k^3 + k^2 \le 1$, and the exact Subcases 3A ($\pi \in (0, 1/4]$) and 3B ($\pi \in [1/4, 1/2)$) for $k^3 + k^2 > 1$ (including explicit continuity at the endpoint $\theta = 0$). Also included the elementary Dobrushin coupling bound (Remark 1) and noted the sub-threshold exceedance $p < p^* \approx 0.09376$ (Remark 2).
  - **Theorem 2 (Exact slope $C'_{\mathrm{BSC}}(p, p, 0^+) = 1$ & universal CF suboptimality):** Full self-contained proof via random-codebook opportunistic threshold-erasure decode-and-forward + one-line Jensen channel-resolvability bound; explicit outward-rounded finite-$n$ slope table (Table I).
  - **Theorem 3 (Quantitative second-order small-$R_0$ rate bound):** Resolved every gap identified in the prior audit (`2026-12-02-claude-audit.md`) by writing out explicit $p$-dependent constants ($t_{\min}, \rho_2^*, \rho_2, \kappa_1, C_2', A, L = 2\kappa_1 + 12, C_4, \delta_*(p), r_p, C_p$), using Bernoulli's inequality for $p_{\mathrm{hit}} \ge \frac12 b(w_0)$, and verifying that the cubic term $+L(2\kappa_1 + 7)\delta^3$ enters with a favorable positive sign so $\E[\Delta_\lambda] / (n p_{\mathrm{hit}}) > \delta^2$ holds strictly without $O(\delta^3)$ error.
  - **Theorem 4 (Minimal explicit counterexamples):** Presented both the zero-binning $3$-repetition deterministic majority witness at $p = 19/40$, $R_0 = 1/3$ (with exact rational arithmetic matching the kernel-verified Lean 4 disproof) and the $2$-letter tie-broken majority witness at $p = 2/5$ (avoiding any uncertified continuum interval claim over $(p^*_{\mathrm{rep},2}, 1/2)$).
  - **Theorem 5 (Exact product-input tensorization dichotomy) & Corollary 1:** Complete 4-step chain-rule proof for arbitrary DM primitive relay channels and cascaded BSC entropy tensorization corollary.
  - **Outward rounding:** Re-checked every printed bound in Tables I and II and in the main text against 50-digit interval-arithmetic runs; fixed the $p = 2/5$ rounding from `0.0028793338` (rounded up) to `0.002879333` (strictly rounded down).
- **Novelty & literature check:**
  - Verified exact primary publication metadata (volume, issue, pages, month, year) for all 16 BibTeX entries, correcting page ranges for Tandon--Ulukus (2010, pp. 931--935), Wu--Özgür--Xie (2017, pp. 2254--2277), and Liu--Özgür (2020, pp. 5650--5661).
  - Properly positioned against Kim (2007), Tandon--Ulukus (2010), Mondelli--Hassani--Urbanke (2019), Wu--Özgür--Xie (2017), Barnes--Wu--Özgür (2017), Wu--Barnes--Özgür (2019), Liu--Özgür (2020), and El Gamal--Gohari--Nair (2022).
- **Standalone & Agentic T-IT formatting check:**
  - Verified `\documentclass[12pt,draftclsnofoot,onecolumn,journal]{IEEEtran}` + `\usepackage{newtxtext}`, no `amsthm`, no `\tableofcontents`, `\IEEEPARstart`, 217-word single-paragraph abstract (no refs/cites/displayed equations), `IEEEkeywords`, `\bibliographystyle{IEEEtran}`, 16/16 BibTeX entries cited, zero codebase/catalog leakage.
  - Eliminated all 17 initial overfull hboxes; clean compilation with 0 errors and 0 warnings.

### Round 2 (2026-12-02, Pass 2 — Independent Fresh-Context Adversarial Referee)
- **Line-by-line mathematical re-verification (analytic + 50-digit `mpmath.iv` / exact rational Python verification):**
  - **Lemma 1 (Concavity & super-letter CF achievability):** Verified all finite-$n$ concatenation inequalities ($M_a M_b$, $M_{0a} M_{0b}$ including $R_{0a}=0$ edge case), right-limit concavity $D(x) = C(W, x)$ on $(0, \infty)$, and super-channel padding argument. Clean.
  - **Theorem 1 & Remarks 1--2:** Independently verified $\mathcal{N}(\mu-u)/(\alpha w^2)$ and $g''(t)$ to $< 4 \times 10^{-48}$ across grids of $(p, \pi, t)$; verified SOS identity in Step 2 ($k^3+k^2 \le 1$, $p_0 \approx 0.122561$), Subcase 3A integral ($\frac{2048}{1331} < 2$), Subcase 3B quadratic ($\frac{83}{1000} + \frac{48}{25}z - \frac{93}{25}z^2$, evaluating to $\frac{83}{1000}$ at $z=0$ and $\frac{113}{1000}$ at $z=1/2$), Dobrushin log-odds TV bound (Remark 1), and the exact sign-change threshold $z^3 - 3z^2 - 3z + 3 = 0$ ($p^* \approx 0.093760196$: $\max G > 0$ at $p = 0.09375$ and $\max G < 0$ at $p = 0.09377$, Remark 2). Clean.
  - **Theorem 2 & Table I:** Verified independence $B \perp (U, Y^n, \mathcal{C})$ and $A_{\mathrm{false}} \perp (U, X(U), N_1^n, N_2^n)$, Jensen channel-resolvability bound, lower/upper tail bounds, and Term 1/2/3 bounds. **Caught & fixed two issues:**
    1. *Binary entropy monotonicity gap in Theorem 2:* Applying $h(\Pr(J \neq U \mid B=1)) \le h(2^{-cK})$ in Term 1 and Term 3 requires $2^{-cK} \le 1/2$, i.e., $K \ge \lceil 1/c \rceil$ (not any $K \ge 1$ when $p > 1/3$). Fixed in `main.tex` (Construction and Conclusion of Theorem 2).
    2. *Table I reproducibility specification:* Evaluating \eqref{eq:T1} and \eqref{eq:T3b} literally (with $n\delta - 1$ and $2^{-cK}$) gives slightly smaller slopes (e.g., $0.736385$ vs.\ $0.746093$ at $p=0.05$), whereas retaining exact $\log_2 M - n(1-h(p))$ and the exact union bound $q_f := M \cdot 2^{-n} \sum_{w=0}^{w_n} \binom{n}{w}$ (both already established in the proof) certifies all 6 rows of Table I with strict outward rounding (`0.746163 > 0.746093`, `0.608340 > 0.608112`, `0.835455 > 0.835168`, `0.873080 > 0.873039`, `0.739407 > 0.738817`, `0.394752 > 0.392737`, and all 6 $R_0^{\min}$ lower bounds and $s_p$ upper bounds). Clarified the paragraph introducing Table I in `main.tex`.
  - **Theorem 3 & Remark 3:** Verified every explicit constant and inequality across $p \in \{0.01, 0.05, 0.1, 0.25, 0.4, 0.49, 0.499\}$ and verified Remark 3's $n = \Theta(\delta^{-3}) \implies O(R_0/\log_2(1/R_0))$ scaling. **Caught & fixed one boundary pedantry:** Condition (1) gives $t_0 \in [\frac{p+t_{\min}}{2}, p)$ (closed left endpoint, attained at $p=0.49$), not open $(\frac{p+t_{\min}}{2}, p)$. Fixed in `main.tex`.
  - **Theorem 4 & Remark 4:** Verified every rational fraction in Part (a) (`801/640000`, `7/12030`, `1411603/769920000`, `1437601/772312803`, difference `1848743585199/66068785920640000 > 2.7982e-5`, rational bits $> 3.9974e-5$, exact gap `6.012107...e-5 > 6.012e-5`) and Part (b) (`R0(2/5) = 0.25888913...`, exact rational-entropy identity, gap `0.00287933379... > 0.002879333`). Confirmed Remark 4's formal-verification claims match the Lean 4 proof accurately.
  - **Theorem 5 & Corollary 1:** Verified every Markov chain, conditional independence, and index in Steps 1--4 and verified the dithered cascaded-BSC reduction in Corollary 1. Clean.
  - **Section VI & Table II:** Independently verified all 12 rows of Table II (`[2,1]` Rep, `[3,2]` SPC, `[7,3]` Simplex, `[16,7]` Ext. BCH via 25-digit `mpmath.iv` FWHT, and $L$-bit repetition codes up to $L=749$), $p_{\mathrm{rep},2}^* \in [0.32177331436, 0.32177331437]$, and the $188.603 \times s_{0.49} > 188.5 \times s_{0.49}$ claim. **Caught & fixed one ambiguity and two prose/precision points:**
    1. *Noisy-ML relay definition (Section VI.A):* Replaced the ambiguous parenthetical with the exact formula $p_0(e) = (1 - q) P_{\mathrm{ML}}(0 \mid e) + q / M$ (which reproduces the `[3,2]` SPC and `[7,3]` Simplex rows of Table II to all 7 digits).
    2. *Section VI.B phrasing:* Fixed "By contrast, on the symmetric binary erasure channel..." to "For instance, on the symmetric binary erasure channel...".
    3. *Conclusion open question 1:* Replaced the unverified quantitative claim that existing converses "yield $-O(R_0^2)$" with the honest, accurate statement that they "leave a substantial second-order gap to this lower bound as $R_0 \to 0^+$".
- **Primary-source literature & BibTeX audit:**
  - Checked all references against DBLP / IEEE Xplore / Springer primary metadata and scanned relay error-exponent and opportunistic-relaying literature (confirming novelty of $C'_{\mathrm{BSC}}(p, p, 0^+) = 1$, the universal CF ceiling $s_p$, and universal CF suboptimality on the symmetric BSC primitive relay channel).
  - **Caught & fixed two genuine BibTeX metadata errors + added one missing converse reference:**
    1. `LiuOzgur20`: Corrected pages `5650--5661` $\to$ `5448--5455` (confirmed via DBLP `journals/tit/LiuO20` and IEEE Xplore DOI `10.1109/TIT.2020.3008599`).
    2. `PolyanskiyWu17`: Corrected booktitle `Convexity, Concentration and Discrete Structures` $\to$ `Convexity and Concentration` and pages `289--305` $\to$ `211--249` (Springer IMA Vol. 161, 2017).
    3. Added `Xue14` (F. Xue, *IEEE Trans. Inf. Theory*, vol. 60, no. 8, pp. 4786--4798, Aug. 2014) in Section I for complete converse-literature attribution.
- **Compilation & standalone re-audit:**
  - Automated audit: 217-word single-paragraph abstract (0 cites, 0 refs, 0 display equations), 17/17 BibTeX entries cited (0 uncited, 0 missing), 0 codebase/catalog leakage hits.
  - `tectonic -X compile main.tex --keep-logs` verified: 0 errors, 0 undefined refs/citations, 0 hyperref bookmark warnings, 0 BibTeX warnings (`main.blg` clean), 0 overfull hboxes; logs removed and final `main.pdf` (231.9 KiB) freshly compiled.

## Open Checks

The proof gaps and implementation order are tracked in the Lean campaign
below. The coordinator can independently replay and review each completed
package for AI (Agentic) Transactions on Information Theory.

## Current Lean coverage (2026-12-03)

All seven stated results are MATCH. The current
`PrimitiveBscRelay` guard covers 115 declarations. The table of verified
components records narrower claims and certified finite evaluations.

| Manuscript result | Lean theorem or certificate | Verdict |
|---|---|---|
| Lemma 1, concavity and super-letter CF achievability | `primitiveCapacity_mono`, `primitiveCapacity_concave`, `primitiveCapacity_continuous_slope`, `primitiveCapacity_ge_superLetterCf`, and `primitiveBscRelaySlope_ge_superLetterCf` | MATCH |
| Theorem 1, linear ceiling and exact initial slope of CF | `cf_lagrangian_ceiling`, `cf_conditional_sdpi`, `cf_threshold_root`, `cf_threshold_iff`, `cf_rates_universal_ceiling`, `cf_initial_slopes` | MATCH |
| Theorem 2, exact operational unit slope and universal CF suboptimality | `operational_slope_one` proves the right limit, the printed bound for every admissible $\delta$, its scalar limit, and strict separation at all sufficiently small positive budgets. It applies the audited Kim coding theorem pointwise to the physical super-channels. | MATCH |
| Theorem 3, quantitative second-order rate lower bound | `primitiveBscRelay_second_order`, including the explicit constants, uniform finite parameter estimates, deterministic codebook selection, and exact-budget transfer with the audited Kim input | MATCH |
| Theorem 4, minimal explicit counterexamples | `majority_three_rate`, `majority_three_rational_gap`, `threeRepetition_gap_expansion`, `twoRepetitionBlock_information`, `twoRepetition_cost_identity`, `twoRepetition_operational_rate`, `twoRepetition_gap_expansion`, and `twoRepetition_operational_gap_at_two_fifths`. The labelled endpoint evaluations are NUMERIC below. | MATCH |
| Theorem 5, product-input tensorization | `primitive_product_input_tensorization`, using `primitive_product_test_decomposition` and the unrestricted finite time-sharing rate from `primitiveTimeSharedCf` | MATCH |
| Corollary 1, cascaded BSC entropy tensorization | `cascaded_bsc_entropy_tensorization`, using the attained scalar maximum, the exact reverse-cascade score, and product-input tensorization | MATCH |

| Verified component or finite computation | Lean theorem or certificate | Verdict |
|---|---|---|
| Lemma 1(a), general operational monotonicity, concavity, positive-budget continuity, and extended right derivative | `primitiveCapacity_mono`, `primitiveCapacity_concave`, and `primitiveCapacity_continuous_slope` | MATCH |
| Lemma 1(a), physical concatenation and exact time sharing with a silent relay | `primitive_concat_code`, `primitiveAchievable_timeShare_zero`, and `primitiveBscRelayCapacity_zero_timeShare` | MATCH |
| Lemma 1(b), padding, exact physical pipe budget, and message subcodes | `primitiveAchievable_of_superLetter` transfers operational codes at all sufficiently large physical blocklengths. | MATCH |
| Lemma 1(b), exact-budget super-letter CF for the published auxiliary bound | `primitiveAchievable_of_superLetterCf`, `primitiveCapacity_ge_superLetterCf_of_card`, and `primitiveBscRelayCapacity_ge_superLetterCf`, with the audited Kim hypothesis below. | MATCH |
| Lemma 1(b), unrestricted finite test alphabets with the exact pipe cost | `sparse_auxiliary_weights`, `primitiveTest_reduce_auxiliary`, `primitiveCapacity_ge_superLetterCf`, and `primitiveBscRelaySlope_ge_superLetterCf` | MATCH |
| Theorem 1(a), universal Lagrangian bound | `cf_lagrangian_ceiling` (posterior kernel `cfGnat_le_entropy_slack`) | MATCH |
| Theorem 1(b), conditional SDPI on $k^3+k^2\le 1$, including threshold equivalence | `cf_conditional_sdpi`, `cf_threshold_root`, and `cf_threshold_iff` | MATCH |
| Theorem 1(c), both universal rate inequalities | `cf_rates_universal_ceiling` | MATCH |
| Theorem 1(c), both exact initial slopes | `cf_initial_slopes`, from `symmetricCf_witness` and `symmetricCf_gain_budget_limit` | MATCH |
| Theorem 2, destination cut $C_{\mathrm{BSC}}(p,p,R_0)\le 1-h(p)+R_0$ used in the proof | `primitiveBscRelayCapacity_le_destinationCut`, valid also for unequal crossover probabilities, proves the destination branch directly. | MATCH |
| Theorem 2, binomial-mass arithmetic and codebook alphabet size in the false-alarm calculation | `false_alarm_weight_comparison` and `slope_codebook_rate_lt_one` verify the upper-bound comparison of sums and the strict codebook rate ceiling. The arithmetic combines with the exact ensemble bound below. | MATCH |
| Theorem 2, Eq. `F1` and the weighted false-alarm bound | `bsc_codebook_false_alarm_probability_le` proves the printed bound for the actual uniform-message, i.i.d.-codebook law. `bsc_codebook_false_alarm_exponent` also proves the estimate with an arbitrary nonnegative weight on the selected word's noise. | MATCH |
| Theorem 2, finite Eq. `T2` | `conditionalCodebook_log_bound`, `iidCodebook_output_kl_le`, `bsc_codebook_resolvability_bound` | MATCH |
| Theorem 2, finite geometric bounds on the sum in Eq. `T2` and on the actual ensemble divergence | `bernoulliWeight_succ_mul`, `bernoulliWeight_lower_tail_geometric`, `bernoulliWeight_upper_tail_geometric`, `bsc_resolvability_sum_le_binomial_weight`, `bsc_codebook_resolvability_le_binomial_weight` | MATCH |
| Theorem 2, shifted selected-hit mass, type lower bound, and normalized output divergence in Eq. `L-T2` | `eventually_bernoulliWeight_shift_lower`, `bernoulliWeight_type_lower`, `bsc_resolvability_div_hit_tendsto_zero` | MATCH |
| Theorem 2, conditional entropy and information bounds for the actual threshold-erasure decoder | `bsc_threshold_relay_fano`, using the unconditional and normalized branch laws with the same destination marginal | MATCH |
| Theorem 2, destination label entropy given the output and codebook | `relayTrialLaw_label_conditionalEntropy`, including the exact average output divergence | MATCH |
| Theorem 2, finite scaled flag entropies used in Eqs. `L-T1` and `L-T3` | `bscHitMass_scaled_binaryEntropy_le`, with the true-hit flag obtained at $\beta=1$ | MATCH |
| Theorem 2, actual random-codebook limiting bounds on Terms 1 and 3 | `eventually_bscEnsemble_gain_cost` gives the printed liminf and limsup comparisons through all strict threshold values, with the exact floor for the codebook and shifted floor for the threshold. | MATCH |
| Theorem 2, conditional codebook averaging and deterministic positive score | `bscEnsemble_eq_codebook_average` and `exists_bscCodebook_positive_score` give the actual average and a fixed threshold decoder with positive score and auxiliary cardinality at most $2^n+1$. | MATCH |
| Theorem 2, identification of the deterministic test score and exact pipe cost | `bscCodebookScore_superLetter_eq`, including encoding collisions and lossless recoding of the relay erasure symbol | MATCH |
| Theorem 2, limit of the parameterized rate bound and implication from the operational slope to strict small-budget separation | `operationalSlope_ratio_limit` proves the scalar limit on the right of the slope bound. `strict_cf_gap_of_operational_slope` is applied to the operational limit in `operational_slope_one`. | MATCH |
| Theorem 2, finite-block Table I arithmetic | `attempts/primitive-relay-channel-bsc/code/certify_printed_slope_table.py` compares the six rows with certified endpoints. The finite decoder probability bounds are independently kernel-verified. | NUMERIC |
| Theorem 4(a), two rate inequalities at $R_0=1/3$ for every $0<p<1/2$ | `majority_three_rate` | MATCH |
| Theorem 4(a), exact witness expansion and eventual positivity | `threeRepetition_gap_expansion` | MATCH |
| Theorem 4(a), rational lower bound $3.997\cdot 10^{-5}$ at $p=19/40$ | `majority_three_rational_gap` | MATCH |
| Theorem 4(a), numerical lower bound $6.012\cdot 10^{-5}$ at $p=19/40$ | `majority_three_gap_of_entropy_gap` and `attempts/primitive-relay-channel-bsc/code/certify_majority_gaps.py` | NUMERIC |
| Theorem 4(b), normalized mutual-information rate in Eq. `eq:rep2-R` | `twoRepetition_rate_identity`, for the explicit fair tie-breaking test under the uniform repetition input | MATCH |
| Theorem 4(b), normalized pipe cost and its upper bound in Eq. `eq:rep2-R0` | `twoRepetition_cost_identity` | MATCH |
| Theorem 4(b), operational achievability at the exact pipe cost and the analytic lower bound in Eq. `eq:rep2-gap` | `twoRepetitionBlock_information`, `twoRepetition_operational_rate`, and `twoRepetition_operational_gap_at_two_fifths`, with the audited Kim input at block length two | MATCH |
| Theorem 4(b), exact witness expansion and eventual positivity | `twoRepetition_gap_expansion` | MATCH |
| Theorem 4(b), finite entropy expression at $p=2/5$ exceeds $0.002879333$ and the pipe budget lies in $(0.258889,0.258890)$ | `attempts/primitive-relay-channel-bsc/code/certify_majority_gaps.py` | NUMERIC |


**Numeric certificate.** The Python script uses only the standard library. For
$x\in[1,2]$ and $z=(x-1)/(x+1)$, its 32-term lower bound for $\ln x$ is
$2\sum_{j=0}^{31} z^{2j+1}/(2j+1)$. Its upper endpoint adds the exact
rational tail bound $2z^{65}/(65(1-z^2))$, obtained by using denominator $65$
in all remaining terms. Power-of-two range reduction, interval scaling
(including negative coefficients), and division by an enclosure of $\ln 2$
use exact fractions. The program checks both lower endpoints by exact
comparison. It prints strict inequalities over $1503/25000000$ and
$2879333/1000000000$, respectively. The same exact-rational script encloses the two-letter pipe budget between the two printed decimals. The operational lower bound and symbolic entropy identities are proved in Lean.

For Table I, the wrapper runs the existing outward-rounded
finite-block certificate at the printed $(p,\delta,K,n)$ values. It compares
the exact dyadic lower endpoints for the slope and pipe budget against the
printed decimal rationals and computes the CF ceiling coefficient exactly
from $p$. The finite codebook calculation uses an interval-certified integer
$M\le 2^{nR_c}$ and retains $\log_2 M$ explicitly, so it does not require
certifying the exact floor of an enormous real number. All six rows pass
with mpmath 1.4.1.

The opening December 3 editorial audit replayed the scoped 6,847-job Lake build, the main
module kernel check, and the 25 headline axiom prints. All declarations used
only standard axioms. The 169-statement lock and temporary site build passed.
Tectonic reported zero errors, undefined references or citations, and overfull
boxes. The manuscript source scan reported zero leakage.

## Lean campaign history (2026-12-02)

The module is `InfoTheory.PaperProofs.PrimitiveBscRelay`. For the majority witness,
the operational capacity unfolds to the supremum of nonnegative rates with a
deterministic binary encoder, relay index and decoder at every sufficiently large
physical blocklength, with average error tending to zero. Its relay message
count is the floor of $2^{n/3}$. The achieved mutual information is for the
uniform input to two conditionally independent majority outputs, and division by
three converts from repeated-bit blocks to bits per physical use.
For the universal ceiling, the single-letter joint law has mass
$P_X(x) W_Y(y\mid x)W_Z(z\mid x)Q(u\mid z)$ and the two BSC rows use crossover
$p$. The finite auxiliary labels are represented by `Fin kU`. Conditional
mutual information unfolds as $H(A,C)+H(B,C)-H(A,B,C)-H(C)$ in bits.
The weighted branch bound uses $s_p=(1-2p)^2/(1+(1-2p)^2)$. The two exact
chain identities rewrite it as $I(X;Y,U)-s_p I(U;Z\mid Y)$, with no pipe-rate
constraint on $Q$. The proof uses comparison functions with second derivative
$(\mu-t)/t$ or $1/(t(1-t))$ below the prior and monotonicity above it.
Each comparison is anchored at $\mu$, with continuity at the endpoints. This
replaces the integral Taylor remainder with two applications of derivative
monotonicity. The threshold enclosure lies strictly between
$0.1225605$ and $0.1225615$.

The frozen single-letter formula takes the supremum of the two-branch minimum
over all binary input laws and all kernels from the relay output, with a finite
auxiliary indexed by `Fin kU`. Its concavification takes the supremum of finite
nonnegative weighted averages with total weight one and mean pipe rate at most
the available rate.

**Published source form.** Checked the author-hosted published Allerton 2007
proceedings version of Kim, “Coding Techniques for Primitive Relay Channels,”
p. 130, Proposition 1, Eq. (2), and pp. 132–134, Proposition 3, Eq. (6),
Proposition 4, Eq. (9), and the comparison after Fig. 6.
[Published proceedings PDF](https://web.eng.ucsd.edu/~yhk/pdfs/allerton2007.pdf#page=4)
Eq. (6) maximizes $I(X;Y,U)$ under $I(U;Z\mid Y)\le R_0$. Eq. (9), titled
extended hash-and-forward, has exactly the manuscript's two branches and Markov
factorization and also gives the finite cardinality bound $|\mathcal U|\le |\mathcal Z|+1$. The frozen expression takes the same supremum over arbitrary
finite auxiliaries. Kim's time-sharing argument covers the corner at
$R_0=I(U;Z\mid Y)$: points below that budget are dominated by the chord from
the direct-link point to the corner, and above it the rate is already
available with the original formulation. The paper now names Eq. (9) as the
form actually used.

**Remaining proof dependencies and size estimates.**

1. **Remaining parts of Lemma 1, 400–750 Lean lines.**
   The finite-alphabet capacity definition matches the manuscript's floors
   and uniform-message average error. The block split, tail averaging,
   best-message subcode selection, and exact pipe budget are proved.
   Concatenate two physical codes with product message and relay labels,
   then remove the price of floor rounding via right-limit concavity.
   The explicit Kim Proposition 3 hypothesis retains the published auxiliary bound.
   For fixed input law, eliminate auxiliary symbols from an arbitrary
   finite test by moving its posterior weights along a null direction
   preserving the relay observation marginal and the average conditional
   pipe cost. Choose the sign to preserve or increase the achieved rate and
   stop when a weight vanishes. Iteration reaches the published bound.
2. **Theorems 2 and 3, 1,200–2,200 Lean lines following Lemma 1.**
   The finite false-alarm and resolvability estimates, including the sums of
   both geometric tails, are verified. Prove the eventual upper ratio and the
   fixed-shift lower comparison, including the explicit parameters needed for
   Theorem 3. Formalize the threshold-erasure decoder,
   the flags, and the conditional chain rules and Fano bounds for Terms 1 and 3.
   The hardest steps are the uniform tail comparison and the conditioning
   identities for those entropy bounds.
   Prove the binomial mass and geometric-tail inequalities, select a
   deterministic codebook by averaging, and combine its finite-letter gain
   and cost with Lemma 1(b), its slope quotient lemma, and the destination
   cut. The scalar binary-relative-entropy limit and the last implication
   from the operational limit to strict separation are already proved.
   For Theorem 3 verify the five threshold conditions simultaneously,
   then invert the lower bound on the attainable pipe rate. Its constants
   $C_p$ and $r_p$ need the manuscript's simultaneous smallness threshold
   $\delta_*(p)$, obtained by an explicit formula or a certified search for
   a rational satisfying the eventual tail bound.
3. **Remaining majority claims, 300–550 lines.** For the three-letter expansion
   combine the quadratic and quartic binary-entropy bounds with the rational
   expansion of $1-2q=k(3-k^2)/2$. For the two-letter witness, the
   joint law and the decoder information rate are proved. Evaluate
   $H(J\mid Y^2)$ from the four observation patterns and apply `test_entropy`
   to obtain $H(J\mid Z^2,Y^2)$. Subtract, divide by two, and apply
   Lemma 1(b). The $p=2/5$ arithmetic is already certified.
4. **Theorem 5 and Corollary 1, 750–1,200 lines.** Construct the $n$-letter
   product law and the auxiliary $(U,X^{i-1},Y_{\ne i})$. Prove the one-coordinate
   test-channel factorization, choosing arbitrary normalized rows at
   zero-mass observations. The general projection and conditional row-entropy
   identities `test_joint_map` and `test_entropy` are available. Prove the two chain-rule sums using the head/tail
   equivalence for finite sequences. For the pipe sum, after adjoining
   $Z^{i-1}$, use conditional independence of $X^{i-1}$ given
   $(Y^n,Z^{i-1})$ to remove it from both entropy terms. Use equal
   time-sharing weights $1/n$. Finish with the finite XOR dither,
   entropy invariance, and the uniform-prior reduction to $q\in[0,1/2]$.
   The most labor-intensive piece is the projection and conditioning API
   for arbitrary product laws with nonidentical coordinates.

**Proof clarifications.** Theorem 1(c) previously passed from the limit along
the symmetric test-channel budget to the full right-hand slope without stating
why the budgets cover an interval. Continuity at zero, strict positivity for
positive small parameters, and the intermediate value theorem fill this step.
The proof of Corollary 1 previously described the Lagrangian as an exact sum.
The rate identity and the pipe inequality give an upper bound by the sum
because $\lambda\ge 0$. The proof now states that inequality explicitly, leaving
the corollary unchanged. The small-crossover SDPI remark now constructs a
binary auxiliary whose rare posterior is any point of positive kernel and
whose other posterior restores the mean. Because the kernel is stationary at
the prior, the correction contributes only quadratically in the rare weight.
The prose after the corollary now quantifies the existence of a
successful correlated input. Arbitrary correlation is insufficient, as seen by
taking any correlated repetition input and a constant auxiliary.

The manuscript retains the original results and formulas. The changes identify
Kim's published rate form, specify the two rigorous numerical evaluations, and
state the exact scope of the machine verification. Editorial status remains
`major-update`.

**Earlier verification.** The initial Lean package passed its scoped build,
kernel replay, and axiom audit. The only Solutions edits removed `private`
in `CfUpperBound.lean`, after which `verify_proof.py --verify
primitive-relay-channel-bsc` passed. The frozen lock, numeric certificates,
Tectonic, source scan, and temporary site build passed.

## Round 2 cited hypotheses audit (2026-12-02)

At the time of this audit the Lean declarations used no literature assumptions.
The entries record the manuscript inputs and the scope of the published results.
The current explicit Lean premise is recorded in the Round 3 audit below.

| Hypothesis or input | Published source checked | Faithful | Action |
|---|---|---|---|
| Finite discrete memoryless primitive relay destination-cut bound in the proof of Theorem 2 | Y.-H. Kim, *Proc. 45th Allerton Conf. Commun. Control Comput.*, 2007, p. 130, Proposition 1, Eq. (2), [published PDF](https://web.eng.ucsd.edu/~yhk/pdfs/allerton2007.pdf#page=2) | Yes. The maximum is over all priors for an arbitrary joint transition law and the minimum has the exact destination branch $I(X;Y)+R_0$. Discarding the broadcast branch and maximizing the symmetric BSC direct link gives $1-h(p)+R_0$ in bits. The paper's all-sufficiently-large-blocklength code definition implies the source's sequence definition. | Proved for the BSC case used in Theorem 2. The citation remains for the full primitive-channel cut-set bound. |
| Single-letter CF coding input for Lemma 1(b), in its hard-budget formulation | Kim, same proceedings, p. 132, Proposition 3, Eq. (6), [published PDF](https://web.eng.ucsd.edu/~yhk/pdfs/allerton2007.pdf#page=4) | Yes with the source's auxiliary-cardinality condition. The maximization has the exact test channel $P_{\widehat Y_1\mid Y_1}$, constraint $I(Y_1;\widehat Y_1\mid Y)\le R_0$, and achieved rate $I(X;Y,\widehat Y_1)$ for arbitrary finite primitive channels. Its cardinality bound is $\lvert\widehat{\mathcal Y}_1\rvert\le \lvert\mathcal Y_1\rvert+1$. The preceding proof describes strict rate slack. | Kept as a manuscript coding input. A Lean hypothesis stating the published maximum must retain its cardinality and rate conventions. Arbitrary finite test alphabets, padding to every physical blocklength, and taking a limit at fixed budget require separate proofs. |
| Soft-budget single-letter rate compared in Theorem 1 and Theorem 5 | Kim, same proceedings, pp. 133–134, Proposition 4, Eq. (9), and Fig. 6, [published PDF](https://web.eng.ucsd.edu/~yhk/pdfs/allerton2007.pdf#page=5) | Yes for the two mutual-information branches and Markov factorization. Equation (9) optimizes with $\lvert\widehat{\mathcal Y}_1\rvert\le \lvert\mathcal Y_1\rvert+1$. The manuscript’s defined supremum allows all finite test alphabets. Kim separately discusses equality of time-shared achievable regions. | Kept as the source of the rate form. The Lean slope proofs use the defined supremum and an explicit binary test, so they require neither a coding hypothesis nor a support-size theorem. |
| General relay-channel CF theorem also cited in the proof of Lemma 1(b) | T. M. Cover and A. A. El Gamal, *IEEE Trans. Inf. Theory*, vol. 25, no. 5, 1979, p. 581, Theorem 6, Eqs. (76a)–(77), [published PDF](https://isl.stanford.edu/~cover/papers/transIT/0572cove.pdf#page=10) | Yes as a general-channel antecedent. It uses independent $X_1,X_2$, a finite auxiliary from $(Y_1,X_2)$, and the strict constraint $I(X_2;Y)>I(Y_1;\widehat Y_1\mid X_2,Y)$. Its statement has neither the primitive pipe model nor a super-letter padding conclusion. | Kept as background. Use Kim for the primitive coding statement and prove the operational transfer. |

### Round 2 verification of both CF slopes

The binary test construction `symmetricCf_witness` gives the exact gain
$h((1-k^2\xi)/2)-h((1-k\xi)/2)$ and budget
$h((1-k^2\xi)/2)-h((1-\xi)/2)$ for $0\le\xi\le1$. Its alphabet has
two symbols and the input is uniform. The raw CF witness uses the
two-branch minimum with the budget set to this test's cost.
`symmetricCf_gain_budget_limit` proves the gain/cost limit and eventual
strict positivity of the cost. Theorem `cf_initial_slopes` identifies
both frozen CF values at zero with $1-h(p)$ and both right-hand
difference-quotient limits with $k^2/(1+k^2)$, throughout $0<p<1/2$.
Intermediate values of the cost supply a test for every sufficiently
small positive pipe budget. No cited hypothesis enters these proofs.

The new supports and main module passed build, kernel replay, and axiom checks.
Both numeric certificates, the lock, Tectonic, source scan, and site build passed.

### Round 2 verification of the destination cut and repetition rate

`primitiveBscRelayCapacity_le_destinationCut` applies Fano to the physical
message and the pair of destination output and deterministic relay label.
It bounds the additional information by the entropy of the relay label and
uses the operational message and label floors. It proves the BSC destination
cut used in Theorem 2, including the zero pipe budget and unequal crossover
probabilities. `primitiveBscRelayCapacity_mono` embeds the smaller relay
alphabet in the larger one and preserves the original code's error exactly.

`twoRepetition_rate_identity` sums the fair tie-breaking test over both
relay observations and obtains three conditionally independent BSC outputs
given the uniform repeated bit. It computes the posterior entropy of the
two all-equal and six mixed words. The injective map from the bit to the
input pair `(X,X)` preserves mutual information, and division by two gives
the information rate per physical channel use in Theorem 4(b).

The two new supports and main module passed build, kernel replay, and axiom
checks. The lock, Tectonic, source scan, and temporary site build passed.

## Round 3 cited hypothesis audit (2026-12-02)

| Hypothesis | Published source | Faithful | Action |
|---|---|---|---|
| `KimPrimitiveCfBound` | Y.-H. Kim, “Coding Techniques for Primitive Relay Channels,” *Proc. 45th Allerton Conf. Commun. Control Comput.*, 2007, p. 132, Proposition 3, Eq. (6), with the code definition and uniform-message average error on p. 130. [Published proceedings PDF](https://web.eng.ucsd.edu/~yhk/pdfs/allerton2007.pdf#page=4) | Yes. In Eq. (6) each feasible input law and relay test contributes $I(X;Y,U)$ to a maximum that lower-bounds capacity. The Lean premise retains the hard pipe constraint $I(Z;U\mid Y)\le R_0$ and $\lvert\mathcal U\rvert\le\lvert\mathcal Z\rvert+1$. The code lengths are indexed by $n$ and use the same uniform-message average error. | Kept as an explicit coding hypothesis. The kernel proof takes a strictly smaller source rate from the capacity supremum and transfers its codes to all sufficiently large physical blocklengths. The test-alphabet reduction for arbitrary auxiliaries remains separate. |

### Verified Round 3 components

`primitiveAchievable_of_superLetter` groups arbitrary finite-channel input
words into physical blocks, uses a fixed symbol on the tail, and discards
the tail at both output terminals. It reuses the existing block equivalence
and selects a subcode with average error no larger than the super-code's.
Strict slack in the scaled message rate absorbs the incomplete block.
The relay label embeds into the physical pipe alphabet even when the
scaled pipe bound is tight. `primitiveAchievable_bsc_iff` and
`primitiveCapacity_bsc_eq` make the connection to the original BSC
operational definitions exact.

`primitiveAchievable_of_superLetterCf` applies that transfer to the
audited single-letter capacity bound. `primitiveBscRelayCapacity_ge_superLetterCf`
therefore proves the normalized information lower bound at the exact
physical pipe budget for auxiliaries within the published cardinality
bound. This step works at zero pipe budget as well. The finite-input
cardinality reduction for arbitrary stochastic test alphabets and the
general concavity proof remain separate steps.

`operationalSlope_ratio_limit` proves the scalar limit in the parameterized
lower bound using the zero first derivative of binary relative entropy at
its diagonal. `strict_cf_gap_of_operational_slope` proves the final separation
implication conditional on the unit operational limit. The finite
false-alarm comparison proves the binomial-weight inequality with the
printed exponent and verifies that the codebook rate lies strictly below
one. The random-code ensemble and its information estimates are still
needed to establish the operational slope.

- `lake build InfoTheory.PaperProofs.PrimitiveBscRelay` passed with the
  25-declaration guard.
- `lake env leanchecker` exited zero on the main module and on
  `PrimitiveBscRelaySupport.SuperLetter`, `SuperLetterCf`, `RareEventBasics`,
  and `SlopeCalculus`, in the `InfoTheory.PaperProofs` namespace.
- The 25 explicit headline `#print axioms` checks found only allowed
  axioms from `propext`, `Classical.choice`, and `Quot.sound`.
- `python3 scripts/verify_proof.py --check-lock` matched all 169 frozen
  files. No Solutions file changed.
- Tectonic reported zero errors, undefined references or citations,
  and overfull hboxes. Source leakage checks and the temporary site
  build passed.

### Round 4 random-codebook estimates (2026-12-03)

The published inputs were rechecked before this package. Kim’s author-hosted
Allerton proceedings, p. 130 and Proposition 3, Eq. (6), p. 132, use the
finite primitive channel, uniform-message average error, the hard mutual
information budget, and the auxiliary bound already recorded above.
Proposition 4, Eq. (9), pp. 133–134, remains the source of the comparison
formula. [Published proceedings PDF](https://web.eng.ucsd.edu/~yhk/pdfs/allerton2007.pdf#page=4)
Cover and El Gamal’s journal Theorem 6, p. 581, retains independent inputs and
its strict relay-channel information constraint. It remains background.
[Published journal PDF](https://isl.stanford.edu/~cover/papers/transIT/0572cove.pdf#page=10)

| Hypothesis | Source | Faithful | Action |
|---|---|---|---|
| `KimPrimitiveCfBound` | Y.-H. Kim, *Proc. 45th Allerton Conf. Commun. Control Comput.*, 2007, p. 130 and Proposition 3, Eq. (6), p. 132 | Yes. The hard budget, finite alphabets, cardinality bound, and average error match. | Kept in the operational transfer. The ensemble estimates use no literature premise. |

The normalized fiber `C(m)=x` in an i.i.d. codebook has mass `P(x)`.
`conditionalCodebook_log_bound` computes the off-index likelihood mean
within that fiber and applies log concavity. `iidCodebook_output_kl_le`
rewrites the average output KL divergence as an average over the selected
message, output, and fiber. The sum counts each message label once and allows
repeated words. For the BSC with uniform codewords, the output reference law
is uniform and the fibers of the Hamming distance have exactly `n.choose w`
words. `bsc_codebook_resolvability_bound` consequently proves the whole finite
right-hand side of Eq. `T2` in bits for every positive $M$, including the
manuscript's floor choice.


`codebook_false_alarm_on_selected_fiber` proves the finite union bound over
competing labels in a fixed codeword fiber, with the exact number $M-1$ of
competitors. `codebook_false_alarm_weighted_le` integrates it against a
nonnegative likelihood of the observation. The BSC specialization proves
the uniform Hamming-ball mass, the binomial noise-weight law, and the weighted
estimate. Combining it with the verified binomial comparison and averaging
uniformly over the transmitted label gives the printed Eq. `F1`. The weight
can be the true-hit indicator, giving the corresponding joint estimate
without a separate assumption of event independence.

The operational proof still needs the threshold-erasure decoder and its
information decomposition and entropy bounds (about 400–700 lines), the
geometric tail sums, exact type-counting prefactor, and the asymptotic
resolvability and threshold estimates (about 300–500 lines), and the
deterministic-book selection and operational time-sharing limit (about
150–350 lines after concavity). The seven full-result verdicts above are
unchanged.

**Verification.** The scoped Lake build completed 6,849 jobs. Kernel replay
exited zero for `PrimitiveBscRelaySupport.RareEventResolvability` and the main
module. All 34 explicit headline axiom checks found only standard axioms.
The 169-statement frozen lock, temporary site build, and source scan passed.
Tectonic reported zero errors, undefined references or citations, overfull
boxes, and bookmark warnings. The two majority endpoint comparisons and all
six finite-block Table I rows replayed successfully.

### Round 4 geometric control of resolvability (2026-12-03)

`bernoulliWeight_succ_mul` is the adjacent-weight identity after clearing
its denominators. The lower and likelihood-weighted upper pointwise bounds
follow by iterating that identity. `bsc_resolvability_sum_le_binomial_weight`
uses the two floor inequalities for $w_0$, the half-floor lower bound on $M$,
and the upper ratio constraint with its positive denominator cleared. It
proves the two exact log estimates before summing the lower arithmetic–
geometric series and upper geometric series. It obtains the factor

$$
C_2=\frac{2+c}{1-\rho_1}+\frac{c\rho_1}{(1-\rho_1)^2}
    +\frac{2^{1+c}\rho_2}{(1-\rho_2)\ln 2},
\qquad \rho_1=\frac{t_0(1-p)}{(1-t_0)p}.
$$

`bsc_codebook_resolvability_le_binomial_weight` applies the certified finite
Eq. `T2` to the actual ensemble and bounds its divergence by $b(w_0)C_2$.
For fixed $t_0,K$, the remaining step to Eq. `L-T2` is to choose a uniform
$\rho_2<1$ and prove $b(w_0-K)\ge(\rho_1^K/2)b(w_0)$ eventually.
The first follows by bounding $n-w_0<n(1-t_0)+1$ and $w_0+1>nt_0$,
then absorbing the constant using the positive margin
$\rho_2 t_0(1-p)^2-(1-t_0)p^2$. For the second, choose
$\beta=\rho_1(1-1/(2(K+1)))$, bound the $K$ backward adjacent ratios
below by $\beta$ using the floor inequalities and the positive margin
$t_0(1-p)-\beta(1-t_0)p$, then use Bernoulli's inequality to obtain
$\beta^K\ge\rho_1^K/2$. Combine with $p_{\mathrm{hit}}\ge b(w_0-K)$.
For Theorem 3, make the thresholds uniform at its explicit $n(\delta)$.
The new bounds use no literature premise.

**Exact finite dependencies for Terms 1 and 3.** Use the joint law of the
independent i.i.d. codebook $\mathcal C$, uniform label $U$, and two product
BSC outputs given $\mathcal C(U)$. Let $J$ be `some m` on the unique
within-radius label $m$ and `none` otherwise. Set $B$ to the true-hit flag
and $E$ to `J.isSome`. Prove that $B$ is independent of
$(U,Y^n,\mathcal C)$ by the binary weight law and the factorization of the
product BSC rows. If there is no competing hit, $J$ is `some U` exactly
when $B=1$. The weighted false-alarm theorem with weights $1$, $B$, and
$1-B$ gives the three error estimates needed for conditioning.

Write $D=(Y^n,\mathcal C)$, $a=\Pr(B=1)$, $\eta=2^{-cK}$,
$e=\Pr(B\ne E)$, $f=\Pr(J\ne\text{some }U\mid B=1)$, and
$g=\Pr(E=1\mid B=0)$. Under $0<a<1$ and $\eta\le1/2$ the estimates
are $e\le\eta a$, $f\le\eta$, and $g\le\eta a$. The remaining
finite identities and inequalities can be formalized in this order.

1. For each fixed codebook, the destination row entropy is $nh(p)$ and
   the output entropy is $n-D(P_{Y^n\mid\mathcal C}\|U_n)$. Averaging gives
   $H(U\mid D)=\log_2 M-n(1-h(p))+\mathbb E D(P_{Y^n\mid\mathcal C}\|U_n)$.
   Establish the mutual-information decomposition by treating the selected
   word as a deterministic function of $(\mathcal C,U)$ and $J$ as a
   deterministic function of $(\mathcal C,Z^n)$.
2. For Term 1, expand $I(U;J,B\mid D)$ in both orders. The contribution
   from $I(U;B\mid D)$ is zero by independence. Use Fano on $B$ with
   estimator `J.isSome` and on $U$ with estimator from $J$ on the hit branch.
   This gives $I(U;J\mid D)\ge a[H(U\mid D)-h(f)-f\log_2 M]-h(e)$.
3. For Term 3, adjoin $B$ to $J$ before conditioning. On $B=1$, use the
   entropy chain rule and Fano with `some U` as an estimator of $J$.
   The resulting bound $H(U\mid D)+h(f)+f\log_2 M$ implies the printed
   one with $\log_2(M+1)$. On $B=0$, use the constant estimator `none`,
   which gives $h(g)+g\log_2 M$. Average the two bounds using $a$ and
   $1-a$, add $h(a)$, and use the monotonicity of $h$ on $[0,1/2]$.

This requires normalized positive-mass branch laws and their conditional
entropy averaging identities. The probability bounds alone do not supply
those entropy steps. The full result table remains at one MATCH and six NONE.

**Verification.** The scoped Lake build completed 6,851 jobs. Kernel replay
exited zero for `PrimitiveBscRelaySupport.RareEventBinomialTail` and the main
module. The 39 explicit axiom prints contained only standard axioms. The
169-statement lock, temporary site build, and source scan passed. Tectonic
reported zero errors, undefined references or citations, overfull boxes, and
bookmark warnings. The numeric scripts and claims are unchanged from the
verified random-codebook package.


### Round 5 selected-hit probability and conditional entropy (2026-12-03)

| Component of Theorem 2 | Lean declaration | Scope |
|---|---|---|
| Uniform upper adjacent ratio for all sufficiently large blocklengths | `eventually_bsc_upper_ratio_lt_one` | The threshold satisfies the strict lower bound used in the paper. |
| Shifted selected-hit weight | `eventually_bernoulliWeight_shift_lower` | For fixed $K$, the bound retains the printed factor $\rho_1^K/2$. |
| Type-counting lower bound on the hit probability | `bernoulliWeight_empirical_ge`, `bernoulliWeight_type_lower` | The binomial mass at its own empirical parameter is maximal. An exact likelihood ratio gives the factor $(n+1)^{-1}2^{-nd(w/n\Vert p)}$ for $0<w<n$. |
| Normalized resolvability limit | `bsc_resolvability_div_hit_tendsto_zero` | Equation `L-T2` for the actual codebook ensemble. The denominator uses the exact shifted hit probability. |
| Conditional entropy and information inequalities | `rareEvent_conditional_fano_bounds` | Two finite hit and miss laws with the same $(U,Y^n,\mathcal C)$ marginal and the three flag or label error bounds. The hit-branch pipe-cost bound uses $\log_2 M$ via sharp Fano on the erasure alphabet of size $M+1$. |

The operational theorem still requires instantiating the two branch laws,
identifying the exact destination conditional entropy, passing from the
finite Fano bounds to their normalized limits, and selecting and
time-sharing a deterministic codebook. The formal theorem coverage row
stays NONE while these steps remain open.

**Cited-premise check.** The new declarations take no literature premise.
Rechecked the author-hosted published Allerton 2007 PDF, p. 132,
Proposition 3, Eq. (6). Its bound is optimized over a test channel from
the relay observation, uses a hard pipe-rate inequality, and admits
at most one more test symbol than relay symbols. These are the parameters
in the existing `KimPrimitiveCfBound`.

**Verification.** `lake build InfoTheory.PaperProofs.PrimitiveBscRelay`
completed 6,855 jobs. `lake env leanchecker` exited zero for the main
module and its changed support modules `RareEventBinomialTail`,
`RareEventHit`, and `RareEventEntropy`. All 45 explicit `#print axioms`
commands reported only standard axioms. The 169-file statement lock,
standalone manuscript source scan, temporary site build, and Tectonic
checks passed. No Solutions module changed.


### Round 5 actual threshold decoding law (2026-12-03)

`RareEventDecoder` defines the deterministic decoder on the codebook's
message-label alphabet with an erasure symbol. The decoder checks uniqueness
of the label in the relay ball, so its semantics include colliding
codewords. `relayTrialLaw_branch_side` proves equality of the side
marginals under the two normalized branch laws.
`relayTrialLaw_branch_competing_mass_le` bounds the competitor probability
by $2^{-cK}p_{\mathrm{hit}}$ on each branch, and `relayTrialLaw_flag_eq`
identifies the joint trial and flag law with the unfactored BSC law.
`bsc_threshold_relay_fano` therefore bounds conditional gain and pipe
entropy for the actual decoder, with no abstract error premise. The
destination conditional entropy identity
`relayTrialLaw_label_conditionalEntropy` gives exactly
$\log_2 M-n(1-h(p))+\mathbb E D(P_{Y^n\mid\mathcal C}\|U_n)$.

| Hypothesis | Published source checked | Faithful | Action |
|---|---|---|---|
| `KimPrimitiveCfBound` | Y.-H. Kim, *Proc. 45th Allerton Conf. Commun. Control Comput.*, 2007, Proposition 3, Eq. (6), p. 132 (code definition p. 130). [Author-hosted published proceedings](https://web.eng.ucsd.edu/~yhk/pdfs/allerton2007.pdf#page=4) | Yes. Each feasible test in the published maximization has the hard pipe budget, the bound on the test alphabet, and the uniform-message average-error convention carried in Lean. | Kept only for the earlier block transfer. The true-hit law, decoder bounds, and entropy identity are unconditional. |

**Remaining proof order.**

| Stated result | Remaining steps and dependency | Estimated Lean lines |
|---|---|---:|
| Theorem 2 | Apply the verified scaled flag entropies to the prescribed floor sequences. Take the real-rate and threshold floor limits and derive `L-T1` and `L-T3`. Express the conditional information and pipe entropy as averages over the codebook. Select a codebook of positive score, push the uniform label prior through its possibly noninjective encoder, and apply the verified block transfer. Obtain difference quotients at all small physical budgets by operational time sharing with the direct link. | 600–950 |
| Lemma 1 | Prove concatenation for arbitrary finite primitive channel codes, including floor bounds, subcode extraction and padding. Use right-limit regularization for exact-budget concavity and specialize at zero. Preserve both relevant mutual informations in an arbitrary-auxiliary support reduction. | 500–850 |
| Theorem 3 | Use the conditional-codebook and entropy inequalities with varying `δ, K, n`, verify the uniform constants and floors, and invert the explicit lower bound on the useful pipe budget. Reuse the finite score and time-sharing bridge from Theorem 2. | 650–950 |
| Theorem 4 | Prove the two-letter test's conditional pipe entropy and the equivalence between independent observations in the witness and the physical grouped BSC channel. Apply the exact-budget transfer and use the certified rational comparison. Finish both stated expansion bounds. | 300–500 |
| Theorem 5 | Factor the independent block law, formalize the coordinate auxiliaries, and control both branches of the minimum through conditional chain rules. The hardest step is verifying the auxiliary Markov property after adjoining the other coordinates. | 550–900 |
| Corollary 1 | Apply Theorem 5 to a uniform input and prove the finite dither symmetrization and cascaded BSC entropy algebra. | 150–250 |

**Verification.** The scoped umbrella build completed 6,857 jobs. Kernel
replay exited zero for `PrimitiveBscRelaySupport.RareEventDecoder` and
`PrimitiveBscRelay`. The 51 explicit `#print axioms` commands reported
only standard axioms. The 169-file statement lock and temporary site build
passed. Tectonic reported zero errors, undefined references and citations,
overfull boxes, and bookmark warnings. The standalone source scan passed.
The two numerical certificates passed earlier in the same round.


### Round 5 normalized finite flag entropies (2026-12-03)

`binaryEntropy_le_rare_event_log` proves the finite bound
$h(x)\le x(1/\ln 2-\log_2 x)$ for $x\in[0,1]$.
`bscHitMass_neg_log2_le` derives a reciprocal logarithm bound from the
binary type probability. For $a=p_{\mathrm{hit}}$, the resulting
`bscHitMass_scaled_binaryEntropy_le` proves
$h(\beta a)/(na)\le\beta[d(w/n\|p)+(1/\ln 2-\log_2\beta+\log_2(n+1))/n]$
for $0<w<n$ and $0<\beta\le1$. Setting $\beta=1$ and $\beta=2^{-cK}$
gives the finite entropy penalties used for Terms 1 and 3. These
declarations use no cited premise.

**Verification.** `lake build InfoTheory.PaperProofs.PrimitiveBscRelay`
completed 6,859 jobs. `lake env leanchecker` exited zero for
`PrimitiveBscRelaySupport.RareEventEntropyRate` and the main module.
All 54 explicit axiom reports contained only standard axioms. The
169-file statement lock, temporary site, standalone source scan, and
Tectonic checks passed.


## Lean campaign, round 6 (2026-12-03)

### Normalized rare-event information bounds

`eventually_primitiveCodeSize_bounds` and `log2_primitiveCodeSize_div_tendsto`
prove the exponential floor estimates and the exact limiting rate.
`eventually_shifted_threshold_bounds` and `shifted_threshold_div_tendsto`
prove the exact false-alarm margin and empirical decoding threshold.
`eventually_scaled_hit_entropy_lt` converts the normalized binary type
bound to its limiting upper comparison. Combining this with the exact
conditional-entropy identity and the normalized resolvability limit proves
`eventually_bscEnsemble_gain_cost`, the actual normalized limiting
comparisons in `L-T1` and `L-T3`. The proof uses the larger logs and fixed
false-alarm envelope appearing in the paper's limit constants. It supplies
the eventual strict-inequality forms of the liminf and limsup comparisons,
without assuming convergence of the respective normalized gain and cost.

The new declarations use no literature hypothesis. The existing
`KimPrimitiveCfBound` remains confined to the operational block transfer.
The cited hypotheses audit records the published Allerton 2007 Proposition 3,
Eq. (6), p. 132, with the code convention from p. 130. No result statement
was changed. The sizing table in the last round already covers Lemma 1,
Theorems 3–5, and Corollary 1. The remaining chain for Theorem 2 consists of
averaging over codebooks, extracting a deterministic test with positive score,
and converting the score to the exact operational limit using time sharing.

**Verification.** `lake build InfoTheory.PaperProofs.PrimitiveBscRelay`
completed 6,861 jobs. `lake env leanchecker` exited zero for the main
module and `RareEventEntropy`, `RareEventHit`, and `RareEventLimits`.
All 60 explicit axiom prints reported only standard axioms. Tectonic had
zero errors, undefined references or citations, and overfull boxes. The
standalone source scan, temporary site build, and all 169 frozen-statement
locks passed.


### Deterministic threshold codebook

`symmetric_bsc_block_trans` identifies the actual grouped BSC broadcast
transition as the product of the two independent block BSC rows.
`bscEnsemble_eq_codebook_average` proves that both conditional quantities
in the ensemble are expectations of their fixed-codebook versions. The
entropy proof retains the codebook value in each of the pushforwards and
cancels its entropy by the finite DMC chain rule. Applying the exact
Term 1 and Term 3 limiting bounds and the normalized KL limit,
`exists_bscCodebook_positive_score` gives a deterministic codebook with
positive score for every nonnegative slope satisfying
$s(\delta+d(t_0\|p))<\delta$. The exact codebook floor and $R_c<1$
bound its alphabet by $2^n+1$ after adding erasure. These statements have
no cited premises.

**Verification.** `lake build InfoTheory.PaperProofs.PrimitiveBscRelay`
completed 6,863 jobs. `lake env leanchecker` exited zero for the main
module and `RareEventDecoder` and `RareEventEnsemble`. All 63 explicit
axiom reports contained only standard axioms. Tectonic had zero errors,
undefined references or citations, and overfull boxes. The statement lock,
standalone source scan, and temporary site build passed. Both majority
rational comparisons and all six certified slope-table endpoint
comparisons replayed successfully.


### Exact operational initial slope

`bscCodebookScore_superLetter_eq` identifies the finite score with
$I(X^n;Y^n,J)-n(1-h(p))-s I(Z^n;J\mid Y^n)$ on the physical grouped BSC.
The input distribution is the pushforward of the uniform message law. Both
identities allow coincident codewords. Lossless relay-symbol recoding gives
a test of size $M+1$ for the verified block transfer.

`primitive_concat_code` proves the average-error union bound for two codes
and takes the product of their relay alphabet sizes.
`primitiveAchievable_timeShare_zero` rounds the active block length down,
so the concatenated code respects the exact pipe budget at every sufficiently
large physical length. It retains a lowest-error message subcode and uses a
single relay symbol in the direct-link block.
`primitiveBscRelayCapacity_zero_timeShare` gives the resulting chord from
zero budget. The deterministic positive score gives an achievable strict
comparison at a positive budget. The chord extends it to all sufficiently
small positive budgets. `operational_slope_one` combines these comparisons
with the destination cut and the verified scalar limit. Its conclusion also
includes the strict small-budget separation from time-shared single-letter CF.
No stated result was changed.

#### Cited hypotheses audit

| Hypothesis | Published source checked | Faithful | Action |
|---|---|---|---|
| `KimPrimitiveCfBound` | Y.-H. Kim, “Coding Techniques for Primitive Relay Channels,” *Proc. 45th Allerton Conf. Commun. Control Comput.*, 2007, Proposition 3, Eq. (6), p. 132, with the code definition on p. 130. [Author-hosted published proceedings](https://web.eng.ucsd.edu/~yhk/pdfs/allerton2007.pdf#page=4) | Yes. The hard pipe constraint, the bound $\lvert\mathcal U\rvert\le \lvert\mathcal Z\rvert+1$, and the uniform-message average-error capacity agree. | Kept as an explicit hypothesis for the operational coding step. |
| `BscBlockKimBound` | The same Proposition 3 and Eq. (6), applied to each positive-length grouped symmetric BSC broadcast channel. | Yes. Each grouped channel is finite and discrete memoryless. The specialization preserves the test alphabet bound and hard pipe constraint on the grouped alphabets. | Kept as the pointwise specialization of `KimPrimitiveCfBound` for Theorem 2. |

**Remaining proof order.**

| Stated result | Dependency and hardest remaining step | Estimated Lean lines |
|---|---|---:|
| Lemma 1(b) | Factor each test into posterior relay distributions and weights. Reweight those posteriors while preserving the relay distribution and the conditional-entropy coordinate determining the pipe cost. Use a null direction on the current support to decrease $H(X\mid Y,U)$ and remove one weight. Iterate down to $\lvert\mathcal Z\rvert+1$. Reconstruct the test, including relay symbols of zero marginal mass. | 220–450 |
| Theorem 3 | Use $K=\lceil(2/c)\log_2(1/\delta)\rceil$ and $n=\lceil A\delta^{-4}\rceil$ to make the finite estimates `S-T1`–`S-T3` uniform at small $\delta$. Select a codebook with score at least $np_{\mathrm{hit}}\delta^2$, prove its pipe budget is at least $2^{-C_4/\delta^2}$, and apply the exact chord from zero. Invert that scale with $\delta=\sqrt{C_4/\log_2(1/R_0)}$. | 650–950 |
| Theorem 5 | Factor the product law and construct each $U_i=(U,X^{i-1},Y_{\ne i})$. Prove the single-letter Markov property and the exact rate chain rule. Compare pipe entropies by conditioning on $Z^{i-1}$, then remove $X^{i-1}$ by the factored conditional law. Average these tests in the time-shared single-letter formula. | 550–900 |
| Corollary 1 | Use the coordinate step of Theorem 5 after proving finite binary dither symmetrization. Evaluate the cascaded BSC entropy expression, and prove that the continuous scalar objective attains its maximum on $[0,1/2]$. | 150–250 |

**Estimated remaining effort:** 1,570–2,550 Lean lines across four stated results.

**Verification.** `lake build InfoTheory.PaperProofs.PrimitiveBscRelay`
completed 6,869 jobs. `lake env leanchecker` exited zero for
`InfoTheory.PaperProofs.PrimitiveBscRelay` and the three support modules
`RareEventWitness`, `OperationalTimeSharing`, and `OperationalSlope`.
All 68 explicit `#print axioms` reports contained only `propext`,
`Classical.choice`, and `Quot.sound`. The 169-file statement lock passed.
Both exact rational witness comparisons and all six outward-rounded slope
rows passed their certificate scripts. Tectonic produced zero errors,
undefined references or citations, and overfull boxes. The standalone
source scan and temporary site build passed.


### General operational concavity and the extended right slope

`primitiveAchievable_timeShare_of_le` proves exact-budget time sharing of
any two finite primitive relay codes, with the block using the larger pipe
rate rounded down. The proof specializes to the existing silent-relay
chord. `primitiveAchievable_to_dmc` obtains boundedness of achievable rates
from decoding on the full broadcast output. `primitiveCapacity_mono`,
`primitiveCapacity_concave`, and `primitiveCapacity_continuous_slope` prove
all of Lemma 1(a), including the limit of the nonnegative secant slopes in
$[0,\infty]$ as the budget decreases to zero.
`primitiveCapacity_ge_superLetterCf_of_card` instantiates the published
coding theorem and the exact-budget block transfer for arbitrary finite
primitive channels with cardinality-bounded test alphabets. It uses the
same audited `KimPrimitiveCfBound` and requires no additional literature
premise. The arbitrary-auxiliary reduction in Lemma 1(b) is still needed.

**Verification.** `lake build InfoTheory.PaperProofs.PrimitiveBscRelay`
completed 6,869 jobs. `lake env leanchecker` exited zero for
`InfoTheory.PaperProofs.PrimitiveBscRelay` and
`InfoTheory.PaperProofs.PrimitiveBscRelaySupport.OperationalTimeSharing`.
All 74 explicit `#print axioms` reports contained only standard axioms.
Tectonic reported zero errors, undefined references or citations, and
overfull boxes. The standalone source scan, 169 statement locks, and temporary
site build passed.


### Two-repetition relay cost

`twoRepetition_cost_identity` proves Eq. `eq:rep2-R0` for the fair
randomized tie-breaking test on the same independent BSC pair law as
`twoRepetition_rate_identity`. It uses the entropy of the test row given
the relay observations and the exact posterior of the test bit given the
destination observations. The $2p(1-p)$ contributions cancel in
$I(Z^2;J\mid Y^2)$, and the conditional mutual information is divided by
two physical uses. The theorem also proves $R_0(p)\le (1+(1-2p)^2)/4$.
The pipe-cost identity uses no cited premise. For operational achievability,
use `finTwoArrowEquiv Bool` for the length-two input and observation words
and `finTwoEquiv` for the test bit. Apply `symmetric_bsc_block_trans` to
the repeated input and `Fin.prod_univ_two` to both row products. Use
`family_joint_map` and `test_joint_map` to transfer the prior and relay test,
then preserve the two information quantities under bijective recoding. The
resulting test has two output symbols, within the published cardinality
bound for the four relay words. Apply `primitiveCapacity_ge_superLetterCf_of_card`
at this exact pipe cost and use the certified finite entropy comparison.

**Verification.** `lake build InfoTheory.PaperProofs.PrimitiveBscRelay`
completed 6,877 jobs. `lake env leanchecker` exited zero for
`InfoTheory.PaperProofs.PrimitiveBscRelay` and
`InfoTheory.PaperProofs.PrimitiveBscRelaySupport.TwoRepetition`. The guard
and all 75 explicit `#print axioms` reports contained only standard axioms.
Tectonic reported zero errors, undefined references or citations, and
overfull boxes. The standalone source scan, 169-file statement lock,
and temporary site build passed.


### Witness expansions at crossover one half

`threeRepetition_gap_expansion` and `twoRepetition_gap_expansion` prove
fourth-order remainders and strict positivity near $k=0^+$ for the exact
closed-form witness rates. `threeRepetitionGap` uses the exact achieved rate
in the first inequality of Eq. `eq:maj3-rate` and the ceiling at budget $1/3$.
`twoRepetitionGap` uses the exact rate and cost in Eqs. `eq:rep2-R` and
`eq:rep2-R0`. The entropy estimates apply to the posterior biases
$2k_{\mathrm{maj}}/(1+k_{\mathrm{maj}}^2)$ and
$k(3+k^2)/(1+3k^2)$, respectively. The normalized remainders are bounded by
$100 k^4$ for $0\le k\le 1/8$, with normalization $2\ln 2$.
Eq. `eq:rep2-asymp` now states the verified two-sided expansion at the exact
pipe cost. Both declarations use only the existing proved binary-entropy
bounds. The grouped-law identity and operational comparison described above
remain for Theorem 4(b).

**Verification.** `lake build InfoTheory.PaperProofs.PrimitiveBscRelay`
completed 6,879 jobs. `lake env leanchecker` exited zero for
`InfoTheory.PaperProofs.PrimitiveBscRelaySupport.WitnessExpansions` and
`InfoTheory.PaperProofs.PrimitiveBscRelay`. The guard and all 77 explicit
axiom prints reported only standard axioms. Tectonic had zero errors,
undefined references or citations, and overfull boxes. The standalone source
scan, all 169 statement locks, and temporary site build passed.


### Operational two-repetition witness

`twoRepetitionBlock_information` identifies the actual two-use symmetric BSC
block law with the repeated-bit law, using the constant-word input map and
lossless recodings of both observation pairs and the test bit. On the
support of the repeated-word prior the grouped row factors into the four
single-use BSC probabilities. Off that support both laws have zero mass.
The physical mutual information and conditional mutual information equal
the previously computed rate and cost under these recodings.

`twoRepetition_operational_rate` applies the exact-budget block transfer at
the resulting cost. `twoRepetition_operational_gap_at_two_fifths` combines
this operational lower bound with the time-shared CF ceiling and proves
the exact rational-entropy lower bound in Eq. `eq:rep2-gap`. The independent
exact-rational script verifies its printed strict decimal lower bound and
the printed pipe-budget interval. Together with the previous exact
three-repetition code and the two asymptotic expansions, this completes
Theorem 4.

| Cited hypothesis | Published source checked | Faithful? | Action |
|---|---|---|---|
| `KimPrimitiveCfBound` at block length two | Y.-H. Kim, *Proc. 45th Allerton Conf. Commun. Control Comput.*, 2007, Proposition 3, Eq. (6), p. 132, with the average-error code definition on p. 130. [Author-hosted published proceedings](https://web.eng.ucsd.edu/~yhk/pdfs/allerton2007.pdf#page=4) | Yes. The two-use broadcast law is a finite discrete memoryless super-channel. The binary test has two symbols, within the published bound of five. The premise retains the exact hard constraint on the conditional mutual information. | Kept as the published operational coding input. |

**Verification.** `lake build InfoTheory.PaperProofs.PrimitiveBscRelay`
completed 6,891 jobs. `lake env leanchecker` exited zero for
`InfoTheory.PaperProofs.PrimitiveBscRelaySupport.TwoRepetition` and
`InfoTheory.PaperProofs.PrimitiveBscRelay`. The guard and all 80 explicit
`#print axioms` reports contained only standard axioms. Both exact-rational
gap comparisons, the exact-rational pipe-budget interval, and all six
Table I endpoint comparisons passed. Tectonic had zero errors, undefined
references or citations, and overfull boxes. The standalone source scan,
169 statement locks, and temporary site build passed.

## Round 7 proof plan

| Priority | Open result | Estimate | Proof and hardest dependency |
|---|---|---:|---|
| 1 | Lemma 1(b) | 250–500 Lean lines | Preserve the relay marginal and conditional relay entropy by reweighting the posterior laws. Choose a null direction that does not increase the conditional input entropy, eliminate a positive weight, and reconstruct the test on the smaller alphabet. The reconstruction must cover zero relay mass. |
| 2 | Theorem 5 | 550–900 Lean lines | Factor the independent block law, construct the coordinate auxiliaries, and prove the Markov condition and the two entropy inequalities using finite chain rules. The auxiliary Markov condition with other-coordinate history and observations is the main dependency. |
| 3 | Theorem 3 | 650–950 Lean lines | Make the rare-event resolvability and information estimates uniform in the changing parameters, then invert the explicit positive-budget bound. The joint control of integer floors, tails, and second-order constants is the main dependency. |
| 4 | Corollary 1 | 150–250 Lean lines | Symmetrize the product input with a binary dither and evaluate the resulting BSC formula. Transfer the bound through Theorem 5 and prove attainment of the scalar maximum. |

### Unrestricted auxiliary alphabets in Lemma 1(b)

For a finite relay test, `primitiveTest_reduce_auxiliary` produces a test
with at most `Fintype.card Z + 1` outputs, identical conditional mutual
information for the pipe, and a weakly higher test rate. The rows of the
test law are preserved by scaling unnormalized columns. Column conditional
entropies vary linearly under this scaling because the two entropy sums
have the same total mass. No posterior division is needed on relay
letters of marginal mass zero. The physical transfer and the exact
BSC secant inequalities therefore apply to every original finite test.

The Kim premise is the published Allerton 2007 Proposition 3, Eq. (6),
p. 132, checked in the author-hosted proceedings. The formal premise
retains its upper bound on auxiliary size, and Lean supplies the
reduction before invoking it. No second literature premise was added.
[Published source](https://web.eng.ucsd.edu/~yhk/pdfs/allerton2007.pdf#page=4)

The numbered Lemma 1 statement is unchanged. Its manuscript proof now
includes the cardinality reduction. The next result is Theorem 5.

**Verification.** `lake build InfoTheory.PaperProofs.PrimitiveBscRelay`
completed 7,983 jobs. Individual `lake env leanchecker` replays exited
zero for `InfoTheory.PaperProofs.PrimitiveBscRelaySupport.AuxiliarySparsity`,
`InfoTheory.PaperProofs.PrimitiveBscRelaySupport.AuxiliaryReduction`, and
`InfoTheory.PaperProofs.PrimitiveBscRelay`. The guard and all 84 explicit
`#print axioms` reports contained only standard axioms. Tectonic reported
zero errors, undefined references or citations, and overfull boxes. All
169 statement locks passed.

### Product-input tensorization

`primitive_product_input_tensorization` allows arbitrary finite input,
destination, relay, and auxiliary alphabets, an arbitrary joint channel
row, positive block length, and independently distributed inputs with
possibly different coordinate laws. In an independent two-block split,
the first auxiliary retains the second destination observation. The
second retains the first destination and relay observations. This
choice makes the two pipe costs add exactly. Conditioning the second
rate on the first relay observation instead of the first input gives
the requisite rate inequality by conditional independence. Induction
on the number of coordinates and uniformly weighted time sharing give
the stated normalized bound. The numbered statement is unchanged.

The single-letter rate takes the supremum of the two-branch minimum
over all finite auxiliary alphabets. The formula in Young-Han Kim,
Proc. Allerton Conf. Commun. Control Comput., 2007, Proposition 4,
Eq. (9), p. 133 uses the cardinality-restricted maximum. The verified
auxiliary reduction preserves cost and improves rate, and
`primitiveCfTest_eq_rate_min` rewrites the second branch as the rate
plus budget minus cost. The unrestricted formulation therefore has the
same value. Theorem 5 uses no literature premise.
[Published source](https://web.eng.ucsd.edu/~yhk/pdfs/allerton2007.pdf#page=5)

**Verification.** `lake build InfoTheory.PaperProofs.PrimitiveBscRelay`
completed 7,987 jobs. Individual `lake env leanchecker` replays exited
zero for `InfoTheory.PaperProofs.PrimitiveBscRelaySupport.TensorizationEnvelope`,
`InfoTheory.PaperProofs.PrimitiveBscRelaySupport.TensorizationSplit`, and
`InfoTheory.PaperProofs.PrimitiveBscRelay`. The guard and all 90 explicit
`#print axioms` reports contained only standard axioms. Tectonic reported
zero errors, undefined references or citations, and overfull boxes.
All 169 statement locks, the two exact-rational witness comparisons,
the pipe-budget enclosure, and all six Table I endpoint comparisons passed.

### Quantitative second-order bound

`primitiveBscRelay_second_order` proves the operational bound for every
(p\in(0,1/2)) and every positive budget strictly below its explicit
cutoff. The proof uses the same Allerton 2007 Proposition 3, Eq. (6),
p. 132 premise as Theorem 2, with no new cited or numerical input.

`binaryRelativeEntropy_le_quadratic` controls the changing hit radius.
`bscHitMass_ge_half_threshold_weight`,
`bscCodebookMeanOutputKL_le_second_order`, and
`bscHitMass_second_order_flags` bound the finite tails and flag penalties
at the chosen block length. `bsc_ensemble_quantitative_score` combines
these with conditional Fano. `exists_bscCodebook_score_ge_average`
selects a deterministic codebook. The unrestricted finite test
reduction, destination cut, and silent-relay time sharing give
`second_order_line_of_ensemble`. The type-class lower bound
`secondOrder_pipe_floor` and `logarithmic_second_order_of_lines`
give a positive budget cutoff and the coefficient of the second-order
term. The manuscript now spells out the finite maximum that sets
this cutoff. All numbered statements are unchanged.

**Verification.** `lake build InfoTheory.PaperProofs.PrimitiveBscRelay`
completed 7,997 jobs. Individual `lake env leanchecker` replays exited zero
for `InfoTheory.PaperProofs.PrimitiveBscRelaySupport.SecondOrderTransfer`,
`InfoTheory.PaperProofs.PrimitiveBscRelaySupport.SecondOrderBounds`,
`InfoTheory.PaperProofs.PrimitiveBscRelaySupport.SecondOrderParameters`,
and `InfoTheory.PaperProofs.PrimitiveBscRelay`. The guard and all 102
explicit `#print axioms` reports contained only standard axioms.
Tectonic reported zero errors, undefined references or citations, and
overfull boxes. All 169 statement locks passed.

### Cascaded binary-channel corollary

`cascadedDither_eq_product_test` verifies the actual independent dither law
as a product-uniform-input relay test. The backward and forward BSC laws
hold for differing crossover probabilities. `uniform_bsc_test_reverse_cascade`
proves the reversed relay cascade for every finite auxiliary under uniform
input. `cascadedDither_conditional_entropies` recovers the three original
entropies as conditional entropies given the dither.
`cascadedBsc_conditional_oneLetter_bound` bounds the corresponding
single-coordinate entropy expression by the attained maximum on
([0,1/2]\), with posterior probabilities treated explicitly at zero-mass
letters. `primitive_product_test_lagrangian` transfers a family of
single-coordinate Lagrangian bounds at the same multiplier to the block.

The reverse-cascade entropy cancellations identify the weighted
conditional score with the relay Lagrangian minus the direct-link term.
The direct-link term is evaluated under the uniform BSC input using
the existing row-entropy theorem. Applying the coordinate reduction to the
dithered test and substituting the three original entropies gives
`cascaded_bsc_entropy_tensorization`. Its maximizer belongs to
\([0,1/2]\), dominates every permitted scalar bias, and supplies the
bound for every positive block length and every input word law.

**Remaining effort.** The Lean ledger is complete. Independent
coordinator replay and fresh-context referee review remain.

**Verification.** `lake build InfoTheory.PaperProofs.PrimitiveBscRelay`
completed 8,001 jobs. Individual `lake env leanchecker` replays exited zero
for `InfoTheory.PaperProofs.PrimitiveBscRelaySupport.CascadedEntropy`,
`InfoTheory.PaperProofs.PrimitiveBscRelaySupport.CascadedDither`, and
`InfoTheory.PaperProofs.PrimitiveBscRelay`. The guard and all 111 explicit
`#print axioms` reports contained only standard axioms. Tectonic reported
zero errors, undefined references or citations, and overfull boxes.
All 169 statement locks passed.

### Round 7 cited hypotheses audit

| Hypothesis or published input | Published source | Faithful? | Action |
|---|---|---|---|
| `KimPrimitiveCfBound` and `BscBlockKimBound` | Y.-H. Kim, *Proc. 45th Allerton Conf. Commun. Control Comput.*, 2007, Proposition 3, Eq. (6), p. 132, with the code model on p. 130. | Yes. Each finite test covered by the cardinality bound satisfies the published primitive pipe constraint. The block family applies the same statement to each finite super-channel. | Kept. The alphabet reduction, exact-budget transfer and time sharing, and all quantitative estimates are proved. |
| Two-branch single-letter CF formula | Kim, 2007, Proposition 4, Eq. (9), p. 133. | Yes. The rate and cost identity and the tested support reduction justify the unrestricted supremum used for tensorization. | Used as a definition in the paper. The tensorization theorem assumes no coding result. |

[Author-hosted published proceedings](https://web.eng.ucsd.edu/~yhk/pdfs/allerton2007.pdf)

**Final Round 7 verification.** `lake build InfoTheory.PaperProofs.PrimitiveBscRelay`
completed 8,003 jobs. Individual `lake env leanchecker` runs exited zero
for the umbrella and all ten support modules changed this round:
`AuxiliarySparsity`, `AuxiliaryReduction`, `TensorizationEnvelope`,
`TensorizationSplit`, `SecondOrderTransfer`, `SecondOrderBounds`,
`SecondOrderParameters`, `CascadedEntropy`, `CascadedDither`, and
`CascadedScore`. All 115 explicit `#print axioms` reports agreed with
the guard. Both numerical certificate scripts, all 169 statement locks,
the standalone audit, and an isolated site build passed. Tectonic
reported zero errors, undefined references or citations, and overfull
boxes.

## Fresh-context referee (2026-12-04)

Independent adversarial pass with no access to earlier session context. The Lean
sources were read as text; no build was run. Docstrings and the tables above were not
trusted. Each statement was unfolded to `IsPrimitiveAchievable`/`primitiveCapacity`
(`SuperLetter.lean`), `primitiveTestRate`/`primitiveTestCost`/`KimPrimitiveCfBound`
(`SuperLetterCf.lean`), `primitiveCfTest`/`primitiveCfRate`/`primitiveTimeSharedCf`
(`TensorizationEnvelope.lean`), `cfJoint` (`Solutions/.../CfUpperBound.lean`),
`cfSlope` (`RateCeiling.lean`) and the frozen `Problems/PrimitiveRelayChannelBsc.lean`.

### Faithfulness table

| Result | Lean theorem | Unfolded comparison | Verdict |
|---|---|---|---|
| Def. 1 | `IsPrimitiveAchievable`, `primitiveAchievable_bsc_iff` (`rfl`) | Deterministic encoder, relay and decoder; sizes `max 1 ⌊2^{nR}⌋`, `max 1 ⌊2^{nR₀}⌋`; uniform average error; every `n ≥ N`. Identical to the frozen BSC predicate and to the paper. | MATCH |
| Lemma 1(a) | `primitiveCapacity_mono`, `primitiveCapacity_concave` (`ConcaveOn ℝ (Ici 0)`), `primitiveCapacity_continuous_slope` | Monotone, concave on `[0,∞)`, continuous on `(0,∞)`, secant limit equal to the supremum of secants in `[0,∞]` (`ENNReal`). | MATCH |
| Lemma 1(b) | `primitiveCapacity_ge_superLetterCf`, `primitiveBscRelaySlope_ge_superLetterCf` | `I(Xⁿ;Yⁿ,J)/n ≤ C(W, I(Zⁿ;J|Yⁿ)/n)` for any finite test and `n>0`; BSC secant inequalities for `R₀>0`. Hypothesis `KimPrimitiveCfBound` on the block channel; the paper's proof cites the same theorem. | MATCH (CITED premise) |
| Thm 1(a) | `cf_lagrangian_ceiling` | `I(X;Y,U) − s_p I(U;Z|Y) ≤ 1−h(p)` for every `P_X`, every `Q : DMC Bool (Fin kU)`; `s_p = k²/(1+k²)`. | MATCH |
| Thm 1(b) | `cf_conditional_sdpi`, `cf_threshold_root`, `cf_threshold_iff` | `I(U;X|Y) ≤ s_p I(U;Z|Y)` under `k³+k²≤1`; unique root; `p₀ ∈ (0.1225605, 0.1225615)`. | MATCH |
| Thm 1(c) | `cf_rates_universal_ceiling`, `cf_initial_slopes` | `R_CF ≤ R̄_CF ≤ 1−h+s_pR₀`; both values at 0 equal `1−h(p)`; both right difference quotients tend to `s_p`. | MATCH |
| Thm 2 | `operational_slope_one` | Right limit of `(C(r)−(1−h))/r` equals 1; for each admissible δ, `δ/(δ+d(p−δ/c‖p)) ≤ 1` (with the limit this is eq. (slope-delta)); the scalar limit; `∃ε>0, ∀r∈(0,ε), R̄_CF(r) < C(r)`. Hypothesis `BscBlockKimBound` = `KimPrimitiveCfBound` for every block length. | MATCH (CITED premise) |
| Thm 3 | `primitiveBscRelay_second_order` | `∃A>0, ∃r₀∈(0,1), ∀r∈(0,r₀), 1−h+r−A r/√log₂(1/r) ≤ C(r)`. Witnesses in the proof are `A = L√C₄`, `r₀ = 2^{−C₄/δ₀²}`, `δ₀ = M₀^{−2}`, with `D, N, B, L=D+14, G, C₄=2ND+1, F, F'` and the 11-term maximum exactly as printed after the proof (`secondOrderResolvabilityCoefficient` = `C₂'`, `m = t_min`). | MATCH (statement made existential; see fix 3) |
| Thm 4(a) | `majority_three_rate`, `threeRepetition_gap_expansion`, `majority_three_rational_gap`, `majority_three_gap_of_entropy_gap` | Both inequalities of eq. (maj3-rate) for all `p`, no cited premise; `O(k⁴)` expansion and eventual positivity; `3.997e−5 < C − R̄_CF`; gap ≥ exact entropy expression. | MATCH |
| Thm 4(a) decimal | `certify_majority_gaps.py` | Entropy expression > `1503/25000000`. | NUMERIC |
| Thm 4(b) | `twoRepetition_rate_identity`, `twoRepetition_cost_identity`, `twoRepetitionBlock_information`, `twoRepetition_operational_rate`, `twoRepetition_gap_expansion`, `twoRepetition_operational_gap_at_two_fifths` | `twoRepetitionTest` is the fair tie-break test of the statement; closed forms, `R₀ ≤ (1+k²)/4`, operational rate and the exact rational-entropy lower bound at `p=2/5` (Kim at `n=2`). | MATCH (CITED premise) |
| Thm 4(b) decimals | `certify_majority_gaps.py` | Gap > `0.002879333`; budget in `(0.258889, 0.258890)`. | NUMERIC |
| Thm 5 | `primitive_product_input_tensorization` | Arbitrary finite `W`, `n>0`, independent non-identical coordinates, any finite `U`; `primitiveTimeSharedCf` requires `R₀,ⱼ ≥ 0` (paper definition amended to match). | MATCH |
| Cor. 1 | `cascaded_bsc_entropy_tensorization` | `cascadedBscObjective` = `(1−λ)h(q⋆p₂⋆p₁)+λh(q)−h(q⋆p₂)`; attained maximizer on `[0,1/2]`; bound `n·max`. | MATCH |
| Table I | `certify_printed_slope_table.py` (wraps `wave1-nit/certify_theorem1_slope1.py`) | Six rows re-run. | NUMERIC |
| Table II and Sec. VI-A decimals | `wave1-nit/certify_theorem4_linear_codes.py`, `wave1-nit/certify_theorem2_rep2_minimal.py` | All twelve rows, `p*_rep,2` bracket (interval sign checks at both ends), `188.6 × s_{0.49}`. Rest on the identities (equivariant-rates), which the referee re-derived by hand; now labelled not formally verified in the text. | NUMERIC (not previously tabulated) |

No mismatch between a stated result and its Lean counterpart was found. The only
statement-level difference was the word "explicit" in Theorem 3, which the
Lean statement does not expose; it is now attached to the displayed choice.

### Cited premise audit

Source read: Y.-H. Kim, "Coding techniques for primitive relay channels," Proc. 45th
Allerton Conf., Sept. 2007, author-hosted proceedings PDF
https://web.eng.ucsd.edu/~yhk/pdfs/allerton2007.pdf (pages 129–135; PDF page 4 = p. 132).
Code model on p. 130: `(2^{nR}, 2^{nR₀}, n)` code, encoder, relay map `J : Y₁ⁿ → [2^{nR₀}]`,
decoder, uniform message, `C(R₀)` = supremum of rates with a code sequence and `Pₑ → 0`.
Proposition 3, eq. (6), p. 132: `R_CF(R₀) = max_{p(x)p(ŷ₁|y₁), |Ŷ₁| ≤ |Y₁|+1}
{ I(X;Y,Ŷ₁) : I(Y₁;Ŷ₁|Y) ≤ R₀ }` is achievable.
`KimPrimitiveCfBound W` states: for every `P`, every `Q : DMC Z (Fin k)` with
`k ≤ |Z|+1`, every `R₀ ≥ 0` with `I(Z;U|Y) ≤ R₀`, `I(X;Y,U) ≤ primitiveCapacity W R₀`.
Hard (closed) pipe budget: yes. Auxiliary cardinality `|Z|+1`: yes. Uniform-message
average error and sequence-of-codes capacity: yes, with the standard rendering of
`2^{nR}` as `max 1 ⌊2^{nR}⌋` and of "a sequence of codes" as "every large `n`".
`BscBlockKimBound` applies the same proposition to each finite block channel, which is
itself a finite DM primitive relay channel. Faithful. Proposition 4, eq. (9), p. 133 is
used only as a definition (`primitiveCfTest`), not as a premise.

### Numerics re-run (`.venv/bin/python`, mpmath 1.4.1)

- `certify_printed_slope_table.py`: all six Table I rows pass; slope endpoints 0.746093382,
  0.608112862, 0.835168192, 0.873039918, 0.738817825, 0.39273735, and pipe endpoints
  1.9693e−6, 6.5758e−5, 2.7114e−7, 1.0894e−6, 9.074e−6, 8.1258e−6, each at or above the
  printed value. The margins in the first row are thin (0.746093382 vs 0.746093) but in
  the safe direction. The script uses the exact union bound `q_f`, uses `q_f/p_hit` in place
  of `2^{−cK}`, asserts `q_f/p_hit < 1/2`, and checks that the radius floor is unambiguous;
  the text now says this.
- `certify_majority_gaps.py`: `> 1503/25000000`, `> 2879333/10⁹`, budget enclosure; pure
  `Fraction` arithmetic with an explicit atanh-series tail. Rigorous.
- `wave1-nit/certify_theorem4_linear_codes.py` (14 s) and
  `wave1-nit/certify_theorem2_rep2_minimal.py`: all Table II rows reproduced; every printed
  excess and slope is rounded down and every `s_p` column rounded up.
- Theorem 1 algebra: the identities for `v(x(t))`, `v(y(t))`, `𝒩(t)`, eq. (N-star) and the
  Step 2 sum of squares were checked in exact rational arithmetic at 200 random points;
  the Subcase 3A/3B constants (`2048/1331`, `83/1000`, `113/1000`, `e^{7/10} > 2`,
  `63/64`) were rechecked.

### Mathematics

Every printed proof was read line by line: Lemma 1 (concatenation, right-limit
concavity, cardinality reduction), Theorem 1 (factorization, Step 2, Subcases 3A and 3B,
slope witness), Theorem 2 (independence, false-alarm exponent, Jensen resolvability, both
geometric tails, Fano, the three normalized limits), Theorem 3 (conditions (1)–(5),
Steps 1–3; the cubic term has the favourable sign; `Δ_λ ≤ (1−λ)nR₀`), Theorem 4, Theorem 5
(Markov chain, chain rule, the `X^{i−1}` removal) and Corollary 1 (dither Markov chain and
entropy identity). No error was found. Rounding directions are correct throughout. The
slope-one and second-order statements are consistent with Lean. The claim that
"capacity is asymptotically twice the time-shared CF rate" does not appear in the paper.

### Novelty

Checked Kim (2007), Tandon–Ulukus (Allerton 2010, semi-deterministic class),
Mondelli–Hassani–Urbanke (arXiv:1801.03153; *Algorithms* 2019: chaining DF and CF over
block pairs, proved under conditions (34)–(35), strict gains shown numerically only for
erasure examples with a stronger relay link, no BSC analysis), Xue (2014),
Wu–Özgür–Xie (2017), Barnes–Wu–Özgür (2017), Wu–Barnes–Özgür (2019), Liu–Özgür (2020),
El Gamal–Gohari–Nair (2022), neural CF papers (arXiv:2404.14594, 2405.09534) and
Shiu (arXiv:2609.18727, Sept. 2026, a counterexample with a noiseless direct link). Web
searches found no prior statement of a unit initial capacity slope or of time-shared CF
suboptimality for the symmetric BSC primitive relay channel. Kim's open question (p. 134,
"How can the relay exploit the codebook structure?") is paraphrased accurately. Novelty is
adequate.

### Fixes made in this pass

1. Abstract, Section I, the conclusion and the README: "coded input correlation is both
   necessary and sufficient" overstated sufficiency. It now says correlation is necessary
   and suitable correlated inputs beat CF at every `p`.
2. "Minimal" counterexamples was unsupported. They are now "short", with the correct
   remark that Theorem 5 rules out blocklength one, so blocklength two is the smallest possible.
3. Theorem 3 and its contribution bullet: "explicit constants" is now "constants" plus a
   pointer to the displayed explicit choice, which is identified as the parameterization
   used in the formal proof. The printed proof's non-explicit `δ_*(p)` is flagged.
4. Eq. (rcf-bar-def) now requires `R₀,ⱼ ≥ 0`, as the frozen and Lean definitions do. A
   sentence explains why Kim's cardinality-restricted supremum in Prop. 4 equals the
   unrestricted one.
5. Remark 4 (formal verification) was rewritten to list exactly what Lean covers, which
   results use Kim's Prop. 3 as a stated hypothesis (Lemma 1(b), Theorems 2, 3, 4(b)), and
   which decimals are numerical.
6. Section VI-A: the identities (equivariant-rates) are justified in one line and labelled
   not formally verified, and the operational step via Lemma 1(b) is made explicit.
   Section VI-B is labelled "Not formally verified" and its assertive wording ("yields the
   exact analogue", "applies") is softened.
7. The Table I paragraph states the exact substitutions the certificate makes.
8. Section I's description of Tandon–Ulukus and Mondelli–Hassani–Urbanke now matches the
   sources. "Resolves why" became "explains why". "Direct positive answer to Kim's question"
   became "one answer".

No numbered statement changed content.

### Standards

- 226-token single-paragraph abstract, with no display, `\cite` or `\ref`.
- `IEEEkeywords` present.
- Author line `{\it Agentic Information Theory} Collaborators`, with the agentic `\thanks`
  footnote and an honest Acknowledgment.
- Venue is AI (Agentic) Trans. Inf. Theory.
- Leakage grep is clean.
- 17/17 BibTeX entries are cited, with none missing. Kim07 pages 129–135 and the
  Tandon–Ulukus pages 931–935 were confirmed.
- `tectonic -X compile main.tex`: 0 errors, 0 undefined references or citations,
  0 overfull boxes. One overfull box introduced by fix 4 was removed by splitting the
  display.

**Verdict:** `t-it-ready`. The remaining step is procedural: a coordinator replay of the
Lean build and axiom audit at this commit.
