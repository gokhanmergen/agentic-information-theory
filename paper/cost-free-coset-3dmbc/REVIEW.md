---
paper: cost-free-coset-3dmbc
editorial_status: major-update
target_venue: "IEEE Trans. Inf. Theory (Regular Paper)"
category: network-info-theory
review_rounds: 4
last_reviewed: 2026-12-02
verdict_summary: "Round 4 fresh-context referee: every theorem, proposition and lemma matches a kernel-checked Lean theorem in content (fixed parameters; Thm 3's Lean hypothesis is weaker, so Lean is stronger); all proofs re-derived by hand, the 18-variable LP identity and all printed constants and all 36 Table I entries recomputed independently; no mathematical error found. Added the missing Huang-Liu-Liu (arXiv 2026) citation and the capacity-definition step in Remark 1. Held at major-update solely because the published IEEE T-IT 2018 text of the UM region still could not be read and compared."
next_steps: "(1) BLOCKING: read the published Padakandla-Pradhan paper (IEEE T-IT 64(4):2267-2297, DOI 10.1109/TIT.2018.2798669; closed access, IEEE AAM link returns HTTP 418 to scripts) via institutional access and check its UM-region constraints against Sec. II-B of main.tex; the transfer of Theorem 1 to the published region holds if the published region is contained in R_UM (no weaker covering, no larger packing right-hand sides). Evidence from a later Padakandla paper (arXiv:2203.00110) shows the published version keeps Thm. 6, Thm. 7 and Ex. 2 numbering but shifts Sec. IV subsections, equation numbers and lemma numbers, so cite v6 for numbering as main.tex does. (2) Confirm the current T-IT page limit for Correspondence items (reported as five printed pages); the manuscript (~8 printed pages) is now framed as a regular paper. (3) Human author sign-off: author list, final human proof check, Acknowledgment."
tags: [broadcast-channel, three-receiver-dmbc, coset-codes, marton-coding, interference-alignment, formal-verification]
---

# Peer Review & Editorial Ledger: `cost-free-coset-3dmbc`

## Editorial Verdict

- **Status:** `major-update` *(Round 4 fresh-context referee done 2026-12-02; sole blocking item: the published-version source check; see Round 4)*
- **Target venue:** IEEE Trans. Inf. Theory (Regular Paper; see Round 4 on the Correspondence page limit)
- **Standalone compliance:** Zero codebase/catalog leakage verified (`main.tex` + `references.bib` automated grep 0 hits; 14/14 BibTeX entries cited, 0 uncited, 0 missing, all bibliographic metadata verified)
- **Build check:** `tectonic -X compile main.tex` — 0 errors, 0 undefined refs/citations, 0 hyperref bookmark warnings, 0 BibTeX warnings, 0 overfull/underfull hboxes (`main.pdf`, 163 KiB, 21 double-spaced review pages)

## Round-by-Round Review Log

### Round 1 (2026-12-02, Pass 0 + Pass 1 drafting & Lean-4 alignment audit)
- **Lean-4 alignment (as claimed in Round 1; superseded by the 2026-12-02 Lean-gate audit below, which found the general-parameter statements of Thms 2-4 and Lemma 1 and the constant 11.04033 not covered):**
  - The main separation and its proof chain are covered by the kernel-verified Lean 4 + Mathlib disproof (`lean/InfoTheory/Solutions/BroadcastChannelThreeReceivers.lean` and `BroadcastChannelThreeReceiversSupport/{Channel,BinaryEntropyCert,NumericCertificate,DualReduction,SingleLetterBound,CosetAchievability}.lean`, verified via `leanchecker` + `CheckSolution` with `trustLevel := 0` and standard axioms only):
    - **Theorem 1** (`disproof` + `coset_strict_gap` + `sepFun_le_of_umRegion` + `phiM_le_cert`): $J(R_1^*, R_2^*, R_3^*) > 11.04033 > 11.035 \ge J(r)$ for all $r \in \mathcal{R}_{\mathrm{UM}}(W_{3/100, 13/100})$.
    - **Theorem 2** (`isBC3Achievable_coset` + `coset_point_mem_bc3CapacityRegion`): nested linear coset-code achievability using exact pairwise uniformity, binary Hamming-ball volume bound, Chebyshev tail bound, and joint-typicality decoding over $\mathrm{BSC}(\delta_1)$.
    - **Theorem 3** (`dual_reduction_pre` + `sepFun_le_of_umRegion`): exact 9-constraint LP dual reduction eliminating $(Q, W, U_{12}, U_{23}, U_{31})$ without cardinality bounds, verified across all 18 rate variables with exact zero coefficients on $S_{12}, S_{23}, S_{31}, S_1, S_3$ and explicit nonnegative slacks on $K_1, K_{12}, K_3, L_{23}, L_{31}, S_2$.
    - **Lemma 1 & Theorem 4** (`phiM_le_B1` + `phiM_le_B2A`): MAP-estimator elimination of $(V_1, V_2, V_3)$ via $B_1(a, x_3)$ and $B_{2A}(a, x_3)$ (without needing $B_{2B}$).
    - **Lemma 2 & Proposition 1** (`deriv_binaryEntropy_conv_le`, `one_sub_binaryEntropy_conv_le`, `psiHat_dirty_paper`, `psiHat_eta1_bound`, `B1_a_antitone`): zero-box analytic verification of $\hat{\psi}$ ($\eta_1 = 10^{-4}$), including the exact degree-5 Bernstein sum-of-squares polynomial identity (re-checked numerically in exact rational arithmetic) and antitonicity of $B_{1,a}$.
    - **Proposition 2 & Table I** (`fFun_le_line0`, `fFun_le_line1`, `min_B1_B2A_le`, `coset_strict_gap`): 3-term $\operatorname{atanh}$ rational enclosures, 15-interval two-line envelope $F_{\mathrm{env}}$, and 12-strip 1D certificate with all printed Table I bounds outwardly rounded upward ($\le 2.0340 < 2.035$).
  - Omitted unformalized secondary claims (such as the useless-receiver reduction to two-receiver Marton) from main theorems.
- **Novelty & literature check:**
  - Properly credited Padakandla–Pradhan (*IEEE Trans. Inf. Theory*, vol. 64, no. 4, pp. 2267–2297, Apr. 2018, Example 1 and Theorem 3) and honestly framed this manuscript as an *IEEE Trans. Inf. Theory* Correspondence highlighting: (a) removing the input cost constraint completely on a minimal 4-input additive channel whose every 2-receiver marginal is two independent parallel BSCs, (b) the lossless 9-constraint LP dual reduction + MAP-estimator single-letter outer bound over arbitrary finite auxiliary alphabets, and (c) full formal verification in Lean 4 + Mathlib.
  - Verified primary bibliographic metadata (authors, titles, IEEE journal abbreviations, volume, issue, pages, month, year) for all 14 BibTeX entries (`Cover72`, `Bergmans73`, `Gallager74`, `Marton79`, `KornerMarton79`, `Elias55`, `WynerZiv73`, `CoverThomas06`, `NairElGamal07`, `ElGamalKim11`, `GohariElGamalAnantharam14`, `PadakandlaPradhan18`, `deMouraUllrich21`, `Mathlib20`).
- **Standalone & IEEE T-IT formatting check:**
  - Verified `\documentclass[12pt,draftclsnofoot,onecolumn,journal]{IEEEtran}` + `\usepackage{newtxtext}`, no `amsthm`, no `\tableofcontents`, `\IEEEPARstart`, 182-word single-paragraph abstract (0 cites, 0 refs, 0 displayed equations), `IEEEkeywords`, `\bibliographystyle{IEEEtran}`, 14/14 BibTeX entries cited, zero codebase/catalog leakage.
  - Eliminated all 20 initial overfull hboxes; final compile has 0 errors, 0 undefined refs/cites, 0 bookmark warnings, 0 BibTeX warnings, and 0 overfull hboxes.

### Round 2 (2026-12-02, Pass 2 — Independent Fresh-Context Adversarial IEEE T-IT Referee Review)
- **Complete line-by-line mathematical & Lean-4 correspondence audit:**
  - Verified zero `sorry`/`axiom`/`admit` across `BroadcastChannelThreeReceivers.lean` and all 6 support modules.
  - Independently re-verified in Python (exact rational arithmetic and interval bounds): the exact 18-variable LP dual combination identity (Theorem 3), the exact degree-5 Bernstein sum-of-squares polynomial identity (Proposition 1), all scalar bounds in Proposition 2(1),(2),(5), the 15-interval two-line envelope $F_{\mathrm{env}}$, and all 36 strip entries in Table I.
  - Re-checked Theorem 2 (including rank-deficient $G$, exact uniformity, Hamming-ball volume, Chebyshev tail, and Rx1 Steps 1–2), Theorem 3 (Han's inequality identity, conditioning on $Z = (Q, W, U)$, closed convex hull), Lemma 1 & Theorem 4 (MAP estimators, Jensen + sub-Lipschitz step, additive conditioning identity), and Lemma 2 & Proposition 1.
- **Issues found and fixed in Round 2:**
  1. **BibTeX page error fixed (`Mathlib20`):** `references.bib` listed `pages = {93--107}` for *The Lean Mathematical Library* (CPP 2020); web-verified and corrected to the true published pages `367--381` (ACM, DOI `10.1145/3372885.3373824`). Verified all other 13 `.bib` entries (`Cover72`, `Bergmans73`, `Gallager74`, `Marton79`, `KornerMarton79`, `Elias55`, `WynerZiv73`, `CoverThomas06`, `NairElGamal07`, `ElGamalKim11`, `GohariElGamalAnantharam14`, `PadakandlaPradhan18`, `deMouraUllrich21` LNCS 12699 pp. 625–635).
  2. **Rational-enclosure outward rounding tightened in Proposition 2 & Table I:** Seven entries in Table I (Strip 5 $\widehat{B}_{2A}(x_0)$, Strip 7 $\widehat{B}_{2A}(x_1)$, Strip 9 $\widehat{B}_{2A}(x_0)$ & $\widehat{B}_{2A}(x_1)$, Strip 10 $\widehat{B}_{2A}(x_0)$, Strip 11 $\widehat{B}_{2A}(x_0)$, Strip 12 $\widehat{B}_{2A}(x_0)$) and both `fFun` endpoint summary bounds (`-1.21807`, `-1.25895`) were rounded from exact floating-point evaluation rather than the rational-enclosure upper bounds produced by the 3-term `atanh` enclosure (e.g., Strip 9 certified bound `2.034013 > 2.0340`, `fFun` line-0 certified max `-1.218060 > -1.21807`). Updated those 7 Table I entries upward by `+0.0001` (all $\le 2.0341 < 2.035$), updated the `fFun` summary bounds to `-1.21805 < -1.218` and `-1.2589 < -1.257`, and verified 36/36 Table I entries rigorously upper-bound the Lean rational enclosures.
  3. **Theorem 1 consequence & Lean-4 scope precision:** Refined Theorem 1's conclusion so it states $(R_1^*, R_2^*, R_3^*) \in \mathcal{C}_3(W_{\delta_1,\delta_2}) \setminus \mathcal{R}_{\mathrm{UM}}(W_{\delta_1,\delta_2})$, hence $\mathcal{R}_{\mathrm{UM}}(W_{\delta_1,\delta_2}) \neq \mathcal{C}_3(W_{\delta_1,\delta_2})$ and the achievable UM region of Padakandla–Pradhan (Theorem 2) is strictly contained in $\mathcal{C}_3(W_{\delta_1,\delta_2})$ (avoiding any unproved claim about non-strict boundary points belonging to $\mathcal{C}_3$ or Lean proving $\mathcal{R}_{\mathrm{UM}} \subseteq \mathcal{C}_3$). Refined the Abstract, Remark 1, and `README.md` to state accurately that the complete proof of Theorem 1—including Lemma 2, Propositions 1–2, and the instantiated versions of Theorems 2–4 and Lemma 1 at $(\delta_1, \delta_2, \tau, M) = (3/100, 13/100, 1/10, 10)$—is formally verified in Lean 4.
  4. **Minor proof & hygiene polish:** Made positivity of $\log_2\frac{1 - (u \star \delta_1)}{u \star \delta_1} > 0$ explicit in Proposition 1 Case 1b, and removed the word `amsthm` from the preamble comment so automated leakage/hygiene scans return 0 hits.
- **Post-fix verification:** Recompiled cleanly with `tectonic -X compile main.tex` (0 errors, 0 undefined refs/citations, 0 bookmark warnings, 0 BibTeX warnings, 0 overfull/underfull hboxes; 185-word single-paragraph abstract; 14/14 BibTeX entries cited; 0 leakage hits). Promoted `editorial_status` to `t-it-ready`.

## Known Limitations / Open Checks

- Independent human expert verification of all proofs and supplementary Lean 4 verification code, final author attribution, and editorial sign-off are mandatory prior to external IEEE T-IT / arXiv submission.

## Concrete Next Steps

1. Register `cost-free-coset-3dmbc` in `PAPER_PROBLEMS` (`build.py`) and run `python3 build.py` to publish the manuscript entry on the site.
2. Obtain independent human author verification, finalize the author list, and approve the Acknowledgment prior to external IEEE T-IT / arXiv submission.

## Lean-gate restriction (2026-12-02)

Rule applied: no manuscript statement without a kernel-verified Lean 4 proof of the same
content. New module `lean/InfoTheory/PaperProofs/CostFreeCoset3dmbc.lean` (namespace
`InfoTheory.PaperProofs.CostFreeCoset3dmbc`) restates every result on top of the unchanged
Solutions disproof; `lake build`, `lake env leanchecker` (exit 0), `#print axioms`
(`propext`, `Classical.choice`, `Quot.sound` only) and an end-of-file `run_cmd` axiom guard
pass; `verify_proof.py --verify broadcast-channel-three-receivers` still passes. No Solutions,
Problems, Core, Bridge or Known file was edited.

**Changes to `main.tex`.**
- Theorems 2, 3, 4 and Lemma 1 restated at the instantiated parameters
  `(δ₁, δ₂, τ, M) = (3/100, 13/100, 1/10, 10)` (Lemma 1: `δ₂ = 13/100`, any `M ≥ 0`;
  Theorem 4: `η₁ = 10⁻⁴`, `F_env = min(ℓ₀, ℓ₁)`, MAP ties broken towards 1, as in Lean).
  The general forms are now Remarks 3, 4, 5, each labelled "not formally verified".
- Theorem 4's former hypotheses (ψ̂ majorant, η₁ bound, envelope, M-domination) became
  properties (P1)-(P4) with forward references to Props. 1-2 (no circularity: Sec. V does not
  use Thm. 4). "C¹" claims about ψ̂ removed (Lean proves differentiability on (0,∞) with a
  nonneg., nonincreasing derivative ≤ L₁, concavity, monotonicity, sub-Lipschitz).
- The "PP Theorem 2 region is strictly contained in C₃" clause moved out of Theorem 1 into
  Remark 1, with the (prose) containment argument in Sec. II-B: strict ⇒ non-strict,
  `S_i > 0` ⇒ `S_i ≥ 0`, common alphabet size by zero-probability padding.
- Formal-verification remark (Remark 2) now lists exactly what is checked and what is not.
- Prop. 2 proof: the unverified intermediate numbers −1.21805, −1.2589, 2.0341 replaced by the
  verified thresholds −1.218, −1.257, 2.035. Table I caption marks the four-decimal entries
  as informational (only "≤ 2.035" is used and checked).
- PP citations for section/equation/example/theorem numbers now point to the version actually
  checked, arXiv:1207.3146v6 (new bib entry `PadakandlaPradhanArxiv`); the IEEE T-IT 2018 paper
  remains cited as the publication.
- Abstract and README: "complete proof ... formally verified" replaced by an accurate sentence.

**Final paper → Lean table** (module `InfoTheory.PaperProofs.CostFreeCoset3dmbc`; underlying
Solutions names in parentheses).

| paper | Lean |
|---|---|
| Thm 1 (1) `R* ∈ 𝒞₃`, `J(R*) > 11.04033`; (2) `J ≤ 11.035` on `ℛ_UM`; consequence `R* ∈ 𝒞₃ \ ℛ_UM`, `ℛ_UM ≠ 𝒞₃` | `theorem1`, `theorem1_capacity_ne_um`, `sepFun_coset_gt`, `sepFun_le_of_mem_umRegion` (`disproof`) |
| Thm 2 (1) interior triples achievable; (2) `R* ∈ 𝒞₃` | `theorem2_interior` (`isBC3Achievable_coset`), `theorem2_corner` (`coset_point_mem_bc3CapacityRegion`) |
| Thm 3 (dual reduction, `M = 10`) | `theorem3` (`sepFun_le_of_umRegion`, `dual_reduction_pre`) |
| Lemma 1 (common `Y₂` bound, `M ≥ 0`) | `lemma1`, `lemma1_HY2_le`, `lemma1_condHY2_ge` (were inlined `have`s in `phiM_le_B1`) |
| Thm 4 (`Φ₁₀ ≤ min(B₁, B₂A)`) | `theorem4` (`phiM_le_B1`, `phiM_le_B2A`) |
| Lemma 2, eqs. (deriv-contraction), (ent-contraction), all `δ ∈ (0,1/2)` | `lemma2_deriv`, `lemma2_entropy` (`deriv_binaryEntropy_conv_le`, `one_sub_binaryEntropy_conv_le`) |
| ψ̂ properties after eq. (psihat-def) | `psiHat_properties` |
| Prop 1 (1), (2), (3) | `prop1_part1`, `prop1_part2`, `prop1_part3` (`psiHat_dirty_paper`, `psiHat_eta1_bound`, `B1_a_antitone`) |
| Prop 2 (1) incl. `1.2374 < 1.2412`, `c₀ ≤ 7.0563·10⁻⁵`, `c₀/C₁ < 8.76·10⁻⁵ ≤ η₁` | `prop2_part1` |
| Prop 2 (2) incl. `L₁ ≤ 2.792901`, `L₂ ≤ 2.029454`, `L₁'' ≤ 4.714054`, `< 5.760 < 20`, `< 13.471 < 20` | `prop2_part2` |
| Prop 2 (3) `f ≤ F_env` | `prop2_part3` (`fFun_le_line0`, `fFun_le_line1`) |
| Prop 2 (4) `min(B₁, B₂A) ≤ 2.035` | `prop2_part4` (`min_B1_B2A_le`) |
| Prop 2 (5) `R₁* ≥ 0.346357`, `R₂* = C₂`, `R₃* ≥ 0.270142`, `J(R*) ≥ … > 11.04033 > 11.035` | `prop2_part5`, `R1star_ge`, `R3star_ge` |
| eq. (atanh-enc) | `atanh_enclosure` |

Not formally verified (and labelled so in `main.tex`): Remarks 1, 3, 4, 5; the observation in
Sec. II-C that each two-receiver marginal is a pair of parallel BSCs; Table I's four-decimal
entries; the conjectural sentence in Sec. VI (sup may equal 11).

**Source-form check (blocking item, partially done).** Accessed: arXiv:1207.3146 listing (six
versions; v6, 13 Jan 2015, is the latest and says "submitted to IEEE Transactions on Information
Theory"), full TeX/PDF of v6, v5, v3 and PDF of v1; Crossref metadata for the published paper
(IEEE T-IT 64(4):2267-2297, Apr. 2018, DOI 10.1109/TIT.2018.2798669, Xplore 8270716) and its
section list. Not accessible: the published full text (Xplore paywall/fetch refused), Padakandla's
2014 thesis (Deep Blue 2027.42/107264; download refused), ISIT 2013 version.
- v6 Sec. II-D eqs. (1)-(11) match the frozen `umRegion` term by term, including
  `+I(U_ij;U_ki|QW)` on every packing RHS, `K_i+K_j+K_k` in (11), the multi-information in
  (3)-(6), and the rate split `R_j = T_j + K_jk + L_ij + K_j` (same as the frozen
  `R_i = T_i + Ks_i + L_{i+2} + K_i` after renaming). Differences only in the direction that
  makes the frozen region larger: v6 has `S_i > 0` and strict `>` in (2)-(11) (v5/v3 have strict
  (1)-(6) and `≥` in (7)-(11)), and per-auxiliary alphabets. Hence v6's cost-free region ⊆
  frozen region, and the disproof transfers to v6.
- v6 numbering: region in Sec. II-D (no Definition number), achievability is Theorem 2,
  additive example is Example 1 (Sec. III), suboptimality is Theorem 3 (+ Corollary 1),
  non-additive example is Example 2 (per-user costs κ_j). v5/v3 number the suboptimality
  result Theorem 5. `main.tex` now cites these numbers against arXiv v6 explicitly.
- Published 2018 version: sections I-VI have the same titles as v6, but there is no
  Sec. VII "Proof of Theorem 3" and the appendices differ, so numbering may differ. Still to do:
  read the published Sec. II-D and compare (1)-(11). The transfer would fail only if the
  published region had weaker covering or larger packing constraints than v6.
- Side observation (from v6): Lemma 5 in v6's proof of Theorem 3 sets `S_2 = S_3 = 0`, which
  is inconsistent with the printed `S_i > 0`; this supports reading (1) as `≥`, which is the
  frozen form.

**Build:** `tectonic -X compile main.tex`: 0 errors, 0 undefined references/citations,
0 overfull hboxes in the final pass, 15/15 BibTeX entries cited.

## Round 4 (fresh-context referee, 2026-12-02)

Independent referee pass with no access to earlier session context. Read the Manuscript
Protocol, `MANUSCRIPT_STANDARDS.md`, `main.tex`, `references.bib`, the frozen definitions
(`umRegion`, `umCoveringConstraints`, `umDecodingConstraints`, `IsBC3Achievable`,
`bc3CapacityRegion`), `PaperProofs/CostFreeCoset3dmbc.lean`, the Solutions disproof and the
definitions in its six support modules (`W3`, `bit2`/`bit3`, `sepFun`, `M_wt`, `C₁`, `C₂`,
`R*star`, `PhiM`, `jointW3`, `mapEst`, `minProb`, `probNe`, `psiHat`, `t₀`, `L₁`, `c₀`, `η₁`,
`L₂`, `L₁''`, `fFun`, `B1_a`, `B1_x`, `B1`, `F_env`, `B2A`) and Core `binaryEntropy`,
`binaryConv`, `log2`, `condEntropy`, `condMutualInfo`. Lean was read as text only; the build
was not run in this round (the coordinator verifies it separately).

**Verdict: `major-update`.** No mathematical error and no Lean/paper content mismatch. The only
blocking item is the published-version source check, which could not be done (below).

### 1. Lean faithfulness (paper result -> Lean theorem, definitions unfolded)

| paper | Lean | match |
|---|---|---|
| Thm 1 (1)(2) + consequence | `theorem1`, `theorem1_capacity_ne_um` | exact; `sepFun r = r.1/C₁ + 10·(r.2.1/C₂) + r.2.2/C₂` is (eq:sepFun) |
| Thm 2 (1)(2) | `theorem2_interior`, `theorem2_corner` | exact; same seven hypotheses; `IsBC3Achievable` matches Sec. II-A (incl. `M_j = max(1, floor 2^{nR_j})`, average joint error, `R ≥ 0`) |
| Thm 3 | `theorem3` | Lean hypothesis only over `Fin k` alphabets, so Lean is stronger than printed |
| Lemma 1 | `lemma1` | exact (`a = minProb A`, `q₂ = probNe X₂ A`, any `M ≥ 0`) |
| Thm 4 | `theorem4` | exact; `mapEst` = `decide (1/2 ≤ P(X₂=1 given V₂=v₂))`, i.e. ties towards 1; `x₃ = minProb X₃`; `B1`, `B2A`, `F_env` match (eq:B1-def), (eq:B2A-def) |
| Lemma 2 | `lemma2_deriv`, `lemma2_entropy` | exact, all `δ ∈ (0,1/2)` |
| ψ̂ properties (prose) | `psiHat_properties` | matches; continuity is `psiHat_continuousOn` in the support module (not a numbered result) |
| Prop 1 (1)(2)(3) | `prop1_part1..3` | exact, same hypotheses |
| Prop 2 (1)-(5) | `prop2_part1..5` | exact, every printed constant appears |
| eq. (atanh-enc) | `atanh_enclosure` | exact |

`PhiM` was unfolded term by term against (eq:PhiM) (indices `z.1.2.1 = V₂`, `z.1.2.2.1 = V₃`,
`condEntropy (Y, V) = H(Y given V)`): exact. The frozen `umRegion` was compared constraint by
constraint with Sec. II-B: rate split `R_i = T_i + K_{ij} + L_{ki} + K_i` is the frozen
`T i + Ks i + L (i+2) + K i`; (cov2)-(cov6), (dec7)-(dec11), Γ_U, Γ_V, J_i all match.
One unformalized identification, now stated in Remark 2: Lean's channel `W3` has input alphabet
`Fin 4` (bits `bit2`, `bit3`), the paper's has `{0,1}²`; both regions are invariant under this
relabelling.

### 2. Mathematics

Re-derived by hand: Thm 2 (margins, Hamming-ball volume, exact uniformity, coset Step 1 bound
`2·2^{-n(1-R₂-h(τ⋆δ₁+γ₁))}`, Step 2), Thm 3 (LP identity, Steps 1-5 including the Han-type
identity `-I(A;C|B) - I(B;AC)` and the final collection into `E_Z Φ_M`), Lemma 1, Thm 4 (both
bounds, including the constant collection to `B₁` and the `E f(T₃)` collection to `B₂A`),
Lemma 2, Prop 1 (Cases 1a/1b, the cubic-vs-square reduction behind the degree-5 inequality,
Parts 2-3), the strip reduction (monotonicity of `B₂A` in `a`, of `B₁,ₓ` in `x₃`, tangent/chord
directions). All correct.

Independent computations (`.venv/bin/python`, mpmath 40 digits; exact `Fraction` arithmetic for
the LP):
- LP identity of Thm 3: coefficient-by-coefficient equality on all 18 variables for 5 random
  rational `(w₁, w₂, M)`: holds.
- `h(δ₁) = 0.19439186`, `C₁ = 0.80560814`; `h(δ₂) = 0.55743819`, `C₂ = 0.44256181`
  (inside all printed intervals).
- `R₁* = 0.34635862 ≥ 0.346357`, `R₃* = 0.27014368 ≥ 0.270142`,
  `J(R*) = 11.0403433`; printed lower bound evaluates to `11.0403354 > 11.04033`.
- `h(31/250) = 0.54075048 ≥ 0.540750`, `h(51/250) = 0.72985632 ≤ 0.729858`.
- `L₁ = 2.79289993`, `L₂ = 2.02945280`, `L₁'' = 4.71405332`; conditions `5.75967 < 5.760`,
  `13.47026 < 13.471`; `(1-2δ₂)²/C₂ = 1.237341 < 1.2374`, `1/C₁ = 1.241298 > 1.2412`;
  `c₀ = 6.8035e-5 ≤ 7.0563e-5`, `c₀/C₁ = 8.445e-5 < 8.76e-5`; `p_max = 961/9400`.
- `max f = -1.21922 ≤ -1.218`, `max (f - h/4) = -1.25957 ≤ -1.257` (attained at `t = 0`).
- Table I: all 36 strip bounds recomputed from the stated relaxation; every printed entry is
  an upward rounding of the recomputed value; worst entry `2.033992` (strip 9,
  `B̂₂A(x₀)`) `< 2.035`. Direct grid maximum of `min(B₁, B₂A)` on `[0,1/2]²` (101×101):
  `2.02056`.
Every printed upper bound is rounded up and every printed lower bound down.

### 3. Source faithfulness

- **v6 (arXiv:1207.3146v6) re-read** from the TeX: Sec. II-D constraints (1)-(11), region
  `α_U = cocl(∪ α_U(p))`, Thm. 2, Example 1, Thm. 3, Cor. 1, Example 2 (per-user costs). The
  Remark 1 argument is correct: v6 has strict inequalities and `S_i > 0`, which imply the
  non-strict ones; per-auxiliary finite alphabets embed into a common alphabet by
  zero-probability padding; the closure of the convex hull is taken in both. Hence v6's
  cost-free region is contained in `R_UM`. The containment of v6's region in `C₃` needs PP's
  Thm. 2 plus the equivalence of PP's capacity definition (at least `2^{n(R-η)}` messages)
  with Sec. II-A's (exactly `max(1, floor 2^{nR})`); this step was missing and is now one
  sentence in Remark 1 (random sub-message-set argument).
- **Published IEEE T-IT 64(4) 2018 version: NOT accessed.** Tried: Crossref metadata (confirms
  title, authors, 64(4):2267-2297, Apr. 2018, and lists an IEEE AAM PDF link
  `ieeexplore.ieee.org/ielaam/18/8318403/8270716-aam.pdf`); that link returns HTTP 418 to
  scripted access, and the Xplore document page returns no content; OpenAlex reports the work
  closed access with no repository full text; Semantic Scholar has no record; Padakandla's
  thesis on Deep Blue returns HTTP 403. (A script with a browser user-agent was not used.)
- **Indirect evidence about the published numbering** from Gouiaa-Padakandla, arXiv:2203.00110,
  which cites the T-IT paper as [10]: "[10, Sec. III]" holds the detailed proof of
  sub-optimality (v6 puts it in Sec. VII), "[10, Ex. 2]" is the non-additive example (as in
  v6), "[10, Thm. 6 in Sec. IV.C]" and "[10, Thm. 7 in Sec. IV.D]" (v6: Sec. IV-B and IV-C),
  "[10, Bnds. (45), (46)]" and "(72)" are PCC-region bounds and "[10, App. A, Proof of Lemma 8]"
  is an encoder-error lemma (v6's (45), (46), (72) and Lemma 8 are different objects). So the
  published version keeps theorem/example numbers for Thms 6-7 and Ex. 2 but renumbers
  equations, lemmas and Sec. IV subsections. `main.tex` cites v6 for every number, which is
  correct. Nothing found restates the published UM constraints, so the content check remains
  open. **Blocking.**

### 4. Novelty and literature

Searched (web): PP's later work (arXiv:1502.04367 / ISIT 2015 non-additive channels: all 3-BC
and 3-IC examples have Hamming costs; read the TeX), Padakandla-Sahebi-Pradhan 3-IC (costed
examples), Gouiaa-Padakandla CQ broadcast (2022/2025), Pradhan-Padakandla-Shirani monograph
(FnT 2021, not read in full), Heidari-Shirani-Pradhan quasi-structured codes (no 3-BC cost-free
separation found), recent arXiv. No prior cost-free coset-code-vs-UM separation found.
**Gap fixed:** Huang-Liu-Liu, arXiv:2608.19869 (Aug. 2026, v1, unrefereed, not withdrawn) claim
two-receiver Marton is strictly suboptimal. With a useless third receiver this would bear on
"UM = capacity" without costs, so it had to be cited. Added `HuangLiuLiu26` and one sentence in
Sec. I: such a gap is not a structured-coding gain and plays no role here (every two-receiver
marginal of the present channel is a pair of parallel BSCs). The abstract's open-question
sentence concerns the coset-code separation and remains accurate.

### 5. Standards

- `\documentclass[12pt,draftclsnofoot,onecolumn,journal]{IEEEtran}` + `newtxtext`, no `amsthm`,
  no `\tableofcontents`, `\IEEEPARstart`, `IEEEkeywords`, `\bibliographystyle{IEEEtran}`.
- Abstract: one paragraph, 200 words, no displays, cites or refs. Changed "All results are
  stated ... for one explicit choice" to "The main results ..." (Lemma 2 is general).
- Leakage grep (catalog, frozen, InfoTheory, Solutions/, attempts/, problems/, REVIEW,
  verify_proof, leanchecker, trustLevel, agent names, repository, commit, PR): 0 hits. One
  human-style Lean remark (Remark 2).
- Bib: 16/16 entries cited, none missing. Fixed `Elias55` volume (`3, pt. 4`), added publisher
  and address to `Mathlib20` and `deMouraUllrich21`, added `HuangLiuLiu26`.
- `tectonic -X compile main.tex`: 0 errors, 0 undefined references/citations, 0 overfull
  hboxes, 23 pages. (The `TU/ptm` font-shape warnings are substitutions to TeX Gyre Termes X,
  which `pdffonts` shows embedded.)

### 6. Significance and venue

A clean, explicit answer to the cost question left open by PP, with a genuinely three-receiver
separation and a lossless LP reduction; the result is worth publishing. The ITSoc notice
reported by search limits T-IT Correspondence items to five printed pages; at ~8 printed pages
this is a short regular paper. "Correspondence" wording removed from `main.tex` and `README.md`;
`target_venue` changed accordingly (to be re-checked against current Information for Authors).

### Issues (severity, location, status)

1. Blocking - source: published 2018 UM constraints not compared (Sec. II-B, Remark 1). Open.
2. Major - literature: Huang-Liu-Liu 2026 preprint uncited (Sec. I). Fixed.
3. Minor - proof gap in a remark: containment of PP's region in `C₃` needs equivalence of the
   capacity definitions (Remark 1). Fixed (one sentence; remark stays unverified).
4. Minor - Lean scope: `{0,1}²` vs `Fin 4` relabelling unstated (Remark 2). Fixed.
5. Minor - abstract overstated "All results ... one explicit choice" (Lemma 2 is general). Fixed.
6. Minor - venue: Correspondence page limit (title-page footnote, Sec. I, README). Fixed wording;
   limit to be confirmed by a human.
7. Minor - bib completeness (`Elias55`, `Mathlib20`, `deMouraUllrich21`). Fixed.
8. Human sign-off (author list, final human proof check, Acknowledgment). `human_signoff_required`.

