---
paper: binary-mi-exact-moduli
editorial_status: t-it-ready
verified: 2026-12-07
paper_type: full-paper
human_contributors: []
target_venue: "Full-Paper Preprint"
category: entropy-inequalities
review_rounds: 6
last_reviewed: 2026-12-07
verdict_summary: "Verified Full-Paper Preprint (re-accepted 2026-12-07, Round 6 fresh-context referee, C5/N4/S4/E4): exact MI continuity moduli for binary alphabets (MI and CMI), every perfect-square size d = k^2 on the whole pre-saturation range, and, new in Round 5, the three-letter modulus M_3(eps) = 2h(eps) - eps on [0,1/7] via a coupled three-letter certificate; every theorem, proposition, lemma and corollary is kernel-checked in Lean 4."
next_steps: "None blocking. Optional: extend the coupled certificate to (1/7,1/3] (Conjecture 1) with a finer case analysis; formalize Remark 1 and the Remark 2 composition; read the published IEEE versions of Berta-Lami-Tomamichel 2025 and Alhejji-Smith 2020, the full texts of Zhang 2007 and Prelov 2007, and the full PDF of Y. Zhang 2026 (only the Zenodo record metadata/abstract was read)."
tags: [mutual-information, coupled-certificate, conditional-mutual-information, continuity-bounds, total-variation, data-processing, lagrangian-certificate, lean4-verified]
---

# Peer Review & Editorial Ledger: `binary-mi-exact-moduli`

## Editorial Verdict

- **Status (Round 6, fresh-context referee of the Round 5 additions, 2026-12-07):** `Verified Full-Paper Preprint` restored (`t-it-ready`, `paper_type: full-paper`, `verified: 2026-12-07`). Referee scores: Correctness 5/5, Novelty 4/5, Significance 4/5, Exposition 4/5. See "Round 6" below.
- **Status (Round 5, revision with a new result, 2026-12-07):** `In review/revision` (`major-update`), Full-Paper candidate. The paper **was accepted as a Verified Full-Paper Preprint on 2026-12-07** (Round 4 below) before this addition. Round 5 adds the exact three-letter modulus on [0,1/7] (Theorem 5) and its supporting results. The previously accepted material is unchanged except for cross-references and the narrowed Conjecture 1. The added material is **not** self-accepted: a fresh-context referee check of it is required before the status returns to `t-it-ready`.
- **Status (Round 4, fresh-context referee, 2026-12-07):** `Verified Full-Paper Preprint` (`t-it-ready`, `paper_type: full-paper`). Referee scores: Correctness 5/5, Novelty 4/5, Significance 4/5, Exposition 4/5 (after the referee's edits). See "Round 4" below. The drafting-round text that follows is kept for the record and was not relied on.
- **Status (Round 3, drafting):** `In review/revision` (`major-update`). The previous version was a Verified Note Preprint (verified 2026-12-06). This Round 3 rewrite is a Full-Paper candidate and is **not** self-accepted. A fresh-context referee pass is required.
- **Preprint category (proposed):** `Full-Paper Preprint`. Justification by contribution depth: (i) the first exact MI continuity moduli for any alphabet size d >= 3, for an infinite family (all perfect squares) and on the whole range below saturation; (ii) a reusable method (data processing to a statistic that is lossless at the extremizer, plus a separable Lagrangian certificate with a structural explanation of when it is exact); (iii) the exact binary MI and CMI moduli and the general-d attainment theorem from the Note. If the referee judges (i)-(ii) too narrow, the fallback is an expanded Note.
- **4-Axis *IEEE T-IT* self-scores (drafting agent; not a referee score):**
  - **Correctness & Rigor:** `5/5` provisional. Every numbered result maps to a kernel-checked Lean theorem (map below). Proposition 2 and Lemma 4 were re-derived by hand, and the constants were re-checked numerically (identity residual below 2e-16; both letter types reach psi = A). The block family and the end-to-end formula were checked numerically for k = 2, 3, 4. Pending an independent referee.
  - **Originality & Technical Novelty:** `4/5`. No prior source gives an exact MI modulus for d >= 3 (searches below). The diagonal-statistic reduction and the balanced separable certificate are new as far as we can tell. Deduction: the lower bound and the reduction to [d]x[d] come from earlier work (companion preprint, Note).
  - **Significance & Scope:** `4/5`, borderline. It settles an infinite family and closes a linear gap of 2 eps log2(k/(k-1)) bits. It quantitatively answers the classical form of the Berta-Lami-Tomamichel question for square sizes. But it is classical only, TV only, and the non-square sizes (including d = 3) and d >= 3 CMI remain open. A strict referee may give 3.
  - **Clarity, Conciseness & Exposition:** `4/5` provisional. Section I answers the four positioning questions and has a comparison table. The square-alphabet proof is short in the main text, with case analysis in Appendix A, and the expansions are in Appendix B. Weak points: the binary MI upper-bound proof (Theorem 2, Step 3) is still a dense case analysis in the main text, and at 22 pages the paper is long.
- **Standalone compliance:** zero repository leakage. `check_papers.py` forbidden-pattern scan is clean. No Lean identifiers or paths appear in `main.tex`. The required `\thanks` metadata and the Alphabet Inc. disclaimer in the Acknowledgment are present.
- **Build check:** see Round 3 log.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could argue:

1. **Narrowness.** The exact result covers only perfect-square d. The first open case, d = 3, and every other non-square size remain open, and the paper admits that no separable certificate can close them. A result tied to an arithmetic accident (d - k = k(k-1)) may look like a lucky computation rather than a theory.
2. **Stapled contributions.** The binary MI/CMI results (already a verified Note) and the square-alphabet result use different techniques: cubic or rational envelopes versus data processing plus a Lagrange certificate. Combining them could be read as inflating a Note into a Full Paper.
3. **Prior-art concentration in self-citations.** The lower bound (block family), the general upper bound 2h + eps log2 d, and the saturation thresholds all come from the author's companion preprint, which has not been externally refereed. The quantitative "gap closed" is therefore measured against the author's own earlier bounds.
4. **Limited downstream use.** Applications (converses, capacity continuity) rarely need exact moduli. The classical TV setting also excludes the quantum case, where the Berta-Lami-Tomamichel question was posed.
5. **Verification scope.** The most informative non-square statements (Remarks 2-3) and the d = 3 conjecture are not formally verified, and the conjecture rests on numerics.

**Assessment.** Objections 1 and 2 are the serious ones. Against 1: exact continuity moduli are notoriously hard. For entropy and conditional entropy, one exact formula was a paper each (Audenaert; Zhang; Alhejji-Smith). Here an infinite family is settled on the full pre-saturation range, and the paper explains exactly why squares are special and what is missing elsewhere. Against 2: both parts answer the same question (exact M_d), they share the reduction (Theorem 1), and Theorem 1 is what makes Theorem 4 possible. The objection is not fatal, but the referee should decide Full Paper versus Note. Objection 3 is mitigated because the comparison table also cites the independent bounds (Shirokov; doubled Alhejji-Smith), which are weaker. Objection 5 is handled by labelling the unformalized material as Remarks.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Units: the paper states moduli in bits and the square-alphabet lemmas in nats. Lean uses the same conventions: `mutualInfo` is in bits, and the `SquareMiExact` scalar lemmas use `Real.negMulLog` and `Real.log`, which are nats. `miModulus d ε` (in `MutualInformationSharpContinuitySupport/Thresholds.lean`) is `sSup` of `|I_P - I_Q|` over all finite types `α, β` with `min |α| |β| = d` and `tvDistance P Q ≤ ε`, which is exactly eq. (1) of `main.tex`.

| Stated result in `main.tex` | Backing Lean 4 declaration(s) | Verdict |
|---|---|---|
| Lemma 1 (Output compression) | `InfoTheory.PaperProofs.BinaryMiExactModuli.output_compression_block`, `output_compression_block_fin`, `mi_output_compression_fin`, `cmi_output_compression` | `MATCH` |
| Theorem 1 (Attainment, all d >= 1) | `BinaryMiExactModuli.mi_modulus_attained`, `three_weight_pivot`, `cmi_modulus_attained` | `MATCH` |
| Theorem 2 (Exact binary MI) | `BinaryMiExactModuli.binary_mi_cubic_root`, `binary_mi_saturation`, `binary_mi_exact_modulus`, `binary_mi_exact_expansion` | `MATCH` |
| Lemma 2 (Block tangent) | `BinaryMiExactModuli.binary_cmi_block_tangent`, `cmi_rational_envelope`, `cmi_symmetric_cost_min`, `cmi_symmetric_cost_tangent_of_endpoint` | `MATCH` |
| Theorem 3 (Exact binary CMI) | `BinaryMiExactModuli.binary_cmi_saturation`, `binary_cmi_exact_modulus`, `binary_cmi_exact_modulus_of_le_third`, `binary_cmi_exact_expansion`, `binary_cmi_exact_entropy_expansion` | `MATCH` |
| Proposition 1 (Block family; k >= 2, m >= 1, eps in [0,1]) | `InfoTheory.PaperProofs.MutualInformationSharpContinuity.theorem2_block` (construction `blkPf`/`blkQf` is identical to the pair in the proof) | `MATCH` |
| Lemma 3 (Diagonal-statistic bound) | `InfoTheory.PaperProofs.SquareMiExact.mi_lower`. Lean states `-(Σ η(t_i) + Σ 2 t_i log √(q_X q_Y) + ω log((1-Σ ρ_i²)/ω)) ≤ log 2 · I(Q)`, which is eq. (dpi) after expanding; `0·log(·) = 0` matches the stated convention | `MATCH` |
| Lemma 4 (Per-letter certificate; real k > 1, 0 < eps ≤ (k-1)/k, a=0 or b=0, ρ>0 if c+b>0) | `SquareMiExact.psi_le` (with `gibbs`, `gibbs_mono`, `quad_le`, `lemmaK`, `param_facts`) | `MATCH` |
| Proposition 2 (Separable vector inequality, any d) | `SquareMiExact.vector_bound_card` (general d; the correction term is `(k² - card ι)·ε/(k(k-1))`), `vector_bound` (d = k²), `const_eq`, `omega_tangent` | `MATCH` |
| Theorem 4 (M_{k²}(eps) = 2h + 2 eps log2(k-1), integer k >= 2, 0 ≤ eps ≤ (k-1)/k) | `SquareMiExact.square_mi_modulus` (uses `square_mi_upper`, `block_mono`, `mi_diag`, `mi_modulus_attained`, `theorem2_block`) | `MATCH` |
| Corollary 1 (M_4, M_9) | `SquareMiExact.square_mi_modulus` at `kn = 2, 3` (log2 1 = 0, log2 2 = 1) | `MATCH` (direct instance) |
| Lemma 5 (Letter bounds for k = 2; 0 < eps ≤ 1/7; c,a,b,ρ ≥ 0, a=0 or b=0, ρ>0 if c+b>0; ψ+a ln2 ≤ eps, and ≤ eps/2 if c ≥ eps/4) | `InfoTheory.PaperProofs.TernaryMiExact.psi3_le` (with `psi3_crude`, `ell_le`, `mul_log_chord`, `lamA2`, `Aval2`; reuses `SquareMiExact.psi_le`, `gibbs`, `gibbs_mono`, `lemmaK`) | `MATCH` |
| Lemma 6 (Heavy letter; 0 < eps ≤ 1/7; a,b ≥ 0, c,ρ ≤ 1, a=0 or b=0, ρ>0 if c+b>0, c ≥ 1-3eps/2; ψ ≤ 3eps/10) | `TernaryMiExact.psi_le_big` (with `log_le_quad`, `kap2`, `lamR2`, `lamB2`). Lean has no explicit `0 ≤ c`/`0 ≤ ρ` hypotheses (they follow), exactly as stated | `MATCH` |
| Proposition 3 (Coupled three-letter certificate; Fin 3; Σc = 1-eps, Σa = eps, Σρ ≤ 1; Σψ ≤ 2eps - eps ln 2) | `TernaryMiExact.three_sum` | `MATCH` |
| Proposition 4 (Three-letter vector inequality; bound 2h_nat(eps) - eps ln 2) | `TernaryMiExact.ternary_vector_bound` (uses `three_sum`, `SquareMiExact.omega_tangent`, `const_eq`, `param_facts`) | `MATCH` |
| Theorem 5 (M_3(eps) = 2h(eps) - eps bits, 0 ≤ eps ≤ 1/7) | `TernaryMiExact.ternary_mi_modulus : miModulus 3 ε = 2 * binaryEntropy ε - ε` for `0 ≤ ε`, `ε ≤ 1/7` (uses `ternary_mi_upper`, `ternary_mono`, `mi_lower`, `mi_modulus_attained`, `theorem2_block` with k = 2, m = 1) | `MATCH` |
| Remark 1 (Saturation for eps >= 1-1/k) | General-d `MutualInformationSharpContinuity.miModulus_eq_of_ge` (threshold `epsMI d`) and `miModulus_le`. The identity `epsMI (k²) = 1 - 1/k` is not formalized | `NONE` (Remark; labelled) |
| Remark 2 (Uniform non-square bound; d=3: 2h - eps/(2 ln 2), superseded by Theorem 5 on [0,1/7]) | Ingredients `vector_bound_card`, `mi_lower`, `mi_modulus_attained`; the composition and the max over delta are not formalized | `NONE` (Remark; labelled) |
| Remark 3 (Linear coefficient log2 C_d with O(sqrt eps) remainder) | Only the scalar core `InfoTheory.PaperProofs.QaryMiSecondOrder.pi_bound`, `pi_bound_sqrt`; the entropy steps are not formalized | `NONE` (Remark; labelled) |
| Conjecture 1 (M_3 = 2h - eps on (1/7,1/3]; narrowed in Round 5) | numerical evidence only (`attempts/conditional-entropy-sharp-continuity/code/`, incl. `mi_ternary_exact.py`) | `NONE` (conjecture) |
| Remark 4 (Binary CMI certificate fails at d = 3) | exact one-line identity plus numerics; not formalized | `NONE` (Remark; labelled) |

Kernel checks: the coordinator re-ran `lake build` and `lake env leanchecker` on `InfoTheory.PaperProofs.SquareMiExact` (exit 0, 2026-12-07; reported in the task brief). `BinaryMiExactModuli` and `MutualInformationSharpContinuity` were kernel-replayed at their own validations (2026-12-06 and 2026-12-05). The drafting agent did not re-run Lean in Round 3 (Lean files untouched). The `run_cmd` axiom guard in `SquareMiExact.lean` lists every declaration used above. Round 5: the coordinator independently re-ran `lake build` and `lake env leanchecker` on `InfoTheory.PaperProofs.TernaryMiExact`, `TernaryMiExactSupport.Certificate` and `TernaryMiExactSupport.EndToEnd` (both exit 0, 2026-12-07; reported in the task brief); the `run_cmd` guard in `TernaryMiExact.lean` covers all 16 new declarations. The Round 5 drafting agent did not modify or re-run Lean.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL / record | Checked |
|---|---|---|---|
| Berta, Costa Rico, Kossmann, Lami, Zeiss (2026) | arXiv:2607.24687v2 (28 Sep 2026), full text (pdftotext), Round 3 | https://arxiv.org/abs/2607.24687 | Thm 1.1 (quantum conditional entropy); Sec. 3, Prop. 3.1 and Remark 3.2 treat **channel** MI only (diamond distance). No state MI modulus. Cited only as an announcement of the sharp quantum conditional-entropy bound |
| Berta, Lami, Tomamichel (2025) | arXiv:2408.15226v2 (3 Oct 2024), full text, concluding discussion; journal metadata via Crossref (IEEE T-IT 71(3):1896-1908) | https://arxiv.org/abs/2408.15226 | Eq. (106) of arXiv v2: `I(A:B)_ρ - I(A:B)_σ ≤? ε log(min(|A|²,|B|²) - 1) + h₂(ε)` "for ε small enough", plus footnote 2 ("open even in the classical case"). Because only the arXiv numbering was checked, `main.tex` cites the journal paper without an equation number |
| Shirokov (2017) | arXiv:1512.09047v7 (1 Jun 2017), which is the J. Math. Phys. 58, 102202 version, full text | https://arxiv.org/abs/1512.09047 | Prop. 1, eqs. (20)-(21); Cor. 1, eq. (25): `|ΔI(A:B|C)| ≤ 2ε log d + 2g(ε)`, `g(ε) = (1+ε)h₂(ε/(1+ε))`, with tightness of the leading term for quantum states. `main.tex` cites it without a corollary number |
| Alhejji, Smith (2020) | arXiv:1909.00787v3 (14 Jul 2020) abstract page and metadata (ISIT 2020, pp. 2270-2274); theorem statement as logged in Round 1 | https://arxiv.org/abs/1909.00787 | Sharp classical conditional-entropy modulus `h(ε) + ε log₂(d-1)` |
| Sason (2013) | arXiv:1209.5259v5 abstract; Crossref metadata (IEEE T-IT 59(11):7118-7131) | https://doi.org/10.1109/TIT.2013.2274515 | Entropy (not MI) bounds via maximal coupling; cited only as entropy-continuity background |
| Mergen (2026), companion preprint | Companion `main.tex` (verified full paper) | companion page | Thm. 2 (general classical upper bound `min(log₂ d, 2h + ε log₂ d)` and block lower bound eq. (classical-block)), Thm. 4 (saturation thresholds), Conj. 1 (binary MI) |
| Zhang (2007), Audenaert (2007), Ho-Yeung (2010), Fannes (1973), Alicki-Fannes (2004), Winter (2016), Wilde (2020), Shirokov (2023), Bluhm et al. (2023), Audenaert et al. (2025) | Not re-read in Round 3; as logged in Rounds 1-2 (published versions) | DOIs in `references.bib` | Background statements unchanged from the verified Note |
| Y. Zhang (2026) | Zenodo record 10.5281/zenodo.23253944 (published 2026-10-08): API metadata and abstract only, read in Round 6; PDF not read | https://doi.org/10.5281/zenodo.23253944 | Abstract: explicit ternary classical pair with MI difference 2h(eps) - eps (bits) at exact TV eps for 0 < eps <= 1/16. Cited in Section I only as prior exhibition of the d = 3 lower-bound value |
| Prelov (2007) | Crossref metadata and OpenAlex abstract only (Round 4) | https://doi.org/10.1134/S0032946007010024 | Abstract: bounds on I(X;Y) via variational distance in the Pinsker line (single law). Cited only to distinguish that question from the continuity modulus |
| Zhang (2007), MI content | OpenAlex abstract (Round 4) | https://doi.org/10.1109/TIT.2007.903122 | Abstract: coupling-based upper bounds on MI in terms of Kolmogorov distance. Cited alongside Prelov in the distinguishing parenthetical, with "typically" hedging the product-law reading |
| Cover, Thomas (2006) | Textbook (standard) | — | Data-processing inequality for relative entropy (used in Lemma 3) |

**Novelty searches (Round 3, 2026-12-07).**
- Web searches: "sharp uniform continuity bound classical mutual information total variation distance exact modulus" (extended) and "mutual information continuity bound 2h(ε) total variation optimal alphabet 2025 2026 arXiv" (extended).
- Full-text checks of arXiv:2607.24687v2 and arXiv:2408.15226v2 for "mutual".
- No source gives an exact MI modulus for any d >= 3, or an MI upper bound with linear coefficient below log₂ d at moderate ε.
- The 2026-12-07 referee attempt's additional searches also found nothing: arXiv:2611.28749 (abstract), and the Y. Zhang Zenodo note, which per earlier attempts gives only a d = 3 lower bound and is not cited because it was not inspected.
- The diagonal-statistic reduction and the separable certificate appear to be new.

## Round-by-Round Review Log

### Round 6 (2026-12-07, fresh-context adversarial referee, claude-opus-5-5): Round 5 additions

**Disposition: re-accept as a Verified Full-Paper Preprint** (`t-it-ready`, `paper_type: full-paper`, `verified: 2026-12-07`). Scope of this pass: Section VI, Appendix D, the new title, and every summary statement changed in Round 5 (abstract, Section I, Table I, Remarks 2-3, Conjecture 1 and the paragraph after it, Discussion, Remark 5). The accepted Round 4 material was not re-refereed.

**Four-axis scores (referee):**
- **Correctness & Rigor: 5/5.**
  - Hand checks of Lemma 5 (Appendix D): the case split a = 0 / (b = 0, c = 0) / (b = 0, c >= eps) / (b = 0, 0 < c < eps) is exhaustive under ab = 0. The tangent bound for ln rho at x0 = c/(1-2eps) cancels lambda rho exactly. The crude bound psi_3 <= eps + c(ln(c/eps) - 1 + 2 ell) re-derived term by term. Chord of x ln x through (1/4, -ln2/2) and (1,0) is -(2/3)(1-x)ln 2; the identity -(2/3)(1-x)ln2 + x(2ln2-2) = -1/2 - (x-1/4)(2-(8/3)ln2) holds, and 2-(8/3)ln2 > 0. Range constant: (1-eps)/(1-2eps) <= 6/5 at eps <= 1/7 and e < 25/9.
  - Lemma 6: c >= 2eps >= kappa rho^2 and c >= A need only eps <= 2/7. Both reductions to K(c,rho) (b = 0 via g_A; a = 0 via g_{kappa rho^2} and the extra +lambda_b c) re-derived. Branch M >= 1-3eps/2 gives 2eps rho(1-rho) with rho >= 11/12, so <= eps/6. Branch M < c: ln y <= y-1-(1-y)^2/2 on (0,1] is correct (ln y minus the right side is increasing, derivative (1-y)^2/y, and vanishes at 1). The polynomial identity has residual <= 1.8e-15 at 10^4 random points; the smaller root of 18eps^2-20eps+3 is 0.17876 > 1/7.
  - Proposition 3: "no large letter" is impossible since 3eps/4 < 1-eps; two or three large letters give eps/2+eps/2+eps = 2eps or 3eps/2; exactly one large letter forces c_i > 1-3eps/2, and Lemma 6 plus Lemma 4 (k = 2, needs eps <= 1/2) give 13eps/10 <= 2eps - eps ln 2 since ln 2 < 7/10. The endpoint eps = 1/7 is covered by every step (all inequalities are non-strict where they must be).
  - Proposition 4: constant identity with k = 2 gives lambda + lambda_c(1-eps) + lambda_a eps + lambda_b eps + kappa = 2h_nat - 4A = 2h_nat - 2eps. Theorem 5: derivative 2ln((1-delta)/delta) - ln 2 >= 0 iff delta <= sqrt2 - 1; lower bound from Proposition 1 with k = 2, m = 1.
  - Section VI.A prose: block letter psi = eps/2 and outside letter psi = (1-ln2)eps (checked numerically to 6 digits); the (3/2 + ln 2)eps configuration; derivative ln(2eps/(1-eps)) of psi_3 in a at a block letter.
  - Numerics (scratch scripts, not in the repo): SLSQP multistart (240 starts) over the compressed problem P = diag(c+a), Q = diag(c) + B, sum a = sum B <= eps. After renormalizing the returned laws and recomputing the exact TV, the optimum is below 2h(TV) - TV at eps in {0.05, 0.1, 0.13, 1/7, 0.2, 0.3} (differences -2e-8 to -2e-10), and matches 2h - eps to <= 2e-7 (constraint tolerance) at eps in {0.02, 0.25, 0.32, 1/3}; at eps = 0.36 the optimum exceeds 2h - eps by 2.6e-3. This supports Theorem 5 and Conjecture 1 on (1/7,1/3]. Random sampling (2e6 points per eps, eps in {0.01, 0.05, 0.1, 0.13, 1/7}) and Nelder-Mead maximization: max(psi_3 - eps) < 0, max(psi_3 - eps/2 | c >= eps/4) < 0 with supremum exactly eps/2 (attained at c = eps/4), and the heavy-letter supremum is 0.092 eps at eps = 0.05 and 0.230 eps at eps = 1/7 (bound 0.3 eps). An independent Nelder-Mead maximization of sum psi_3 under only the constraints of Proposition 3 (all 8 letter-type patterns, 60 starts each) stays below 2 eps at eps in {0.1, 1/7, 0.2, 0.25, 0.3, 0.33} (best 1.99999 eps), consistent with the unnumbered prose after Conjecture 1.
- **Originality & Technical Novelty: 4/5.** The coupled certificate (retuned outside multiplier, hard mass constraints, case split by number of large letters, second-order Gibbs for the heavy letter) is new as far as I can tell. The d = 3 lower-bound value was exhibited earlier (Y. Zhang 2026, eps <= 1/16; and the block family of the companion); the new content is the matching upper bound.
- **Significance & Scope: 4/5.** The addition removes the main weakness the Round 4 referee recorded (d = 3 "untouched"): the first exact MI modulus at a non-square size d >= 3, improving the strongest published bound by 3eps bits. Against: only on [0,1/7], an artifact of the case split, and the technique is tailored to three letters.
- **Clarity & Exposition: 4/5.** Section VI motivates the coupling before the lemmas, keeps the main-text proof of Proposition 3 to one paragraph, and moves the letter-bound calculations to Appendix D, in line with Section 1.5(5). The paragraph on the origin of 1/7 labels its numerical part. The paper is now 28 pages, which is long but proportionate to four exact results.

**Lean gate (Section 1.6), independently re-checked.**
- `lake build InfoTheory.PaperProofs.TernaryMiExact` (exit 0; only the known Mathlib "module system" warnings) and `lake env leanchecker` on `TernaryMiExact`, `TernaryMiExactSupport.Certificate`, `TernaryMiExactSupport.EndToEnd` (all exit 0, no output). The `run_cmd` guard covers all 16 new declarations.
- Definitions unfolded: `psi 2 eps c a b rho` = negMulLog(c+a) + negMulLog(c+b) + 2(c+b)log rho - kap rho^2 - lamR rho - lamC c - lamA a - lamB b with `kap 2 = 2eps`, `lamR 2 = 2-4eps`, `Aval 2 = eps/2`, `lamA 2 = -1-log(eps/2)`, `lamB 2 = log(1/(2eps))-1`; Lean's `log 0 = 0` matches the paper's convention 2(c+b)ln rho := 0 at c+b = 0 (and rho > 0 whenever c+b > 0).
- `psi3_le` (0 < eps <= 1/7; c,a,b,rho >= 0; a = 0 or b = 0; 0 < c+b -> 0 < rho; conclusion psi + a log 2 <= eps and (eps/4 <= c -> <= eps/2)): MATCH with Lemma 5.
- `psi_le_big` (c <= 1, a,b >= 0, rho <= 1, a = 0 or b = 0, 0 < c+b -> 0 < rho, 1-3eps/2 <= c; conclusion psi <= 3eps/10): MATCH with Lemma 6, which states the same hypotheses (no 0 <= c, 0 <= rho).
- `three_sum` (Fin 3; nonnegativity; sum c = 1-eps, sum a = eps, sum rho <= 1; conclusion sum psi <= 2eps - eps log 2): MATCH with Proposition 3.
- `ternary_vector_bound` (adds sum b = eps - omega, omega >= 0, sum rho^2 <= 1, omega > 0 -> sum rho^2 < 1; right side 2(negMulLog eps + negMulLog(1-eps)) - eps log 2 = 2h_nat(eps) - eps ln 2): MATCH with Proposition 4.
- `ternary_mi_modulus : 0 <= eps -> eps <= 1/7 -> miModulus 3 eps = 2 * binaryEntropy eps - eps`, with `miModulus` = sSup of |I_P - I_Q| over all finite alpha, beta with min(card) = d and TV <= eps (Thresholds.lean), `mutualInfo`/`binaryEntropy` in bits: MATCH with Theorem 5 and eq. (1), including eps = 0 and eps = 1/7. The lower bound uses `theorem2_block` with k = 2, m = 1 (card = 3 = min), the upper bound `mi_modulus_attained` + `ternary_mi_upper`.
- No numbered result exceeds its Lean statement. The "about 0.19" limit of the split, the coupled-relaxation numerics and Conjecture 1 are unnumbered prose or a labelled conjecture.

**Strongest Case for Rejection (referee's own, Round 5 material).**
1. *Partial range.* [0,1/7] is an artifact of a crude case split (threshold eps/4, budget 0.3eps vs (1-ln2)eps), not a natural boundary; the paper itself says the split cannot reach much beyond 0.19. A strict AE could call Theorem 5 a lucky special case and ask for the full (0,1/3] before publication.
2. *Prior art for the d = 3 extremizer.* The value 2h - eps at d = 3 was exhibited by a ternary pair of Y. Zhang (Zenodo, Oct. 2026, eps <= 1/16), which the Round 5 text did not cite; the paper credited only the author's own companion.
3. *Overstated barrier.* The abstract asserted that "no separable certificate can reach this value", and Section I that the outside letter is overpaid "by any separable certificate". The paper shows this only for the certificate it uses (Lemma 4's multipliers and the retuned psi_3); a universal impossibility statement is not proved.
4. *Remark 2 positioning.* Remark 2 called 2h - eps/(2 ln 2) the strongest known bound on (1/7, 0.4378], but it exceeds the trivial bound log2 3 for eps > 0.3249.

*Why these are not fatal:* (1) Exact continuity moduli are typically first obtained on partial ranges or to first order; an exact formula with no remainder on an explicit interval, at the first non-square size, is a genuine advance, and the open part is stated honestly as Conjecture 1 with supporting numerics. (2)-(4) are fixed by the referee edits below.

**Referee edits applied to `main.tex` / `references.bib`** (wording and attribution only; no mathematics changed):
1. Abstract: "No separable certificate can reach this value" -> "The separable certificate used for square sizes cannot reach this value" (objection 3).
2. Section I, new ingredient (iv): "overpaid by any separable certificate" -> "the separable certificate of (iii) overpays the outside letter" (objection 3).
3. Section I, Prior Results: added that the d = 3 block value is attained for eps <= 1/16 already by an explicit ternary pair of Y. Zhang; new bib entry `YZhang26` (Zenodo, DOI 10.5281/zenodo.23253944; record metadata and abstract verified via the Zenodo API) (objection 2).
4. Contribution 4: replaced "it proves the conjectured three-letter formula on [0,1/7]" (the conjecture was only in this paper's earlier version) with a pointer to Conjecture 1 for (1/7,1/3].
5. Remark 2: "on (1/7, 0.4378] it is the strongest upper bound" -> "on (1/7, 0.3249], beyond which it exceeds the trivial bound log2 3, ..." (objection 4; crossing at eps = 0.324948 computed by root-finding).

**Integration checks.** Title, abstract (237 words), contributions 4-5, Positioning (3eps improvement over 2h + 2eps log2(d-1) = 2h + 2eps at d = 3: correct), Table I (M_3 row: prior 2h + eps log2 3, exact 2h - eps on eps <= 1/7), Sharpness, Remarks 2-3, Conjecture 1, Discussion and Remark 5 (Lemmas 1-6, Propositions 1-4, Theorems 1-5, Corollary 1) are mutually consistent after the edits. Novelty is stated as "first exact MI modulus for a non-square size d >= 3" on a partial range: fair. No repository leakage (forbidden-pattern scan clean).

**Build.** `python3 scripts/check_papers.py --compile binary-mi-exact-moduli`: 0 errors, 0 warnings (49 manuscripts checked). Date restamped with `stamp_paper_dates.py --compile` and `--check`.

**Required fixes:** none blocking.

### Round 5 (2026-12-07, drafting agent claude-opus-5-5: new three-letter result)

**Context.** The paper was accepted as a Verified Full-Paper Preprint in Round 4 (same day). This round adds a new Lean-verified theorem, so the status returns to `major-update` until a fresh-context referee checks the added material.

**Added mathematics** (source: `attempts/conditional-entropy-sharp-continuity/2026-12-07-claude-opus-5-5-ternary-exact-mi.md`, Lean `InfoTheory.PaperProofs.TernaryMiExact`):
- New Section VI, "Exact Modulus for Three Letters": a motivation subsection (why separable certificates fail at d = 3 and why the constraint Σc = 1-ε must stay hard), Lemma 5 (letter bounds for ψ₃ = ψ + a ln 2), Lemma 6 (heavy letter), Proposition 3 (coupled three-letter certificate, proved in the main text by the case split on the number of letters with c_i ≥ ε/4), Proposition 4 (three-letter vector inequality), Theorem 5 (M₃(ε) = 2h(ε) - ε on [0,1/7]), and a paragraph on where 1/7 comes from.
- New Appendix D (the small-ε expansions move from D to E): proofs of Lemmas 5 and 6 (Gibbs, tangent cancellation of λρ, the chord of x ln x on [1/4,1], the second-order bound ln y ≤ y - 1 - (1-y)²/2, and the exact polynomial identity behind 3ε/10).
- Section I: abstract (232 words) gains the three-letter result and drops the binary expansion; new contribution item 4 and the certificate item now covers coupled certificates; Prior Results adds the d = 3 gap ε log₂ 6; Positioning adds the 3ε improvement over the strongest published bound, new ingredient (iv), and a revised Sharpness paragraph; Table I gains an M₃ row; Organization updated.
- Section VII: Remark 2 notes it is superseded on [0,1/7]; Remark 3 notes the remainder is removed for d = 3, ε ≤ 1/7; Conjecture 1 is narrowed to (1/7,1/3]; the paragraph after it now reports the coupled-relaxation numerics and states that Proposition 3 on (0,1/3] would imply the conjecture.
- Discussion and the formal-verification remark updated (Lemmas 1-6, Propositions 1-4, Theorems 1-5).
- Retitled "Exact Continuity Moduli of Classical Mutual Information: Binary, Ternary and Perfect-Square Alphabets" (`\title`, `pdftitle`, README). The `\markboth` short title is unchanged.

**Checks performed by the drafting agent.**
- Statement-to-Lean match: Lemma 5 ↔ `psi3_le` (hypotheses 0 < ε ≤ 1/7, c,a,b,ρ ≥ 0, a = 0 ∨ b = 0, 0 < c+b → 0 < ρ); Lemma 6 ↔ `psi_le_big` (c ≤ 1, a,b ≥ 0, ρ ≤ 1, a = 0 ∨ b = 0, 0 < c+b → 0 < ρ, 1 - 3ε/2 ≤ c); Proposition 3 ↔ `three_sum`; Proposition 4 ↔ `ternary_vector_bound`; Theorem 5 ↔ `ternary_mi_modulus` (0 ≤ ε ≤ 1/7). The k = 2 multipliers in the paper (κ = 2ε, λ = 2-4ε, A = ε/2, λ_a = -1-ln(ε/2), λ_b = ln(1/(2ε))-1) agree with `kap2`, `lamR2`, `Aval2`, `lamA2`, `lamB2`.
- Hand re-derivation of every case of Lemmas 5-6 and of Proposition 3 (including the crude bound ψ₃ ≤ ε + c(ln(c/ε) - 1 + 2ℓ), the chord identity -⅔(1-x)ln 2 + x(2 ln 2 - 2) = -½ - (x-¼)(2 - (8/3)ln 2), ρ ≥ 1 - 1/12 in the Gibbs branch, the block-pair values ψ = ε/2, ε/2, ε(1-ln 2), the (3/2 + ln 2)ε configuration, and the derivative ln(2ε/(1-ε)) of ψ₃ in a at a block letter).
- The polynomial identity of Lemma 6 was checked at random points (residual ≤ 5e-16); the smaller root of 18ε²-20ε+3 is (10-√46)/18 ≈ 0.1788 > 1/7.
- `python3 attempts/conditional-entropy-sharp-continuity/code/mi_ternary_exact.py --quick` re-run: per-letter maxima/ε = 0.989, 0.490, 0.218 (limits 1, 0.5, 0.3); coupled relaxation max Σψ₃/ε = 2.0000000000 at ε ∈ {0.05, 0.1, 1/7, 0.2, 0.25, 0.3, 0.33}. These numerics back only the unnumbered prose after Conjecture 1 and in Section VI, which is labelled as numerical.
- Novelty: no new literature search this round; the Round 3-4 searches found no exact MI modulus for any d ≥ 3, and the coupled certificate is new as far as we know (see the attempt's novelty check).

**Self-assessment (not a referee score).** The addition strengthens Significance (first non-square exact case; answers Strongest-Case objection 2 of Round 4 partially) without changing Correctness of the accepted material. Expected weak points for the referee: the range 1/7 is an artifact of the case split, and the "≈ 0.19" limit of the split is numerical and stated as such.

**Build.** See the compile results recorded at the end of this round's commit: `stamp_paper_dates.py --compile`/`--check` and `check_papers.py --compile binary-mi-exact-moduli`.

**Required before re-acceptance.** A fresh-context adversarial referee pass on the Round 5 additions (see `next_steps`).

### Round 4 (2026-12-07, fresh-context adversarial referee, claude-opus-5-5): Full Paper vs Note decision

**Disposition: accept as a Verified Full-Paper Preprint** (`t-it-ready`, `paper_type: full-paper`, `verified: 2026-12-07`). The referee made the edits listed under "Referee edits applied". No blocking item remains.

**Four-axis scores (referee):**
- **Correctness & Rigor: 5/5.**
  - Hand checks:
    - Lemma 3 (data processing under f(x,y) = x·1{x=y}; conventions; strictness R < 1 when ω > 0).
    - All five cases of Lemma 4 / Appendix C, including the two square identities λ-(1-ε)+κA/(1-ε) = s²/((k-1)²(1-ε)) and A - c₀(1-λ/(1-ε)) = s²/(k(k-1)ε), and the identity behind Lemma K, 2ρ(1-ε)-κρ²-λρ = A - A(kρ-1)².
    - The perspective/tangent step and the constant identity of Proposition 2; the bookkeeping Σa = δ, Σb = δ-ω, Σρ ≤ 1 (AM-GM) in Theorem 4; the monotonicity in δ.
    - The block-family values of Proposition 1; Remark 1 (2h(1/k)+2(1-1/k)log₂(k-1) = 2log₂k); the d = 3 threshold 1/(1+e^{1/4}) in Remark 2; the ε < 1/8 crossover in Remark 3; the ε² violation in Remark 4.
  - Numerical checks (scratch scripts, not in the repo): SLSQP multistart over the compressed problem (P = diag(c+a), Q = diag(c)+B, Σa ≤ ε).
    - d = 4: matches 2h(ε) to ≤ 3e-9 at ε ∈ {0.02, 0.1, 0.25, 0.4, 0.5}; saturates at 2 bits for ε = 0.55.
    - d = 9: matches 2h(ε)+2ε to ≤ 2e-8 (constraint tolerance) at ε ∈ {0.05, 0.2, 0.4, 0.6}.
    - d = 2: matches the cubic-root formula of Theorem 2 to 8 digits at ε ∈ {0.02, 0.1, 0.2, 0.3, 0.4}.
    - d = 3: equals 2h(ε)-ε to ≤ 1e-9 at ε ≤ 0.32; exceeds it by 1.7e-4 at 0.34 and 1.6e-2 at 0.40. This is consistent with Conjecture 1 and the text after it.
    - ψ ≤ A: 4·10⁷ random samples for k ∈ {1.3, 2, 3, 4, 7.5} and 40 values of ε each (maximum of ψ - A was -1.3e-6), plus Nelder-Mead local maximization for k ∈ {2, 3, 5} (maximum excess 3e-16). The block and outside letters attain ψ = A, and the constant identity holds to 1e-12.
- **Originality & Technical Novelty: 4/5.**
  - Searches: web searches (extended) for exact or optimal MI continuity moduli under TV; Crossref, OpenAlex and Semantic Scholar metadata and abstracts for Zhang 2007 and Prelov 2007; the Round 3 log for arXiv:2607.24687v2 and arXiv:2408.15226v2.
  - No exact MI modulus for any d ≥ 3 was found. The new ingredients are genuinely new as far as I can tell:
    - the choice of a statistic that is lossless at the extremizer;
    - a separable certificate whose per-letter balance condition is exactly d = k².
  - DPI itself and the block family are not new.
- **Significance & Scope: 4/5 (borderline).**
  - In favour:
    - first exact MI moduli for d ≥ 3, for an infinite family and on the whole pre-saturation range;
    - the exact binary MI and CMI moduli;
    - answers the classical form of the Berta-Lami-Tomamichel question for square sizes.
  - Against: the scope is classical and TV-only, and d = 3, all non-square d and the d ≥ 3 CMI case remain open.
  - The three exact results answer one question (exact M_d) and share the reduction of Theorem 1. That is enough for "multiple cohesive analytical advances". It is not a Note padded with an unrelated second result.
- **Clarity & Exposition: 4/5 after the referee edits** (3.5/5 before). The binary MI case analysis and the four-step proof of Lemma 2 were proof dumps in the main text, contrary to §1.5(5). Both now sit in Appendices A-B, behind roadmap paragraphs. The square-alphabet section is short and well motivated. The paper is 23 pages, acceptable for three exact results.

**Lean gate (§1.6), independently re-checked.**
- Ran `lake build` on SquareMiExact, BinaryMiExactModuli, MutualInformationSharpContinuity and QaryMiSecondOrder (exit 0).
- Ran `lake env leanchecker` on SquareMiExact, SquareMiExactSupport.{Certificate, EndToEnd}, BinaryMiExactModuli, BinaryMiExactModuliSupport.Attainment, MutualInformationSharpContinuity and QaryMiSecondOrder (all exit 0).
- Every entry module carries a `run_cmd` axiom guard (standard axioms only).
- Definitions unfolded:
  - `miGapSet`/`miModulus` take the sup of |I_P - I_Q| over all `α β : Type` with `Fintype`, `min (card α) (card β) = d` and `tvDistance P Q ≤ ε`.
  - `tvDistance` = ½Σ|P-Q|.
  - `mutualInfo` is in bits (`log2 = log / log 2`), and `binaryEntropy` is in bits.
  - This is exactly eq. (1).
- `square_mi_modulus`: `2 ≤ kn`, `0 ≤ ε ≤ (kn-1)/kn`, conclusion `miModulus (kn^2) ε = 2h(ε) + 2ε log₂(kn-1)`. MATCH with Theorem 4, including ε = 0 and the right endpoint.
- `psi_le`: real `k > 1`, `0 < ε ≤ (k-1)/k`, `a = 0 ∨ b = 0` (⇔ ab = 0), `0 < c+b → 0 < ρ`. MATCH with Lemma 4.
- `vector_bound_card` (any `Fintype ι`, correction `(k²-card ι)·ε/(k(k-1))` in nats): MATCH with Proposition 2.
- `mi_lower`: MATCH with Lemma 3, after expanding -Σ2t_i log ρ_i = Σt_i log(1/ρ_i²) and -ω log((1-R)/ω) = ω log(ω/(1-R)). Lean's `log 0 = 0` agrees with the stated 0·log conventions.
- `theorem2_block` (k ≥ 2, m ≥ 1, ε ∈ [0,1], TV = ε exactly): MATCH with Proposition 1.
- `mi_modulus_attained` / `cmi_modulus_attained` (d ≥ 1, ε ≥ 0): MATCH with Theorem 1.
- Binary declarations: MATCH, as in the Round 2 map. `binaryMiModulus` unfolds to eq. (mi-exact) with b the cubic root in (ε/2, 1/2-ε/2).
- No numbered result exceeds its Lean statement. Remarks 1-4 and Conjecture 1 are correctly labelled as not formally verified.

**Strongest Case for Rejection (referee's own).**
1. The "gap closed" is advertised against the author's own unrefereed companion preprint (2h + ε log₂ d), and Table I listed only that bound as prior art.
2. The perfect-square condition is an arithmetic coincidence of a separable certificate. The method provably cannot be exact off the squares (the balance argument), so the technique's reach is narrow, and the first open case, d = 3, is untouched except for a non-numbered bound.
3. Historically, each exact continuity modulus (Zhang 2007; Audenaert 2007; Alhejji-Smith 2020) appeared as a short correspondence or conference paper. By that yardstick each of the three results here is Note-sized, and the bundle could be read as stapling.
4. Pinsker-type MI-vs-variation results (Zhang 2007 itself is titled "Estimating mutual information via Kolmogorov distance"; Prelov 2007) were not discussed, and a reader could confuse the two questions.

*Why these are not fatal:*
- (1) is fixed by the added comparison with the strongest published bound 2h + 2ε log₂(d-1) (Zhang + Alhejji-Smith). Against it the improvement is 2ε log₂(k+1), for example 2ε log₂ 3 at d = 4, which is larger and independent of the companion.
- (2) is a real limitation, honestly stated (Section VII, Discussion). An infinite exact family on the full range is still a first for d ≥ 3.
- (3) is a judgement call. The results share one question and one reduction (Theorem 1 is used by both Theorems 2 and 4), and the combined contribution is three exact moduli plus a method. That clears the "multiple cohesive advances" bar, though narrowly.
- (4) is fixed by a sentence in Section I citing Zhang 2007 and Prelov 2007. Prelov's metadata comes from Crossref and its abstract from OpenAlex.

**Referee edits applied to `main.tex` / `references.bib`** (all mechanical or wording; no mathematics changed):
1. Moved the binary MI upper-bound case analysis (Theorem 2, Step 3) to a new Appendix A. Step 3 in the main text is now a roadmap paragraph. The case text is verbatim; only a one-line context sentence was added.
2. Moved the proof of Lemma 2 to a new Appendix B, with a roadmap paragraph after the lemma. The former Appendices A and B become C and D, and all labels are unchanged.
3. Section I, "Strongest prior result": added the strongest published classical bound 2h + 2ε log₂(d-1) and the improvement 2ε log₂(k+1) at d = k².
4. Section I: added a parenthetical distinguishing Pinsker-type bounds on I of a single law [Zhang07, Prelov07]. Added the `Prelov07` bib entry (Probl. Inf. Transm. 43(1):12-22, Mar. 2007, DOI 10.1134/S0032946007010024; Crossref-verified).
5. The abstract, `\thanks` and Acknowledgment said "All numbered results are machine-checked". Remarks and Conjecture 1 are numbered too, so this was an overclaim. All three now say "theorems, propositions, lemmas and corollaries".
6. Replaced the unsupported claim that the indicator statistic "loses too much elsewhere for the certificate to close" with the actual reason the letter is kept: the per-letter certificate needs the individual diagonal masses t_i.

**Build:** `python3 scripts/check_papers.py --compile binary-mi-exact-moduli` reports 0 errors, 0 warnings and 0 overfull hboxes. The abstract is 230 words. Date stamped via `stamp_paper_dates.py --compile`/`--check`.

**Required fixes:** none blocking. Optional items are listed in `next_steps`.

### Round 3 (2026-12-07, drafting agent claude-opus-5-5: Full-Paper upgrade)
- **Scope change.** Retitled "Exact Continuity Moduli of Classical Mutual Information: Binary and Perfect-Square Alphabets". Added the perfect-square theorem and its supporting results: new Sections VI-VII and Appendix A. Moved the binary small-ε expansions to Appendix B. Rewrote Section I with explicit answers to the four positioning questions and an expanded Table I.
- **Definition alignment.** The moduli are now defined with `min(|X|,|Y|) = d`, which is literally the Lean `miModulus`/`cmiModulus`. The previous `|X| = d` form is noted as equivalent.
- **Lean-gate decisions.**
  - The saturation of `M_{k²}` beyond `1-1/k` is **not** part of Theorem 4. It is Remark 1, because only the general-d threshold theorem is formalized, not its specialization.
  - The non-square uniform bound (including `M_3 ≤ 2h - ε/(2 ln 2)` on `[0, 0.4378]`) is Remark 2. Its ingredients are Lean theorems, but the composition and the max over δ are not formalized.
  - The q-ary second-order result is Remark 3. Only its scalar inequality is formalized, and the remark records the referee caveat that it improves on `2h + ε log₂ d` only for small ε.
  - The failure of the binary-CMI certificate at d = 3 is Remark 4.
  - `M_3 = 2h - ε` is Conjecture 1.
- **Checks performed.**
  - Hand re-derivation of every case of Lemma 4 against the Lean proof structure of `psi_le`.
  - The constant identity was checked numerically for k = 2, 3, 5 (residual ≤ 2e-16).
  - The block letter and the outside letter both attain ψ = A at the stationary point.
  - The block family value and TV were checked numerically for k = 2, 3, 4 at ε ∈ {0.05, 0.3, 1-1/k}.
  - The d = 3 threshold `1/(1+e^{1/4}) = 0.43782` was checked.
- **Bibliography.** Added Sason (2013), Berta et al. (arXiv:2607.24687v2) and Cover-Thomas (2006). Removed the BLT equation number, which was verified only in arXiv v2. Every entry is cited.
- **Build.** Results of the Round 3 compile and lint run:
  - `python3 scripts/stamp_paper_dates.py --compile` and `--check`: OK.
  - `python3 scripts/check_papers.py --compile binary-mi-exact-moduli`: 0 errors, 0 undefined references or citations, 0 overfull hboxes for this paper.
- **Disposition.** `major-update`, proposed as a Full Paper. Not self-accepted, because Pass 2 is required.


### Round 1 (2026-12-06, Author Draft)
- Drafted standalone IEEEtran Note preprint aligned with `InfoTheory.PaperProofs.BinaryMiExactModuli` (14 modules, 25 guarded declarations, standard axioms only, kernel-replayed with `leanchecker`).
- Compiled with `tectonic` and verified 0 lint errors/warnings via `check_papers.py --strict-bib --compile`.

### Round 2 (2026-12-06, Fresh-Context Adversarial Referee & Revision)
- **Independent fresh-context referee audit** identified five blocking issues and polish items:
  1. **B1 (Theorem 2 Step 4):** Replaced the two separately inaccurate $O(\varepsilon^{3/2})$ expansions with the exact combined $w(u) = (1-u)\ln(1-u)$ identity matching `RootExpansion.lean`, deriving $-\varepsilon^{3/2}/\ln 2 + O(\varepsilon^2)$ directly without canceling errors.
  2. **B2 (Lemma 2 Step 3):** Fixed the $+2t\ln 2$ sign error by replacing the derivation with Lean's exact superadditivity identity $G_{\mathrm{nat}}(1,z) - J_{\mathrm{nat}}(\begin{psmallmatrix} 1 & t \\ t & z \end{psmallmatrix}) = 2(G_{\mathrm{nat}}(1,t) + G_{\mathrm{nat}}(z,t)) - G_{\mathrm{nat}}(1+z,2t) - 2t\ln 2 \le G_{\mathrm{nat}}(1+z,2t) - 2t\ln 2$.
  3. **B3 (Section I Eq. (3)):** Restricted $M_2^{\mathrm{c}}(\varepsilon) \le \min(1, 2h(\varepsilon))$ explicitly to $\varepsilon \in [0, 1/2]$ (avoiding the false $\varepsilon > 0.890$ regime).
  4. **B4 (§1.6 Theorem 1(2) parity):** Matched Theorem 1(2) literally 1-to-1 with `cmi_modulus_attained` (including explicit $I(X;Y\mid Z)_P - I(X;Y\mid Z)_Q = M_d^{\mathrm{c}}(\varepsilon)$), noting in the proof that Lemma 1 (`cmi_output_compression`) additionally diagonalizes every slice.
  5. **B5 (`REVIEW.md` schema & ledgers):** Upgraded frontmatter and body to full template conformance.
  6. **Polish:** Fixed $x=0$ strict inequality in Theorem 2 Step 1, $u=v=0$ inequality in Lemma 2, added self-contained first-derivative proof of off-diagonal symmetrization and marginal-preserving shift in Theorem 2 Step 3, added Section I quantitative comparison Table I, trimmed abstract to $\le 250$ raw words, matched Conjecture 1 domain `(0, \sqrt{2}-1]`, and clarified $\min(|\cX|, |\cY|) = d$ equivalence.
- **Disposition:** All blocking issues resolved; promoted to `t-it-ready` (`Verified Note Preprint`, `verified: 2026-12-06`).
