---
paper: binary-mi-exact-moduli
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: entropy-inequalities
review_rounds: 3
last_reviewed: 2026-12-07
verdict_summary: "Full-Paper candidate (Round 3 drafting): the verified binary MI/CMI Note is extended by the exact MI modulus 2h(eps)+2eps log2(k-1) for every perfect-square alphabet size d=k^2 on [0,1-1/k], proved by data processing to X*1{X=Y} plus a separable per-letter Lagrangian certificate; every numbered result maps to a kernel-checked Lean theorem, while the non-square bounds and the second-order result are labelled Remarks; awaiting a fresh-context adversarial referee pass."
next_steps: "(1) Fresh-context adversarial referee pass (Pass 2) on the new Section VI-VII, Appendix A and the Full-Paper vs Note decision; (2) coordinator re-run of lake build and leanchecker on BinaryMiExactModuli, SquareMiExact and MutualInformationSharpContinuity; (3) optional: formalize the non-square composition (Remark 2) and the saturation specialization (Remark 1) so they can be promoted to numbered results; (4) optional: read the published IEEE versions of Berta-Lami-Tomamichel 2025 and Alhejji-Smith 2020 (arXiv versions were read)."
tags: [mutual-information, conditional-mutual-information, continuity-bounds, total-variation, data-processing, lagrangian-certificate, lean4-verified]
---

# Peer Review & Editorial Ledger: `binary-mi-exact-moduli`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`). The previous version was a Verified Note Preprint (verified 2026-12-06). This Round 3 rewrite is a Full-Paper candidate and is **not** self-accepted. A fresh-context referee pass is required.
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
| Remark 1 (Saturation for eps >= 1-1/k) | General-d `MutualInformationSharpContinuity.miModulus_eq_of_ge` (threshold `epsMI d`) and `miModulus_le`. The identity `epsMI (k²) = 1 - 1/k` is not formalized | `NONE` (Remark; labelled) |
| Remark 2 (Uniform non-square bound; d=3: 2h - eps/(2 ln 2)) | Ingredients `vector_bound_card`, `mi_lower`, `mi_modulus_attained`; the composition and the max over delta are not formalized | `NONE` (Remark; labelled) |
| Remark 3 (Linear coefficient log2 C_d with O(sqrt eps) remainder) | Only the scalar core `InfoTheory.PaperProofs.QaryMiSecondOrder.pi_bound`, `pi_bound_sqrt`; the entropy steps are not formalized | `NONE` (Remark; labelled) |
| Conjecture 1 (M_3 = 2h - eps on [0,1/3]) | numerical evidence only (`attempts/conditional-entropy-sharp-continuity/code/`) | `NONE` (conjecture) |
| Remark 4 (Binary CMI certificate fails at d = 3) | exact one-line identity plus numerics; not formalized | `NONE` (Remark; labelled) |

Kernel checks: the coordinator re-ran `lake build` and `lake env leanchecker` on `InfoTheory.PaperProofs.SquareMiExact` (exit 0, 2026-12-07; reported in the task brief). `BinaryMiExactModuli` and `MutualInformationSharpContinuity` were kernel-replayed at their own validations (2026-12-06 and 2026-12-05). The drafting agent did not re-run Lean in Round 3 (Lean files untouched). The `run_cmd` axiom guard in `SquareMiExact.lean` lists every declaration used above.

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
| Cover, Thomas (2006) | Textbook (standard) | — | Data-processing inequality for relative entropy (used in Lemma 3) |

**Novelty searches (Round 3, 2026-12-07).**
- Web searches: "sharp uniform continuity bound classical mutual information total variation distance exact modulus" (extended) and "mutual information continuity bound 2h(ε) total variation optimal alphabet 2025 2026 arXiv" (extended).
- Full-text checks of arXiv:2607.24687v2 and arXiv:2408.15226v2 for "mutual".
- No source gives an exact MI modulus for any d >= 3, or an MI upper bound with linear coefficient below log₂ d at moderate ε.
- The 2026-12-07 referee attempt's additional searches also found nothing: arXiv:2611.28749 (abstract), and the Y. Zhang Zenodo note, which per earlier attempts gives only a d = 3 lower bound and is not cited because it was not inspected.
- The diagonal-statistic reduction and the separable certificate appear to be new.

## Round-by-Round Review Log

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
