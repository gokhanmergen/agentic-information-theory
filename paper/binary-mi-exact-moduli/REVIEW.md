---
paper: binary-mi-exact-moduli
editorial_status: t-it-ready
verified: 2026-12-06
paper_type: note
human_contributors: []
target_venue: "Note Preprint"
category: entropy-inequalities
review_rounds: 2
last_reviewed: 2026-12-06
verdict_summary: "Verified Note Preprint: general-d output compression and finite-alphabet attainment plus exact binary classical MI and CMI total-variation continuity moduli are kernel-verified in Lean 4 and passed Pass-2 adversarial review after repairing all blocking proof and alignment items."
next_steps: "Verified Note Preprint; archived and published on the companion site."
tags: [mutual-information, conditional-mutual-information, continuity-bounds, total-variation, lean4-verified]
---

# Peer Review & Editorial Ledger: `binary-mi-exact-moduli`

## Editorial Verdict

- **Status:** `Verified Note Preprint`
- **Preprint category:** `Note Preprint` — sharp, self-contained resolution of the exact binary ($d = 2$) classical MI and CMI continuity moduli (resolving Conjecture 1 of `Mergen26MI`) together with a general-$d$ finite-alphabet attainment theorem.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, post-Pass-2 revision):**
  - **Correctness & Rigor:** `5/5` (all blocking Pass-2 proof errors repaired; 1-to-1 match with kernel-verified Lean 4 suite `InfoTheory.PaperProofs.BinaryMiExactModuli`)
  - **Originality & Technical Novelty:** `4/5` (common-part proportional output compression via scalar chord convexity + explicit rational stationary-branch parametrization $z(t)$ bypassing raywise concavity failure)
  - **Significance & Scope:** `3/5` (first exact unrestricted TV continuity moduli for classical binary MI and CMI, plus exact finite-alphabet attainment for every $d \ge 1$)
  - **Clarity, Conciseness & Exposition:** `4/5` (concise abstract $\le 250$ words, quantitative Section I comparison Table I, clean self-contained proofs, zero repo leakage)
- **Standalone compliance:** Zero codebase/catalog/Lean-identifier leakage verified; required personal-capacity disclaimer present in Acknowledgment; 0 uncited `.bib` entries.
- **Build check:** `python3 scripts/check_papers.py --strict-bib --compile binary-mi-exact-moduli` — `0 errors, 0 warnings, 0 overfull hboxes`.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could argue that (1) the companion preprint `Mergen26MI` already identified the attaining families, saturation thresholds $\sqrt{2}-1$ and $1/3$, and leading envelopes $h(\varepsilon)+\varepsilon$ and $2h(\varepsilon)$, so the present work closes only the remaining $O(\varepsilon^{3/2})$ and $O(\varepsilon)$ converse gaps; and (2) the exact formulas are restricted to classical binary alphabets ($d = 2$), leaving $d \ge 3$ and quantum extensions open.

**Why this objection is overcome for a Note Preprint:** Proving exact unrestricted continuity converses is qualitatively harder than finding attaining families (cf. Audenaert 2007 and Alhejji–Smith 2020); Lemma 1 + Theorem 1 establish a genuinely general-$d$ alphabet-reduction and attainment principle valid for all $d \ge 1$; and Lemma 2 overcomes both unequal conditional block masses and raywise non-concavity through an explicit rational stationary-branch envelope. This cleanly satisfies the bar for a **Verified Note Preprint**.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Units | Backing Lean 4 declaration (`InfoTheory.PaperProofs.BinaryMiExactModuli.*`) | Verdict |
|---|---|---|---|
| Lemma 1 (Output Compression) | bits | `output_compression_block`, `output_compression_block_fin`, `mi_output_compression_fin`, `cmi_output_compression` | `MATCH` |
| Theorem 1(1) (MI Attainment, $d \ge 1$) | bits | `mi_modulus_attained` | `MATCH` |
| Theorem 1(2) (CMI Attainment, $d \ge 1$) | bits | `three_weight_pivot`, `cmi_modulus_attained` | `MATCH` |
| Theorem 2 (Exact Binary MI Modulus & Expansion) | bits | `binary_mi_cubic_root`, `binary_mi_saturation`, `binary_mi_exact_modulus`, `binary_mi_exact_expansion` | `MATCH` |
| Lemma 2 (Homogeneous Block Tangent) | nats | `binary_cmi_block_tangent`, `cmi_rational_envelope`, `cmi_symmetric_cost_min`, `cmi_symmetric_cost_tangent_of_endpoint` | `MATCH` |
| Theorem 3 (Exact Binary CMI Modulus & Expansions) | bits | `binary_cmi_saturation`, `binary_cmi_exact_modulus`, `binary_cmi_exact_modulus_of_le_third`, `binary_cmi_exact_expansion`, `binary_cmi_exact_entropy_expansion` | `MATCH` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL / bibliographic record | Equations / theorems checked |
|---|---|---|---|
| Mergen (Dec. 2026) | Companion preprint `paper/mutual-information-sharp-continuity/main.tex` | Companion page | Conjecture 1 (`conj:binary-exact`), saturation thresholds $\sqrt{2}-1$ & $1/3$, attaining families, Table I envelopes |
| Alhejji & Smith (2020) | *Proc. IEEE ISIT*, pp. 2270–2274, Jun. 2020 (`arXiv:1909.00787`) | DOI `10.1109/ISIT44484.2020.9174350` | Sharp classical conditional-entropy continuity bound $h(\varepsilon) + \varepsilon\log_2(d-1)$ |
| Audenaert (2007) & Zhang (2007) & Ho–Yeung (2010) | Published journal articles (*J. Phys. A*, *IEEE T-IT*) | DOIs `10.1088/1751-8113/40/28/S18`, `10.1109/TIT.2007.903122`, `10.1109/TIT.2010.2080452` | Sharp unconditional entropy continuity modulus |
| Alicki–Fannes (2004), Winter (2016), Shirokov (2017, 2023), Wilde (2020), Bluhm et al. (2023) | Published journal articles | DOIs in `references.bib` | Conditional entropy and CMI continuity methods |
| Berta–Lami–Tomamichel (2025) & Audenaert et al. (2025) | *IEEE Trans. Inf. Theory* 71(3) & 71(9), 2025 | DOIs `10.1109/TIT.2025.3527858`, `10.1109/TIT.2025.3586478` | Integral-representation and fundamental-inequality continuity methods |

## Round-by-Round Review Log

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
