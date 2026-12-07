---
paper: zero-error-feedback-variable-length
editorial_status: t-it-ready
accepted: 2026-12-06
paper_type: note
authors: ["Leonard MacEachern", "Gökhan Mergen"]
human_contributors: ["Leonard MacEachern | maceacla | mathematical proof and Lean 4 formalization"]
target_venue: "Note Preprint"
category: zero-error
review_rounds: 2
last_reviewed: 2026-12-06
verdict_summary: "Accepted as a Note Preprint (scores 5/3/3/4): proves deterministic zero-error variable-length feedback coding with explicit constant overhead E[tau] <= (log_2 M + B)/C + 4/p for every finite DMC with unequal conditional output supports (C_1 = infinity), via a unified Foster-Lyapunov potential and Tychonoff compactness; all numbered results are kernel-verified in Lean 4 and passed Pass-2 adversarial referee audit."
next_steps: "None (accepted Note Preprint)."
tags: [variable-length-feedback, zero-error-coding, discrete-memoryless-channels, foster-lyapunov-potential, tychonoff-compactness]
---

# Peer Review & Editorial Ledger: `zero-error-feedback-variable-length`

## Editorial Verdict

- **Status:** `Accepted Note Preprint` (`t-it-ready`, `paper_type: note`)
- **Preprint category:** `Note Preprint` — concise, self-contained deterministic non-asymptotic $O(1)$-overhead achievability theorem for all finite DMCs with $C_1 = \infty$ (without common randomness or a forward termination symbol), proved via an elementary unified Foster–Lyapunov potential and Tychonoff compactness without KKT, Wald's identity, or Ville's inequality.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, post-Pass-2 revision):**
  - **Correctness & Rigor:** `5/5` (all numbered results Lean-verified via `verify_proof.py --verify`; all Pass-2 scope/rounding/map fixes applied)
  - **Originality & Technical Novelty:** `3/5` (clears Note bar `>= 3/5`)
  - **Significance & Scope:** `3/5` (clears Note bar `>= 3/5`)
  - **Clarity, Conciseness & Exposition:** `4/5`
- **Standalone compliance:** Zero repository/catalog leakage verified (`check_papers.py --strict-bib --compile`).
- **Attribution note:** Leonard MacEachern is registered in `contributors/humans.yml` (`maceacla`, Carleton University, ORCID `0009-0006-4396-520X`) and listed as first co-author at the project lead's direction (with non-self-referential contribution disclosure in `\thanks` and `\section*{Acknowledgment}`).

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Pass-2 adversarial objection:** (i) Combining sequential likelihood-ratio thresholding with two-slot zero-error confirmation synthesizes classical ideas, so the qualitative $O(1)$ overhead for $C_1 = \infty$ may be viewed as folklore; (ii) Polyanskiy–Poor–Verdú (2011, eq. (133)) noted that Burnashev's $\sqrt{\ell\log\ell}$ penalty was loose without naming $O(1)$ overhead as a formal open conjecture; (iii) the constant $B/C + 4/p$ is loose on benchmark channels (e.g., $5/(1-\varepsilon)$ vs. exact $1/(1-\varepsilon)$ on $\mathrm{BEC}(\varepsilon)$).
- **Why overcome as a Note Preprint:** No prior published proof of an explicit, non-asymptotic, **deterministic** $O(1)$-overhead bound without common randomness or a forward termination symbol appears in PPV (2011) or subsequent literature; the unified Foster–Lyapunov potential $\Phi_m(s)$ + Tychonoff compactness proof is unusually short, elementary, and reusable, and completes the exact deterministic zero-error VLF characterization together with PPV Theorem 9.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Verified independently by the coordinator on 2026-12-06 via `python3 scripts/verify_proof.py --verify zero-error-feedback-variable-length`:
`VERIFIED zero-error-feedback-variable-length: OK proof of InfoTheory.Problems.ZeroErrorFeedbackVariableLength.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)`.

All declarations live under namespace `InfoTheory.Solutions.ZeroErrorFeedbackVariableLength` across `Solutions/ZeroErrorFeedbackVariableLength.lean` and its 7 support modules in `Solutions/ZeroErrorFeedbackVariableLengthSupport/`.

| Stated result in `main.tex` | Backing Lean declaration | Verdict |
|---|---|---|
| Theorem 1 (`thm:main`) | `proof`, `Scheme.scheme_achieves` (`private`), `exists_capacity_achieving`, `exists_logIncrement_bound` | `MATCH` |
| Lemma 1 (`lem:invariant`) | `Scheme.valid_initial`, `Scheme.valid_step`, `Scheme.reserve_le_base`, `Scheme.two_le_reserve`, `Scheme.potential_nonneg`, `Scheme.initial_potential_le` | `MATCH` |
| Proposition 1 (`prop:drift`) | `Scheme.data_potential_step`, `Scheme.confirm_potential_step`, `Scheme.nextMean_potential` (`private`), `ColumnMachine.meanCost_le_potential`, `Scheme.meanCost_bound` (`private`) | `MATCH` |
| Lemma 2 (`lem:tychonoff`) | `ColumnMachine.exists_fixed_of_meanCost`, `Machine.achieves` | `MATCH` |
| Remark 1 (`rem:prior-art`) | PPV (2011) Thms. 2 & 9 (necessity also verified separately in `InfoTheory.Known.Certificates.ZeroErrorFeedbackVariableLength.distinguishing_transition_of_zeroErrorVLF`) | `CITED` |
| Remark 2 (`rem:tighter`) | Support-restricted $B_{\mathrm{supp}}$, $-\frac{2}{pM}$, $p^*$ tightenings and Z-channel numerical illustration; explicitly labelled not formally verified in Lean 4 | `NONE` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Polyanskiy–Poor–Verdú (2011) | Published metadata + author manuscript `vbf_journal.pdf` (checked in 2026-12-01 audit) | `https://doi.org/10.1109/TIT.2011.2158476` | Def. 1, Thms. 2, 3, 8–11, eq. (133) |
| Burnashev (1976) | Cited via PPV (2011) eq. (133) + published bibliographic metadata | *Probl. Inf. Transm.* 12(4), pp. 250–265 | Zero-error VLF achievability eq. (133) |
| Yamamoto–Itoh (1979) | Published metadata | `https://doi.org/10.1109/TIT.1979.1056119` | Two-phase confirmation context |
| Devassy et al. (2016) | Published metadata + arXiv:1607.06837 | `https://doi.org/10.1109/ITW.2016.7606801` | BEC exact zero-error length |
| Kovačević–Wang–Tan (2019) | Published metadata (*IEEE Trans. Commun.*) + arXiv:1712.07756 | `https://doi.org/10.1109/TCOMM.2019.2894158` | First-order zero-error VLF capacity |
| Guo–Kostina (2023) | Published metadata (*IEEE Trans. Inf. Theory*) | `https://doi.org/10.1109/TIT.2022.3225167` | Zero-error streaming with common randomness |
| Yavas–Tan (2025) | Published metadata (*IEEE Trans. Inf. Theory*) | Vol. 71, no. 5, pp. 3271–3286 | Fixed positive-error VLF |

## Round-by-Round Review Log

### Round 1 (2026-12-06, `gemini-neon`)
- Independently ran `python3 scripts/verify_proof.py --verify zero-error-feedback-variable-length` (PASSED: standard axioms only, `leanchecker + CheckSolution`).
- Unfolded all 7 support modules + top-level assembly and drafted the standalone IEEEtran Note presenting the exact unified Foster–Lyapunov potential and Tychonoff compactness proof.

### Round 2 (2026-12-06, fresh-context adversarial referee)
- Audited `main.tex`, `references.bib`, `README.md`, `REVIEW.md`, `contributors/humans.yml`, and all 8 Lean modules line by line, plus independently verified the Z-channel calculation in Remark 2.
- **Blocking issues identified and resolved:**
  1. Resolved the self-referential Acknowledgment wording while retaining clean co-author attribution (`Leonard MacEachern and Gökhan Mergen`, `Ottawa, Canada`).
  2. Replaced `"the Lean~4 wrapper"` in Remark 2 with standalone phrasing, explicitly labelled all tightenings and Z-channel numerics as `"not formally verified in Lean~4"`, and updated the outward-rounded upper bound to `8.192 < 8.20`.
  3. Separated the necessity formalization (`Known.Certificates...`) from MacEachern's Zenodo DOI `10.5281/zenodo.24618303` in Remark 3.
  4. Corrected all Lean namespace prefixes in `REVIEW.md` (`Scheme.scheme_achieves`, `Scheme.data_potential_step`, `Scheme.confirm_potential_step`, `ColumnMachine.meanCost_le_potential`, `ColumnMachine.exists_fixed_of_meanCost`, `Machine.achieves`, `Scheme.two_le_reserve`) and relabelled Remark 2 as `NONE`.
- **Polish items also applied:** Explicitly defined first-stopping transcript in Definition 1, noted zero-denominator convention in Eq. (5), added terminal-state and invariant-preservation clauses to Proposition 1's induction, distinguished finite prefix $(c_0,\dots,c_{n-1})\in V^n$ from $c\in V^{\mathbb{N}}$ with the column-pointer independence clause in Lemma 2(1), and cited PPV Thm. 2 ($\mathbb{E}[\tau]\ge (\log_2 M)/C$) + BEC $5/(1-\varepsilon)$ vs. $1/(1-\varepsilon)$ comparison in Remark 1.
- **Final disposition:** Promoted to `editorial_status: t-it-ready`, `paper_type: note` (4-axis scores: `5/3/3/4`).
