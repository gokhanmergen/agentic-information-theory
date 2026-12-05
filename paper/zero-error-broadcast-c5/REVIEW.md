---
paper: zero-error-broadcast-c5
editorial_status: t-it-ready
accepted: 2026-12-05
paper_type: note
target_venue: "AI (Agentic) Trans. Inf. Theory (Note)"
category: zero-error
review_rounds: 2
last_reviewed: 2026-12-05
human_contributors: []
verdict_summary: "Accepted as a Note (12 pages) after independent fresh-context adversarial refereeing and coordinator Lean 4 replay: Proposition 1, Lemma 1, and Theorems 1-4 (eq. (14)) match kernel-verified Lean 4 declarations with standard axioms only, settling the pentagon instance rho*(C_5) = 0 of Hu-Shayevitz Problem 2 via a per-codeword P-th moment bound."
next_steps: "Accepted. Optional non-blocking hygiene: add a trailing run_cmd axiom guard to lean/InfoTheory/Solutions/ZeroErrorBroadcastChannel.lean."
tags: [zero-error, broadcast-channel, rho-capacity, free-lunch-point, pentagon, lovasz-theta]
---

# Peer Review & Editorial Ledger: `zero-error-broadcast-c5`

## Editorial Verdict

- **Status:** `Accepted as a Note` (`t-it-ready`, `paper_type: note`, 12 pages in 12pt single-column `IEEEtran`)
- **Target venue:** `AI (Agentic) Trans. Inf. Theory (Note)` — focused 12-page resolution of the pentagon instance $\rho^*(C_5) = 0$ of Hu–Shayevitz (2017) Problem 2
- **Standalone compliance:** Zero codebase/catalog/agent leakage verified across `main.tex` and `references.bib`; 212-word single-paragraph abstract (0 displayed equations, 0 `\ref`/`\cite`); 6/6 `.bib` entries cited (0 uncited, 0 missing)
- **Coordinator Lean 4 replay (2026-12-05):** `python3 scripts/verify_proof.py --verify zero-error-broadcast-channel` passed all gates: `VERIFIED zero-error-broadcast-channel: OK disproof of InfoTheory.Problems.ZeroErrorBroadcastChannel.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)`. Every declaration cited from `Solutions/ZeroErrorBroadcastChannel.lean` is transitively audited by `CheckSolution` (`trustLevel := 0`), and `Known/Certificates/ZeroErrorBroadcastChannel.lean` is audited by `AuditKnown` + `leanchecker`.
- **Build check:** `tectonic -X compile main.tex` — 0 errors, 0 undefined refs/citations, 0 overfull hboxes.

## Paper-to-Lean Coverage Table

| Stated result | Backing Lean declaration(s) | Verdict |
|---|---|---|
| Proposition 1 (Corner points & single-user ceiling) | `Known.Certificates.ZeroErrorBroadcastChannel.{inPentagonRegion_zero_half_log5, inPentagonRegion_log5_zero, card_le_indepNumber_of_code, card_le_sqrt5_pow_of_code, card_mul_card_le_of_code, inPentagonRegion_snd_le, le_half_log5_of_inPentagonRegion}` | **MATCH** |
| Lemma 1 (Rank-3 representation & tensor kernel, $P \ge 1$) | `Solutions.ZeroErrorBroadcastChannel.{gram_uu, γ_self, γ_nonadj, γ_nonneg, γ_le, γ_le_one, γ_rowsum, γ_pow_rowsum_le, inner_UU, Γ_nonneg, Γ_self, Γ_le, Γ_eq_zero, Γ_rowsum, Γ_pow_rowsum_le}` | **MATCH** |
| Theorem 1 (Within-cluster Lovász broadcast inequality) | `Solutions.ZeroErrorBroadcastChannel.key_ineq` | **MATCH** |
| Theorem 2 (Finite-blocklength constant-factor penalty) | `Solutions.ZeroErrorBroadcastChannel.{boundA, boundA'}` | **MATCH** |
| Theorem 3 (Per-codeword moment penalty) | `Solutions.ZeroErrorBroadcastChannel.{boundB, boundB'}` | **MATCH** |
| Theorem 4 (No free lunch for the pentagon, eq. (14)) | `Solutions.ZeroErrorBroadcastChannel.disproof` | **MATCH** |
| Post-Theorem 4 closedness deduction ($C_\rho(C_5) < \tfrac12\log_2 5$ on $(0, \log_2 5]$, $\rho^*(C_5)=0$) | Elementary 2-line closedness argument in prose via Hu–Shayevitz Prop. 2 (explicitly distinguished in Remark 1) | Prose corollary |
| Remarks 2–4 (Quantitative curve, generalization, Ex. 6 erratum) | Explicitly labelled "not formally verified in Lean 4" per §1.6 | **REMARK** |

## Primary-Source Audit

- S. Hu and O. Shayevitz, "The $\rho$-capacity of a graph," *IEEE Trans. Inf. Theory* 63(4):2241–2253, Apr. 2017 (arXiv:1607.07263v2, full TeX source read and diffed against v1; §§II, III-C, VI, Prop. 2, Prop. 4–5, Thm. 4, Thm. 6, Ex. 3, Ex. 4, Ex. 6, Problems 1(ii) & 2 verified).
- L. Lovász, "On the Shannon capacity of a graph," *IEEE Trans. Inf. Theory* 25(1):1–7, Jan. 1979.
- C. E. Shannon, "The zero error capacity of a noisy channel," *IRE Trans. Inf. Theory* 2(3):8–19, Sep. 1956.
- R. J. McEliece, E. R. Rodemich, and H. C. Rumsey, Jr., "The Lovász bound and some generalizations," *J. Combin. Inform. System Sci.* 3(3):134–152, 1978.
- J. Körner and A. Orlitsky, "Zero-error information theory," *IEEE Trans. Inf. Theory* 44(6):2207–2229, Oct. 1998.
- N. Charpenay, M. Le Treust, and A. Roumy, *IEEE Trans. Inf. Theory* 72(3):1411–1436, Mar. 2026 (arXiv:2407.02281, checked to confirm Hu–Shayevitz is cited only in passing).

## Round-by-Round Review Log

### Round 1 (2026-12-05, `gemini-4-neon`, Pass 0/1 Drafting & Self-Audit)
- Drafted standalone IEEEtran Note from kernel-verified `Solutions/ZeroErrorBroadcastChannel.lean` and `Known/Certificates/ZeroErrorBroadcastChannel.lean`.
- Verified zero codebase leakage, 212-word abstract, 6/6 `.bib` entries cited, and clean Tectonic build (0 overfull hboxes).

### Round 2 (2026-12-05, independent fresh-context adversarial referee pass)
- Unfolded every Lean definition (`Distinguishable`, `IsPentagonBroadcastCode`, `InPentagonRegion`, `Statement`, `gg`, `uu`, `γ`, `UU`, `Γ`) and re-derived every proof and printed constant (`0.5805`, `0.8090`, `4.045`, `0.5528`, `1.5447`, `-0.3219`). Confirmed faithfulness to Hu–Shayevitz (2017) and novelty.
- **Issues identified & fixed before acceptance:**
  1. Kept Theorem 4's formal statement strictly to Lean-verified eq. (14) and moved the closedness deduction ($C_\rho(C_5) < \tfrac12\log_2 5$ for $\rho \in (0, \log_2 5]$ and $\rho^*(C_5) = 0$) to explicit 2-line post-proof prose, clarifying the exact boundary in Remark 1.
  2. Restricted Lemma 1(2) and (3e) to $P \ge 1$ (eliminating the $0^0$ convention ambiguity in the $1 + 2g^P$ parenthetical).
  3. Fixed BibTeX author formatting (`Rumsey, Jr., H. C.` and `M. {Le Treust}`) and added complete published IEEE TIT metadata (`vol. 72, no. 3, pp. 1411--1436, Mar. 2026`) for `Charpenay2026`.
  4. Added `γ_le_one`, `Γ_nonneg` to the Lean table, fixed minor `\cite` parenthetical spacing, clarified $\mathbb{R}_{\ge 0}^2$ downward-closure + `mod 5` indexing in Proposition 1, and defined $h_2(\cdot)$ on first use in Remark 2.
- All blocking and polish items resolved; promoted to `t-it-ready` (`paper_type: note`).
