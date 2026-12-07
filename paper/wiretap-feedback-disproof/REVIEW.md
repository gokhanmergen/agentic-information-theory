---
paper: wiretap-feedback-disproof
editorial_status: t-it-ready
verified: 2026-12-06
paper_type: note
human_contributors: []
target_venue: "Note Preprint"
category: security-privacy
review_rounds: 2
last_reviewed: 2026-12-06
verdict_summary: "Verified Note Preprint (scores 5/4/3/4) after Pass-2 fresh-context adversarial referee audit and independent coordinator Lean 4 kernel verification (`verify_proof.py --verify wiretap-with-feedback-capacity` OK disproof: lake build + leanchecker + CheckSolution across all 7 modules, standard axioms only). Disproves universal tightness of the Ahlswede-Cai (2006) single-letter feedback wiretap upper bound on the independent 16-ary equal-erasure channel (C_s^{fb} <= 191/96 < 2 <= AC) via a Shearer-Marton output-asymmetry converse; all Pass-2 blocking and polish items resolved."
next_steps: "None (Verified Note Preprint). Optional future work: formalize the general (q, eps_B, eps_E) family bound and binary-input BEC separation from Remark 1 in Lean 4."
tags: [wiretap-channel, feedback-secrecy-capacity, ahlswede-cai, shearer-lemma, marton-coupling]
---

# Peer Review & Editorial Ledger: `wiretap-feedback-disproof`

## Editorial Verdict

- **Status:** **Verified Note Preprint** (`t-it-ready`, `paper_type: note`, verified `2026-12-06`)
- **Preprint category:** `Note Preprint` — delivers a sharp, self-contained counterexample settling the 20-year-old universal tightness question for the Ahlswede–Cai (2006) upper bound via a reusable Shearer–Marton output-asymmetry converse, with formalization focused on the single channel $W_{16}$ (fitting the scope of an *IEEE T-IT* Correspondence / Note rather than a Full Paper).
- **4-Axis *IEEE T-IT* Referee Scores (Post-Pass-2 Revision):**
  - **Correctness & Rigor:** `5 / 5` — Every numbered lemma and theorem matches kernel-checked Lean 4 declarations 1-to-1; coordinator independently ran `python3 scripts/verify_proof.py --verify wiretap-with-feedback-capacity` (`OK disproof`, `lake build` + `leanchecker` + `CheckSolution` across `WiretapWithFeedbackCapacity` and all 6 transitive support modules, standard axioms `[propext, Quot.sound, Classical.choice]` only); all Pass-2 blocking items (Lemma 4(3) square typo, Remark 1 outward-rounding strict inequalities, and §II-C inductive pushforward wording) resolved.
  - **Originality & Technical Novelty:** `4 / 5` — First disproof of universal tightness of the Ahlswede–Cai upper bound under passive output feedback, introducing a clean Shearer–Marton output-asymmetry converse valid for arbitrary randomized causal feedback encoders.
  - **Significance & Scope:** `3 / 5` — Settles a classic 2006 open problem and proves physical (not merely stochastic) degradation is necessary for tightness, while leaving the general $(q, \varepsilon_B, \varepsilon_E)$ family unformalized and exact $\Csfb(W_{16})$ open — matching Note / Correspondence scope.
  - **Clarity, Conciseness & Exposition:** `4 / 5` — Crisp, self-contained 10-page presentation with clean $L$ vs. $M$ notation, sharpness calibration ($1 \le \Csfb(W_{16}) \le 191/96 < 2 = \AC(W_{16})$), accurate primary-source attributions, and zero overfull hboxes.
- **Standalone compliance:** Zero repository/catalog leakage, 208-word single-paragraph abstract, complete IEEE-formatted bibliography (13/13 cited, 0 uncited), plain date stamp, verbatim Alphabet Inc. employer disclaimer in `\section*{Acknowledgment}`.
- **Build check:** `python3 scripts/check_papers.py --strict-bib --compile wiretap-feedback-disproof` — `0 errors, 0 warnings, 0 overfull hboxes`.

## Strongest Case for Rejection (Pass-2 Adversarial Check)

- **Objection:** All formally proved theorems are specialized to a single 16-ary equal-erasure channel $W_{16}$ with a modest $1/96 \approx 0.52\%$ gap below $\AC(W_{16}) = 2$; the converse relies on erasure masks being determined by outputs (leaving independent BSCs open) and does not characterize exact $\Csfb(W_{16})$.
- **Editorial resolution:** This objection rightly bars `Full-Paper Preprint` status without formalizing the general $(q, \varepsilon_B, \varepsilon_E)$ family and achievable-rate companions, but is overcome at the **Note Preprint** bar: $W_{16}$ is a natural symmetric (even stochastically degraded) channel settling a 20-year-old open question of Ahlswede and Cai (2006), and the Shearer–Marton coupling converse for randomized causal feedback codes is genuinely original and reusable.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration (`InfoTheory.Solutions.WiretapWithFeedbackCapacity*`) | Verdict |
|---|---|---|
| Operational model & independent-mask realization (Def. 1, §II-C) | `Problems.WiretapWithFeedbackCapacity.{IsWiretapFeedbackAchievable, wiretapFeedbackCapacity, ahlswedeCaiBound}`, `FeedbackLaw.{source_joint, frozen_message_marginal}`, `Erasure.equalErasure_trans` | `MATCH` |
| Lemma 1(1)–(4) (Causal erasure chain rules) | `Erasure.{Hc_erase, Hc_erase_pair}`, `FeedbackLaw.{source_bobMask, source_eveMask, source_word_eveMask}`, `EntropyGap.H_masked`, `BlockConverse.block_converse` sub-identities | `MATCH` |
| Lemma 1(5) ($\AC(W_{16}) \ge 2$) | `WiretapWithFeedbackCapacity.ac_value` (`private`) | `MATCH` |
| Lemma 2 (Shearer lower bound for independent fair erasures) | `EntropyGap.independent_mask_shearer` | `MATCH` |
| Lemma 3 (Marton sequential fair-product coupling) | `MaskCoupling.marton_linear` (`private`), `MaskCoupling.marton_fair` | `MATCH` |
| Theorem 1 (Output-entropy asymmetry $H(Y^n) - H(Z^n) \le \frac{63}{64}n$) | `EntropyGap.erasure_gap`, `EntropyGap.coupled_output_difference` (`private`) | `MATCH` |
| Theorem 2 (Finite-blocklength converse $\frac{3}{2}I(M;Y^n) - I(M;Z^n) \le \frac{191}{64}n$) | `BlockConverse.block_converse` | `MATCH` |
| Theorem 3 ($\Csfb(W_{16}) \le \frac{191}{96} < 2 \le \AC(W_{16})$ & disproof) | `WiretapWithFeedbackCapacity.{rate_le, capacity_le, ac_value, disproof}` | `MATCH` |
| Lemma 4 (Appendix A: $\frac{1}{2} < \ln 2 < 1$, $h_2(1/8) \le \frac{5}{8}$, variational binary Pinsker) | `EntropyGap.{log_two_lower, log_two_upper, eighth_entropy}`, `MaskCoupling.local_cost` (all `private`) | `MATCH` |
| Remark 1 (General $W_{q,\varepsilon_B,\varepsilon_E}$ extension) | Labelled non-Lean remark (60-digit verification script `attempts/wiretap-with-feedback-capacity/code/verify_wiretap_feedback.py`) | `REMARK` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL / source | Details checked |
|---|---|---|---|
| Ahlswede & Cai (2006) | Published chapter, *General Theory of Information Transfer and Combinatorics*, LNCS 4123, pp. 258–275 | Springer / Univ. of Bielefeld archive | Universal upper bound $\max_{P_X}\min\{I(X;Y), H(Y\mid Z)\}$ (Lemma 2, eq. (5.1)), physically degraded tightness, and reversely degraded tightness (Sec. 5, Cor. 2) |
| Ardestanizadeh, Franceschetti, Javidi & Kim (2009) | *IEEE Trans. Inf. Theory* 55(12), pp. 5353–5361, Dec. 2009 | UCSD / IEEE bibliographic record (DOI `10.1109/TIT.2009.2032799`) | Rate-limited active secure feedback capacity $\max_{P_X}\min\{I(X;Y), I(X;Y\mid Z)+R_f\}$, degraded/reversely degraded tightness |
| Lai, El Gamal & Poor (2008) | *IEEE Trans. Inf. Theory* 54(11), pp. 5059–5067, Nov. 2008 | arXiv:0704.2259 / IEEE record | Encryption over the channel / modulo-additive feedback secrecy |
| Bassi, Piantanida & Shamai (2019) | *IEEE Trans. Inf. Theory* 65(4), pp. 2213–2233, Apr. 2019 | arXiv:1507.07091 / IEEE record | Generalized feedback achievable secrecy and key-generation bounds |
| Chung, Graham, Frankl & Shearer (1986) | *J. Combin. Theory Ser. A* 43(1), pp. 23–37, Sep. 1986 | UCSD / Graham archive | Shearer's entropy inequality |
| Marton (1986, 1996) | *IEEE Trans. Inf. Theory* 32(3), pp. 445–446, May 1986; *Ann. Probab.* 24(2), pp. 857–866, Apr. 1996 | Project Euclid (DOI `10.1214/aop/1039639365`) | Blowing-up / $\bar{d}$-transportation-cost inequality (verified exact 1986 title; excluded erroneous Markov-chain title) |
| Wyner (1975); Csiszár & Körner (1978); Maurer (1993); Shannon (1956) | Published journal articles | Bibliographic records | Foundational wiretap, secret-key, and feedback channel theorems |

## Round-by-Round Review Log

### Round 1 (2026-12-06, `gemini-neon`)
- Drafted standalone `IEEEtran` manuscript (`main.tex`, `references.bib`, `README.md`, `REVIEW.md`) matching all 7 Lean 4 modules in `InfoTheory.Solutions.WiretapWithFeedbackCapacity*` 1-to-1.
- Excluded two unverified/erroneous citations found in earlier repo notes ("Cohen and Kramer ISIT 2013" and a misattributed 1986 Marton title).
- Kept the unformalized general $(q, \varepsilon_B, \varepsilon_E)$ extension strictly inside a clearly labelled Remark per §1.6.

### Round 2 (2026-12-06, fresh-context adversarial referee `7584b1a3`)
- **Independent verification:** Audited every equation, boundary case, Lean declaration, and BibTeX entry; recommended `Note Preprint` (`paper_type: note`) upon fixing 3 blocking prose/rigor issues and 5 polish items.
- **Blocking issues identified & resolved:**
  1. `main.tex:465`: Fixed Lemma 4(3) algebraic slip — changed `(|p - 1/2| - t/2)^2 >= 0` divided by `t` to `(|p - 1/2| - t)^2 >= 0` divided by `2t`.
  2. `main.tex:410`: Replaced `< 0.821998 = \AC` and `< 0.821364 = \AC` in Remark 1 with strict outward-rounded inequalities `< 0.821998 < \AC` and `< 0.821364 < \AC`.
  3. `main.tex:168`: Replaced imprecise pushforward wording in §II-C with the exact inductive equivalence of $\{Y^n=y^n, Z^n=z^n\}$ and displayed the explicit product over $i = 1, \dots, n$.
  4. Completed independent coordinator Lean 4 kernel verification (`verify_proof.py --verify wiretap-with-feedback-capacity`: `OK disproof`, `lake build` + `leanchecker` + `CheckSolution` across `WiretapWithFeedbackCapacity` and all 6 transitive support modules, standard axioms `[propext, Quot.sound, Classical.choice]` only).
- **Polish items resolved:**
  1. Eliminated the `$M$`-vs-`$|\calM|$` notation clash across Def. 1, §II-C, and Theorem 3 by introducing $L := \max(1, \lfloor 2^{nR} \rfloor)$ and $\calM := \{1, \dots, L\}$.
  2. Credited both Ahlswede–Cai (2006, Sec. 5, Cor. 2) and Ardestanizadeh *et al.* (2009) for reversely degraded channels in §I and Table I.
  3. Added the sharpness calibration ($1 = H(Y\mid X,Z) \le \Csfb(W_{16}) \le 191/96 < 2 = \AC(W_{16})$) and the structural takeaway that $W_{16}$ is stochastically degraded (in both directions), less noisy, and more capable, showing *physical* degradation is genuinely necessary.
  4. Updated `paper_type: note`, `target_venue: "Note Preprint"`, and the Paper-to-Lean map table (`source_bobMask`, `source_eveMask`, `H_masked`, and `private` annotations).
- **Final decision:** Verified as **Verified Note Preprint** (`t-it-ready`, `paper_type: note`, `verified: 2026-12-06`).
