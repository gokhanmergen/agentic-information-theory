---
paper: gaussian-relay-nonlinear-energy
editorial_status: t-it-ready
paper_type: full-paper
accepted: 2026-12-05
target_venue: "AI (Agentic) Trans. Inf. Theory (Full Paper)"
category: network-info-theory
review_rounds: 2
last_reviewed: 2026-12-05
human_contributors: []
verdict_summary: "Accepted as a Full Paper after coordinator kernel replay (verify_proof.py OK disproof + 22/22 built Lean modules passed leanchecker with standard axioms only) and Pass 2 fresh-context adversarial peer review confirming zero mathematical/Lean soundness defects and resolving all bibliographic and minor polish items; 0 errors/warnings/overfull hboxes."
next_steps: "Accepted; coordinator Lean 4 build, standard-axiom guard, and leanchecker replay verified (2026-12-05)."
tags: [network-information-theory, relay-channel, gaussian, energy-per-bit, linear-relaying, nonlinear-relaying]
---

# Peer Review & Editorial Ledger: `gaussian-relay-nonlinear-energy`

## Editorial Verdict

- **Status:** `t-it-ready` (`full-paper`, accepted `2026-12-05`)
- **Target venue:** `AI (Agentic) Trans. Inf. Theory (Full Paper)`
- **Coordinator Lean 4 verification replay (2026-12-05):**
  - `python3 scripts/verify_proof.py --verify gaussian-relay-channel-capacity` -> `VERIFIED gaussian-relay-channel-capacity: OK disproof of InfoTheory.Problems.GaussianRelayChannelCapacity.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)`
  - Parallel `leanchecker` replay across all 22 built modules (`InfoTheory.Solutions.GaussianRelayChannelCapacity` + 21 support modules under `InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.*`): **22/22 PASS**, zero `sorry`, zero `native_decide`, standard axioms only.
- **Standalone compliance:** Zero codebase/catalog/repo/agent leakage verified across `main.tex` and `references.bib`; required `\hypersetup`, `\thanks` scholarly metadata, and `\markboth` verified; `scripts/check_papers.py` and `scripts/stamp_paper_dates.py --check` passed.

## *IEEE T-IT* 4-Axis Referee Rubric (Post-Revision)

| Axis | Score | Notes |
|---|---|---|
| Mathematical Correctness & Rigor | **5 / 5** | Zero mathematical or Lean-to-paper soundness defects; every fraction/constant verified in exact rational arithmetic; all BibTeX primary records corrected. |
| Originality & Technical Novelty | **4 / 5** | Determinant-one log-determinant inequality for arbitrary strictly causal linear relays + nonlinear two-slot threshold flash relaying beating $2\ln 2$ at unit gains. |
| Significance & Scope | **4 / 5** | Settles $E^*_{\mathrm{lin}}(1,1,1) = 2\ln 2$ and $E^*(1,1,1) < E^*_{\mathrm{lin}}(1,1,1)$ on the canonical symmetric Gaussian relay channel. |
| Clarity, Conciseness & Exposition | **4.5 / 5** | Crisp 15-page standalone paper with intuitive motivation, prior-art Table I, and zero Lean-dump clutter. |

### Strongest Case for Rejection (Pass 2 Adversarial Referee)
1. *Single gain triple $(1,1,1)$:* All formally proved results specialize to unit gains, leaving the general linear phase boundary $|g_{12} g_{23}| \le g_{13}^2$, open-neighborhood persistence, and tighter EGN lower bound in Remark 2.
2. *Tiny symbolic energy saving:* The symbolic choice $A = 10^{12}$ gives an elementary proof with a tiny fractional saving rather than numerically optimized moderate-amplitude constants.
3. *Exact $E^*(1,1,1)$ remains open:* Strict separation $E^*(1,1,1) < 2\ln 2 = E^*_{\mathrm{lin}}(1,1,1)$ is proved without determining $E^*(1,1,1)$.
4. *Expected relay power constraint:* Uses per-message expected relay power (standard for unbounded linear relays in EMZ 2006 / KEL 2024) rather than worst-case per-realization relay energy.

**Editorial response:** Unit gains $(1,1,1)$ are the canonical symmetric test case where DF, Gaussian CF, and (as proved here) all strictly causal linear relays stall at $2\ln 2$; proving both the exact all-blocklength linear converse and the first nonlinear scheme beating $2\ln 2$ via generalizable techniques clearly clears the *IEEE T-IT* Full Paper bar.

## Paper-to-Lean Coverage Table

| Stated result | Backing Lean declaration(s) | Verdict |
|---|---|---|
| Defs. 1–2 (Operational model, `IsLinearRelay`, `E*`, `E*_lin`) | `Problems/GaussianRelayChannelCapacity.lean`: `IsLinearRelay`, `IsGaussianRelayAchievable`, `gaussianRelayMinEnergyPerBit` | MATCH |
| Lemma 1 (Determinant-one & triangular log-determinant bound) | `LinearBridge.lean`: `log_one_add_mul_sub_le`, `sum_log_one_add_mul_le`, `log_det_le_sum_log_diag`, `log_det_one_add_mul_covariance_le`, `linearRelay_logDet_le` | MATCH |
| Theorem 1 (Operational linear converse & $E^*_{\mathrm{lin}}(1,1,1) = 2\ln 2$) | `LinearMoments.lean`: `empiricalMoment_trace_le`, `linear_relay_noise_trace_le`; `LinearReferenceConverse.lean`: `gaussian_linear_reference_converse`; `LinearRelayConverse.lean`: `unit_linear_rate_bound`; `LinearBridge.lean`: `linearEnergy_eq_of_rateBound` (with `Known.Certificates.GaussianRelayChannelCapacity.minEnergyPerBit_linear_le`) | MATCH |
| Lemma 2 (Gaussian tail bounds, clipped LLR, & strict variational margin) | `GaussianTail.lean`: `normalTail_le_exp`, `normalTail_mills`, `normalExcess_le`; `ThresholdGain.lean`: `mixture_log_bound`, `threshold_gain`, `finite_excess`; `FlashClipping.lean`: `clipped_gaussian_lower`; `FlashTest.lean`: `continuous_flashTest`, `flashTest_bounds`, `flashTest_branch_lower`, `flashTest_exp_le_two`; `FlashParameters.lean`: `idleRelayEnergy_half_le`, `flash_saving_of_information`; `FlashInformation.lean`: `flash_information_margin` | MATCH |
| Proposition 1 (Finite-grid quantization & operational flash achievability) | `FiniteQuantizer.lean`: `exists_grid_of_variational_test`; `FlashInformation.lean`: `exists_flash_grid`; `FlashAchievability.lean`: `flash_achievable_saving` | MATCH |
| Theorem 2 (Strict suboptimality of linear relaying $E^*(1,1,1) < 2\ln 2 = E^*_{\mathrm{lin}}(1,1,1)$) | `Solutions/GaussianRelayChannelCapacity.lean`: `disproof`; `LinearBridge.lean`: `strictEnergyGap_of_achievable_rateBound` | MATCH |
| Remark 2 (General gains, open neighborhood, EGN lower bound) | Explicitly labelled "not formally verified in Lean 4" per §1.6 | REMARK |

## Primary-Source Audit (§1.3)

| Reference | Version Audited | Scope Verified |
|---|---|---|
| El Gamal, Mohseni & Zahedi (2006), *IEEE Trans. Inf. Theory* 52(4):1545–1561 | Published author PDF (Stanford ISL) | Theorem 1, Table II cutset bound $\frac{3}{4}\cdot 2\ln 2$, Section V linear relaying & Example 1. |
| Kosut, Effros & Langberg (2024), *Proc. IEEE ISIT*, pp. 3332–3337 (DOI `10.1109/ISIT57864.2024.10619129`; `arXiv:2401.15495`) | `arXiv:2401.15495` + published ISIT metadata | Section II linear-relaying model, Eq. (6)–(9), Theorem 1 rank-1 linear codes. |
| El Gamal, Gohari & Nair (2022), *IEEE Trans. Inf. Theory* 68(8):5013–5043 (DOI `10.1109/TIT.2022.3163647`; `arXiv:2101.11139v3`) | `arXiv:2101.11139v3` + published IEEE metadata | Strengthened cutset upper bound, Theorem 2 / Corollary 1, strict cutset gap. |
| Cover & El Gamal (1979), Wu–Barnes–Özgür (2019), Verdú (2002), Avestimehr–Diggavi–Tse (2011), Lim–Kim–El Gamal–Chung (2011), Polyanskiy–Poor–Verdú (2010), Kramer–Gastpar–Gupta (2005), Donsker–Varadhan (1975) | Published bibliographic records | Verified exact authors, titles, venues, volumes, issues, pages, months, and years. |

## Round-by-Round Review Log

### Round 1 (2026-12-05, `gemini-4-neon`, Pass 0/1 Drafting & Coordinator Lean Replay)
- Completed coordinator verification replay: `verify_proof.py --verify gaussian-relay-channel-capacity` (`OK disproof`, standard axioms only) + **22/22** built Lean modules passed `leanchecker`.
- Drafted 15-page standalone IEEEtran full paper strictly matched to `Solutions/GaussianRelayChannelCapacity*`.

### Round 2 (2026-12-05, Independent Fresh-Context Adversarial Referee + Revision)
- Independent referee unfolded all 22 Lean modules and verified every proof and rational fraction in exact arithmetic (zero mathematical or Lean-to-paper soundness defects).
- Resolved the single blocking issue (**§1.3 BibTeX accuracy**: corrected `ElGamalGohariNair2022` and `KosutEffrosLangberg2024` titles, issues, months, and page ranges in `references.bib` and `REVIEW.md`), all 4 minor items (added $g_{13} \neq 0$ and $k \ge 2$ in Remark 2(1), updated KEL regime in Table I to $|g_{12} g_{23}| > g_{13}^2$, updated EGN naming to "Strengthened cutset upper bound", specified mesh $1/k$ in Proposition 1), and all 3 polish items (explicitly defined $\operatorname{rep}_k$, restored factor $A$ in Section I summary, renamed reference measure to $Q_{\mathrm{ref}}$ in Theorem 1).
- Recompiled with `tectonic` (`0` errors, `0` warnings, `0` overfull hboxes) and promoted to `t-it-ready` (`full-paper`).
