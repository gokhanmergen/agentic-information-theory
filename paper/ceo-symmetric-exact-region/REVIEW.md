---
paper: ceo-symmetric-exact-region
title: "The Exact Rate-Distortion Region of the Two-Agent Symmetric Binary CEO Problem Under Hamming Distortion"
editorial_status: t-it-ready
paper_type: full-paper
verified: 2026-12-07
target_venue: "Full-Paper Preprint"
category: network-info-theory
review_rounds: 2
last_reviewed: 2026-12-07
verdict_summary: "Verified Full-Paper Preprint (5/5 Correctness, 5/5 Novelty, 4/5 Significance, 4/5 Exposition): resolves the exact operational sum-rate distortion function for all 0 < p1 <= p2 < 1/2 and the complete 2D operational and Berger-Tung rate-distortion regions on the symmetric slice p1 = p2 = p in (0, 1/2) of the two-agent binary symmetric CEO problem under Hamming distortion; all 10 Lean 4 modules kernel-replayed via leanchecker with zero custom axioms."
next_steps: []
tags: [ceo-problem, multiterminal-source-coding, binary-symmetric-channel, hamming-distortion, berger-tung-region, moment-inequalities, lean-verified]
human_contributors: []
---

# Editorial Review Log — `ceo-symmetric-exact-region`

## Four-Axis *IEEE T-IT* Assessment (Post-Round-2 Final)

| Axis | Score | Summary |
|---|---|---|
| **Mathematical Correctness & Rigor** | **5 / 5** | Every numbered result (Theorems 1–5, Proposition 1, Lemmas 1–3, and all 28 exact rational interval certificates in Table II) matches the 10-module Lean 4 formalization (`InfoTheory.PaperProofs.CeoSymmetricExactRegion*`) 1-to-1 with zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only) and 10/10 `leanchecker` kernel replays passed. Contextual calculations in Remark 1 (log-loss $p_*$ $b^4$/$b^6$ expansion, classical BT outer-bound failure at $D=p$ for $p > p_{\mathrm{BT}}$, centralized rate $(1-2p(1-p))R_{\text{1-agent}}(p,D)$) independently verified in exact arithmetic and cleanly labelled as outside Lean 4. |
| **Originality & Technical Novelty** | **5 / 5** | Introduces the Two-Variable Power-Sum Inequality $(\mathbb{E}[|X+Y|])^{2m} \le \mathbb{E}[|X|^{2m}] + \mathbb{E}[|Y|^{2m}]$, the Separable Bias Inequality via positive even power series, and an $X^{-i}$-conditioned finite-block single-letterization whose output cancels Fano's binary entropy term identically—bypassing both the log-loss relaxation and the classical Berger–Tung outer bound where both provably fail. |
| **Significance & Scope** | **4 / 5** | Resolves the exact operational sum-rate distortion function for all $0 < p_1 \le p_2 < 1/2$ and completely solves the 2D operational and Berger–Tung rate-distortion regions on the symmetric slice $p_1 = p_2 = p \in (0, 1/2)$ of the canonical 1996 Berger–Zhang–Viswanathan binary CEO problem under Hamming distortion, quantifying the exact distributed rate-loss factor $1/(1-2p(1-p))$. |
| **Clarity, Conciseness & Exposition** | **4 / 5** | Clean, self-contained IEEEtran preprint with crisp prior-art positioning (Table I), transparent back-of-the-envelope analytic tail ($r \ge 28$) plus exact rational certificates (Appendix A, Table II), and honest framing of open asymmetric ($\mu \in (0, 1)$) and $L \ge 3$ regimes. |

**Classification:** **Verified Full-Paper Preprint** (`editorial_status: t-it-ready`, `paper_type: full-paper`), justified by contribution depth across a 30-year-old multiterminal source-coding problem, a standalone new even-moment inequality, and a complete exact 2D operational region characterization.

## Strongest Case for Rejection

A demanding *IEEE T-IT* referee could argue that the two-agent binary symmetric CEO problem is a structurally special case: because $L = 2$ binary observations cannot break ties by majority voting, even a centralized decoder has minimum distortion $p_1$, and the optimal distributed scheme on the symmetric slice reduces to time-sharing single-sensor point-to-point codes. Meanwhile, the two regimes with genuine distributed cooperation—strictly asymmetric individual-rate tradeoffs ($p_1 < p_2$, weighted sum $R_1 + \mu R_2$ with $\mu \in (0, 1)$) and $L \ge 3$ agents (where majority voting beats $p$)—remain open. A skeptical referee could further question whether a converse establishing zero sum-rate gain extends to cooperative regimes, and note that Lemma 1 uses 28 explicit rational interval certificates for odd $3 \le r \le 27$ alongside the analytic proof for $r \ge 28$.

**Why the paper decisively overcomes this objection:** Even on the $L = 2$ symmetric slice, centralized coding achieves a strict multiplicative rate saving of $1 - 2p(1-p)$ (up to $50\%$ as $p \to 1/2^-$), and *both* standard multiterminal converse architectures (Fano + Courtade–Weissman log-loss relaxation and the classical Berger–Tung outer bound) provably fail strictly on large portions of the slice ($p \ge 0.2113$ and $p > 0.2525$). Proving that non-communicating sensors forfeit $100\%$ of the centralized rate gain therefore captures a genuine multiterminal information-theoretic barrier; the Two-Variable Power-Sum Inequality (Theorem 3) and $X^{-i}$-conditioned exact Fano cancellation (Theorem 5) are reusable analytical tools; and all 28 rational certificates are elementary, exact polynomial checks free of floating-point error.

---

## Manuscript-to-Lean Theorem Coverage Ledger

All 10 Lean 4 modules (`CeoSymmetricExactRegion.lean` + 9 modules in `CeoSymmetricExactRegionSupport/`) pass `lake build` and individual `lake env leanchecker` replays (10/10 passed, 0 `sorry`/`admit`/`axiom`/`native_decide`, 17 public theorems guarded by `run_cmd` against `[propext, Classical.choice, Quot.sound]`):

| Paper item | Lean 4 declaration(s) | Module(s) | Verdict |
|---|---|---|---|
| **Theorem 1** (Asymmetric sum-rate converse & distortion floor) | `operational_distortion_floor`, `operational_sum_rate_converse`, `berger_tung_distortion_floor`, `berger_tung_sum_rate_converse` | `BlockConverse.lean`, `BergerTung.lean` | **MATCH** |
| **Theorem 2** (Exact symmetric operational & Berger–Tung region) | `symmetric_operational_region`, `symmetric_berger_tung_region`, `symmetric_exact_region`, `symmetric_berger_tung_inner`, `symmetric_operational_achievable` | `CeoSymmetricExactRegion.lean`, `BergerTung.lean`, `Achievability.lean` | **MATCH** |
| **Lemma 1** (Scalar inequality $\Phi(y,r)\ge 2$, odd $r\ge 1$) | `scalar_inequality` (via `phi_large` and `certificate_interval`) | `Scalar.lean` | **MATCH** |
| **Lemma 2** (Centered $L^1$ bound $\mathbb{E}[|X+Y|]\le 1$) | `expected_abs_add_le_one` | `Moments.lean` | **MATCH** |
| **Theorem 3** (Two-Variable Power-Sum Inequality) | `two_variable_power_sum` | `Moments.lean` | **MATCH** |
| **Proposition 1** (Monotonicity, convexity, Separable Bias Inequality) | `biasCost_monotoneOn`, `biasCost_convexOn`, `separable_bias_inequality` | `EntropySeries.lean` | **MATCH** |
| **Theorem 4** (Single-letter converse) | `single_letter_converse` | `SingleLetter.lean` | **MATCH** |
| **Theorem 5** (Finite-block operational converse) | `block_converse` | `BlockConverse.lean` | **MATCH** |
| **Lemma 3 & Table II** (28 exact rational interval certificates) | `certificate_interval` & 28 `norm_num` calls inside `scalar_inequality` | `Scalar.lean` | **MATCH** |

Unformalized contextual calculations (log-loss failure for $p\ge p_*=(1-1/\sqrt{3})/2$, classical Berger–Tung outer-bound failure at $D=p$ for $p>p_{\mathrm{BT}}\approx 0.2525$, centralized rate $(1-2p(1-p))R_{\text{1-agent}}(p,D)$, and asymmetric $\mu\ge 1$ achievability) are explicitly isolated in Remark 1 and marked as outside the Lean 4 development.

---

## Primary Literature Versions Checked

- T. Berger, Z. Zhang, and H. Viswanathan, "The CEO problem," *IEEE Trans. Inf. Theory*, vol. 42, no. 3, pp. 887–902, May 1996 (published journal version).
- A. D. Wyner, "On source coding with side information at the decoder," *IEEE Trans. Inf. Theory*, vol. IT-21, no. 3, pp. 294–300, May 1975 (published journal version).
- A. D. Wyner and J. Ziv, "The rate-distortion function for source coding with side information at the decoder," *IEEE Trans. Inf. Theory*, vol. IT-22, no. 1, pp. 1–10, Jan. 1976 (published journal version).
- A. B. Wagner and V. Anantharam, "An improved outer bound for multiterminal source coding," *IEEE Trans. Inf. Theory*, vol. 54, no. 5, pp. 1919–1937, May 2008 (published journal PDF).
- T. A. Courtade and T. Weissman, "Multiterminal source coding under logarithmic loss," *IEEE Trans. Inf. Theory*, vol. 60, no. 1, pp. 740–761, Jan. 2014 (published journal version).
- X. He et al., "A lower bound analysis of Hamming distortion for a binary CEO problem with joint source-channel coding," *IEEE Trans. Commun.*, vol. 64, no. 1, pp. 343–353, Jan. 2016 (author repository PDF).
- R. L. Dobrushin and B. S. Tsybakov, "Information transmission with additional noise," *IRE Trans. Inf. Theory*, vol. IT-8, no. 5, pp. 293–304, Sep. 1962 (published journal reference).
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011 (published textbook).

---

## Round-by-Round Editorial History

### Round 1 — Drafting & Self-Audit (2026-12-07)
- Drafted standalone IEEEtran Full-Paper Preprint (`main.tex`, `references.bib`, `README.md`), compiled with 0 errors, 0 warnings, and 0 overfull hboxes.
- Confirmed `lake build InfoTheory.PaperProofs.CeoSymmetricExactRegion` and all 10 `lake env leanchecker` replays pass with exit code `0`.

### Round 2 — Independent Fresh-Context Adversarial Referee Pass & Resolution (2026-12-07)
- Independent referee verified all 10 Lean modules, unfolded definitions, all 28 Table II rational certificates, all analytic steps in Sections III–V and Remark 1, and standalone standards compliance.
- **Resolved all 4 blocking issues and 2 minor wording fixes:**
  1. Replaced misattributed `WynerZiv1973` (Mrs. Gerber's Lemma) with `Wyner1975` and `WynerZiv1976` for source coding with side information.
  2. Aligned Theorem 2(3) strictly to the Lean type signature `symmetric_berger_tung_inner` (`(R_1, R_2) \in \mathcal{R}_{\mathrm{BT}}(p, p, D)`), noting the constructive binary-alphabet witness $|\mathcal{Q}| = |\mathcal{U}_1| = |\mathcal{U}_2| = 2$ immediately below Theorem 2 and in Section V-D.
  3. Tightened the domain condition in Section V-A / Eq. (24) to $p \in [0, 1/2)$ and $D \in [p, 1/2]$ so all arguments of $h_2$, $\psi$, and $R_{\text{1-agent}}$ stay strictly in their defined domains.
  4. Refined `N \ge 1` in operational achievability (Section II-A), `"is at most"` in Theorem 2 operational distortion averaging (Section V-D), and `"theorems, propositions, and lemmas"` in `README.md`.
- Promoted to **Verified Full-Paper Preprint** (`editorial_status: t-it-ready`, `paper_type: full-paper`, `verified: 2026-12-07`).
