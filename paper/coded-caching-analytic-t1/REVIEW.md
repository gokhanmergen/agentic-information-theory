---
paper: coded-caching-analytic-t1
editorial_status: t-it-ready
accepted: 2026-12-06
paper_type: note
target_venue: "Note Preprint"
category: network-coding
review_rounds: 2
last_reviewed: 2026-12-06
human_contributors: []
verdict_summary: "Accepted as Note Preprint after Pass-2 fresh-context adversarial referee audit and full coordinator Lean 4 kernel replay (8/8 modules, standard axioms only). Proves a parameter-uniform analytic coded-placement converse settling R*(N, K, N/K) = (K - 1)/2 for all K >= 7 with ceil((K-1)^2/2) <= N <= C(K, 2), plus (5, 4) and (13, 6), strictly improving YMA (2019) Thm. 2 on floor((K-1)/2) new file counts per K >= 7; all six Pass-2 blocking items (Lemma 3 arithmetic fixes, YMA Thm. 2 slope sign, YMA Thm. 4 second branch, and demoting the unformalized YMA comparison to a labeled Remark) and all five polish items resolved."
next_steps: "Ready for publication; future work may harness higher-width telescopes G_d (d >= 3) to reach smaller file counts N = o(K^2) and higher memory corners t >= 2."
tags: [coded-caching, coded-placement, rate-memory-tradeoff, shannon-outer-bound, maddah-ali-niesen, polymatroids]
---

# Peer Review & Editorial Ledger: `coded-caching-analytic-t1`

## Editorial Verdict

- **Status:** **Accepted as Note Preprint** (`t-it-ready`, `paper_type: note`, accepted `2026-12-06`).
- **Four-Axis *IEEE T-IT* Scores (Post-Pass-2 Revision):**
  - **Correctness & Rigor:** `5 / 5` — Every numbered theorem, proposition, lemma, and definition matches Lean 4 1-to-1; coordinator `lake build` and individual `lake env leanchecker` replays passed on all 8/8 modules (standard axioms `propext`, `Classical.choice`, `Quot.sound` only); all six Pass-2 blocking issues resolved (including all three rational arithmetic fixes in Lemma 3, the YMA Thm. 2 slope sign and YMA Thm. 4 two-branch analysis, and demoting the unformalized YMA comparison to Remark 1 per §1.6).
  - **Originality & Technical Novelty:** `4 / 5` — Clean, genuinely novel proof architecture combining MAN-centered $S_N \times S_K$-symmetrized polymatroids, the width-$d$ geometric concavity telescope $G_d$ from cache--cache submodularity, and closed-form credit elimination.
  - **Significance & Scope:** `3 / 5` — Settles a new infinite two-parameter family of exact coded-placement optimality points ($\lfloor(K-1)/2\rfloor$ new corners per $K \ge 7$ plus $(13, 6)$) beating YMA (2019), but covers an $O(K)$-wide strip below $\binom{K}{2}$ at $t = 1$ only, fitting the scope of an *IEEE T-IT* Note / Correspondence rather than a Full Paper.
  - **Clarity, Conciseness & Exposition:** `4 / 5` — Crisp, self-contained presentation with explicit credit-sum increment identity, accurate prior-art attribution (including Ghasemi--Ramamoorthy 2017 and Wang--Saeedi Bidokhti--Wigger 2018), and zero overfull hboxes.
- **Standalone compliance:** Zero repository/catalog leakage, 221-word single-paragraph abstract, complete IEEE-formatted bibliography with 0 uncited entries, plain date stamp, verbatim Alphabet Inc. employer disclaimer in `\section*{Acknowledgment}`.

## Coordinator Lean 4 Kernel Replay Verification

- **Build command:** `lake build InfoTheory.PaperProofs.CodedCachingAnalyticT1` (zero `sorry`, built-in `run_cmd` axiom guard verified all 9 main declarations using only `[propext, Classical.choice, Quot.sound]`).
- **Kernel replays (`lake env leanchecker`):** **8 / 8 modules passed** individually:
  1. `InfoTheory.PaperProofs.CodedCachingAnalyticT1`
  2. `InfoTheory.PaperProofs.CodedCachingAnalyticT1Support.Achievability`
  3. `InfoTheory.PaperProofs.CodedCachingAnalyticT1Support.CodeRank`
  4. `InfoTheory.PaperProofs.CodedCachingAnalyticT1Support.Coordinates`
  5. `InfoTheory.PaperProofs.CodedCachingAnalyticT1Support.Credits`
  6. `InfoTheory.PaperProofs.CodedCachingAnalyticT1Support.Signs`
  7. `InfoTheory.PaperProofs.CodedCachingAnalyticT1Support.Symmetry`
  8. `InfoTheory.PaperProofs.CodedCachingAnalyticT1Support.Telescope`

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Exact Lean module & declaration(s) | Verdict |
|---|---|---|
| Definition~\ref{def:caching} (zero-error coded-placement model & $R^*(N,K,M)$) | `Problems.CodedCachingExactTradeoff`: `IsCodedCachingAchievable`, `codedCachingOptimalRate` | `MATCH` |
| Section~\ref{sec:prelim} (code polymatroid & $S_N \times S_K$-symmetrization) | `CodeRank`: `code_to_rank`; `Symmetry`: `CachingRank`, `CachingRank.average`, `CachingRank.average_symmetric` | `MATCH` |
| Lemma~\ref{lem:centered-shannon} (MAN-centered coordinates & 5+2 homogeneous Shannon inequalities) | `Coordinates`: `distinct`, `uncenteredX`, `uncenteredG`, `manX`, `manG`, `centered`, `centered_cache_le`, `centered_broadcast_le`; `Telescope`: `Centered` | `MATCH` |
| Lemma~\ref{lem:b1-and-gd} ($B_1(0)$ diagonal chain bound & width-$d$ geometric telescope $G_d$) | `Telescope`: `Centered.shift`, `Centered.terminal`, `secant_last`, `Centered.diagonalWalk`, `Centered.B₁`, `Centered.G` | `MATCH` |
| Proposition~\ref{prop:row-sum} (cache-indexed row inequality from $B_1(0) + G_2 + \mathrm{IZX}(0,0,0)$) | `Credits`: `beta`, `access`, `row`, `Centered.rows` | `MATCH` |
| Proposition~\ref{prop:credits} (closed-form credit elimination under `CreditSigns`) | `Credits`: `normalized`, `normalized_file`, `normalized_cache`, `rawCredit`, `edge`, `delta`, `totalCredit`, `credit`, `negativeWeight`, `rawCredit_one`, `totalCredit_end`, `credit_step`, `credit_end`, `CreditSigns`, `Centered.closedForm` | `MATCH` |
| Lemma~\ref{lem:signs} (symbolic verification of `CreditSigns` for $K \ge 7$ + $(5, 4), (13, 6)$) | `Signs`: `creditSigns_general`, `creditSigns_five_four`, `creditSigns_thirteen_six` | `MATCH` |
| Theorem~\ref{thm:main} (operational analytic converse & exact $R^*(N, K, N/K) = (K - 1)/2$) | `CodedCachingAnalyticT1`: `InRange`, `slope`, `intercept`, `analytic_converse`, `exact_corner`, `exact_corner_general`, `exact_corner_five_four`, `exact_corner_thirteen_six`; `Achievability`: `man_achievable` | `MATCH` |

*(Remark~\ref{rem:yma-gap} is explicitly labeled as an unformalized paper comparison against the published formulas of YMA (2019, Thms. 2 and 4), in full compliance with §1.6.)*

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL / source | Equations / theorems checked |
|---|---|---|---|
| Maddah-Ali & Niesen (2014) | Author version (`arXiv:1209.5807`) & IEEE T-IT 60(5) record | `https://doi.org/10.1109/TIT.2014.2306938` | Theorems 1--2 (MAN scheme & cut-set bound) |
| Wang, Lim & Gastpar (2016) | Author version (`arXiv:1601.05690`) & ITA record | `https://doi.org/10.1109/ITA.2016.7888186` | Theorem 1, Eq. (3) |
| Ghasemi & Ramamoorthy (2017) | Published IEEE T-IT 63(7) record (`arXiv:1501.06003`) | `https://doi.org/10.1109/TIT.2017.2693025` | Tree-labeling converse & factor-4 gap |
| Yu, Maddah-Ali & Avestimehr (2018) | Published IEEE T-IT 64(2) record | `https://doi.org/10.1109/TIT.2017.2785237` | Exact uncoded-placement tradeoff |
| Wang, Saeedi Bidokhti & Wigger (2018) | Published IEEE T-IT 64(11) record (`arXiv:1702.04834`) | `https://doi.org/10.1109/TIT.2018.2818694` | Improved converses & factor-2.315 worst-case gap |
| Tian (2018) | Published *Entropy* 20(8):603 (open access) | `https://www.mdpi.com/1099-4300/20/8/603` | Proposition 1 ($S_N \times S_K$-symmetry) & Section 4 |
| Yu, Maddah-Ali & Avestimehr (2019) | Author version (`arXiv:1702.04563`) & Yu dissertation Eq. (11.11) | `https://arxiv.org/pdf/1702.04563` | Factor-2 theorem, Theorems 2 & 4 (both branches), Section V |
| Chen--Fan--Letaief (2016); Tian--Chen (2018); G\'omez-Vilardeb\'o (2018) | Published journal records | `https://doi.org/10.1109/TIT.2017.2775617` | Small-memory coded-placement schemes |
| Tuninetti (2026) | arXiv preprint (`arXiv:2611.03045`) | `https://arxiv.org/abs/2611.03045` | Hotplug row-wise coded placements |

## Strongest Case for Rejection (Pass-2 Adversarial Referee)

> YMA (2019) Theorem 2 already proves exact $t = 1$ MAN optimality for all $N \ge \binom{K}{2} = \frac{1}{2} K^2 - \frac{1}{2} K$. Theorem 1 lowers this threshold only to $\lceil (K - 1)^2 / 2 \rceil = \frac{1}{2} K^2 - K + \frac{1}{2}$—an additive reduction of $\lfloor (K - 1)/2 \rfloor$ files that leaves the quadratic scaling $N = \Theta(K^2)$ intact and closes an additive gap of order $O(1/K^2)$ relative to YMA Theorem 2 (e.g., $3/119 \approx 0.025$ at $(18, 7)$). Furthermore, Lemma 2 proves the general width-$d$ telescope $G_d$ for all $d \ge 2$, but the credit elimination uses only $(d, k, r) = (2, 2, 0)$, leaving both linear file counts $N = \Theta(K)$ and higher memory corners $t \ge 2$ open.

**Editorial response:** These limitations accurately bound the paper's scope and directly motivate publishing it as an **Accepted Note Preprint** (`paper_type: note`, Significance `3/5`) rather than a Full Paper. As a Note, it settles a new infinite two-parameter family of exact coded-placement optimality points analytically, isolates cache--cache submodularity (`IZZoo`/`IZZon`) as the exact mechanism strictly beating diagonal-only YMA chains, and provides a 100% Lean 4 kernel-verified operational proof.

## Pass-2 Referee Audit & Revision Log (2026-12-06)

Fresh-context adversarial audit unfolded the frozen problem statement and all 8 Lean modules alongside `main.tex`, `references.bib`, and exact rational checks of every formula. All 6 blocking items and all 5 polish items were resolved:
1. **[Blocking #1 — Fixed]** Corrected $D_3$ in Lemma 3's proof (`main.tex` L368) to $D_3 = -\frac{5}{12}N - \frac{1}{3}\Delta + 1 \le 0$.
2. **[Blocking #2 — Fixed]** Corrected $D_2$ for $(5, 4)$ in Lemma 3's proof (`main.tex` L371) from $-1$ to $-1/2$.
3. **[Blocking #3 — Fixed]** Corrected $c_3$ for $(13, 6)$ in Lemma 3's proof (`main.tex` L371) from $25/12$ to $13/6$.
4. **[Blocking #4 — Fixed]** Corrected the YMA Theorem 2 slope sign inversion to $\min_{1 \le \ell \le s}(-\frac{sA - C_s - C_\ell}{N - \ell + 1}) = -\max_{1 \le \ell \le s}\frac{sA - C_s - C_\ell}{N - \ell + 1}$.
5. **[Blocking #5 — Fixed]** Added the complete two-branch verification of YMA Theorem 4 ($n = 1$, $n = 2$, and $n \ge 3$) and explicit evaluation at $(13, 6)$.
6. **[Blocking #6 — Fixed]** Demoted the unformalized YMA comparison from numbered Proposition 3 to labeled Remark~\ref{rem:yma-gap} (explicitly noting it is paper-verified and not formalized in Lean 4), achieving 100% §1.6 Lean Gate compliance across every numbered theorem, proposition, lemma, and definition.
7. **[Track & Polish #1–#5 — Applied]** Reclassified to **Note Preprint** (`paper_type: note`); corrected `YMA18` vs `YMA19` factor-2 attribution; added verified citations `GhasemiRamamoorthy17` and `WangBidokhtiWigger18`; clarified Table 1 scope, horizontal-shift domain, Lemma 2 elimination, and the explicit $U_u - U_{u-1}$ increment identity; updated `REVIEW.md` primary-source log (adding `Tuninetti26` and removing stale `RowWise26`).
