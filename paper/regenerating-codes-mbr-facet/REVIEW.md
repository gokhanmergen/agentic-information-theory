---
paper: regenerating-codes-mbr-facet
editorial_status: t-it-ready
accepted: 2026-12-06
paper_type: full-paper
target_venue: "Full-Paper Preprint"
category: network-coding
review_rounds: 2
last_reviewed: 2026-12-06
human_contributors: []
verdict_summary: "Accepted as Full-Paper Preprint after Pass-2 fresh-context adversarial referee audit and full coordinator Lean 4 kernel replay (8/8 modules, 265 public theorems, standard axioms only). Proves the universal pure-Shannon MBR-adjacent supporting inequality for all 3 <= k <= d < n directly from the original-variable Shannon outer bound, settling exact-repair optimality along the entire MBR-to-Cascade (mode 1 to mode 2) segment; all four Pass-2 blocking items (c_bw(d) sign/term fix, 6-author Sasidharan et al. citation, R_exact definition and Corollary 1 proof/scoping, and ledger completeness) resolved."
next_steps: "Ready for publication; future work may extend the dual-contraction method to Cascade modes mu >= 2 when d > k."
tags: [regenerating-codes, exact-repair, distributed-storage, shannon-outer-bound, cascade-codes, polymatroids]
---

# Peer Review & Editorial Ledger: `regenerating-codes-mbr-facet`

## Editorial Verdict

- **Status:** **Accepted as Full-Paper Preprint** (`t-it-ready`, `paper_type: full-paper`, accepted `2026-12-06`).
- **Four-Axis *IEEE T-IT* Scores (Post-Pass-2 Revision):**
  - **Correctness & Rigor:** `5 / 5` — Every numbered theorem, proposition, lemma, definition, algebraic identity, and the $(4, 8)$ quantitative benchmark matches Lean 4 and exact rational arithmetic 1-to-1; coordinator `lake build` and individual `lake env leanchecker` replays passed on all 8/8 modules (265 public theorems, standard axioms `propext`, `Classical.choice`, `Quot.sound` only); all Pass-2 blocking defects resolved.
  - **Originality & Technical Novelty:** `4 / 5` — Clean, genuinely original analytic converse across the entire open two-parameter regime $4 \le k < d < n$, combining local ordered-repair increments, an explicit nonnegative $\ell_\infty$-contraction of modulus $(3t+1)/(3t+3) < 1$, an exact conservation law, and two-profile slope identification with positive determinant $\Delta = (k-1)(k+2t)/2$.
  - **Significance & Scope:** `4 / 5` — Settles the exact-repair storage--bandwidth tradeoff on the MBR-adjacent segment across the full infinite two-parameter family $3 \le k \le d < n$, answering the structural question of whether pure original-variable Shannon inequalities suffice throughout this regime.
  - **Clarity, Conciseness & Exposition:** `4 / 5` — Self-contained, concise, explicit elimination derivation, clean separation of Lean-verified converse/equality from cited Cascade achievability, and zero overfull hboxes.
- **Standalone compliance:** Zero repository/catalog leakage, 196-word single-paragraph abstract, complete IEEE-formatted bibliography with 0 uncited entries, plain date stamp, verbatim Alphabet Inc. employer disclaimer in `\section*{Acknowledgment}`.

## Coordinator Lean 4 Kernel Replay Verification

- **Build command:** `lake build InfoTheory.PaperProofs.RegeneratingCodesMbrFacet` (zero `sorry`, built-in `run_cmd` axiom guard verified **265** public theorems using only `[propext, Classical.choice, Quot.sound]`).
- **Kernel replays (`lake env leanchecker`):** **8 / 8 modules passed** individually:
  1. `InfoTheory.PaperProofs.RegeneratingCodesMbrFacet`
  2. `InfoTheory.PaperProofs.RegeneratingCodesMbrFacetSupport.Contraction`
  3. `InfoTheory.PaperProofs.RegeneratingCodesMbrFacetSupport.DualCertificate`
  4. `InfoTheory.PaperProofs.RegeneratingCodesMbrFacetSupport.Elimination`
  5. `InfoTheory.PaperProofs.RegeneratingCodesMbrFacetSupport.Endpoints`
  6. `InfoTheory.PaperProofs.RegeneratingCodesMbrFacetSupport.FiniteSums`
  7. `InfoTheory.PaperProofs.RegeneratingCodesMbrFacetSupport.RepairInequalities`
  8. `InfoTheory.PaperProofs.RegeneratingCodesMbrFacetSupport.Symmetry`

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Exact Lean module & declaration(s) | Verdict |
|---|---|---|
| Definition~\ref{def:shannon-bound} ($\Rshan(n, k, d)$) | `Problems.RegeneratingCodesExactRepair.InShannonRepairOuterBound`; `Core.Entropy.IsPolymatroid` | `MATCH` |
| Section~\ref{sec:prelim} ($S_{d+1}$-symmetrization & $(a_m, o_r, e_m)$) | `Symmetry`: `RepairRank`, `RepairRank.average`, `exists_symmetric_repairRank`; `RepairInequalities`: `prefixRank`, `outgoingRank`, `overlapRank` | `MATCH` |
| Lemma~\ref{lem:sym-shannon} (outgoing-overlap, local ordered-repair, lower-triangular inequalities) | `RepairInequalities`: `outgoing_increment`, `ordered_increment`, `triangular_repair` | `MATCH` |
| Remark 1 (cumulative prefix/suffix ordered-repair bounds) | `RepairInequalities`: `ordered_prefix`, `ordered_suffix` | `MATCH` |
| Proposition~\ref{prop:contraction} ($\ell_\infty$-contraction, reflected fixed point, exact conservation law) | `Contraction`: `dualOperator_nonneg`, `dualOperator_contracting`, `exists_nonnegative_fixedPoint`, `exists_dual_weights` | `MATCH` |
| Definition~\ref{def:dual-cert} (dual certificate & boundary coefficients $c_{\mathrm{store}}, c_{\mathrm{bw}}(d), c_{\mathrm{file}}$) | `DualCertificate.DualCertificate`; `Elimination`: `storageCoeff`, `bandwidthCoeff`, `fileCoeff` | `MATCH` |
| Proposition~\ref{prop:dual-cert} (existence, elimination, Profile 1 & Profile 2 slope identification) | `DualCertificate`: `dualCertificate_three`, `dualCertificate_large`, `exists_dualCertificate`; `Elimination`: `fileCoeff_pos`, `eliminate`, `bound`; `Endpoints`: `mbr_certificate_equality`, `modeTwo_certificate_equality`, `DualCertificate.coefficients` | `MATCH` |
| Theorem~\ref{thm:universal-facet} (universal pure-Shannon converse & MBR / Cascade mode-2 segment equality) | `RegeneratingCodesMbrFacet`: `universal_mbr_adjacent_facet`, `cascade_mode_one_endpoint_equality`, `mbr_adjacent_segment_equality`; `Endpoints`: `mbr_endpoint_equality`, `cascade_mode_two_endpoint_equality` | `MATCH` |
| Corollary~\ref{cor:exact-segment} (exact-repair optimality on $[P_{\mathrm{MBR}}, P_{\mathrm{Cas}, 2}]$) | Converse & segment equality from Theorem~\ref{thm:universal-facet} (`MATCH`); Cascade achievability cited from Elyasi--Mohajer (2020, Thm. 1, Cor. 1) & standard $\Rex \subseteq \overline{\Rshan}$ (`CITED`) | `MATCH + CITED` |
| Lemma~\ref{lem:finite-sums} (moment and moment-average telescoping identities) | `Contraction`: `moment_one`, `momentAverage_recurrence`, `momentAverage_sum` | `MATCH` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL / source | Equations / theorems checked |
|---|---|---|---|
| Dimakis et al. (2010) | Published IEEE T-IT record | `https://doi.org/10.1109/TIT.2010.2054295` | Functional-repair cut-set bound & MBR/MSR points |
| Rashmi, Shah & Kumar (2011) | Published IEEE T-IT record | `https://doi.org/10.1109/TIT.2011.2159049` | Product-matrix exact-repair MBR/MSR constructions |
| Tian (2014) | Published IEEE JSAC record | `https://doi.org/10.1109/JSAC.2014.140516` | $(4,3,3)$ exact-repair region & Shannon outer bound |
| Tian et al. (2015) | Published IEEE T-IT record | `https://doi.org/10.1109/TIT.2015.2399495` | Layered exact-repair regenerating codes |
| Tian (2015) | arXiv preprint (`arXiv:1503.00011`) | `https://arxiv.org/abs/1503.00011` | $(5,4,4)$ exact-repair facet |
| Mohajer & Tandon (2015) | Published IEEE ISIT record | `https://doi.org/10.1109/ISIT.2015.7282817` | Theorem 1 ($d = k$ MBR-adjacent converse & $(4,8)$ benchmark) |
| Duursma (2014) | arXiv preprint (`arXiv:1406.4852`) | `https://arxiv.org/abs/1406.4852` | Polymatroid outer bounds for exact repair |
| Sasidharan, Prakash, Krishnan, Vajha, Senthoor & Kumar (2016) | Published IJICoT vol. 3(4), pp. 255--298 / `arXiv:1606.04467` | `https://doi.org/10.1504/IJICOT.2016.079498` | Table I, Thm. V.1, Eq. (43) ($k = 3$ converse & $(4,8)$ benchmark) |
| Elyasi & Mohajer (2020) | Published IEEE T-IT vol. 66(12), pp. 7490--7527 | `https://doi.org/10.1109/TIT.2020.3033338` | Theorem 1 & Corollary 1 (mode $\mu = 1$ MBR, mode $\mu = 2$ adjacent corner) |
| Tian (2026) | arXiv preprint (`arXiv:2611.40189v1`) | `https://arxiv.org/abs/2611.40189` | Conditional-copy converse for $d = k$ (noted as recent preprint) |

## Strongest Case for Rejection (Pass-2 Adversarial Referee)

> An $(n, k, d)$ exact-repair regenerating code tradeoff has $k - 1$ segments between MBR ($\mu = 1$) and MSR ($\mu = k$). This paper settles only the single MBR-adjacent segment ($\mu \in [1, 2]$), which was already known along both boundary lines $d = k$ (Mohajer–Tandon 2015; Tian 2026) and $k = 3$ (Sasidharan et al. 2016). All $k - 2$ remaining interior segments for $4 \le k < d$ remain open. Furthermore, without a mode-2-to-3 converse, the paper does not rule out continuation of the supporting line (22) strictly to the left of $P_{\mathrm{Cas}, 2}(k, t)$ inside $\Rshan(n, k, d)$ when $4 \le k < d$; the interior dual weights are produced non-constructively via Banach's fixed-point theorem; and at the showcased $(k, d) = (4, 8)$, $(\alpha, \beta) = (15/2, 1)$ test point, the strict gain over Sasidharan et al. (2016) is $11/126 \approx 0.087$ out of $25.06$ ($\approx 0.35\%$).

**Editorial response:** Even on a single segment, closing the entire infinite two-parameter family $4 \le k < d < n$ resolves a decade-old open regime of the exact-repair regenerating-code tradeoff and answers a central structural question (pure original-variable Shannon inequalities suffice everywhere on the MBR-adjacent segment, with zero non-Shannon or auxiliary-variable machinery). All overclaims regarding extreme-point status left of $P_{\mathrm{Cas}, 2}$ have been removed from the abstract and Corollary 1, and every blocking defect from Pass 2 has been resolved.

## Pass-2 Referee Audit & Revision Log (2026-12-06)

Fresh-context adversarial audit unfolded the frozen problem statement, all 8 Lean modules, `main.tex`, `references.bib`, and recomputed the $(4, 8)$ benchmark in exact rational arithmetic. All 4 blocking defects and all 10 non-blocking polish items were resolved:
1. **[Blocking #1 — Fixed]** Corrected the sign and missing-term bug in `c_bw(d)` (`main.tex` Def. 2, eq. `eq:dual-coeffs`) to match `Elimination.lean` verbatim: $c_{\mathrm{bw}}(d) := (t + 1) w_{k-1} + \sum_{m=1}^{k-2} w_m - u_1 + \sum_{j=0}^{k-1} (d - j) v_j$, noting nonnegativity for $d \ge k - 1$ via $v_0 = u_1$, and added the explicit 3-bullet elimination derivation in Proposition 2 Part (1).
2. **[Blocking #2 — Fixed]** Fixed the misattributed `SasidharanSenthoorKumar16` BibTeX entry (all 6 authors, exact IJICoT 2016 title, pages `255--298`, DOI `10.1504/IJICOT.2016.079498`, updated prose to "Sasidharan et al.") and fixed `Tian26`'s title.
3. **[Blocking #3 — Fixed]** Added formal definition of $\Rex(n, k, d)$ and standard inclusion $\Rex \subseteq \overline{\Rshan}$ in Section II, added explicit proof of Corollary 1 clearly separating Theorem 1 from cited Cascade achievability, and refined Abstract & Corollary 1 to state accurately that eq. (22) is a tight supporting inequality along which $[P_{\mathrm{MBR}}, P_{\mathrm{Cas}, 2}]$ is an exact optimal boundary segment (leaving extreme-point status left of $P_{\mathrm{Cas}, 2}$ for $4 \le k < d$ to a future mode-2-to-3 converse).
4. **[Blocking #4 — Fixed]** Completed the `REVIEW.md` Paper-to-Lean map (adding Definition 1, Symmetrization, Remark 1, and Corollary 1 `MATCH + CITED`), logged the coordinator's 8/8 `leanchecker` replays, and cleared stale `next_steps`.
5. **[Polish #1–#10 — Applied]** Defined $[n] := \{0, \dots, n-1\}$ and $\bar\alpha, \bar\beta > 0$; added $C \twoheadrightarrow D \Rightarrow h(A \mid C) \le h(A \mid D)$; removed unused macros `\calR`, `\out` and redundant parenthetical in Section IV; specified $0 \le m \le k$ in Profile 2 and $M_1(w) := 0$ / $r = 2$ case in Appendix Lemma 2; noted $29/30 : 1/30$ space-sharing weights in Section V-A; added background citations Rashmi--Shah--Kumar (2011) and Tian et al. (2015).
