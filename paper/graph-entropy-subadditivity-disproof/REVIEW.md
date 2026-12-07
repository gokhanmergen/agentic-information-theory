---
paper: graph-entropy-subadditivity-disproof
editorial_status: t-it-ready
accepted: 2026-12-06
paper_type: full-paper
human_contributors: []
target_venue: "Full-Paper Preprint"
category: zero-error
review_rounds: 2
last_reviewed: 2026-12-06
verdict_summary: "Accepted as a Full-Paper Preprint (scores 5/5/5/5): disproves edge-union subadditivity for both complementary graph entropy and Witsenhausen's zero-error rate on 125 vertices via an explicit rank-11 circulant fitting matrix over F_16 on C_5^{vee 3}, refutes OR-product supermultiplicativity of Shannon capacity on vertex-transitive graphs, establishes 10 <= Theta(C_5^{vee 3}) <= 11 < 5 sqrt(5) = vartheta(C_5^{vee 3}), proves a cyclotomic Galois-orbit obstruction (rank >= 12) over every Phi_5-irreducible field, and drives both additive violations to +infinity via lexicographic powers; all numbered results are kernel-verified in Lean 4 and passed Pass-2 adversarial referee audit."
next_steps: "None (accepted Full-Paper Preprint)."
tags: [graph-entropy, complementary-graph-entropy, witsenhausen-rate, shannon-capacity, haemers-minrank, lovasz-theta, finite-fields, galois-orbits, lexicographic-powers]
---

# Peer Review & Editorial Ledger: `graph-entropy-subadditivity-disproof`

## Editorial Verdict

- **Status:** `Accepted Full-Paper Preprint` (`t-it-ready`, `paper_type: full-paper`)
- **Preprint category:** `Full-Paper Preprint` — resolves the longstanding open edge-union subadditivity questions for both complementary graph entropy $\overline{H}(G, P)$ (Simonyi 2001, §7.4) and Witsenhausen's zero-error rate $R_0(G)$, refutes OR-product supermultiplicativity of Shannon capacity on vertex-transitive graphs, constructs an explicit exact rank-11 circulant fitting matrix over $\mathbb{F}_{16}$ strictly beating $\vartheta(C_5^{\vee 3}) = 5\sqrt{5}$, proves a cyclotomic Galois-orbit obstruction explaining why $\Phi_5$-irreducible fields cannot reach rank $\le 11$, and proves unbounded lexicographic-power amplification of both additive violations to $+\infty$.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, post-Pass-2 revision):**
  - **Correctness & Rigor:** `5/5` (all numbered results Lean-verified via 42-theorem axiom guard + 7 `leanchecker` replays + `verify_proof.py --verify`; all Pass-2 proof/prose/BibTeX defects fixed)
  - **Originality & Technical Novelty:** `5/5`
  - **Significance & Scope:** `5/5`
  - **Clarity, Conciseness & Exposition:** `5/5`
- **Standalone compliance:** Zero repository/catalog leakage verified (`check_papers.py --strict-bib --compile`).

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Pass-2 adversarial objection:** (i) The exact value of $\Theta(C_5^{\vee 3}) \in [10, 11]$ and $\operatorname{minrk}_K(C_5^{\vee 3})$ over non-circulant matrices remain open; (ii) lexicographic amplification scales the *additive* violation to $+\infty$ while the *multiplicative* ratio remains in $[1.006736, 1.046216]$; (iii) Theorem 4's Galois-orbit lower bound ($\operatorname{rank}_K(M) \ge 12$) applies to *circulant* fitting matrices over $\Phi_5$-irreducible fields rather than arbitrary non-circulant matrices; (iv) all counterexamples derive from lexicographic powers of one 125-vertex witness $C_5^{\vee 3}$.
- **Why overcome:** Resolving a flagship multi-decade open question in zero-error information theory (Körner / Simonyi 2001 §7.4) for both $\overline{H}$ and $R_0$, refuting OR-product supermultiplicativity of Shannon capacity via an elementary rank-11 $\mathbb{F}_{16}$ witness that strictly separates $\operatorname{minrk}_{\mathbb{F}_{16}}$ below $\vartheta$, explaining the rational/prime-field barrier structurally via Galois orbits, and proving unbounded additive divergence — all 100% kernel-verified in Lean 4 — decisively clears the *IEEE T-IT* Full-Paper bar.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Independently verified by coordinator on 2026-12-06:
- `lake build InfoTheory.PaperProofs.GraphEntropySubadditivityDisproof` → `Graph entropy axiom guard checked 42 public theorems`, `Build completed successfully (7559 jobs).`
- Individual `lake env leanchecker` runs passed with exit 0 for all 7 modules:
  - `InfoTheory.PaperProofs.GraphEntropySubadditivityDisproof`
  - `InfoTheory.PaperProofs.GraphEntropySubadditivityDisproofSupport.Rates`
  - `InfoTheory.PaperProofs.GraphEntropySubadditivityDisproofSupport.Theta`
  - `InfoTheory.PaperProofs.GraphEntropySubadditivityDisproofSupport.Fourier`
  - `InfoTheory.PaperProofs.GraphEntropySubadditivityDisproofSupport.Lexicographic`
  - `InfoTheory.Solutions.GraphEntropySubadditivity`
  - `InfoTheory.Solutions.GraphEntropySubadditivitySupport.PentagonOrCubeRank`
- `python3 scripts/verify_proof.py --verify graph-entropy-subadditivity` → `VERIFIED graph-entropy-subadditivity: OK disproof of InfoTheory.Problems.GraphEntropySubadditivity.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)`.

| Stated result in `main.tex` | Backing Lean declaration | Verdict |
|---|---|---|
| Lemma 1 (`lem:rate-bridge`) | `Solutions.GraphEntropySubadditivity.coEntropy_le_rate`, `uniform_lower_of_indep_bound`, `PaperProofs.GraphEntropySubadditivityDisproof.coEntropy_uniform_eq_rate_of_transitive`, `PaperProofs.WitsenhausenForestSubadditivity.transitiveRateIdentity_proved` | `MATCH` |
| Lemma 2 (`lem:factors`) | `PaperProofs.WitsenhausenForestSubadditivity.theorem4_indepNumber`, `theorem4_shannonCapacity`, `Solutions.GraphEntropySubadditivity.twoPentagons_rate`, `PaperProofs.GraphEntropySubadditivityDisproof.factor_F_values`, `factor_G_values`, `cube_capacity_ge` | `MATCH` |
| Theorem 1 (`thm:f16`) | `Solutions.GraphEntropySubadditivitySupport.kernel_fits`, `cube_independent_bound`, `PaperProofs.GraphEntropySubadditivityDisproof.kernel_circulant_fits`, `kernel_circulant_rank`, `F16_fitting_rank_eleven`, `cube_capacity_le` | `MATCH` |
| Theorem 2 (`thm:disproof`) | `Solutions.GraphEntropySubadditivity.disproof`, `PaperProofs.GraphEntropySubadditivityDisproof.union_coEntropy_lower`, `witsenhausen_rate_violation`, `eleven_lt_pentagon_product`, `gap_pos`, `lex_coEntropy_gap 1`, `lex_witsenhausen_gap 1` | `MATCH` |
| Theorem 3 (`thm:theta`) | `PaperProofs.GraphEntropySubadditivityDisproof.cube_lovaszTheta`, `pentagon_or_cube_capacity_comparison` | `MATCH` |
| Theorem 4 (`thm:galois`) | `PaperProofs.GraphEntropySubadditivityDisproof.circulant_rank_mod_four`, `circulant_fitting_rank_ge_twelve` | `MATCH` |
| Lemma 3 (`lem:lex-props`) | `PaperProofs.GraphEntropySubadditivityDisproof.lexPower_union`, `lexPower_rate_le`, `lexPower_indep_le` | `MATCH` |
| Theorem 5 (`thm:lex`) | `PaperProofs.GraphEntropySubadditivityDisproof.lex_union_coEntropy_lower`, `lex_coEntropy_gap`, `lex_witsenhausen_gap`, `lex_coEntropy_gap_tendsto`, `lex_witsenhausen_gap_tendsto` | `MATCH` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Simonyi (2001) | Published metadata (*Perfect Graphs*, Wiley, pp. 293–328) + author PDF `perfhgp.pdf` (checked in prior audits) | `https://www.renyi.hu/~simonyi/perfhgp.pdf` | §7.4 co-entropy definition & edge-union subadditivity open question |
| Lovász (1979) | Published metadata (*IEEE Trans. Inf. Theory* 25(1), pp. 1–7) | `https://doi.org/10.1109/TIT.1979.1055985` | $\Theta(C_5) = \vartheta(C_5) = \sqrt{5}$, $\Theta \le \vartheta$ |
| Haemers (1979, 1981) | Published metadata (*IEEE Trans. Inf. Theory* 25(2), pp. 231–232; North-Holland 1981, pp. 267–272) | `https://doi.org/10.1109/TIT.1979.1056027` | Fitting-matrix rank bound $\Theta(G) \le \minrk_K(G)$ |
| Alon (1998) | Published metadata (*Combinatorica* 18(3), pp. 301–310) | `https://doi.org/10.1007/PL00009824` | Disjoint-union Shannon capacity superadditivity |
| Körner (1973, 1986), Körner–Longo (1973), Witsenhausen (1976), Körner–Marton (1988), CKLMS (1990), Koulgi et al. (2001, 2003), TNKR (2009), Bukh–Cox (2019), Zuiddam (2019), Charpenay et al. (2023) | Cross-checked against `paper/witsenhausen-forest-subadditivity/references.bib` and web-verified metadata | Published / arXiv records | Definitions and prior positive subadditivity results |

## Round-by-Round Review Log

### Round 1 (2026-12-06, `gemini-neon`)
- Cherry-picked `14b62a62` onto `main` and independently ran `lake build InfoTheory.PaperProofs.GraphEntropySubadditivityDisproof` (42-theorem axiom guard passed), all 7 individual `leanchecker` replays, and `verify_proof.py --verify graph-entropy-subadditivity`.
- Unfolded all 7 Lean modules and drafted the standalone IEEEtran Full-Paper manuscript.

### Round 2 (2026-12-06, fresh-context adversarial referee)
- Audited `main.tex`, `references.bib`, `README.md`, `REVIEW.md`, and all 7 Lean modules line by line.
- **Blocking issues identified and resolved:**
  1. Rewrote Lemma 2(1) lower-bound proof with the rigorous forward-propagation induction ($b_i \sim_{C_5} b_i'$ for $i = j,\dots,t$, contradicting $b_t, b_t' \in \{0,2\}$).
  2. Rewrote Lemma 2(1) upper-bound proof with the inductive $5$-clique-slice proof ($\alpha((C_5\vee C_5)^{\boxtimes(t+1)}) \le 5\,\alpha((C_5\vee C_5)^{\boxtimes t})$ from base case $\alpha(C_5\vee C_5)=4$), removing the erroneous $4\cdot 5^{t-1}$ clique-cover claim and forward reference to Theorem 3; corrected Lemma 2(3) parenthetical to independence of $\{0,2\}^t$ in $C_5^{\vee t}$ (matching public `cube_capacity_ge`).
  3. Fixed the reversed multiplicative-ratio inequality in Section VI item 3 (ratio lies in $[\log_2(125/11)/\log_2(5\sqrt{5}),\, \log_2(12.5)/\log_2(5\sqrt{5})] \approx [1.006736,\, 1.046216]$).
  4. Fixed the reversed Euler–forest barrier direction in Section I & VI ("every $2$-graph Euler--forest lower bound on $\Theta(C_5^{\vee 3})$ is capped at $10 < 5\sqrt{5}$") and qualified the Section I equivalence to vertex-transitive blowup pairs $(A \vee \overline{K_{|B|}}, \overline{K_{|A|}} \vee B)$.
  5. Moved the decimal bound `> 0.023460` out of Theorem 2 into the prose sentence immediately following (so Theorem 2 matches `gap_pos : 0 < gap` verbatim under §1.6) and fixed the `PaperProofs.WitsenhausenForestSubadditivity.transitiveRateIdentity_proved` namespace in `REVIEW.md`.
  6. Protected compound surnames `M. {Le Treust}` and `J. L. {Ram{\'i}rez Alfons{\'i}n}` in `references.bib` so `IEEEtran.bst` renders them properly.
- **Polish items also applied:** Removed all 5 exclamation marks, added clarifying Table I footnote for the $\Theta/\vartheta$ gap benchmark, sharpened Theorem 4's Galois group to $\operatorname{Gal}(K(\zeta)/K)$, and added publisher location to `Simonyi01`.
- **Final disposition:** Promoted to `editorial_status: t-it-ready`, `paper_type: full-paper` (4-axis scores: `5/5/5/5`).
