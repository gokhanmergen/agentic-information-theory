---
paper: haemers-quantum-functional-barrier
editorial_status: t-it-ready
verified: 2026-12-06
paper_type: full-paper
target_venue: "Full-Paper Preprint"
category: zero-error
review_rounds: 2
last_reviewed: 2026-12-06
human_contributors: []
verdict_summary: "Verified Full-Paper Preprint after Round-2 fresh-context adversarial audit and targeted revision: all theorems, lemmas, and axiomatic CVZ interfaces match kernel-verified Lean 4 declarations (15/15 leanchecker replays passed, 167 public theorems under standard axioms only), all blocking prose/notation/proof fixes resolved, and manuscript compiles cleanly with 0 errors and 0 warnings."
next_steps: "Verified."
tags: [zero-error, shannon-capacity, haemers-minrank, slice-rank, partition-rank, quantum-functionals, odd-cycles, perfect-hashing]
---

# Peer Review & Editorial Ledger: `haemers-quantum-functional-barrier`

## Editorial Verdict

- **Status:** `Verified Full-Paper Preprint`
- **Preprint category:** `Full-Paper Preprint` — proves general leg-elimination contraction and characteristic-free finite-field scalar descent showing complete asymptotic collapse of clique-fitting partition rank, slice rank, and CVZ upper quantum functionals to regularized Haemers minrank over every field; combines Bukh–Cox's diagonal-block integer recurrence, an explicit modular binary-cube cover, and field independence to establish the odd-cycle barrier and exact finite-power scalar and tensor fitting ranks in the divisibility regime $2^k \mid (n+1)$ (in particular, $14$ for $C_7^{\boxtimes 2}$ and $49$ for $C_7^{\boxtimes 3}$ over every field); and proves a blocklength-uniform $2/q$ hashing barrier for cut-weighted upper quantum functionals.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, post-revision):**
  - **Correctness & Rigor:** `5/5` (all theorems, lemmas, and axiomatic CVZ interfaces 1-to-1 `MATCH` against kernel-verified Lean 4 proofs; all Round-2 blocking items resolved)
  - **Originality & Technical Novelty:** `4/5`
  - **Significance & Scope:** `4/5`
  - **Clarity, Conciseness & Exposition:** `4/5`
- **Standalone compliance:** Zero repository/catalog leakage verified; abstract trimmed to $\le 250$ words.
- **Coordinator Lean 4 Verification (2026-12-06):** `lake build InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier`, built-in `run_cmd` standard-axiom guard (`167` public theorems depending only on `propext`, `Classical.choice`, `Quot.sound`), and individual `lake env leanchecker` replays on **15/15** modules (entrypoint + 14 support modules) all passed with 0 `sorry`.
- **Build check:** `python3 scripts/check_papers.py --compile haemers-quantum-functional-barrier` — 0 errors, 0 warnings, 0 overfull hboxes.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* referee raised three substantive objections in Round 2:
1. **Stronger-than-minimal support hypotheses:** Theorems 1–2 require *clique-$d$-fitting* tensors (vanishing on any non-edge pair) rather than merely *independent-set-vanishing* tensors; Theorem 4 requires off-diagonal `RepeatedWordSupport` rather than diagonal-only nonvanishing.
2. **Existing odd-cycle ingredients and two-part scope:** The scalar rate $\Hinf_{\F}(C_n) = n/2$ combines Bukh–Cox (2019) with fractional clique covering, torus cube-covering counts appear in earlier combinatorics literature, and Section V uses an independent two-leg restriction argument.
3. **Axiomatic CVZ interfaces:** Quantum-functional results formalize the published CVZ properties (Definitions 1–2) as explicit interfaces rather than re-formalizing the full analytic construction of $F^\theta$ from CVZ (2023).

**Why these objections are overcome:** Theorem 1's leg-elimination contraction and characteristic-free finite-field descent are genuinely original and drive a complete, field-independent asymptotic collapse across all finite graphs and orders (Theorem 2); combining Bukh–Cox's integer recurrence, the modular binary-cube cover, and field-independent tensor collapse yields exact finite-power scalar and tensor fitting ranks for all $C_n^{\boxtimes k}$ with $2^k \mid (n+1)$ (ruling out fitting searches on $C_7^{\boxtimes 2}, C_7^{\boxtimes 3}$ over every field); and Theorem 4 cleanly extends single-letter slice-rank obstructions to arbitrary blocklengths $k \ge 1$ and arbitrary cut-weighted quantum functionals. Both support-hypothesis boundaries and the axiomatic CVZ interface scope are stated transparently in Sections I-B, V, and VI.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration (`InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier.*`) | Verdict |
|---|---|---|
| Definition~\ref{def:cvz-interface} (CVZ upper quantum-functional interface) | `Bipartition`, `QuantumWeights`, `firstWeight`, `CVZUpper`, `quantumFittingValue` | `MATCH` |
| Theorem~\ref{thm:leg-elim} (leg elimination, exact large-field reduction, finite-field descent) | `enoughScalars_infinite`, `enoughScalars_finite`, `minrank_le_partitionRank`, `minFittingRanks_eq_minrank`, `minrank_le_degree_mul_partitionRank` | `MATCH` |
| Theorem~\ref{thm:asymptotic-collapse} (per-tensor rate, unregularized/regularized collapse, CVZ quantum-functional collapse) | `minrankRate_le_partition_liminf`, `minrankRate_le_slice_liminf`, `tendsto_minFittingRanks`, `optimized_asymptotic_fittingRanks`, `quantumFittingValue_bounds`, `tendsto_quantumFittingValue` | `MATCH` |
| Lemma~\ref{lem:diag-recurrence} (diagonal-block recurrence & odd-cycle lower bound) | `minrank_strongProd_ge_fractional`, `fractionalMinrank_oddCycle_ge`, `minrank_oddCycle_recurrence`, `minrank_oddCyclePower_scaled_ge` | `MATCH` |
| Lemma~\ref{lem:modular-cover} (modular binary-cube cover in divisibility regime) | `modularCubeStart`, `modularCubeCover`, `minrank_cyclePower_le_modular` | `MATCH` |
| Theorem~\ref{thm:odd-cycles} (odd-cycle barrier, exact divisible-power ranks, $C_7^{\boxtimes 2}=14$, $C_7^{\boxtimes 3}=49$) | `oddCycle_barrier`, `oddCycle_tensor_barriers`, `oddCycle_divisiblePower_ranks`, `cycle7_square_ranks`, `cycle7_cube_ranks`, `lovaszTheta_oddCycle`, `lovaszTheta_oddCycle_lt_half` | `MATCH` |
| Definition~\ref{def:hashing-interface} (hashing support & entangled-pair functional interface) | `SeparatedVanishing`, `hashInput`, `RepeatedWordSupport`, `entangledPair`, `CutWeights`, `CutWeights.cross`, `HashingFunctional`, `singletonCutWeights`, `singletonCutWeights_cross` | `MATCH` |
| Theorem~\ref{thm:hashing-barrier} (blocklength-uniform $2/q$ hashing barrier & $q=3,4$ strict inequalities) | `hashing_entangled_restriction`, `exists_cross_ge`, `hashing_barrier`, `hashing_singleton_barrier`, `hashing_ternary_strict`, `hashing_quaternary_strict` | `MATCH` |
| Lemma~\ref{lem:scalar-descent} (finite-extension scalar descent $\Hmin_{\F}(G) \le b\,\Hmin_K(G)$) | `minrank_le_extension_degree_mul` | `MATCH` |
| Lemma~\ref{lem:det-cover} (deterministic fractional-cover rounding on cycle powers) | `cyclePower_has_cover_log` (clique-partition coloring built internally from greedy binary-cube translate cover via `FractionalCover.exists_coloring`) | `MATCH` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL / source | Equations / theorems checked |
|---|---|---|---|
| Shannon (1956) | Published journal record (`doi:10.1109/TIT.1956.1056798`) | `https://doi.org/10.1109/TIT.1956.1056798` | Zero-error capacity definition |
| Christandl, Vrana & Zuiddam (2023) | Published journal version (`J. Amer. Math. Soc.`) + arXiv v3 | `https://pure.uva.nl/ws/files/116323867/Universal_points_in_the_asymptotic_spectrum_of_tensors.pdf` | Def. 3.14, Lem. 3.17, Thm. 3.24, Thm. 3.30, Thm. 5.3, Cor. 5.7 ($F^\theta$ upper vs. $F_\theta$ lower notation) |
| Zuiddam (2019) | arXiv author copy (`arXiv:1807.00169`) | `https://arxiv.org/abs/1807.00169` | Asymptotic spectrum of graphs and Shannon capacity duality |
| Bukh & Cox (2019) | Author preprint (`arXiv:1802.00476`) | `https://arxiv.org/pdf/1802.00476` | Thm. 3, Prop. 4 (fractional Haemers bound & diagonal-block argument) |
| Lovász (1979) | Published journal PDF | `https://people.orie.cornell.edu/miketodd/orie6327/lovshannon.pdf` | Cor. 5 (odd-cycle $\vartheta(C_n)$ formula) |
| Haemers (1979, 1981) | Proceedings PDF + IEEE bibliographic record | `https://www.researchgate.net/profile/Willem-Haemers/publication/238126189_An_upper_bound_for_the_Shannon_capacity_of_a_graph/links/545a2f360cf26d5090ad70ff/An-upper-bound-for-the-Shannon-capacity-of-a-graph.pdf` | pp. 267–268 (fitting-matrix bound; 1979 IEEE note checked via record) |
| Tao & Sawin (2016); Naslund (2020) | Author blog / `arXiv:1701.04475` | `https://arxiv.org/abs/1701.04475` | Defs. 3–4 (slice rank & partition rank) |
| Costa & Dalai (2021); Dalai, Guruswami & Radhakrishnan (2020) | `arXiv:1905.07355` & verified journal PDF | `https://arxiv.org/abs/1905.07355` | Single-letter trifference/hashing slice-rank gap $\frac{q}{(q-1)^{(q-1)/q}}$; Thm. 3 ($R_4 \le 6/19$) |
| McEliece & Taylor (1973); Bollobás, Janson & Riordan (2011); Bogdanov et al. (2022); Barnes & Jaffe (2026) | `arXiv:0910.3815`, `arXiv:2112.12202`, `arXiv:2608.16883`, journal records | `https://arxiv.org/abs/2608.16883` | Thm. 3.1 / Cor. 3.2 (BJR); Thm. 1.1 (BJ); torus cube-covering benchmarks |

## Round-by-Round Review Log

### Round 1 (2026-12-06, `gemini-neon`)
- Drafted standalone Full-Paper Preprint aligned with `lean/InfoTheory/PaperProofs/HaemersQuantumFunctionalBarrier.lean` and its 14 support modules; compiled cleanly with 0 errors and 0 warnings.

### Round 2 (2026-12-06, fresh-context adversarial referee)
- Independent fresh-context referee unfolded all 15 Lean modules and audited every proof step, notation choice, and reference, flagging 7 blocking items and 6 polish items.
- **All blocking and polish items resolved in Round-2 revision:**
  1. **Abstract:** Trimmed to $\le 250$ words and corrected odd-cycle attribution (scalar rate from Bukh–Cox + clique covering; tensor/QF collapse from Theorem 2).
  2. **CVZ23 notation:** Switched $F_\theta \to F^\theta$ for upper quantum functionals throughout and added the singleton-weight coincidence remark.
  3. **Lemma 1 proof:** Formally defined $\Hf{\F}(G)$ and replaced the vague parenthetical with the exact 4-line subspace-intersection proof matching `CycleLower.lean:183–238` (explicitly showing where $n \ge 5$ enters).
  4. **Definition 2(3):** Added $i \neq j$ guards to both the singleton crossing formula and the entangled-pair axiom, and specified finiteness of $I$.
  5. **Lemma 4:** Reconciled $n \ge 3$ with Section II and replaced the backwards inequality sentence with the direct $U_m \le n^k e^{-m(2/n)^k} \le e^{-1} < 1 \implies U_m = 0$ decay proof matching `FractionalColoring.lean:168–186`.
  6. **Prior art & scope:** Removed misattributed `CFTZ22` entry, added Costa–Dalai's exact single-letter gap $\frac{q}{(q-1)^{(q-1)/q}}$ in Section I & Table 1, distinguished `RepeatedWordSupport` from diagonal-only support in Section V, and refined trifference/DGR phrasing.
  7. **Polish (#8–#13):** Replaced undefined $\calQ_d^\infty(G)$ in Table 1, added subscript $d$ in Section I-A and Section II-A, noted $T_M^{\otimes j} = T_{M^{\otimes j}}$ in Theorem 2's proof, stated $L_i$ cleanly on basis vectors $e_w$, and sharpened Open Question (1) around independent-set-vanishing tensors.
- Re-stamped validation date (`December~6, 2026`), recompiled, and re-verified clean with `check_papers.py --compile haemers-quantum-functional-barrier` (0 errors, 0 warnings, 0 overfull hboxes). Promoted to **Verified Full-Paper Preprint** (`t-it-ready`, `full-paper`).
