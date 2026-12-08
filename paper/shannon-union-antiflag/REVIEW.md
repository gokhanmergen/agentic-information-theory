---
paper: shannon-union-antiflag
editorial_status: t-it-ready
verified: 2026-12-07
paper_type: note
human_contributors: []
target_venue: "Note Preprint"
category: zero-error
review_rounds: 2
last_reviewed: 2026-12-07
verdict_summary: "Verified Note Preprint (Round 2, 2026-12-07): all numbered results—m-fold quantitative water-filling union-product bounds, pointwise uniform boundedness equivalence, cohomomorphism-universality and exact Lovasz theta of projective antiflag graphs A_{r,q}, two-walk representation theorem, and certified C=6 (41; 13) and C=7 (63; 6*sqrt(7)) witnesses—are kernel-verified in Lean 4; all 5 blocking Round 2 prose/Lean-gate/primary-source findings resolved; 4-axis scores 5/3/3/4."
next_steps: "Verified; coordinator Lean 4 build, standard-axiom guard (151 public theorems across all 17 modules), and leanchecker replays verified (2026-12-07). Open directions: Alon's C=3 uniform boundedness problem and closing the threshold gap C in (2,6)."
tags: [shannon-capacity, lovasz-theta, haemers-minrank, disjoint-union, strong-product, projective-antiflag, strongly-regular-graphs]
---

# Peer Review & Editorial Ledger: `shannon-union-antiflag`

## Editorial Verdict

- **Status:** `Verified Note Preprint` (`t-it-ready`, `paper_type: note`, verified 2026-12-07 after Pass 2 fresh-context adversarial referee review and resolution of all 5 blocking items)
- **Preprint category:** `Note Preprint` — delivers a sharp exact extremal Lovász theta formula over fixed finite-field minrank (Theorems 2–3), an elementary method-of-types $m$-fold water-filling union–product comparison sharpening Lavi–Sason (2026) Theorem 7.2 for unequal capacities (Theorem 1), and new explicit symmetric superadditivity/supermultiplicativity witnesses at $C=6$ and unpadded $C=7$ (Theorem 4). Because Alon's uniform boundedness question at $C=3$ and the threshold gap $C\in(2,6)$ remain open, the manuscript is honestly positioned as a **Verified Note Preprint** rather than a Full Paper.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, post-revision):**
  - **Correctness & Rigor:** `5/5` (all numbered lemmas, propositions, theorems, and corollaries match kernel-verified Lean 4 proofs with zero `sorry`/custom axioms; all Round 2 prose-proof defects and quantifier mismatches repaired)
  - **Originality & Technical Novelty:** `3/5` (clean SDP-free extremal $\vartheta(A_{r,q})$ theorem, non-uniform $m$-fold water-filling sharpening, and lowered $C=6$ witness)
  - **Significance & Scope:** `3/5` (sharp benchmarks and structural minrank–theta obstruction on Alon's problem; narrower than a full resolution)
  - **Clarity, Conciseness & Exposition:** `4/5` (tight, self-contained IEEEtran Note with zero repository leakage and exact primary-source positioning)
- **Standalone compliance:** Zero repository leakage verified; `python3 scripts/check_papers.py --compile shannon-union-antiflag --strict-bib` passes with `0 errors, 0 warnings, 0 overfull hboxes`.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* referee could object that: (1) the paper motivates itself via Alon's 1998 uniform boundedness problem yet leaves $C=3$ and $C\in(2,6)$ open, combining three distinct elementary toolkits (method of types, finite projective incidence geometry, and strongly regular graphs); (2) the qualitative union–product equivalence is known (Zuiddam 2019; elementary proof in Schrijver 2023), the symmetric $\ell$-fold lower bound $\ell P^{1/\ell}\le U$ was recently proved elementarily by Lavi–Sason (2026, Thm. 7.2), and Proposition 1 recovers Lovász's eigenvalue bound in the symmetric-eigenvalue ($\lambda=\mu$) SRG case on classical graphs ($\mathrm{NO}_5^-(3)$ and $\mathrm{Sp}(6,2)$); and (3) the initial Pass 1 draft contained careless prose-proof errors ($S_5$ vectors in Theorem 4(1) and a false limit in Lemma 1(4)).

**Why the objection is overcome for a Verified Note Preprint:** All Pass 1 prose defects and primary-source inaccuracies have been repaired and re-verified against the Lean kernel. While the multi-theme scope and unresolved $C=3$ question rule out a Full Paper (`Novelty = 3/5`, `Significance = 3/5`), the three results meet the **Note Preprint** bar squarely: Theorem 2 + Theorem 3 settle the exact reverse minrank–theta extremal problem over every $\mathbb{F}_q$ and $r\ge 2$ via an unusually clean SDP-free construction; Theorem 1 strictly sharpens Lavi–Sason Theorem 7.2 whenever $\max_i a_i > t$ and supplies a matching quantitative upper bound; and Theorem 4 lowers the explicit symmetric threshold from $C=7$ (padded Schläfli) to $C=6$ and improves $C=7$ without padding.

## Paper-to-Lean Verification Map (§1.6)

All Lean declarations reside in `InfoTheory.PaperProofs.ShannonUnionProductAntiflag` (and `ShannonUnionProductAntiflagSupport/*`), verified by the coordinator with `lake build`, `lake env leanchecker` across all 17 modules, and the closing `run_cmd` standard-axiom guard (`propext`, `Classical.choice`, `Quot.sound` only; 151 public theorems checked).

| Stated result in `main.tex` | Backing Lean declaration | Verdict |
|---|---|---|
| Lemma 1(1), cohomomorphism monotonicity of $\Theta$ and $\vartheta$ | `capacity_mono_nonadj`, `theta_mono_nonadj` | `MATCH` |
| Lemma 1(2), Haemers minrank bound & fitting-factor bound | `le_shannonCapacity`, `indep_le_haemers`, `capacity_le_haemers`, `capacity_le_of_fitting_factor` | `MATCH` |
| Lemma 1(3), Fekete limit, strong powers, product supermultiplicativity | `log_indep_root_tendsto`, `capacity_strongPower`, `product_capacity_ge_prod` | `MATCH` |
| Lemma 1(4), union-power sum & $\alpha(G)+\Theta(H)\le \Theta(G\sqcup H)$ | `indep_union_power_eq_sum`, `union_capacity_ge_indep_add` | `MATCH` |
| Lemma 2, scalar water-filling existence & optimality | `exists_water_level`, `water_level_minimizes_sum` | `MATCH` |
| Theorem 1, $m$-fold two-sided water-filling bounds & product-from-union bound | `union_product_water_filling`, `water_filling_union_lower`, `union_capacity_le_sum_add_max`, `product_capacity_ge_union_bound` | `MATCH` |
| Corollary 1, binary sandwich $2\sqrt{\Theta(G\boxtimes H)}\le\Theta(G\sqcup H)\le 2\Theta(G\boxtimes H)$, $4\alpha(G\boxtimes H)\le \Theta(G\sqcup H)^2$, pointwise uniform boundedness equivalence | `twice_sqrt_product_le_union`, `four_mul_indep_le_union_sq`, `capacity_union_le_twice_product`, `uniform_boundedness_equiv_at`, `uniform_boundedness_equiv` | `MATCH` |
| Theorem 2, projective antiflag universality & $\alpha=\Theta=\minrk=r$ | `antiflag_map_of_fitting_factor`, `antiflag_universal`, `antiflag_exact_parameters` | `MATCH` |
| Lemma 3, regular PSD certificate for $\vartheta(G)\ge \rho$ | `theta_ge_of_regular_psd` | `MATCH` |
| Theorem 3, exact $\vartheta(A_{r,q})$ & extremal $\max_{\minrk_{\mathbb{F}_q}(G)\le r}\vartheta(G) = \vartheta(A_{r,q})$ | `crossGram_posSemidef`, `antiflag_theta_upper`, `antiflag_theta_geometric`, `antiflag_theta_exact`, `theta_le_antiflag_of_minrank_le`, `theta_le_of_minrank_le` | `MATCH` |
| Proposition 1, two-walk orthonormal representation bound | `theta_le_of_two_walks` | `MATCH` |
| Theorem 4(1), $C=6$ padded orthogonal witness ($41 > 36$, $13 > 12$) | `orthogonal_capacity_le`, `orthogonal_padded_capacity_le`, `orthogonal_complement_theta_le`, `orthogonal_padded_product_indep_ge`, `threshold_six_product`, `threshold_six_union` | `MATCH` |
| Theorem 4(2), $C=7$ unpadded symplectic witness ($63 > 49$, $6\sqrt{7} > 14$) | `symplectic_capacity_le`, `symplectic_complement_theta_le`, `symplectic_product_indep_ge`, `threshold_seven_product`, `threshold_seven_union` | `MATCH` |

## Primary-Source Literature Verification Log (§1.3)

| Reference | Version inspected | URL / source | Checked claims / equations |
|---|---|---|---|
| Lavi & Sason (2026) | arXiv:2509.24600v3 (HTML; published *AIMS Math.* 11(1):2747–2796, DOI `10.3934/math.2026111`) | `https://arxiv.org/html/2509.24600v3` | Section 7, Theorem 7.2, eqs. (218)–(224): elementary balanced multinomial proof of $\Theta(G_1\boxtimes\cdots\boxtimes G_\ell)\le(\Theta(G_1+\cdots+G_\ell)/\ell)^\ell$; equality conditions |
| Schrijver (2023) | arXiv:2204.06853 (published *Indag. Math.* 34(1):37–41) | `https://arxiv.org/abs/2204.06853` | Abstract & main theorem: elementary proof of binary equivalence $\Theta(G\sqcup H)>\Theta(G)+\Theta(H)\iff \Theta(G\boxtimes H)>\Theta(G)\Theta(H)$ avoiding Kadison–Dubois duality |
| Haviv (2018) | *APPROX/RANDOM 2018*, LIPIcs vol. 116, art. 13, pp. 13:1–13:15 | `https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX-RANDOM.2018.13` | Constant $\vartheta(G)$ with polynomial $\minrk_{\mathbb{F}_p}(G)\ge n^\delta$ over prime-order fields |
| Wigderson & Zuiddam (2026) | *Bull. Amer. Math. Soc.* 63(2):199–331 | Published AMS/IAS bibliographic record | Asymptotic spectra survey and Strassen duality for graph capacity |
| Shannon (1956), Lovász (1979), Haemers (1979), Alon (1998) | Classical primary journal articles | Standard foundational definitions | $\Theta(G)$, orthonormal-rep $\vartheta(G)$, $\minrk_{\mathbb{F}}(G)$ & Schläfli witness, Alon's union disproof & §5 boundedness question |
| Brouwer & Van Maldeghem (2022) | *Strongly Regular Graphs*, Cambridge Univ. Press | Standard reference monograph | Classical parameters of $\mathrm{NO}_5^-(3)=\mathrm{srg}(36,15,6,6)$ and symplectic $\mathrm{Sp}(6,2)$ / $\mathrm{srg}(63,32,16,16)$ |

## Round-by-Round Review Log

### Round 1 (2026-12-07, drafting pass)
- Drafted standalone `main.tex`, `references.bib`, and `README.md` from the kernel-verified `ShannonUnionProductAntiflag` Lean suite (adding `theta_mono_nonadj`, `theta_le_antiflag_of_minrank_le`, and `theta_le_of_minrank_le` in `ThetaCertificate.lean` / `AntiflagTheta.lean`).

### Round 2 (2026-12-07, independent fresh-context adversarial referee)
- **Initial Round 2 scores (pre-fix):** Correctness `3/5` (5 blocking items), Novelty `3/5`, Significance `3/5`, Exposition `3/5`.
- **Blocking findings identified and resolved in full:**
  1. **Theorem 4(1) $S_5$ vectors (`main.tex` L462):** Replaced the erroneous prose vectors with the actual Lean-verified vectors $(1,1,0,0,0), (1,0,1,0,0), (1,0,0,1,0), (1,0,0,0,1), (1,1,1,1,1)$ matching `independentOrthogonalPoints = {18,16,14,12,19}` in `FiniteArithmetic.lean` (norm $2\pmod 3$ and pairwise dot products $1$ or $2\pmod 3$ by inspection).
  2. **Lemma 1(4) proof (`main.tex` L136):** Removed the invalid $(a^k+b)^{1/k}\to a+\Theta(H)$ limit and replaced it with the exact binomial-sum proof matching `UnionSingleton.lean` ($\alpha(H^{\boxtimes j})\ge c^{-1} r^j \implies \alpha((G\sqcup H)^{\boxtimes n})\ge c^{-1}(a+r)^n$).
  3. **Theorem 1 lower-bound proof (`main.tex` L190–205):** Closed the $0 < c_i - m < N_0$ gap via the uniform additive-loss bound $\ln\alpha(G_i^{\boxtimes k})\ge k(\ln a_i-\varepsilon)-C$ for all $k\ge 0$ (matching `log_indep_lower_with_loss` in `WaterFilling.lean`) and explicitly took $\varepsilon\downarrow 0$.
  4. **Corollary 1 pointwise quantifier match (§1.6):** Formalized `uniform_boundedness_equiv_at (C : ℝ)` in `UnionUpper.lean`, added all 23 headline declarations to the `required` list in `ShannonUnionProductAntiflag.lean`, and re-verified `lake build` + `leanchecker`.
  5. **Primary-source inspection of Lavi–Sason (2026) (§1.3):** Directly inspected `https://arxiv.org/html/2509.24600v3` Section 7, Theorem 7.2, eqs. (218)–(224), corrected `main.tex` to credit Lavi–Sason's elementary balanced-multinomial proof of $\ell P^{1/\ell}\le U$, and sharpened our positioning (Theorem 1 strictly improves $\ell P^{1/\ell}$ whenever $\max_i a_i > t$ and supplies the reverse bound).
- **Non-blocking polish also applied:** Clarified $\mathrm{PG}(-1,\mathbb{F})=\emptyset$ at $r=0$, replaced "axiom of choice" with "Zorn's lemma" in Remark 1, noted $k=0$ in Lemma 1(3), connected Proposition 1 to Lovász's $\lambda=\mu$ eigenvalue bound, and explained the padded Schläfli ($60$, $1+6\sqrt{6}$) and $C=6$ ($13 > 2\sqrt{41}$) numbers in Section I.
- **Post-revision scores:** Correctness `5/5`, Novelty `3/5`, Significance `3/5`, Exposition `4/5` — promoted to **Verified Note Preprint** (`t-it-ready`, `paper_type: note`).
