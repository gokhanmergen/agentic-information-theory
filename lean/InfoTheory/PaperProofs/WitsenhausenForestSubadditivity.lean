import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.PaleyBounds
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Schrijver
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.TransitiveRatio
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.OneSided
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.StrongSquare
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.CaterpillarRate
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.CubicSpectrum
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.TransitiveFractional
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.CoordinateCeiling
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Minrank
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Theta
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.RegularizedEntropy
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.CliqueIteration
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.EulerCapacity
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.ScheduleCapacity
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Caterpillar
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Cluster
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Hyperforest
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Perfect
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Transitive
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.ForestRealization
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.PentagonCeiling

/-!
# Lean proofs for "Witsenhausen forest subadditivity" (`paper/witsenhausen-forest-subadditivity`)

Kernel-checked proofs of the load-bearing finite and `H̄` statements of the manuscript, stated
against the repository's frozen definitions `strongPower`, `indepNumber`, `IsIndepSet`
(`Core/ZeroError.lean`) and `graphUnion`, `iidProb`, `coEntropyBlock`, `coEntropyLimsup`,
`complementaryGraphEntropy` (`Problems/GraphEntropySubadditivity.lean`).

| paper | Lean |
|---|---|
| Thm 1(a), any `s` (set form, eq. (block-fact)) | `theorem1a` |
| Thm 1(a), pairwise form; `s = 2` with `graphUnion` | `theorem1a_pair`, `theorem1a_union` |
| Thm 1(b), any `s` (set form; pairwise form) | `theorem1b`, `theorem1b_pair` |
| Thm 1(c), eq. (euler-budget) | `theorem1c` |
| Lemma 1, complementary graph entropy as a strong-power infimum and limit | `complementaryGraphEntropy_eq_kornerStrongRateInf` |
| Proposition 1, universal theta and minrank bounds | `theta_compl_union_barriers`, `haemersMinrank_compl_union_le` |
| Thm 6(c), exact Schrijver theta and three-factor ceiling | `pentagon_orPower_schrijverTheta`, `pentagon_orCube_strongSquare_bound` |
| Thm 5, exact denominators, finite-block ratios, and asymptotic bound | `theorem5_fractional_ratio`, `theorem5_integral_ratio`, `theorem5_paley_asymptotic_ratios`, `theorem5_paley101` |
| Thm 6(a), universal coordinate-factorized ceiling | `theorem6a_card`, `coordinateFactorized_cover_lower`, `coordinateFactorized_rpow_le` |
| Vertex-transitive fractional quotient and rate identity | `fractionalChromatic_eq_card_div_indepNumber`, `transitiveRateIdentity_proved` |
| Corollary 3 and Theorem 5, even powers of a self-complementary vertex-transitive graph | `self_complementary_transitive_powers`, `fractionalChromatic_even_self_complementary` |
| Eq. (r0-frac), fractional-rate infimum and limit | `witsenhausenRate_eq_fractionalInf`, `fractionalBlockRate_tendsto_witsenhausenRate` |
| Thm 2(a), arbitrary finite-support laws | `theorem2a_euler_rate` |
| Thm 3(a), `α(F) = 2` | `theorem3a_alpha` |
| Thm 3(a), `α(F^{⊠2}) = 5` (upper bound by Ramsey, no computer search) | `theorem3a_alpha_sq` |
| Thm 3(a), `α(F^{⊠3}) ≥ 13` | `theorem3a_alpha_cube_ge` |
| (replaces Thm 3(a)'s clique search) `α(G) ≤ 2 → α(G^{⊠2}) ≤ 5` | `ramsey_alpha_sq_le_five` |
| Thm 3(b), least adjacency eigenvalue and exact theta formula | `cubic_least_adjacency_eigenvalue`, `cubic_theta_eq` |
| Thm 3(c), strict caterpillar separation | `theorem3_caterpillar_separation`, `cubic_log_card_div_theta_le_rate` |
| Thm 3, `H₀ = {x³ : x ≠ 0}` and `H₁ ∪ H₂ = 2H₀ ∪ 4H₀` | `theorem3_cubicResidues`, `theorem3_diffs` |
| Cor 1, eq. (one-sided-hbar), `H̄(F ∪ G) ≤ H(F) + H̄(G)` | `corollary1_hbar` |
| Cor 1, eq. (one-sided-hbar), `H̄(F ∪ G) ≤ H̄(F) + H(G)` | `corollary1_hbar'` |
| Cor 1, colouring form `H̄(F ∪ G) ≤ log₂ m + H̄(G)` | `corollary1_hbar_coloring` |
| `H̄(G, P) ≤ H(G, P)` (used in the proof of Cor 2) | `hbar_le_korner` |
| Cor 3, strong-square bounds and consequences | `corollary3_chromatic`, `corollary3_entropy`, `corollary3_capacity`, `corollary3_self_complementary_capacity` |
| Cor 1, one-sided unweighted bound and tightness instances | `corollary1_rate`, `corollary1_rate_of_tight`, `rate_tight_of_perfect`, `rate_tight_of_bipartite`, `rate_tight_of_kneser` |
| Cor 1, eq. (one-sided-hbar), single-letter entropy | `corollary1_singleLetter` |
| Cor 2, all graphs and input distributions in the statement | `corollary2` |
| Cor 2, instances `χ(F)θ(F) = |V|`, `P` uniform, `G` arbitrary | `corollary2_uniform_instance` |
| Cor 2, cluster graphs `s·K_a` (instances of the frozen `Statement`) | `statement_instance_cluster`, `hbar_cluster_uniform` |
| Cor 2, balanced complete multipartite graphs | `statement_instance_multipartite`, `hbar_multipartite_uniform` |
| Cor 2 proof, parenthetical claim (**false**): counterexample `C₅`, `{(0,0),(1,2)}` | `corollary2_proof_claim_counterexample` |

`H(F, P)` here is `kornerOpEntropy`, Körner's 1973 operational definition (typical-set colourings
of co-normal powers `F^{∨t}`); its equality with the `min I(X;W)` formula is Körner's theorem,
represented as an explicit cited hypothesis in `corollary1_singleLetter` and `corollary2`.
`corollary2` uses CKLMS entropy splitting as an explicit cited hypothesis. The mixed-entropy
bound is proved through the complete-graph AEP converse and the coding identity. The original proof's false parenthetical is separately refuted. In Theorem 1 the partitions `𝒫ⱼ` are the
fibres of labellings `b j : Fin K → ι` and the incidence graph is `incGraph b`.
Theorem 2(c) uses the finite forest schedule and rounded block counts at lengths
`K + 1`. The manuscript review records the exact coverage of all other results.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.GraphEntropySubadditivity

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

/-! ## Theorem 1 (Berge-hyperforest characterization) -/

/-- **Theorem 1(a)** (sufficiency, arbitrary `G₁, …, Gₛ`): if `𝓘(𝓗)` is acyclic, every
block-factorized set `S({I_{j,B}})` with `I_{j,B} ∈ 𝓘(Gⱼ^{⊠|B|})` is independent in
`(G₁ ∪ ⋯ ∪ Gₛ)^{⊠K}`. -/
theorem theorem1a {V ι : Type*} {K s : ℕ} [DecidableEq ι] [Finite ι] (G : Fin s → SimpleGraph V)
    (b : Fin s → Fin K → ι) (hacyc : (incGraph b).IsAcyclic)
    (I : ∀ (j : Fin s) (i : ι), Finset (Fin (Fintype.card {k // b j k = i}) → V))
    (hI : ∀ j i, IsIndepSet (strongPower (G j) _) (I j i)) :
    ∀ u ∈ blockFactorized b I, ∀ v ∈ blockFactorized b I,
      ¬ (strongPower (⨆ j, G j) K).Adj u v :=
  hyperforest_sufficiency G b hacyc I hI

/-- **Theorem 1(a)**, pairwise form: blockwise "equal or separated" pairs are non-adjacent. -/
theorem theorem1a_pair {V ι : Type*} {K s : ℕ} [Finite ι] (G : Fin s → SimpleGraph V)
    (b : Fin s → Fin K → ι) (hacyc : (incGraph b).IsAcyclic) (u v : Fin K → V)
    (hblock : ∀ j i, (∃ k, b j k = i ∧ u k ≠ v k) →
      ∃ k, b j k = i ∧ u k ≠ v k ∧ ¬ (G j).Adj (u k) (v k)) :
    ¬ (strongPower (⨆ j, G j) K).Adj u v :=
  hyperforest_pair G b hacyc u v hblock

/-- **Theorem 1(a)** for `s = 2` (`𝓕`, `𝓖` given by labellings `bF`, `bG`), stated with the
frozen `graphUnion F G`. -/
theorem theorem1a_union {V ι : Type*} {K : ℕ} [Finite ι] (F G : SimpleGraph V)
    (b : Fin 2 → Fin K → ι) (hacyc : (incGraph b).IsAcyclic) (u v : Fin K → V)
    (hF : ∀ i, (∃ k, b 0 k = i ∧ u k ≠ v k) → ∃ k, b 0 k = i ∧ u k ≠ v k ∧ ¬ F.Adj (u k) (v k))
    (hG : ∀ i, (∃ k, b 1 k = i ∧ u k ≠ v k) → ∃ k, b 1 k = i ∧ u k ≠ v k ∧ ¬ G.Adj (u k) (v k)) :
    ¬ (strongPower (graphUnion F G) K).Adj u v := by
  have h := hyperforest_pair ![F, G] b hacyc u v (fun j => by
    fin_cases j
    · exact hF
    · exact hG)
  have heq : (⨆ j, ![F, G] j) = graphUnion F G := by
    rw [iSup_pair_eq_graphUnion]; ext x y; rfl
  rwa [heq] at h

/-- **Theorem 1(b)** (necessity, graphs with private edges). -/
theorem theorem1b {V ι : Type*} {K s : ℕ} [DecidableEq ι] (G : Fin s → SimpleGraph V)
    (b : Fin s → Fin K → ι)
    (hpriv : ∀ j, ∃ x y, (G j).Adj x y ∧ ∀ ℓ, ℓ ≠ j → ¬ (G ℓ).Adj x y)
    (h : ∀ I : ∀ (j : Fin s) (i : ι), Finset (Fin (Fintype.card {k // b j k = i}) → V),
      (∀ j i, IsIndepSet (strongPower (G j) _) (I j i)) →
      ∀ u ∈ blockFactorized b I, ∀ v ∈ blockFactorized b I,
        ¬ (strongPower (⨆ j, G j) K).Adj u v) :
    (incGraph b).IsAcyclic :=
  hyperforest_necessity G b hpriv h

/-- **Theorem 1(b)**, pairwise form. -/
theorem theorem1b_pair {V ι : Type*} {K s : ℕ} (G : Fin s → SimpleGraph V)
    (b : Fin s → Fin K → ι)
    (hpriv : ∀ j, ∃ x y, (G j).Adj x y ∧ ∀ ℓ, ℓ ≠ j → ¬ (G ℓ).Adj x y)
    (h : ∀ u v : Fin K → V, (∀ j i, (∃ k, b j k = i ∧ u k ≠ v k) →
      ∃ k, b j k = i ∧ u k ≠ v k ∧ ¬ (G j).Adj (u k) (v k)) →
      ¬ (strongPower (⨆ j, G j) K).Adj u v) :
    (incGraph b).IsAcyclic :=
  hyperforest_necessity_pair G b hpriv h

/-- **Theorem 1(c)**, eq. (euler-budget), in the subtraction-free form
`s·K + 1 ≤ K + ∑ⱼ |𝒫ⱼ|` (equivalently `∑ⱼ ∑_{B ∈ 𝒫ⱼ} (|B| - 1) ≤ K - 1`). -/
theorem theorem1c {ι : Type*} {K s : ℕ} [DecidableEq ι] (b : Fin s → Fin K → ι)
    (hacyc : (incGraph b).IsAcyclic) (hK : 0 < K) :
    s * K + 1 ≤ K + ∑ j, (Finset.univ.image (b j)).card :=
  euler_budget b hacyc hK

/-! ## Theorem 3(a) -/

/-- **Theorem 3**: `H₀ = {1, 5, 8, 12}` is the set of nonzero cubes in `ℤ₁₃`. -/
theorem theorem3_cubicResidues :
    cubicResidues = (Finset.univ.filter (· ≠ 0)).image (fun x : ZMod 13 => x ^ 3) :=
  cubicResidues_eq

/-- **Theorem 3**: the connection set of `F` is `H₁ ∪ H₂ = 2H₀ ∪ 4H₀ = {2,3,4,6,7,9,10,11}`. -/
theorem theorem3_diffs : cubicFDiffs = {2, 3, 4, 6, 7, 9, 10, 11} := cubicFDiffs_eq

/-- **Theorem 3(a)**: `α(F) = 2`. -/
theorem theorem3a_alpha : indepNumber cubicF = 2 := indepNumber_cubicF

/-- **Ramsey bound** used for Theorem 3(a): every graph with `α(G) ≤ 2` has `α(G^{⊠2}) ≤ 5`. -/
theorem ramsey_alpha_sq_le_five {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : indepNumber G ≤ 2) : indepNumber (strongPower G 2) ≤ 5 :=
  indepNumber_strongPower_two_le_five_of_le_two G h

/-- **Theorem 3(a)**: `α(F^{⊠2}) = 5`. -/
theorem theorem3a_alpha_sq : indepNumber (strongPower cubicF 2) = 5 := indepNumber_cubicF_sq

/-- **Theorem 3(a)**: `α(F^{⊠3}) ≥ 13`, witnessed by `L = {(c, 2c, 4c)}`. -/
theorem theorem3a_alpha_cube_ge : 13 ≤ indepNumber (strongPower cubicF 3) :=
  thirteen_le_indepNumber_cubicF_cube

/-! ## Corollary 1, eq. (one-sided-hbar) -/

/-- **Corollary 1, eq. (one-sided-hbar)**, first term: `H̄(F ∪ G, P) ≤ H(F, P) + H̄(G, P)`. -/
theorem corollary1_hbar {V : Type*} [Fintype V] [Nonempty V] (F G : SimpleGraph V)
    (P : ProbDist V) :
    complementaryGraphEntropy (graphUnion F G) P ≤
      kornerOpEntropy F P + complementaryGraphEntropy G P :=
  coEntropy_union_le_kornerOp_add F G P

/-- **Corollary 1, eq. (one-sided-hbar)**, second term: `H̄(F ∪ G, P) ≤ H̄(F, P) + H(G, P)`. -/
theorem corollary1_hbar' {V : Type*} [Fintype V] [Nonempty V] (F G : SimpleGraph V)
    (P : ProbDist V) :
    complementaryGraphEntropy (graphUnion F G) P ≤
      complementaryGraphEntropy F P + kornerOpEntropy G P :=
  coEntropy_union_le_add_kornerOp F G P

/-- **Corollary 1**, colouring form: `H̄(F ∪ G, P) ≤ log₂ m + H̄(G, P)` for a proper
`m`-colouring of `F`. -/
theorem corollary1_hbar_coloring {V : Type*} [Fintype V] [Nonempty V] (F G : SimpleGraph V)
    (P : ProbDist V) {m : ℕ} (hm : 0 < m) (c : V → Fin m) (hc : ∀ x y, F.Adj x y → c x ≠ c y) :
    complementaryGraphEntropy (graphUnion F G) P ≤ log2 m + complementaryGraphEntropy G P :=
  coEntropy_union_le_log2_coloring_add F G P hm c hc

/-- `H̄(G, P) ≤ H(G, P)`, operational forms. -/
theorem hbar_le_korner {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (P : ProbDist V) : complementaryGraphEntropy G P ≤ kornerOpEntropy G P :=
  coEntropy_le_kornerOp G P

/-! ## Corollary 2, certified special family -/

/-- **Corollary 2, special family**: if `F` has a proper `m`-colouring and a cover by `s` cliques
with `m·s ≤ |V|`, then `H̄(F, Unif) = log₂ m` and `H̄(F ∪ G, Unif) ≤ H̄(F, Unif) + H̄(G, Unif)`
for every graph `G`. -/
theorem corollary2_uniform_instance {V : Type*} [Fintype V] [Nonempty V] (F G : SimpleGraph V)
    {m s : ℕ} (hm : 0 < m) (c : V → Fin m) (hc : ∀ x y, F.Adj x y → c x ≠ c y)
    (q : V → Fin s) (hq : ∀ x y, x ≠ y → q x = q y → F.Adj x y)
    (hcard : m * s ≤ Fintype.card V) :
    complementaryGraphEntropy F ProbDist.uniform = log2 (m : ℝ) ∧
    complementaryGraphEntropy (graphUnion F G) ProbDist.uniform ≤
      complementaryGraphEntropy F ProbDist.uniform +
        complementaryGraphEntropy G ProbDist.uniform :=
  ⟨coEntropy_uniform_eq_of_coloring_cliqueCover F hm c hc q hq hcard,
    coEntropy_union_le_of_coloring_cliqueCover F G hm c hc q hq hcard⟩

/-- `H̄(s·K_a, Unif) = log₂ a`. -/
theorem hbar_cluster_uniform {s a : ℕ} (hs : 0 < s) (ha : 0 < a) :
    haveI : Nonempty (Fin (s * a)) := ⟨⟨0, Nat.mul_pos hs ha⟩⟩
    complementaryGraphEntropy (clusterGraph s a) ProbDist.uniform = log2 a :=
  coEntropy_clusterGraph_uniform hs ha

/-- `H̄(K_{a,…,a}, Unif) = log₂ s` (`s` parts of size `a`). -/
theorem hbar_multipartite_uniform {s a : ℕ} (hs : 0 < s) (ha : 0 < a) :
    haveI : Nonempty (Fin (s * a)) := ⟨⟨0, Nat.mul_pos hs ha⟩⟩
    complementaryGraphEntropy (multipartiteGraph s a) ProbDist.uniform = log2 s :=
  coEntropy_multipartiteGraph_uniform hs ha

/-- **Instances of the frozen `Statement`**: `F = s·K_a` on `Fin (s * a)`, `P` uniform,
`G` arbitrary. -/
theorem statement_instance_cluster {s a : ℕ} (hs : 0 < s) (ha : 0 < a)
    (G : SimpleGraph (Fin (s * a))) :
    haveI : Nonempty (Fin (s * a)) := ⟨⟨0, Nat.mul_pos hs ha⟩⟩
    complementaryGraphEntropy (graphUnion (clusterGraph s a) G) ProbDist.uniform ≤
      complementaryGraphEntropy (clusterGraph s a) ProbDist.uniform +
        complementaryGraphEntropy G ProbDist.uniform :=
  statement_clusterGraph_left hs ha G

/-- **Instances of the frozen `Statement`**: `F = K_{a,…,a}` on `Fin (s * a)`, `P` uniform,
`G` arbitrary. -/
theorem statement_instance_multipartite {s a : ℕ} (hs : 0 < s) (ha : 0 < a)
    (G : SimpleGraph (Fin (s * a))) :
    haveI : Nonempty (Fin (s * a)) := ⟨⟨0, Nat.mul_pos hs ha⟩⟩
    complementaryGraphEntropy (graphUnion (multipartiteGraph s a) G) ProbDist.uniform ≤
      complementaryGraphEntropy (multipartiteGraph s a) ProbDist.uniform +
        complementaryGraphEntropy G ProbDist.uniform :=
  statement_multipartiteGraph_left hs ha G

open InfoTheory.Known in
/-- **The parenthetical claim in the proof of Corollary 2 is false.** It asserts that every
independent set of `F^{⊠K}` meets every independent set of `F̄^{⊠K}` in at most one vertex.
For `F = C₅`, `K = 2`, the two-element set `{(0,0), (1,2)}` is independent in both `C₅^{⊠2}` and
`(C₅ᶜ)^{⊠2}`. (Corollary 2 itself is not refuted; only this justification.) -/
theorem corollary2_proof_claim_counterexample :
    IsIndepSet (strongPower (cycleGraph 5) 2) {![0, 0], ![1, 2]} ∧
    IsIndepSet (strongPower (cycleGraph 5)ᶜ 2) {![0, 0], ![1, 2]} ∧
    ({![0, 0], ![1, 2]} : Finset (Fin 2 → ZMod 5)).card = 2 := by
  decide

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

-- Fail the build if any headline result depends on a non-standard axiom.
run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.complementaryGraphEntropy_eq_kornerStrongRateInf,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.kornerGraphEntropy_le_retained_coloring,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.kornerBlockRate_le_powBlock_add,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.kornerStrongRateInf_le_complementary,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.kornerStrongEntropy_add_le,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem1a,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.forest_schedule_independence,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.euler_schedule_independence,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.FractionalCover.exists_coloring,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.productCover_bound,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.fractionalChromatic_le_product,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.fractionalChromatic_strongPower_add_le,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.witsenhausenRate_eq_fractionalInf,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.fractionalBlockRate_tendsto_witsenhausenRate,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.forest_schedule_fractional,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.euler_schedule_fractional,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem2a_euler_rate,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.iidDist_map_restriction,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.iidDist_map_groupedPrefix,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.coEntropy_le_grouped_operational,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.coEntropy_le_grouped_korner,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.kornerGraphEntropy_le_sum_of_block_maps,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.forest_schedule_kornerGraphEntropy,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem2b_euler_entropy,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem2c_euler_capacity,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.shannonEntropy_le_complete_coEntropy,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.mixed_entropy_operational,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.koulgiLowerBound,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem1a_pair,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem1a_union,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem1b,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem1b_pair,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem1c,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem3_cubicResidues,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem3_diffs,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem3a_alpha,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.ramsey_alpha_sq_le_five,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem3a_alpha_sq,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem3a_alpha_cube_ge,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.corollary1_hbar,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.corollary1_hbar',
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.corollary1_hbar_coloring,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.hbar_le_korner,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.corollary1_singleLetter,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.corollary2,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.coEntropy_eq_korner_of_perfect,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.corollary2_uniform_instance,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.hbar_cluster_uniform,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.hbar_multipartite_uniform,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.statement_instance_cluster,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.statement_instance_multipartite,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.orPower_vertexTransitive,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.fractionalChromatic_relabel,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.indepNumber_relabel,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.indepNumber_orPower,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.pentagonSchrijverMatrix_feasible,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.pentagonSchrijverTensor_feasible,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.pentagon_orPower_schrijverTheta,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.pentagon_orCube_strongSquare_bound,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.pentagon_orPower_capacity_of_union_subadd,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem5_fractional_ratio,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.cayley_strongSquare_coloring,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem5_integral_ratio,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.corollary1_rate,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.corollary1_rate_of_tight,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.vertexTransitive_tight_of_capacity,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.rate_tight_of_perfect,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.rate_tight_of_bipartite,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.kneser_vertexTransitive,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.rate_tight_of_kneser,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.corollary3_rate,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.corollary3_chromatic,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.corollary3_entropy,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.corollary3_capacity,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.corollary3_rate_of_tight,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.corollary3_entropy_of_tight,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.self_complementary_transitive_square_tight,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.corollary3_self_complementary_capacity,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.square_tight_isomorphicCopies,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.square_tight_indepBlowup,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.paleyGraph_vertexTransitive,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.paleyGraph_additive_complement,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem5_paley_integral_ratio,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem5_paley_prime_asymptotic,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem5_paley_asymptotic_ratios,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.paleyGraph_fractional_over_asymptotic,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem5_paley101,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.paleyGraph_self_complementary,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.square_tight_paley,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.square_tight_pentagon,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.graphEntropyBlockRate_two_le_one,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.entropy_tight_at_m_le_two,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.fractionalBlockRate_comap_snd,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.caterpillar_euler_rate,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem3_caterpillar_separation,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.realAdjacency_hermitian,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.cubic_least_adjacency_eigenvalue,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.cubic_greatest_adjacency_eigenvalue,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.cubicF_compl_adj_iff,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.cubicF_compl_regular,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.cubicF_vertexTransitive,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.cubicF_compl_edgeTransitive,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.cubic_theta_eq,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.cubic_log_card_div_theta_le_rate,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.fractionalChromatic_eq_card_div_indepNumber,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.strongPower_vertexTransitive,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.transitiveRateIdentity_proved,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.self_complementary_transitive_powers,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.fractionalChromatic_even_self_complementary,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem4_asymptoticChromatic_proved,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.orProd_capacity_ge_of_union_subadd_proved,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.lovaszTheta_relabel,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.lovaszTheta_compl_union_le,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.lovaszTheta_compl_le_asymptoticChromatic,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theta_compl_union_barriers,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.haemersMinrank_compl_union_le,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.strongPower_blowup_chromatic_eq,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.strongPower_blowup_fractional_eq,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.orProd_rate_le_of_union_subadd,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.indepNumber_strongProd_le_fractional,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.strongPower_cliqueSlice_one_step,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.strongPower_cliqueSlice_iterate,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.card_le_fractionalChromatic_mul_indepNumber,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.strongPower_fractional_mass_bound,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.orSquare_fractional_lower,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.orProd_indepNumber,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem4_indepNumber,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem4_shannonCapacity,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.lemma2_bipartite_forest,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.orProd_chromatic_le_of_union_subadd,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.orProd_capacity_ge_of_union_subadd,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.corollary1_or_capacity,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem4_asymptoticChromatic,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.pentagon_block_bound,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.mem_coordinateFactorized,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.coordinateFactorized_card,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.coordinateFactorized_acyclic,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.coordinateFactorized_card_le,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem6a_card,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.coordinateFactorized_cover_lower,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.coordinateFactorized_rpow_le,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.theorem6b,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.corollary2_proof_claim_counterexample] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
