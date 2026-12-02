import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Caterpillar
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Cluster

/-!
# Lean proofs for "Witsenhausen forest subadditivity" (`paper/witsenhausen-forest-subadditivity`)

Kernel-checked proofs of the load-bearing finite and `H̄` statements of the manuscript, stated
against the repository's frozen definitions `strongPower`, `indepNumber`, `IsIndepSet`
(`Core/ZeroError.lean`) and `graphUnion`, `iidProb`, `coEntropyBlock`, `coEntropyLimsup`,
`complementaryGraphEntropy` (`Problems/GraphEntropySubadditivity.lean`).

| paper | Lean |
|---|---|
| Thm 3(a), `α(F) = 2` | `theorem3a_alpha` |
| Thm 3(a), `α(F^{⊠2}) = 5` (upper bound by Ramsey, no computer search) | `theorem3a_alpha_sq` |
| Thm 3(a), `α(F^{⊠3}) ≥ 13` | `theorem3a_alpha_cube_ge` |
| (replaces Thm 3(a)'s clique search) `α(G) ≤ 2 → α(G^{⊠2}) ≤ 5` | `ramsey_alpha_sq_le_five` |
| Thm 3, `H₀ = {x³ : x ≠ 0}` and `H₁ ∪ H₂ = 2H₀ ∪ 4H₀` | `theorem3_cubicResidues`, `theorem3_diffs` |
| Cor 1, eq. (one-sided-hbar), `H̄(F ∪ G) ≤ H(F) + H̄(G)` | `corollary1_hbar` |
| Cor 1, eq. (one-sided-hbar), `H̄(F ∪ G) ≤ H̄(F) + H(G)` | `corollary1_hbar'` |
| Cor 1, colouring form `H̄(F ∪ G) ≤ log₂ m + H̄(G)` | `corollary1_hbar_coloring` |
| `H̄(G, P) ≤ H(G, P)` (used in the proof of Cor 2) | `hbar_le_korner` |
| Cor 2, instances `χ(F)θ(F) = |V|`, `P` uniform, `G` arbitrary | `corollary2_uniform_instance` |
| Cor 2, cluster graphs `s·K_a` (instances of the frozen `Statement`) | `statement_instance_cluster`, `hbar_cluster_uniform` |
| Cor 2, balanced complete multipartite graphs | `statement_instance_multipartite`, `hbar_multipartite_uniform` |

`H(F, P)` here is `kornerOpEntropy`, Körner's 1973 operational definition (typical-set colourings
of co-normal powers `F^{∨t}`); its equality with the `min I(X;W)` formula is Körner's theorem,
which the paper cites and which is not formalized. Corollary 2 is formalized only for the stated
special family, by an argument that does not use the paper's (false) claim that independent sets
of `F^{⊠K}` and `F̄^{⊠K}` meet in at most one vertex. Theorems 1, 2, 3(b)(c), 4–6, Lemmas 1–2,
Propositions 1–2 and Corollary 3 are not formalized; see the coverage report
`attempts/graph-entropy-subadditivity/2026-12-02-claude-opus-5-5-paper-lean-coverage.md`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.GraphEntropySubadditivity

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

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

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

-- Fail the build if any headline result depends on a non-standard axiom.
run_cmd do
  for result in [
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
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.corollary2_uniform_instance,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.hbar_cluster_uniform,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.hbar_multipartite_uniform,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.statement_instance_cluster,
      ``InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.statement_instance_multipartite] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
