import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.EulerCapacity
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.TransitiveFractional

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Logic.Equiv.Fintype
import InfoTheory.Known.Certificates.ZeroErrorSourceCodingSideInfo

open InfoTheory InfoTheory.Known InfoTheory.Problems.GraphEntropySubadditivity
open InfoTheory.Known.Certificates.ZeroErrorSourceCodingSideInfo
open Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {V : Type*} [Fintype V] [Nonempty V]

private noncomputable def terminalLaw (n : ℕ) (i : Fin (n+1)) : ℝ :=
  if i = Fin.last n then 1 else 0

private theorem terminalLaw_sum (n : ℕ) : ∑ i, terminalLaw n i = 1 := by
  simp [terminalLaw]

private theorem terminalLaw_nonneg (n : ℕ) (i : Fin (n+1)) : 0 ≤ terminalLaw n i := by
  unfold terminalLaw
  split_ifs <;> norm_num

private theorem terminalLaw_sum_div (n : ℕ) :
    (∑ i, terminalLaw n i / (i.val+1 : ℕ)) = 1 / (n+1 : ℕ) := by
  simp [terminalLaw, ite_div, zero_div]

private theorem terminalLaw_sum_mul (n : ℕ) (c : ℕ → ℝ) :
    (∑ i, terminalLaw n i * c (i.val+1)) = c (n+1) := by
  simp [terminalLaw, ite_mul]

omit [Nonempty V] in
private theorem fractionalBlockRate_one (F : SimpleGraph V) :
    fractionalBlockRate F 1 = log2 (fractionalChromatic F) := by
  let p : strongPower F 1 →g F := ⟨fun x => x 0, by
    intro x y h
    rcases h.2 0 with h' | h'
    · exact False.elim (h.1 (funext fun i => by simpa [Fin.fin_one_eq_zero i] using h'))
    · exact h'⟩
  let s : F →g strongPower F 1 := ⟨fun x _ => x, fun h => ⟨fun he => h.ne (congrFun he 0),
    fun _ => .inr h⟩⟩
  simp only [fractionalBlockRate, Nat.cast_one, div_one]
  rw [le_antisymm (fractionalChromatic_mono_hom p) (fractionalChromatic_mono_hom s)]

private theorem oneSided_fractional_rate (F G : SimpleGraph V) :
    witsenhausenRate (graphUnion F G) ≤ log2 (fractionalChromatic F) + witsenhausenRate G := by
  have h (k : ℕ) (hk : 0 < k) :
      witsenhausenRate (graphUnion F G) ≤ log2 (fractionalChromatic F) + fractionalBlockRate G k := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have he : 1 ≤ (∑ i, terminalLaw 0 i / (i.val+1 : ℕ)) +
        ∑ j, terminalLaw n j / (j.val+1 : ℕ) := by
      rw [terminalLaw_sum_div, terminalLaw_sum_div]
      norm_num
      positivity
    have hs := theorem2a_euler_rate F G (terminalLaw 0) (terminalLaw n)
      (terminalLaw_nonneg _) (terminalLaw_sum _) (terminalLaw_nonneg _) (terminalLaw_sum _) he
    rwa [terminalLaw_sum_mul 0 (fractionalBlockRate F), terminalLaw_sum_mul n (fractionalBlockRate G),
      fractionalBlockRate_one] at hs
  have ht : Tendsto (fun k : ℕ => log2 (fractionalChromatic F) + fractionalBlockRate G k)
      atTop (𝓝 (log2 (fractionalChromatic F) + witsenhausenRate G)) :=
    tendsto_const_nhds.add (fractionalBlockRate_tendsto_witsenhausenRate G)
  exact ge_of_tendsto ht (eventually_atTop.mpr ⟨1, fun k hk => h k hk⟩)

/-- The unweighted one-sided bound in Corollary 1. -/
theorem corollary1_rate (F G : SimpleGraph V) :
    witsenhausenRate (graphUnion F G) ≤
      min (log2 (fractionalChromatic F) + witsenhausenRate G)
        (witsenhausenRate F + log2 (fractionalChromatic G)) := by
  apply le_min (oneSided_fractional_rate F G)
  have h : graphUnion F G = graphUnion G F := by
    ext x y; exact or_comm
  rw [h, add_comm]
  exact oneSided_fractional_rate G F

theorem corollary1_rate_of_tight (F G : SimpleGraph V)
    (h : witsenhausenRate F = log2 (fractionalChromatic F) ∨
      witsenhausenRate G = log2 (fractionalChromatic G)) :
    witsenhausenRate (graphUnion F G) ≤ witsenhausenRate F + witsenhausenRate G := by
  rcases h with h | h
  · rw [h]
    exact (corollary1_rate F G).trans (min_le_left _ _)
  · rw [h]
    exact (corollary1_rate F G).trans (min_le_right _ _)

theorem vertexTransitive_tight_of_capacity (G : SimpleGraph V) (hG : VertexTransitive G)
    (hcap : shannonCapacity G = indepNumber G) :
    witsenhausenRate G = log2 (fractionalChromatic G) := by
  have hr := transitiveRateIdentity_proved G hG
  rw [hcap] at hr
  have hn : 0 < (indepNumber G : ℝ) := by exact_mod_cast (one_le_indepNumber G)
  have hf : asymptoticChromatic G = fractionalChromatic G := by
    rw [fractionalChromatic_eq_card_div_indepNumber hG, eq_div_iff hn.ne']
    exact hr
  have hl := congrArg (Real.logb 2) hf
  change Real.logb 2 ((2 : ℝ) ^ witsenhausenRate G) = log2 (fractionalChromatic G) at hl
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hl

private theorem tight_of_colorable_clique (F : SimpleGraph V) {n : ℕ} (hcol : F.Colorable n)
    (S : Finset V) (hS : F.IsClique S) (hc : S.card = n) :
    witsenhausenRate F = log2 (fractionalChromatic F) := by
  have hu := witsenhausenRate_le_fractionalBlockRate F (k := 1) one_pos
  rw [fractionalBlockRate_one] at hu
  refine le_antisymm hu ?_
  obtain ⟨f⟩ := hcol
  have hcost : fractionalChromatic F ≤ (n : ℝ) := by
    simpa [FractionalCover.cost, FractionalCover.ofColoring] using
      fractionalChromatic_le_cost (FractionalCover.ofColoring f fun _ _ h => f.valid h)
  have hpos := zero_lt_one.trans_le (one_le_fractionalChromatic F)
  refine (log₂_le_log₂ hpos hcost).trans ?_
  simpa only [hc] using log2_clique_le_witsenhausenRate F S hS

theorem rate_tight_of_perfect (G : SimpleGraph V) (hG : IsPerfect G) :
    witsenhausenRate G = log2 (fractionalChromatic G) := by
  have h := SimpleGraph.chromaticNumber_mono_of_hom (G.induceUnivIso).symm.toHom
  rw [hG Set.univ] at h
  have hg : G.chromaticNumber ≤ G.cliqueNum :=
    h.trans (by exact_mod_cast G.cliqueNum_induce_le Set.univ)
  obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
  exact tight_of_colorable_clique G (SimpleGraph.chromaticNumber_le_iff_colorable.mp hg) S
    hS.isClique hS.card_eq

theorem rate_tight_of_bipartite (G : SimpleGraph V) (hG : G.IsBipartite) :
    witsenhausenRate G = log2 (fractionalChromatic G) := by
  classical
  by_cases hd : G = ⊥
  · obtain ⟨x⟩ : Nonempty V := inferInstance
    exact tight_of_colorable_clique G (SimpleGraph.colorable_one_iff.mpr hd) {x} (by simp) (by simp)
  have hs : ∃ x y, G.Adj x y := by
    by_contra! hs
    apply hd
    ext x y
    simp [hs]
  obtain ⟨x, y, h⟩ := hs
  have hc : G.IsClique (↑({x, y} : Finset V) : Set V) := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      (SimpleGraph.isClique_pair (G := G) (a := x) (b := y)).mpr (fun _ => h)
  exact tight_of_colorable_clique G hG {x, y} hc (by simp [h.ne])

/-- The vertices of the Kneser graph are the (k)-subsets of (n) labels. -/
abbrev KneserVertices (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

/-- Kneser adjacency is disjointness between distinct subsets. The distinctness
condition matters only when `k = 0`, where it keeps the graph loopless. -/
def kneserGraph (n k : ℕ) : SimpleGraph (KneserVertices n k) where
  Adj x y := x ≠ y ∧ Disjoint x.val y.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- L. Lovász, "On the Shannon capacity of a graph," IEEE Trans. Inf. Theory
25(1), 1979, p. 6, Theorem 13 (capacity) and Corollary 7 (independence).
These statements use the disjointness graph of nonempty subsets and
the range `n ≥ 2 k`. -/
def LovaszKneserCapacity : Prop :=
  ∀ n k : ℕ, 0 < k → 2*k ≤ n →
    shannonCapacity (kneserGraph n k) = ((n-1).choose (k-1) : ℝ) ∧
      indepNumber (kneserGraph n k) = (n-1).choose (k-1)

theorem kneser_vertexTransitive (n k : ℕ) : VertexTransitive (kneserGraph n k) := by
  intro x y
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq x.val y.val (x.2.trans y.2.symm)
  let p : KneserVertices n k ≃ KneserVertices n k :=
    e.finsetCongr.subtypeEquiv fun s => by simp
  let E : kneserGraph n k ≃g kneserGraph n k := ⟨p, by
    intro a b
    change p a ≠ p b ∧ Disjoint (a.val.map e.toEmbedding) (b.val.map e.toEmbedding) ↔
      a ≠ b ∧ Disjoint a.val b.val
    rw [p.injective.ne_iff, Finset.disjoint_map]⟩
  exact ⟨E, Subtype.ext he⟩

theorem rate_tight_of_kneser (lovasz : LovaszKneserCapacity)
    {n k : ℕ} (hk : k ≤ n) :
    witsenhausenRate (kneserGraph n k) = log2 (fractionalChromatic (kneserGraph n k)) := by
  classical
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (by simpa using hk)
  let x : KneserVertices n k := ⟨s, hs⟩
  let : Nonempty (KneserVertices n k) := ⟨x⟩
  by_cases h : 0 < k ∧ 2*k ≤ n
  · obtain ⟨hcap, hind⟩ := lovasz n k h.1 h.2
    apply vertexTransitive_tight_of_capacity (kneserGraph n k) (kneser_vertexTransitive n k)
    rw [hcap, hind]
  have hd : kneserGraph n k = ⊥ := by
    ext a b
    refine ⟨fun hab => ?_, False.elim⟩
    have hj : a ≠ b ∧ Disjoint a.val b.val := hab
    by_cases hk₀ : k = 0
    · apply hj.1
      apply Subtype.ext
      have ha₀ : a.val = ∅ := Finset.card_eq_zero.mp (a.2.trans hk₀)
      have hb₀ : b.val = ∅ := Finset.card_eq_zero.mp (b.2.trans hk₀)
      exact ha₀.trans hb₀.symm
    have hc : (a.val ∪ b.val).card ≤ n := by simpa using Finset.card_le_univ (a.val ∪ b.val)
    rw [Finset.card_union_of_disjoint hj.2, a.2, b.2] at hc
    exact h ⟨by omega, by omega⟩
  exact tight_of_colorable_clique (kneserGraph n k) (SimpleGraph.colorable_one_iff.mpr hd)
    {x} (by simp) (by simp)

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
