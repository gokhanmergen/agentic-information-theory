import InfoTheory.Problems.EntropicDoublingConstant
import InfoTheory.Known.EntropyRegion
import InfoTheory.Bridge.CoverThomas
import InfoTheory.Known.Operational
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Quotient entropy, the dual projection lattice, and extremal nearest subspaces. -/

namespace InfoTheory.PaperProofs.EntropicDoublingExchangeable

open InfoTheory.Known.MapEntropy
open scoped BigOperators Classical

abbrev Word (n : ℕ) := Fin n → ZMod 2
abbrev Space (n : ℕ) := Submodule (ZMod 2) (Word n)
abbrev DualSpace (n : ℕ) := Submodule (ZMod 2) (Module.Dual (ZMod 2) (Word n))

variable {n : ℕ}

noncomputable def quotientEntropy (P : ProbDist (Word n)) (W : Space n) : ℝ :=
  shannonEntropy (P.map W.mkQ)

/-- Entropy of the evaluations of a dual subspace. Evaluation and the quotient by
its common kernel have exactly the same fibers. -/
noncomputable def projectionEntropy (P : ProbDist (Word n)) (V : DualSpace n) : ℝ :=
  quotientEntropy P V.dualCoannihilator

lemma mkQ_eq_iff (W : Space n) (x y : Word n) : W.mkQ x = W.mkQ y ↔ x - y ∈ W :=
  Submodule.Quotient.eq W

theorem projectionEntropy_eq_evaluations (P : ProbDist (Word n)) (V : DualSpace n)
    [Fintype V] :
    projectionEntropy P V = shannonEntropy (P.map (fun x (φ : V) => φ.val x)) := by
  unfold projectionEntropy quotientEntropy
  refine entropy_map_eq_of_ker P fun x y => ?_
  rw [mkQ_eq_iff, Submodule.mem_dualCoannihilator]
  constructor
  · intro h φ hφ
    exact (map_sub φ x y).trans (sub_eq_zero.mpr (congrFun h ⟨φ, hφ⟩))
  · intro h
    funext φ
    exact sub_eq_zero.mp (by simpa only [map_sub] using h φ.val φ.property)

theorem quotientEntropy_submodular (P : ProbDist (Word n)) (U V : Space n) :
    quotientEntropy P (U ⊓ V) + quotientEntropy P (U ⊔ V) ≤
      quotientEntropy P U + quotientEntropy P V := by
  have h := entropy_submod_triple P U.mkQ V.mkQ (U ⊔ V).mkQ
  have hu : shannonEntropy (P.map fun x => (U.mkQ x, (U ⊔ V).mkQ x)) =
      quotientEntropy P U :=
    (entropy_map_eq_of_ker P fun x y => by
      simp only [Prod.mk.injEq, mkQ_eq_iff]
      exact ⟨And.left, fun hx => ⟨hx, (show U ≤ U ⊔ V from le_sup_left) hx⟩⟩).symm
  have hv : shannonEntropy (P.map fun x => (V.mkQ x, (U ⊔ V).mkQ x)) =
      quotientEntropy P V :=
    (entropy_map_eq_of_ker P fun x y => by
      simp only [Prod.mk.injEq, mkQ_eq_iff]
      exact ⟨And.left, fun hx => ⟨hx, (show V ≤ U ⊔ V from le_sup_right) hx⟩⟩).symm
  have huv : shannonEntropy (P.map fun x => (U.mkQ x, V.mkQ x, (U ⊔ V).mkQ x)) =
      quotientEntropy P (U ⊓ V) :=
    (entropy_map_eq_of_ker P fun x y => by
      simp only [Prod.mk.injEq, mkQ_eq_iff, Submodule.mem_inf]
      exact ⟨fun hx => ⟨hx.1, hx.2.1⟩, fun hx => ⟨hx.1, hx.2, (show U ≤ U ⊔ V from le_sup_left) hx.1⟩⟩).symm
  rw [hu, hv, huv] at h
  exact h

theorem projectionEntropy_submodular (P : ProbDist (Word n)) (U V : DualSpace n) :
    projectionEntropy P (U ⊔ V) + projectionEntropy P (U ⊓ V) ≤
      projectionEntropy P U + projectionEntropy P V := by
  simpa only [projectionEntropy, Submodule.dualCoannihilator_sup_eq,
    Subspace.dualCoannihilator_inf] using
    quotientEntropy_submodular P U.dualCoannihilator V.dualCoannihilator

noncomputable def subspaceCost (P : ProbDist (Word n)) (W : Space n) : ℝ :=
  quotientEntropy P W + (Module.finrank (ZMod 2) W : ℝ) / 2 - shannonEntropy P / 2

theorem subspaceCost_submodular (P : ProbDist (Word n)) (U V : Space n) :
    subspaceCost P (U ⊓ V) + subspaceCost P (U ⊔ V) ≤
      subspaceCost P U + subspaceCost P V := by
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hd' := congrArg (fun k : ℕ => (k : ℝ)) hd
  push_cast at hd'
  unfold subspaceCost
  linarith [quotientEntropy_submodular P U V]

def IsMinimizer (P : ProbDist (Word n)) (W : Space n) : Prop :=
  ∀ V, subspaceCost P W ≤ subspaceCost P V

theorem minimizers_nonempty (P : ProbDist (Word n)) : ∃ W, IsMinimizer P W := by
  classical
  obtain ⟨W, -, hW⟩ := Finset.exists_min_image Finset.univ (subspaceCost P) Finset.univ_nonempty
  exact ⟨W, fun V => hW V (Finset.mem_univ _)⟩

noncomputable def nearestDistance (P : ProbDist (Word n)) : ℝ :=
  subspaceCost P (Classical.choose (minimizers_nonempty P))

lemma nearestDistance_le (P : ProbDist (Word n)) (W : Space n) :
    nearestDistance P ≤ subspaceCost P W :=
  Classical.choose_spec (minimizers_nonempty P) W

lemma IsMinimizer.cost_eq {P : ProbDist (Word n)} {W : Space n} (h : IsMinimizer P W) :
    subspaceCost P W = nearestDistance P :=
  le_antisymm (h _) (nearestDistance_le P W)

lemma IsMinimizer.inf_sup {P : ProbDist (Word n)} {U V : Space n}
    (hU : IsMinimizer P U) (hV : IsMinimizer P V) :
    IsMinimizer P (U ⊓ V) ∧ IsMinimizer P (U ⊔ V) := by
  have h := subspaceCost_submodular P U V
  rw [hU.cost_eq, hV.cost_eq] at h
  have hi := nearestDistance_le P (U ⊓ V)
  have hs := nearestDistance_le P (U ⊔ V)
  exact ⟨fun W => by linarith [nearestDistance_le P W],
    fun W => by linarith [nearestDistance_le P W]⟩

/-- The global minimum is attained at a least and a greatest subspace. -/
theorem minimizers_extremal (P : ProbDist (Word n)) :
    ∃ L G, IsLeast {W | IsMinimizer P W} L ∧ IsGreatest {W | IsMinimizer P W} G := by
  classical
  let T := Finset.univ.filter (IsMinimizer P)
  have hT : T.Nonempty := by
    obtain ⟨W, hW⟩ := minimizers_nonempty P
    exact ⟨W, by simp [T, hW]⟩
  obtain ⟨L, hL, hl⟩ := Finset.exists_min_image T (fun W : Space n => Module.finrank (ZMod 2) W) hT
  obtain ⟨G, hG, hg⟩ := Finset.exists_max_image T (fun W : Space n => Module.finrank (ZMod 2) W) hT
  have hm (W : Space n) : W ∈ T ↔ IsMinimizer P W := by simp [T]
  rw [hm] at hL hG
  refine ⟨L, G, ⟨hL, ?_⟩, ⟨hG, ?_⟩⟩
  · intro W hW
    have he := Submodule.eq_of_le_of_finrank_eq (inf_le_left : L ⊓ W ≤ L)
      (le_antisymm (Submodule.finrank_mono inf_le_left) (hl _ ((hm _).2 (hL.inf_sup hW).1)))
    exact he ▸ inf_le_right
  · intro W hW
    have he := Submodule.eq_of_le_of_finrank_eq (le_sup_left : G ≤ G ⊔ W)
      (le_antisymm (Submodule.finrank_mono le_sup_left) (hg _ ((hm _).2 (hG.inf_sup hW).2)))
    exact he ▸ le_sup_right

theorem subspaceCost_map (P : ProbDist (Word n)) (e : Word n ≃ₗ[ZMod 2] Word n)
    (W : Space n) :
    subspaceCost (P.map e) (W.map e.toLinearMap) = subspaceCost P W := by
  unfold subspaceCost quotientEntropy
  have he : shannonEntropy (P.map e) = shannonEntropy P :=
    Bridge.shannonEntropy_map_equiv e.toEquiv P
  have hq : shannonEntropy (P.map ((W.map e.toLinearMap).mkQ ∘ e)) =
      shannonEntropy (P.map W.mkQ) := by
    refine entropy_map_eq_of_ker P fun x y => ?_
    simp only [Function.comp_apply, mkQ_eq_iff, ← map_sub]
    constructor
    · intro h
      exact ⟨x - y, h, rfl⟩
    · rintro ⟨z, hz, eq⟩
      rwa [← e.injective eq]
  rw [Bridge.map_comp_eq, he, hq, ← (e.submoduleMap W).finrank_eq]

/-- Every law-preserving linear automorphism fixes both extremal minimizers. -/
theorem extremal_minimizers_invariant (P : ProbDist (Word n))
    (e : Word n ≃ₗ[ZMod 2] Word n) (he : P.map e = P) (W : Space n)
    (hW : IsLeast {V | IsMinimizer P V} W ∨ IsGreatest {V | IsMinimizer P V} W) :
    W.map e.toLinearMap = W := by
  let E := Submodule.orderIsoMapComap e
  have hc (V : Space n) : subspaceCost P (E V) = subspaceCost P V := by
    simpa [E, he] using subspaceCost_map P e V
  have hm (V : Space n) : IsMinimizer P (E V) ↔ IsMinimizer P V := by
    constructor
    · intro h U
      simpa only [hc] using h (E U)
    · intro h U
      obtain ⟨T, rfl⟩ := E.surjective U
      simpa only [hc] using h T
  change E W = W
  rcases hW with hW | hW
  · apply IsLeast.unique _ hW
    refine ⟨(hm W).2 hW.1, ?_⟩
    intro V hV
    obtain ⟨U, rfl⟩ := E.surjective V
    exact E.monotone (hW.2 ((hm U).1 hV))
  · apply IsGreatest.unique _ hW
    refine ⟨(hm W).2 hW.1, ?_⟩
    intro V hV
    obtain ⟨U, rfl⟩ := E.surjective V
    exact E.monotone (hW.2 ((hm U).1 hV))

/-- The uniform law on a subspace, viewed as a law on the full space. -/
noncomputable def uniformSubspace (W : Space n) : ProbDist (Word n) :=
  (ProbDist.uniform : ProbDist W).map Subtype.val

private lemma uniformSubspace_mass (W : Space n) (x : Word n) :
    (uniformSubspace W).pmf x = if x ∈ W then 1 / (Fintype.card W : ℝ) else 0 := by
  classical
  unfold uniformSubspace ProbDist.map
  dsimp only [ProbDist.uniform]
  by_cases hx : x ∈ W
  · rw [ite_eq_left hx, Finset.sum_eq_single (⟨x, hx⟩ : W)]
    · simp
    · exact fun y _ hy => ite_eq_right fun he => hy (Subtype.ext he)
    · simp
  · rw [ite_eq_right hx]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases h : (y : Word n) = x
    · exact (hx (h ▸ y.property)).elim
    · simp [h]

theorem uniformSubspace_pmf_finrank (W : Space n) (x : Word n) :
    (uniformSubspace W).pmf x = if x ∈ W then 1 / (2 : ℝ) ^ Module.finrank (ZMod 2) W else 0 := by
  classical
  rw [uniformSubspace_mass, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  push_cast
  rfl

theorem uniformSubspace_isUniform (W : Space n) :
    Problems.EntropicDoublingConstant.IsUniformOnSubspace n (uniformSubspace W) :=
  ⟨W, uniformSubspace_pmf_finrank W⟩

/-- Convolution with the uniform law preserves coset masses and is uniform in each coset. -/
theorem subspaceCost_eq_ruzsaDist (P : ProbDist (Word n)) (W : Space n) :
    subspaceCost P W = Problems.EntropicDoublingConstant.ruzsaDist n P (uniformSubspace W) := by
  classical
  let U : ProbDist W := ProbDist.uniform
  let Q := (P.prod (uniformSubspace W)).map (fun xy i => xy.1 i + xy.2 i)
  let e : Word n ≃ (Word n ⧸ W) × W :=
    AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := W.toAddSubgroup)
  have he (x : Word n) : (e x).1 = W.mkQ x := rfl
  have hm (z : Word n) : Q.pmf z = (P.map W.mkQ).pmf (W.mkQ z) / Fintype.card W := by
    have h (x y : Word n) : ((fun i => x i + y i) = z) ↔ y = z - x := by
      rw [eq_sub_iff_add_eq']
      rfl
    simp only [Q, ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
    simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [uniformSubspace_mass, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mkQ_eq_iff]
    by_cases h : x - z ∈ W
    · have hz : z - x ∈ W := (neg_sub x z) ▸ W.neg_mem h
      simp [h, hz, div_eq_mul_inv]
    · have hz : z - x ∉ W := fun h' => h ((neg_sub z x) ▸ W.neg_mem h')
      simp [h, hz]
  have hmap : Q.map e = (P.map W.mkQ).prod U := by
    refine Known.Operational.probDist_eq_of_pmf fun y => ?_
    unfold ProbDist.map
    dsimp only
    rw [Finset.sum_eq_single (e.symm y)]
    · rw [ite_eq_left (e.apply_symm_apply y)]
      simp only [hm, ← he, e.apply_symm_apply, ProbDist.map, ProbDist.prod, U, ProbDist.uniform]
      simp only [div_eq_mul_inv, one_mul]
    · exact fun x _ hx => ite_eq_right fun h => hx (e.eq_symm_apply.mpr h)
    · simp
  have hQ : shannonEntropy Q = quotientEntropy P W + shannonEntropy U := by
    rw [← Bridge.shannonEntropy_map_equiv e Q, hmap, Bridge.shannonEntropy_prod]
    rfl
  have hU : shannonEntropy (uniformSubspace W) = shannonEntropy U := by
    exact Known.Operational.shannonEntropy_map_of_injective Subtype.val Subtype.val_injective U
  have hdim : shannonEntropy U = (Module.finrank (ZMod 2) W : ℝ) := by
    change shannonEntropy ProbDist.uniform = _
    rw [Known.shannonEntropy_uniform, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    push_cast
    simp [log2, Real.log_pow, (Real.log_pos one_lt_two).ne']
  unfold subspaceCost Problems.EntropicDoublingConstant.ruzsaDist
  change _ = shannonEntropy Q - _
  rw [hQ, hU, hdim]
  ring

-- Check the axiom dependencies of the exported results.
run_cmd do
  for result in #[
      ``Word,
      ``Space,
      ``DualSpace,
      ``quotientEntropy,
      ``projectionEntropy,
      ``mkQ_eq_iff,
      ``projectionEntropy_eq_evaluations,
      ``quotientEntropy_submodular,
      ``projectionEntropy_submodular,
      ``subspaceCost,
      ``subspaceCost_submodular,
      ``IsMinimizer,
      ``minimizers_nonempty,
      ``nearestDistance,
      ``nearestDistance_le,
      ``IsMinimizer.cost_eq,
      ``IsMinimizer.inf_sup,
      ``minimizers_extremal,
      ``subspaceCost_map,
      ``extremal_minimizers_invariant,
      ``uniformSubspace,
      ``uniformSubspace_pmf_finrank,
      ``uniformSubspace_isUniform,
      ``subspaceCost_eq_ruzsaDist] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropicDoublingExchangeable
