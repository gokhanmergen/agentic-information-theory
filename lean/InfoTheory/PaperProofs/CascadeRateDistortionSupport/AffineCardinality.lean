import InfoTheory.PaperProofs.CascadeRateDistortionSupport.FiniteBlockLaws
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# A support bound from two affine constraints

Two joint coordinates can be eliminated whenever they have distinct
coefficients in a second fixed affine equation. The remaining coordinates
and one extra continuous statistic require at most the original number
of joint coordinates in Carathéodory's theorem. Continuity is not needed
for reduction of an already finite mixture.
-/

open scoped BigOperators
open Module

namespace InfoTheory.PaperProofs.CascadeRateDistortion

universe u v w

private theorem cascade_two_coordinate_recovery {A : Type u} [Fintype A]
    {a b : A} (hab : a ≠ b) (L f g : A → ℝ)
    (hL : L a ≠ L b)
    (hSum : ∑ j, f j = ∑ j, g j)
    (hMoment : ∑ j, L j * f j = ∑ j, L j * g j)
    (h : ∀ j, j ≠ a → j ≠ b → f j = g j) : f = g := by
  classical
  let d : A → ℝ := fun j => f j - g j
  have hSupport (z : A) (hz : z ∉ ({a,b} : Finset A)) : d z = 0 := by
    have hne : z ≠ a ∧ z ≠ b := by simpa using hz
    exact sub_eq_zero.mpr (h z hne.1 hne.2)
  have h₁ : d a + d b = 0 := by
    have hh : (∑ z ∈ ({a,b} : Finset A), d z) = ∑ z, d z :=
      Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => hSupport z hz)
    rw [Finset.sum_insert (by simp [hab]), Finset.sum_singleton] at hh
    rw [hh]
    dsimp [d]
    rw [Finset.sum_sub_distrib, hSum, sub_self]
  have h₂ : L a * d a + L b * d b = 0 := by
    have hh : (∑ z ∈ ({a,b} : Finset A), L z * d z) = ∑ z, L z * d z :=
      Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => by rw [hSupport z hz, mul_zero])
    rw [Finset.sum_insert (by simp [hab]), Finset.sum_singleton] at hh
    rw [hh]
    dsimp [d]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hMoment, sub_self]
  have hb : d b = -d a := by linarith
  have ha : d a = 0 := by
    have hh : (L a - L b) * d a = 0 := by
      rw [hb] at h₂
      linarith only [h₂, show (L a - L b) * d a = L a * d a + L b * (-d a) by ring]
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hL)
  funext j
  by_cases hja : j = a
  · subst j; exact sub_eq_zero.mp ha
  · by_cases hjb : j = b
    · subst j
      have hb0 : d b = 0 := hb.trans (by rw [ha, neg_zero])
      exact sub_eq_zero.mp hb0
    · exact h j hja hjb

private theorem cascade_zero_moment_expectation {A V T : Type*} [Fintype A] [Fintype V]
    (F : T → A → ℝ) (L : A → ℝ) (moment : ∀ z, ∑ j, L j * F z j = 0)
    (w : ProbDist V) (Z : V → T) :
    (∑ j, L j * cascadeExpectation w (fun i => F (Z i) j)) = 0 := by
  unfold cascadeExpectation
  simp_rw [Finset.mul_sum, mul_left_comm (L _)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, moment, mul_zero]
  exact Finset.sum_const_zero

/-- Compress a finite mixture that preserves probability mass, one fixed
linear moment, and an arbitrary additional real statistic. -/
theorem cascade_affine_cardinality {A : Type u} {U : Type v} {T : Type w}
    [Fintype A] [Fintype U] (p : ProbDist U) (t : U → T) (F : T → A → ℝ)
    (stat : T → ℝ) {a b : A} (hab : a ≠ b) (L : A → ℝ) (hL : L a ≠ L b)
    (mass : ∀ z, ∑ j, F z j = 1) (moment : ∀ z, ∑ j, L j * F z j = 0) :
    ∃ k ≤ Fintype.card A, ∃ (q : ProbDist (Fin k)) (t' : Fin k → T),
      (∀ j, cascadeExpectation q (fun i => F (t' i) j) =
        cascadeExpectation p (fun i => F (t i) j)) ∧
      cascadeExpectation q (fun i => stat (t' i)) = cascadeExpectation p (fun i => stat (t i)) := by
  classical
  let s : Finset A := (Finset.univ.erase a).erase b
  let J := Option s
  let Φ : T → J → ℝ := fun z j => j.elim (stat z) (fun j => F z j)
  let x : J → ℝ := fun j => cascadeExpectation p (fun i => Φ (t i) j)
  have hcard : finrank ℝ (J → ℝ) + 1 = Fintype.card A := by
    have hba : b ∈ Finset.univ.erase a := by simp [Ne.symm hab]
    unfold J s
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_coe,
      Finset.card_erase_of_mem hba, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    have hA : 2 ≤ Fintype.card A := by
      have hb' := Finset.card_pos.mpr ⟨b,hba⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ] at hb'
      omega
    omega
  have hx : x ∈ convexHull ℝ (Set.range Φ) := by
    refine mem_convexHull_of_exists_fintype p.pmf (fun i => Φ (t i)) p.nonneg p.sum_one
      (fun i => Set.mem_range_self (t i)) ?_
    funext j
    simp [x, cascadeExpectation, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨I, hI, vec, w, hr, haff, hp, hs, hv⟩ := eq_pos_convex_span_of_mem_convexHull hx
  letI : Fintype I := hI
  let e := Fintype.equivFin I
  let v : I → T := fun i => Classical.choose (hr (Set.mem_range_self i))
  let q : ProbDist (Fin (Fintype.card I)) :=
    ⟨fun i => w (e.symm i), fun i => (hp (e.symm i)).le, by rw [e.symm.sum_comp w, hs]⟩
  let t' : Fin (Fintype.card I) → T := fun i => v (e.symm i)
  have hvcoord (j : J) :
      cascadeExpectation q (fun i => Φ (t' i) j) = x j := by
    change (∑ i, w (e.symm i) * Φ (v (e.symm i)) j) = x j
    rw [e.symm.sum_comp (fun i => w i * Φ (v i) j)]
    have h v' : Φ (v v') = vec v' := Classical.choose_spec (hr (Set.mem_range_self v'))
    simp_rw [h]
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hv j
  have hspan := Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range vec))) 1
  have hbound := haff.card_le_finrank_succ.trans (hspan.trans_eq hcard)
  refine ⟨Fintype.card I, hbound, q, t', ?_, hvcoord none⟩
  let f : A → ℝ := fun j => cascadeExpectation q (fun i => F (t' i) j)
  let g : A → ℝ := fun j => cascadeExpectation p (fun i => F (t i) j)
  have hm (k : ℕ) (w : ProbDist (Fin k)) (Z : Fin k → T) :
      (∑ j, cascadeExpectation w (fun i => F (Z i) j)) = 1 := by
    rw [← cascadeExpectation_sum]
    simp_rw [mass]
    exact cascadeExpectation_const w 1
  have hmp : (∑ j, g j) = 1 := by
    rw [show (∑ j, g j) = cascadeExpectation p (fun i => ∑ j, F (t i) j) from
      (cascadeExpectation_sum _ _).symm]
    simp_rw [mass]
    exact cascadeExpectation_const p 1
  have heq := cascade_two_coordinate_recovery hab L f g hL ((hm _ q t').trans hmp.symm)
    ((cascade_zero_moment_expectation F L moment q t').trans (cascade_zero_moment_expectation F L moment p t).symm) (fun j hja hjb => ?_)
  · exact congrFun heq
  · have hj : j ∈ s := by simp [s, hja, hjb]
    exact hvcoord (some ⟨j,hj⟩)

end InfoTheory.PaperProofs.CascadeRateDistortion
