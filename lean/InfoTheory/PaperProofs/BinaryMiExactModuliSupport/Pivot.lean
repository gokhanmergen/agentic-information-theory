import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Finite-dimensional reduction of mixtures with two scalar constraints. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinaryMiExactModuli

private lemma exists_pivot {ι : Type*} [Fintype ι] (s : Finset ι) (hs : 3 < s.card)
    (d c : ι → ℝ) :
    ∃ v : ι → ℝ, (∀ i ∉ s, v i = 0) ∧
      (∃ i, v i ≠ 0) ∧ (∑ i, v i) = 0 ∧ (∑ i, v i * d i) = 0 ∧ (∑ i, v i * c i) = 0 := by
  classical
  let points (i : s) : Fin 3 → ℝ := ![1, d i, c i]
  have hdep : ¬ LinearIndependent ℝ points := by
    intro h
    have hc := h.fintype_card_le_finrank
    simp at hc
    omega
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let v (i : ι) := if h : i ∈ s then a ⟨i, h⟩ else 0
  refine ⟨v, fun i hi => dite_eq_right hi, ⟨i, by simpa [v, i.property] using hi⟩, ?_⟩
  have hcoord (j : Fin 3) : ∑ i : s, a i * points i j = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply] using congrFun ha j
  have hext (f : ι → ℝ) : (∑ i : s, a i * f i) = ∑ i, v i * f i := by
    calc
      (∑ i : s, a i * f i) = ∑ i : s, v i * f i :=
        Finset.sum_congr rfl fun i _ => by simp [v, i.property]
      _ = ∑ i ∈ s, v i * f i := (Finset.sum_subtype s (fun _ => Iff.rfl) (fun i => v i * f i)).symm
      _ = ∑ i, v i * f i :=
        Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by simp [v, hi]
  have h0 : (∑ i : s, a i * (fun _ : ι => (1 : ℝ)) i) = 0 := by simpa [points] using hcoord 0
  have h1 : (∑ i : s, a i * d i) = 0 := by simpa [points] using hcoord 1
  have h2 : (∑ i : s, a i * c i) = 0 := by simpa [points] using hcoord 2
  rw [hext (fun _ => 1)] at h0
  rw [hext d] at h1
  rw [hext c] at h2
  exact ⟨by simpa using h0, h1, h2⟩

private lemma pivot_step {ι : Type*} [Fintype ι] (w d c g : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : 3 < (Finset.univ.filter (fun i => 0 < w i)).card) :
    ∃ w' : ι → ℝ, (∀ i, 0 ≤ w' i) ∧ (∀ i, w i = 0 → w' i = 0) ∧
      (Finset.univ.filter (fun i => 0 < w' i)).card <
        (Finset.univ.filter (fun i => 0 < w i)).card ∧
      (∑ i, w' i) = (∑ i, w i) ∧ (∑ i, w' i * d i) = (∑ i, w i * d i) ∧
      (∑ i, w' i * c i) = (∑ i, w i * c i) ∧ (∑ i, w i * g i) ≤ (∑ i, w' i * g i) := by
  classical
  let s := Finset.univ.filter (fun i => 0 < w i)
  obtain ⟨v, hv, hnz, hv0, hvd, hvc⟩ := exists_pivot s hs d c
  -- Orient the perturbation so that the objective cannot decrease.
  obtain ⟨v, hv, hnz, hv0, hvd, hvc, hvg⟩ :
      ∃ v : ι → ℝ, (∀ i ∉ s, v i = 0) ∧ (∃ i, v i ≠ 0) ∧ (∑ i, v i) = 0 ∧
        (∑ i, v i * d i) = 0 ∧ (∑ i, v i * c i) = 0 ∧ 0 ≤ ∑ i, v i * g i := by
    by_cases hg : 0 ≤ ∑ i, v i * g i
    · exact ⟨v, hv, hnz, hv0, hvd, hvc, hg⟩
    · refine ⟨fun i => -v i, fun i hi => by simp [hv i hi], ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨i, hi⟩ := hnz
        exact ⟨i, neg_ne_zero.mpr hi⟩
      · simp only [Finset.sum_neg_distrib, hv0, neg_zero]
      · simp only [neg_mul, Finset.sum_neg_distrib, hvd, neg_zero]
      · simp only [neg_mul, Finset.sum_neg_distrib, hvc, neg_zero]
      · simpa only [neg_mul, Finset.sum_neg_distrib, neg_nonneg] using (le_of_not_ge hg)
  let negs := Finset.univ.filter (fun i => v i < 0)
  have hnegs : negs.Nonempty := by
    by_contra h
    have hpos : ∀ i, 0 ≤ v i := fun i => le_of_not_gt fun hi =>
      h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    obtain ⟨i, hi⟩ := hnz
    exact hi ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => hpos i).mp hv0 i (Finset.mem_univ i))
  obtain ⟨i₀, hi₀, hmin⟩ := negs.exists_min_image (fun i => w i / (-v i)) hnegs
  let stepSize := w i₀ / (-v i₀)
  have hi₀neg : v i₀ < 0 := (Finset.mem_filter.mp hi₀).2
  have hi₀s : i₀ ∈ s := by
    by_contra h
    have := hv i₀ h
    linarith
  have hstepSize : 0 ≤ stepSize := div_nonneg (hw _) (neg_nonneg.mpr hi₀neg.le)
  let w' (i : ι) := w i + stepSize * v i
  have hw' (i : ι) : 0 ≤ w' i := by
    by_cases hi : v i < 0
    · have h := (le_div_iff₀ (neg_pos.mpr hi)).mp
        (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      change 0 ≤ w i + stepSize * v i
      change stepSize * (-v i) ≤ w i at h
      rw [mul_neg] at h
      linarith only [h]
    · exact add_nonneg (hw _) (mul_nonneg hstepSize (le_of_not_gt hi))
  have hw'zero : w' i₀ = 0 := by
    dsimp [w', stepSize]
    field_simp [ne_of_lt hi₀neg]
    ring
  have hsub : Finset.univ.filter (fun i => 0 < w' i) ⊂ s := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro i hi
      by_contra h
      have hw0 : w i = 0 := (le_of_not_gt (fun h' =>
        h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩))).antisymm (hw i)
      have hi' := (Finset.mem_filter.mp hi).2
      simp [w', hw0, hv i h] at hi'
    · intro h
      have hi' : i₀ ∈ Finset.univ.filter (fun i => 0 < w' i) := h.symm ▸ hi₀s
      simp [hw'zero] at hi'
  refine ⟨w', hw', ?_, Finset.card_lt_card hsub, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h : i ∉ s := by simp [s, hi]
    simp [w', hi, hv i h]
  · simp [w', Finset.sum_add_distrib, ← Finset.mul_sum, hv0]
  · simp [w', add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hvd]
  · simp [w', add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hvc]
  · simpa [w', add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] using
      (le_add_of_nonneg_right (mul_nonneg hstepSize hvg) :
        (∑ i, w i * g i) ≤ (∑ i, w i * g i) + stepSize * ∑ i, v i * g i)

/-- A finite nonnegative mixture can preserve its total and two moments using
at most three weights, while weakly increasing a prescribed linear objective. -/
theorem three_weight_pivot {ι : Type*} [Fintype ι] (w d c g : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ w' : ι → ℝ, (∀ i, 0 ≤ w' i) ∧ (∀ i, w i = 0 → w' i = 0) ∧ (Finset.univ.filter (fun i => 0 < w' i)).card ≤ 3 ∧
      (∑ i, w' i) = (∑ i, w i) ∧ (∑ i, w' i * d i) = (∑ i, w i * d i) ∧
      (∑ i, w' i * c i) = (∑ i, w i * c i) ∧ (∑ i, w i * g i) ≤ (∑ i, w' i * g i) := by
  classical
  generalize hsize : (Finset.univ.filter (fun i => 0 < w i)).card = n
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hn : n ≤ 3
    · exact ⟨w, hw, fun _ h => h, by omega, rfl, rfl, rfl, le_rfl⟩
    · obtain ⟨v, hv, hvz, hcard, hvw, hvd, hvc, hvg⟩ :=
        pivot_step w d c g hw (by omega)
      obtain ⟨u, hu, huz, huc, huv, hud, huc', hug⟩ := ih _ (hsize ▸ hcard) v hv rfl
      exact ⟨u, hu, fun i h => huz i (hvz i h), huc, huv.trans hvw, hud.trans hvd, huc'.trans hvc, hvg.trans hug⟩

end InfoTheory.PaperProofs.BinaryMiExactModuli
