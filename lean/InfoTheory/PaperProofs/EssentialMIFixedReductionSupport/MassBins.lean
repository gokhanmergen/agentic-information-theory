import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Binning
import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Cutoff
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-! # Geometric mass bins and their finite ordering -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

/-- Every positive mass in \((0,1]\) has a geometric bin. -/
theorem exists_geometric_bin {a x : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hx : 0 < x) (hx₁ : x ≤ 1) : ∃ d : ℕ, a ^ (d + 1) < x ∧ x ≤ a ^ d := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx ha₁
  have he : ∃ n : ℕ, a ^ (n + 1) < x :=
    ⟨n, (show a ^ (n + 1) ≤ a ^ n by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) ha₁.le).trans_lt hn⟩
  let d := Nat.find he
  refine ⟨d, Nat.find_spec he, ?_⟩
  cases h : d with
  | zero => simpa using hx₁
  | succ k =>
    by_contra hh
    have hbad : a ^ (k + 1) < x := by simpa [h] using lt_of_not_ge hh
    have hn' : d ≤ k := Nat.find_min' he hbad
    omega

/-- Geometric bins give the comparable-mass ratio \(1/a\). -/
theorem geometric_bin_ratio {a : ℝ} (ha : 0 < a) (d : ℕ) :
    a ^ d / a ^ (d + 1) = a⁻¹ := by
  rw [pow_succ]
  field_simp [ha.ne']

/-- A finite subtype can be enumerated in order of any natural-valued label,
with ties kept as distinct entries. -/
theorem exists_sorted_label_equiv {ι : Type*} (S : Finset ι) (d : ι → ℕ) :
    ∃ e : Fin S.card ≃ S, Monotone (fun i => d (e i)) := by
  classical
  let e₀ := S.equivFin.symm
  let f : Fin S.card → ℕ := fun i => d (e₀ i)
  refine ⟨(Tuple.sort f).trans e₀, ?_⟩
  exact Tuple.monotone_sort f

end InfoTheory.PaperProofs.EssentialMIFixedReduction
