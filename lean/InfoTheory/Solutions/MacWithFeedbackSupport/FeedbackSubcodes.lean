import InfoTheory.Solutions.MacWithFeedbackSupport.FeedbackCodes
import Mathlib.Algebra.Group.Fin.Basic

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport.FeedbackCode

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

private def shiftedEmbedding {M K : ℕ} [NeZero K] (h : M ≤ K) (s : Fin K) : Fin M ↪ Fin K :=
  ⟨fun m => s + Fin.castLE h m, fun _ _ he => Fin.castLE_injective h (add_left_cancel he)⟩

private theorem exists_shifted_sum_le {M K : ℕ} [NeZero K] (h : M ≤ K) (f : Fin K → ℝ) :
    ∃ s : Fin K, (∑ m, f (shiftedEmbedding h s m)) ≤
      ((M : ℝ) / K) * ∑ t, f t := by
  classical
  have hK : (K : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne K
  have hsum (m : Fin M) : (∑ s : Fin K, f (shiftedEmbedding h s m)) = ∑ t, f t :=
    Equiv.sum_comp (Equiv.addRight (Fin.castLE h m)) f
  let v := ((M : ℝ) / K) * ∑ t, f t
  have htotal : (∑ s : Fin K, ∑ m, f (shiftedEmbedding h s m)) = ∑ _ : Fin K, v := by
    rw [Finset.sum_comm]
    simp_rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold v
    field_simp
  by_contra! hno
  have hlt := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
    Finset.univ_nonempty (fun s _ => hno s)
  change (∑ _ : Fin K, v) < ∑ s : Fin K, ∑ m, f (shiftedEmbedding h s m) at hlt
  exact (not_lt_of_ge htotal.le) hlt

/-- Restrict both message sets to given positive sizes while preserving the average-error
bound. Averaging each cyclic shift in turn suffices for a Cartesian restriction. -/
theorem exists_restrict_avgError_le {n M₁ M₂ K₁ K₂ : ℕ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (h₁ : M₁ ≤ K₁) (h₂ : M₂ ≤ K₂)
    (c : FeedbackCode n K₁ K₂ X₁ X₂ Y) (W : MACChannel X₁ X₂ Y) :
    ∃ c' : FeedbackCode n M₁ M₂ X₁ X₂ Y, c'.avgError W ≤ c.avgError W := by
  have hK₁ := hM₁.trans_le h₁
  have hK₂ := hM₂.trans_le h₂
  have : NeZero M₁ := ⟨hM₁.ne'⟩
  have : NeZero M₂ := ⟨hM₂.ne'⟩
  have : NeZero K₁ := ⟨hK₁.ne'⟩
  have : NeZero K₂ := ⟨hK₂.ne'⟩
  obtain ⟨s₁, hs₁⟩ := exists_shifted_sum_le h₁ (fun a => ∑ b, c.errorAt W a b)
  let e₁ := shiftedEmbedding h₁ s₁
  obtain ⟨s₂, hs₂⟩ := exists_shifted_sum_le h₂ (fun b => ∑ a, c.errorAt W (e₁ a) b)
  let e₂ := shiftedEmbedding h₂ s₂
  refine ⟨c.restrict e₁ e₂, ?_⟩
  change (∑ a, ∑ b, c.errorAt W (e₁ a) b) ≤ _ at hs₁
  change (∑ b, ∑ a, c.errorAt W (e₁ a) (e₂ b)) ≤ _ at hs₂
  have hratio : (0 : ℝ) ≤ (M₂ : ℝ) / K₂ := by positivity
  have hcomp : (∑ a, ∑ b, c.errorAt W (e₁ a) (e₂ b)) ≤
      ((M₂ : ℝ) / K₂) * (((M₁ : ℝ) / K₁) * ∑ a, ∑ b, c.errorAt W a b) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_comm] at hs₁
    exact hs₂.trans (mul_le_mul_of_nonneg_left hs₁ hratio)
  have herror : (∑ a, ∑ b, (c.restrict e₁ e₂).errorAt W a b) ≤
      ∑ a, ∑ b, c.errorAt W (e₁ a) (e₂ b) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => c.restrict_errorAt_le W e₁ e₂ a b
  unfold avgError
  apply (mul_le_mul_of_nonneg_left (herror.trans hcomp) (by positivity)).trans_eq
  have h1 : (M₁ : ℝ) ≠ 0 := by exact_mod_cast hM₁.ne'
  have h2 : (M₂ : ℝ) ≠ 0 := by exact_mod_cast hM₂.ne'
  have h3 : (K₁ : ℝ) ≠ 0 := by exact_mod_cast hK₁.ne'
  have h4 : (K₂ : ℝ) ≠ 0 := by exact_mod_cast hK₂.ne'
  push_cast
  field_simp

end InfoTheory.Solutions.MacWithFeedbackSupport.FeedbackCode

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.FeedbackCode.exists_restrict_avgError_le
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
