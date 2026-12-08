import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.Regions
import Mathlib.Algebra.Group.Fin.Basic

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

open InfoTheory.Problems.CorrelatedSourcesOverBc
open scoped BigOperators

variable {U V X Y₁ Y₂ : Type*}
  [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
  [DecidableEq U] [DecidableEq V]

/-- A finite-block lossless source code with one common and two private indices. -/
structure GrayWynerCode (U V : Type*) (k m₀ m₁ m₂ : ℕ) where
  encode : (Fin k → U × V) → Fin m₀ × Fin m₁ × Fin m₂
  decode₁ : Fin m₀ × Fin m₁ → Fin k → U
  decode₂ : Fin m₀ × Fin m₂ → Fin k → V

noncomputable def GrayWynerCode.error {k m₀ m₁ m₂ : ℕ} (S : GrayWynerCode U V k m₀ m₁ m₂)
    (P : ProbDist (U × V)) : ℝ :=
  ∑ s : Fin k → U × V, (∏ i, P.pmf (s i)) *
    if S.decode₁ ((S.encode s).1, (S.encode s).2.1) = (fun i => (s i).1) ∧
       S.decode₂ ((S.encode s).1, (S.encode s).2.2) = (fun i => (s i).2)
    then 0 else 1

/-- Finite-block composition under average error. The indices can have any joint law. -/
theorem composeGrayWynerCode (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {k n m₀ m₁ m₂ : ℕ} [NeZero m₀] [NeZero m₁] [NeZero m₂]
    (S : GrayWynerCode U V k m₀ m₁ m₂) (C : CommonPrivateCode W n m₀ m₁ m₂) :
    ∃ (enc : (Fin k → U × V) → Fin n → X)
      (dec₁ : (Fin n → Y₁) → Fin k → U) (dec₂ : (Fin n → Y₂) → Fin k → V),
      bcJsccError P W k n enc dec₁ dec₂ ≤ S.error P + C.averageError := by
  classical
  let M := Fin m₀ × Fin m₁ × Fin m₂
  let enc (t : M) s := C.encode (S.encode s + t)
  let d₁ (t : M) y := S.decode₁ (C.decode₁ y - (t.1, t.2.1))
  let d₂ (t : M) y := S.decode₂ (C.decode₂ y - (t.1, t.2.2))
  let p (s : Fin k → U × V) := ∏ i, P.pmf (s i)
  have hp : ∑ s, p s = 1 := by
    dsimp [p]
    rw [← Fintype.prod_sum]
    simp [P.sum_one]
  have hper (t : M) : bcJsccError P W k n (enc t) (d₁ t) (d₂ t) ≤
      S.error P + ∑ s, p s * C.errorAt (S.encode s + t) := by
    let bad (s : Fin k → U × V) : ℝ :=
      if S.decode₁ ((S.encode s).1, (S.encode s).2.1) = (fun i => (s i).1) ∧
         S.decode₂ ((S.encode s).1, (S.encode s).2.2) = (fun i => (s i).2) then 0 else 1
    change _ ≤ (∑ s, p s * bad s) + _
    rw [← Finset.sum_add_distrib, bcJsccError]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => P.nonneg (s i))
    by_cases hs : S.decode₁ ((S.encode s).1, (S.encode s).2.1) = (fun i => (s i).1) ∧
      S.decode₂ ((S.encode s).1, (S.encode s).2.2) = (fun i => (s i).2)
    · have hz : bad s = 0 := ite_eq_left hs
      rw [hz, zero_add]
      unfold CommonPrivateCode.errorAt
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hc : C.decode₁ (fun i => (y i).1) =
          ((S.encode s + t).1, (S.encode s + t).2.1) ∧
          C.decode₂ (fun i => (y i).2) = ((S.encode s + t).1, (S.encode s + t).2.2)
      · have hd₁ : d₁ t (fun i => (y i).1) = (fun i => (s i).1) := by
          change S.decode₁ (C.decode₁ _ - (t.1, t.2.1)) = _
          rw [hc.1]
          change S.decode₁ (((S.encode s).1, (S.encode s).2.1) + (t.1, t.2.1) - (t.1, t.2.1)) = _
          simpa only [add_sub_cancel_right] using hs.1
        have hd₂ : d₂ t (fun i => (y i).2) = (fun i => (s i).2) := by
          change S.decode₂ (C.decode₂ _ - (t.1, t.2.2)) = _
          rw [hc.2]
          change S.decode₂ (((S.encode s).1, (S.encode s).2.2) + (t.1, t.2.2) - (t.1, t.2.2)) = _
          simpa only [add_sub_cancel_right] using hs.2
        simp [hc, hd₁, hd₂]
      · simp only [hc, ite_false, enc]
        split_ifs <;> simp [(W.power n).nonneg]
    · have hrow : (∑ y : Fin n → Y₁ × Y₂,
          if d₁ t (fun i => (y i).1) ≠ (fun i => (s i).1) ∨
             d₂ t (fun i => (y i).2) ≠ (fun i => (s i).2)
          then (W.power n).trans (enc t s) y else 0) ≤ 1 := by
        rw [← (W.power n).sum_one (enc t s)]
        exact Finset.sum_le_sum fun y _ => by split_ifs <;> simp [(W.power n).nonneg]
      have he : 0 ≤ C.errorAt (S.encode s + t) := by
        unfold CommonPrivateCode.errorAt
        refine Finset.sum_nonneg fun y _ => ?_
        split_ifs <;> simp [(W.power n).nonneg]
      simpa [bad, hs] using hrow.trans (le_add_of_nonneg_right he)
  have hsum : (∑ t : M, ∑ s, p s * C.errorAt (S.encode s + t)) = ∑ m : M, C.errorAt m := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have htranslate (s : Fin k → U × V) :
        ∑ t : M, C.errorAt (S.encode s + t) = ∑ m : M, C.errorAt m :=
      Equiv.sum_comp (Equiv.addLeft (S.encode s)) C.errorAt
    simp_rw [htranslate]
    rw [← Finset.sum_mul, hp, one_mul]
  have hc : (Fintype.card M : ℝ) = (m₀ * m₁ * m₂ : ℕ) := by
    push_cast
    simp [M, mul_assoc]
  have hn : 0 < (Fintype.card M : ℝ) := by positivity
  have hright : (Fintype.card M : ℝ) * (S.error P + C.averageError) =
      (Fintype.card M : ℝ) * S.error P + ∑ m : M, C.errorAt m := by
    rw [mul_add, CommonPrivateCode.averageError, ← hc, ← mul_div_assoc, mul_div_cancel_left₀ _ hn.ne']
  by_contra! h
  have hlt : ∀ t : M, S.error P + C.averageError <
      bcJsccError P W k n (enc t) (d₁ t) (d₂ t) := fun t => h (enc t) (d₁ t) (d₂ t)
  have hcontra := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset M))
    Finset.univ_nonempty (fun t _ => (hlt t).trans_le (hper t))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hright, Finset.sum_add_distrib, hsum,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hcontra
  exact (lt_irrefl _ hcontra)

/-- Any sequence of separated source and channel codes with matching index sizes yields
transmission at the same ratio, with the exact blocklength convention of the frozen model. -/
theorem isBcTransmissibleAtRatio_of_matching_codes
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∃ (m₀ m₁ m₂ : ℕ) (_ : 0 < m₀) (_ : 0 < m₁) (_ : 0 < m₂)
        (S : GrayWynerCode U V ⌊ρ * n⌋₊ m₀ m₁ m₂)
        (C : CommonPrivateCode W n m₀ m₁ m₂), S.error P ≤ ε ∧ C.averageError ≤ ε) :
    IsBcTransmissibleAtRatio P W ρ := by
  refine ⟨hρ, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨m₀, m₁, m₂, hm₀, hm₁, hm₂, S, C, hs, hc⟩ := hN n hn
  have _hm₀ : NeZero m₀ := ⟨hm₀.ne'⟩
  have _hm₁ : NeZero m₁ := ⟨hm₁.ne'⟩
  have _hm₂ : NeZero m₂ := ⟨hm₂.ne'⟩
  obtain ⟨enc, d₁, d₂, he⟩ := composeGrayWynerCode P W S C
  exact ⟨enc, d₁, d₂, he.trans (by linarith)⟩

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
