import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Hom.PowersetCard
import InfoTheory.Core

/-! Cardinality and width estimates for the quantile degradation brackets. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

private def bracketEmbedding {n : ℕ} (f : Fin n →o Fin (n + 1)) : Fin n ↪o Fin (2 * n) :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨i.val + (f i).val, by have := i.isLt; have := (f i).isLt; omega⟩)
    (by
      intro i j hij
      have h : (f i).val ≤ (f j).val := f.monotone hij.le
      exact Nat.add_lt_add_of_lt_of_le hij h)

/-- There are at most `binom(2n,n)` endpoint channels encoded by monotone
quantile vectors with `n` entries and `n+1` possible values. -/
theorem monotone_bracket_card_le (n : ℕ) :
    Nat.card {f : Fin n → Fin (n + 1) // Monotone f} ≤ Nat.choose (2 * n) n := by
  classical
  let code (f : {f : Fin n → Fin (n + 1) // Monotone f}) : Set.powersetCard (Fin (2 * n)) n :=
    Set.powersetCard.ofFinEmbEquiv (bracketEmbedding ⟨f.val, f.property⟩)
  have hinj : Function.Injective code := by
    intro f g heq
    have hemb := Set.powersetCard.ofFinEmbEquiv.injective heq
    apply Subtype.ext
    funext i
    apply Fin.ext
    have h := congrArg (fun e : Fin n ↪o Fin (2 * n) => (e i).val) hemb
    change i.val + (f.val i).val = i.val + (g.val i).val at h
    exact Nat.add_left_cancel h
  have hc := Nat.card_le_card_of_injective code hinj
  simpa only [Set.powersetCard.card, Nat.card_fin] using hc

private theorem sum_cell_width_le {n : ℕ} (a b : Fin n → ℝ) (lo hi : ℝ) (hlohi : lo ≤ hi)
    (hlo : ∀ i, lo ≤ a i) (hhi : ∀ i, b i ≤ hi)
    (hinterval : ∀ i, a i ≤ b i) (hsep : ∀ i j, i < j → b i ≤ a j) :
    (∑ i, (b i - a i)) ≤ hi - lo := by
  induction n generalizing lo with
  | zero => simpa using sub_nonneg.mpr hlohi
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h := ih (fun i => a i.succ) (fun i => b i.succ) (b 0) (hhi 0)
      (fun i => hsep 0 i.succ (Fin.succ_pos i)) (fun i => hhi i.succ)
      (fun i => hinterval i.succ) (fun i j hij => hsep i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
    linarith [hlo 0]

/-- Separated quantile-cell intervals in `[0,1]` have total oscillation
at most one. Rounding both ends to a mesh of size `1/n` gives width
at most `3/n` after averaging the cells. -/
theorem rounded_bracket_mean_width_le {n : ℕ} (hn : 0 < n) (a b r s : Fin n → ℝ)
    (hlo : ∀ i, 0 ≤ a i) (hhi : ∀ i, b i ≤ 1)
    (hinterval : ∀ i, a i ≤ b i) (hsep : ∀ i j, i < j → b i ≤ a j)
    (hr : ∀ i, a i - 1 / n ≤ r i) (hs : ∀ i, s i ≤ b i + 1 / n) :
    (∑ i, (s i - r i)) / n ≤ 3 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply (div_le_div_iff_of_pos_right hn').mpr
  calc
    _ ≤ ∑ i, (b i - a i + 2 / n) := Finset.sum_le_sum fun i _ => by
      rw [show (2 : ℝ) / n = 1 / n + 1 / n by ring]
      linarith [hr i, hs i]
    _ = (∑ i, (b i - a i)) + 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_div_assoc, mul_comm (n : ℝ) 2, mul_div_cancel_right₀ _ hn'.ne']
    _ ≤ _ := by linarith [sum_cell_width_le a b 0 1 zero_le_one hlo hhi hinterval hsep]

run_cmd do
  for decl in [``monotone_bracket_card_le, ``rounded_bracket_mean_width_le] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
