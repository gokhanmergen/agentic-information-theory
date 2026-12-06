import InfoTheory.Solutions.MacWithFeedbackSupport.MaskGap
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.LinearCombination

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

/-- The expected number of retained positions under the uniform law on masks is (k/2). -/
theorem half_mask_mean (k : ℕ) :
    (1 / 2 : ℝ)^k * (∑ s : Finset (Fin k), (s.card : ℝ)) = (k : ℝ) / 2 := by
  let e : Finset (Fin k) ≃ Finset (Fin k) :=
    Function.Involutive.toPerm (fun s => sᶜ) compl_compl
  have hcomp (s : Finset (Fin k)) : (s.card : ℝ) + ((e s).card : ℝ) = k := by
    change (s.card : ℝ) + ((sᶜ).card : ℝ) = k
    exact_mod_cast (by simpa [add_comm] using Finset.card_add_card_compl s :
      s.card + (sᶜ).card = k)
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Finset (Fin k)))) rfl
    (fun s _ => hcomp s)
  rw [Finset.sum_add_distrib, e.sum_comp (fun s => (s.card : ℝ))] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
  have hp := congrArg ((1 / 2 : ℝ)^k * ·) hsum
  have hpow : (1 / 2 : ℝ)^k * 2^k = 1 := by rw [← mul_pow]; norm_num
  rw [← mul_assoc, hpow, one_mul] at hp
  linarith only [hp]

/-- A strict gap on a single singleton mask suffices to make the average support
strictly smaller than half the global bound. The bound is stated without any
compactness or attainment assumptions on the possible strategy laws. -/
theorem half_mask_support_le {k : ℕ} (i : Fin k) (x : Finset (Fin k) → ℝ)
    {cap gap : ℝ}
    (hcap : ∀ s, x s ≤ (s.card : ℝ) * cap)
    (hgap : x {i} + gap ≤ cap) :
    ((1 / 2 : ℝ)^k / k) * (∑ s, x s) ≤ cap / 2 - ((1 / 2 : ℝ)^k / k) * gap := by
  let δ (s : Finset (Fin k)) : ℝ := if s = {i} then gap else 0
  have hδ : ∑ s, δ s = gap := by simp [δ]
  have hx : ∑ s, x s ≤ (∑ s : Finset (Fin k), (s.card : ℝ)) * cap - gap := by
    rw [Finset.sum_mul, ← hδ, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases hs : s = {i}
    · subst s
      simpa [δ, le_sub_iff_add_le] using hgap
    · simpa [δ, hs] using hcap s
  have hk : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  apply (mul_le_mul_of_nonneg_left hx (show 0 ≤ (1 / 2 : ℝ)^k / k by positivity)).trans_eq
  rw [mul_sub]
  congr 1
  have hmean := half_mask_mean k
  rw [div_mul_eq_mul_div, ← mul_assoc, hmean]
  field_simp

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.half_mask_mean,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.half_mask_support_le] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
