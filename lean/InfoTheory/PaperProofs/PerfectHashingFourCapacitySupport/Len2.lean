import InfoTheory.PaperProofs.PerfectHashingFourCapacitySupport.Concat
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Analysis.Convex.DoublyStochasticMatrix

/-!
# Proposition 1: the length-2 barrier

For a distribution `P` on `[4]²` with uniform marginals, `π(P) ≤ 1 - (29/32)²`, so Lemma 6
gives at most `(1/3) log₂(32/29)`.  The proof uses the Egorychev–Falikman theorem (van der
Waerden's conjecture), which enters as the explicit hypothesis `VanDerWaerdenBound`.
-/

open scoped BigOperators
open Finset Matrix
open InfoTheory InfoTheory.Problems.PerfectHashingFourCapacity

namespace InfoTheory.PaperProofs.PerfectHashingFourCapacity

/-- **Egorychev (1981) / Falikman (1981)** (van der Waerden's permanent conjecture): every
`n × n` doubly stochastic real matrix has permanent at least `n!/nⁿ`. -/
def VanDerWaerdenBound : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A ∈ doublyStochastic ℝ (Fin n) →
    (n.factorial : ℝ) / (n : ℝ) ^ n ≤ A.permanent

/-- Splitting a 4-tuple of length-2 words into its two columns. -/
def colSplit : (Fin 4 → (Fin 2 → Fin 4)) ≃ (Fin 4 → Fin 4) × (Fin 4 → Fin 4) where
  toFun x := (fun r => x r 0, fun r => x r 1)
  invFun p r := ![p.1 r, p.2 r]
  left_inv x := by funext r t; fin_cases t <;> rfl
  right_inv p := rfl

lemma card_injective_fin4 :
    ((univ : Finset (Fin 4 → Fin 4)).filter Function.Injective).card = 24 := by
  decide

/-- Sum over injective `h : Fin 4 → Fin 4` equals the sum over permutations. -/
lemma sum_injective_eq_sum_perm (F : (Fin 4 → Fin 4) → ℝ) :
    ∑ h : Fin 4 → Fin 4, (if Function.Injective h then F h else 0) =
      ∑ σ : Equiv.Perm (Fin 4), F σ := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun h hh => Equiv.ofBijective h
      (Finite.injective_iff_bijective.1 (mem_filter.1 hh).2)) (fun σ _ => ⇑σ)
    (fun _ _ => mem_univ _) (fun σ _ => mem_filter.2 ⟨mem_univ _, σ.injective⟩)
    (fun _ _ => rfl) (fun σ _ => by ext; rfl) (fun _ _ => rfl)

/-- For injective `f`, summing over injective `g` gives `Σ_σ ∏_i P(i, σ i)`. -/
lemma sum_inj_comp (Pm : Fin 4 → Fin 4 → ℝ) {f : Fin 4 → Fin 4} (hf : Function.Injective f) :
    ∑ g : Fin 4 → Fin 4, (if Function.Injective g then ∏ r, Pm (f r) (g r) else 0) =
      ∑ σ : Equiv.Perm (Fin 4), ∏ i, Pm i (σ i) := by
  classical
  set e : Fin 4 ≃ Fin 4 := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf) with he
  have hprod : ∀ g : Fin 4 → Fin 4, ∏ r, Pm (f r) (g r) = ∏ i, Pm i (g (e.symm i)) := by
    intro g
    rw [← Equiv.prod_comp e.symm (fun r => Pm (f r) (g r))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : f (e.symm i) = i := Equiv.ofBijective_apply_symm_apply f _ i
    rw [this]
  simp_rw [hprod]
  rw [← sum_injective_eq_sum_perm (fun h => ∏ i, Pm i (h i))]
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl (Fin 4))) _ _ fun g => ?_
  have hiff : Function.Injective ((e.arrowCongr (Equiv.refl (Fin 4))) g) ↔
      Function.Injective g := by
    change Function.Injective (fun i => g (e.symm i)) ↔ _
    exact ⟨fun h => by
      have := h.comp e.injective
      simpa [Function.comp_def] using this, fun h => h.comp e.symm.injective⟩
  by_cases hg : Function.Injective g
  · rw [if_pos hg, if_pos (hiff.2 hg)]; rfl
  · rw [if_neg hg, if_neg (fun h => hg (hiff.1 h))]

/-- `π ≤ 1 - (29/32)²` gives `(1/(3·2)) log₂(1/(1-π)) ≤ (1/3) log₂(32/29)`. -/
lemma len2_log_bound {π : ℝ} (h : π ≤ 1 - (29 / 32) ^ 2) :
    1 / (3 * 2) * log2 (1 / (1 - π)) ≤ 1 / 3 * log2 (32 / 29) := by
  have hq : (29 / 32 : ℝ) ^ 2 ≤ 1 - π := by linarith
  have hq0 : 0 < 1 - π := by
    have : (0 : ℝ) < (29 / 32) ^ 2 := by norm_num
    linarith
  have h1 : 1 / (1 - π) ≤ (32 / 29) ^ 2 := by
    rw [div_le_iff₀ hq0]
    have : (32 / 29 : ℝ) ^ 2 * (29 / 32) ^ 2 = 1 := by norm_num
    nlinarith
  have hl2 := Real.log_pos one_lt_two
  have h2 : Real.log (1 / (1 - π)) ≤ 2 * Real.log (32 / 29) := by
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  unfold log2
  have h3 : Real.log (1 / (1 - π)) / Real.log 2 ≤ 2 * Real.log (32 / 29) / Real.log 2 :=
    div_le_div_of_nonneg_right h2 hl2.le
  have : 2 * Real.log (32 / 29) / Real.log 2 = 2 * (Real.log (32 / 29) / Real.log 2) := by ring
  linarith

set_option maxHeartbeats 800000 in
/-- **Proposition 1 (length-2 concatenation barrier).** Assume the Egorychev–Falikman theorem.
If `P` is a distribution on `[4]²` with both marginals uniform, then `π(P) ≤ 1 - (29/32)²`, so
Lemma 6 yields at most `(1/(3·2)) log₂(1/(1 - π(P))) ≤ (1/3) log₂(32/29)`. -/
theorem prop1_len2_barrier (hVdW : VanDerWaerdenBound) (P : (Fin 2 → Fin 4) → ℝ)
    (hP0 : ∀ v, 0 ≤ P v)
    (hrow : ∀ a : Fin 4, ∑ b : Fin 4, P ![a, b] = 1 / 4)
    (hcol : ∀ b : Fin 4, ∑ a : Fin 4, P ![a, b] = 1 / 4) :
    piSep P ≤ 1 - (29 / 32) ^ 2 ∧
      1 / (3 * 2) * log2 (1 / (1 - piSep P)) ≤ 1 / 3 * log2 (32 / 29) := by
  classical
  set Pm : Fin 4 → Fin 4 → ℝ := fun a b => P ![a, b] with hPm
  -- rewrite `π` as a sum over column pairs
  have hsplit : piSep P = ∑ f : Fin 4 → Fin 4, ∑ g : Fin 4 → Fin 4,
      (∏ r, Pm (f r) (g r)) * ((if Function.Injective f then 1 else 0) +
        (if Function.Injective g then 1 else 0) -
        (if Function.Injective f then 1 else 0) * (if Function.Injective g then 1 else 0)) := by
    unfold piSep
    rw [Fintype.sum_equiv colSplit _ (fun p => (∏ r, Pm (p.1 r) (p.2 r)) *
      ((if Function.Injective p.1 then 1 else 0) + (if Function.Injective p.2 then 1 else 0) -
        (if Function.Injective p.1 then 1 else 0) * (if Function.Injective p.2 then 1 else 0)))
      (fun x => ?_), Fintype.sum_prod_type]
    have hx : x = fun r => ![x r 0, x r 1] := by funext r t; fin_cases t <;> rfl
    have hsep : Sep4 x ↔ Function.Injective (fun r => x r 0) ∨
        Function.Injective (fun r => x r 1) := by
      unfold Sep4; exact Fin.exists_fin_two
    have hcs : colSplit x = (fun r => x r 0, fun r => x r 1) := rfl
    rw [hcs]
    dsimp only
    congr 1
    · refine Finset.prod_congr rfl fun r _ => ?_
      rw [hPm]; dsimp only; congr 1; funext t; fin_cases t <;> rfl
    · by_cases h0 : Function.Injective (fun r => x r 0) <;>
        by_cases h1 : Function.Injective (fun r => x r 1) <;> simp [hsep, h0, h1]
  -- first-column term
  have hT1 : ∑ f : Fin 4 → Fin 4, ∑ g : Fin 4 → Fin 4,
      (∏ r, Pm (f r) (g r)) * (if Function.Injective f then 1 else 0) = 3 / 32 := by
    have : ∀ f : Fin 4 → Fin 4, ∑ g : Fin 4 → Fin 4,
        (∏ r, Pm (f r) (g r)) * (if Function.Injective f then 1 else 0) =
        (if Function.Injective f then (1 / 4 : ℝ) ^ 4 else 0) := by
      intro f
      rw [← Finset.sum_mul, ← Fintype.prod_sum (fun r b => Pm (f r) b)]
      simp only [hPm, hrow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      split_ifs <;> ring
    simp_rw [this]
    rw [← Finset.sum_filter, Finset.sum_const, card_injective_fin4]
    norm_num
  have hT2 : ∑ f : Fin 4 → Fin 4, ∑ g : Fin 4 → Fin 4,
      (∏ r, Pm (f r) (g r)) * (if Function.Injective g then 1 else 0) = 3 / 32 := by
    rw [Finset.sum_comm]
    have : ∀ g : Fin 4 → Fin 4, ∑ f : Fin 4 → Fin 4,
        (∏ r, Pm (f r) (g r)) * (if Function.Injective g then 1 else 0) =
        (if Function.Injective g then (1 / 4 : ℝ) ^ 4 else 0) := by
      intro g
      rw [← Finset.sum_mul, ← Fintype.prod_sum (fun r a => Pm a (g r))]
      simp only [hPm, hcol, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      split_ifs <;> ring
    simp_rw [this]
    rw [← Finset.sum_filter, Finset.sum_const, card_injective_fin4]
    norm_num
  -- the permanent term
  set per := ∑ σ : Equiv.Perm (Fin 4), ∏ i, Pm i (σ i) with hper
  have hT3 : ∑ f : Fin 4 → Fin 4, ∑ g : Fin 4 → Fin 4,
      (∏ r, Pm (f r) (g r)) * ((if Function.Injective f then 1 else 0) *
        (if Function.Injective g then 1 else 0)) = 24 * per := by
    have : ∀ f : Fin 4 → Fin 4, ∑ g : Fin 4 → Fin 4,
        (∏ r, Pm (f r) (g r)) * ((if Function.Injective f then 1 else 0) *
          (if Function.Injective g then 1 else 0)) =
        (if Function.Injective f then per else 0) := by
      intro f
      split_ifs with hf
      · rw [hper, ← sum_inj_comp Pm hf]
        refine Finset.sum_congr rfl fun g _ => ?_
        split_ifs <;> ring
      · simp
    simp_rw [this]
    rw [← Finset.sum_filter, Finset.sum_const, card_injective_fin4]
    simp
  have hper : (3 / 32 : ℝ) ^ 2 / 24 ≤ per := by
    set A : Matrix (Fin 4) (Fin 4) ℝ := fun a b => 4 * Pm a b with hA
    have hAds : A ∈ doublyStochastic ℝ (Fin 4) := by
      rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
      · show 0 ≤ 4 * P ![i, j]
        have := hP0 ![i, j]; positivity
      · show ∑ j, 4 * P ![i, j] = 1
        rw [← Finset.mul_sum, hrow]; norm_num
      · show ∑ i, 4 * P ![i, j] = 1
        rw [← Finset.mul_sum, hcol]; norm_num
    have h := hVdW 4 A hAds
    have hpermA : A.permanent = 4 ^ 4 * per := by
      rw [← Matrix.permanent_transpose]
      unfold Matrix.permanent
      rw [hper, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      show ∏ x, (4 * Pm x (σ x)) = _
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpermA] at h
    norm_num [Nat.factorial] at h
    linarith
  have hπ : piSep P = 3 / 32 + 3 / 32 - 24 * per := by
    rw [hsplit, ← hT3]
    have e : ∀ f : Fin 4 → Fin 4, ∑ g : Fin 4 → Fin 4,
        (∏ r, Pm (f r) (g r)) * ((if Function.Injective f then 1 else 0) +
          (if Function.Injective g then 1 else 0) -
          (if Function.Injective f then 1 else 0) * (if Function.Injective g then 1 else 0)) =
        (∑ g : Fin 4 → Fin 4, (∏ r, Pm (f r) (g r)) * (if Function.Injective f then 1 else 0)) +
        (∑ g : Fin 4 → Fin 4, (∏ r, Pm (f r) (g r)) * (if Function.Injective g then 1 else 0)) -
        ∑ g : Fin 4 → Fin 4, (∏ r, Pm (f r) (g r)) * ((if Function.Injective f then 1 else 0) *
          (if Function.Injective g then 1 else 0)) := by
      intro f
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      ring
    rw [Finset.sum_congr rfl fun f _ => e f, Finset.sum_sub_distrib, Finset.sum_add_distrib, hT1,
      hT2]
  have hπle : piSep P ≤ 1 - (29 / 32) ^ 2 := by rw [hπ]; nlinarith
  exact ⟨hπle, len2_log_bound hπle⟩

end InfoTheory.PaperProofs.PerfectHashingFourCapacity
