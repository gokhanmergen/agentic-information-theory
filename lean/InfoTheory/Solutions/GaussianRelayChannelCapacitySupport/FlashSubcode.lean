import InfoTheory.Known.CostConstrainedCoding
import InfoTheory.Bridge.GaussianConverse

open scoped BigOperators

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

open InfoTheory.Bridge (log_max_one_floor_rpow_two_ge)
open InfoTheory.Known.CostConstrainedCoding

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- Restrict an average-error code to any number of messages up to half
its original size, preserving the per-codeword cost bound. -/
theorem restrict_cost_code (W : DMC α β) (c : α → ℝ) {B δ : ℝ} (hδ : 0 < δ)
    {n M K : ℕ} (hK : 0 < K) (hKM : 2*K ≤ M)
    (enc : Fin M → Fin n → α) (dec : (Fin n → β) → Fin M)
    (hcost : ∀ m, ∑ i, c (enc m i) ≤ (n : ℝ) * B)
    (herror : dmcAvgError W n M enc dec ≤ δ / 2) :
    ∃ (e : Fin K → Fin n → α) (d : (Fin n → β) → Fin K),
      (∀ m, ∑ i, c (e m i) ≤ (n : ℝ) * B) ∧ ∀ m, msgError W e d m ≤ δ := by
  classical
  have hM : 0 < M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  let Good := Finset.univ.filter fun m : Fin M => msgError W enc dec m ≤ δ
  have hsum : (∑ m, msgError W enc dec m) ≤ (M : ℝ) * (δ / 2) := by
    rw [dmcAvgError_eq_msgError W hM, one_div, inv_mul_le_iff₀ hMr] at herror
    exact herror
  have hbad : δ * (Goodᶜ.card : ℝ) ≤ (M : ℝ) * (δ / 2) := calc
    _ ≤ ∑ m ∈ Goodᶜ, msgError W enc dec m := by
      rw [mul_comm, ← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun m hm => ?_
      simp only [Good, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hm
      exact hm.le
    _ ≤ _ := (Finset.sum_le_univ_sum_of_nonneg fun m => msgError_nonneg W enc dec m).trans hsum
  have hb := le_of_mul_le_mul_left (by nlinarith only [hbad] :
    δ * (Goodᶜ.card : ℝ) ≤ δ * ((M : ℝ) / 2)) hδ
  have hc : Good.card + Goodᶜ.card = M := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hc' : (Good.card : ℝ) + Goodᶜ.card = M := by exact_mod_cast hc
  have hk' : 2 * (K : ℝ) ≤ M := by exact_mod_cast hKM
  have hGood : K ≤ Good.card := by
    exact_mod_cast (show (K : ℝ) ≤ Good.card by linarith only [hb,hc',hk'])
  let pick : Fin K → Fin M := fun m => Good.orderEmbOfFin rfl (Fin.castLE hGood m)
  have hpick : Function.Injective pick :=
    (Good.orderEmbOfFin rfl).injective.comp (Fin.castLE_injective hGood)
  letI : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  let enc' := enc ∘ pick
  let dec' := Function.invFun pick ∘ dec
  have hinv := Function.leftInverse_invFun hpick
  refine ⟨enc', dec', fun m => hcost (pick m), fun m => ?_⟩
  have hgood : msgError W enc dec (pick m) ≤ δ :=
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Good rfl _)).2
  refine le_trans (Finset.sum_le_sum (fun y _ => ?_)) hgood
  change (if dec' y ≠ m then _ else 0) ≤ if dec y ≠ pick m then _ else 0
  by_cases hy : dec' y ≠ m
  · have hn : dec y ≠ pick m := fun he => hy (by
      change Function.invFun pick (dec y) = m
      rw [he]
      exact hinv m)
    rw [if_pos hy, if_pos hn]
    exact le_rfl
  · rw [if_neg hy]
    split_ifs
    · exact (W.power n).nonneg (enc (pick m)) y
    · exact le_rfl

/-- Fixed rate slack permits expurgation and a trailing silent use. -/
theorem flash_message_count_bound {R S : ℝ} (hR : 0 ≤ R) {l r : ℕ}
    (hr : r ≤ 1) (hslack : R + 2 ≤ (l : ℝ) * (S - 2*R)) :
    2 * max 1 ⌊(2 : ℝ) ^ (((l*2+r : ℕ) : ℝ) * R)⌋₊ ≤
      max 1 ⌊(2 : ℝ) ^ ((l : ℝ) * S)⌋₊ := by
  let M := max 1 ⌊(2 : ℝ) ^ (((l*2+r : ℕ) : ℝ) * R)⌋₊
  let N := max 1 ⌊(2 : ℝ) ^ ((l : ℝ) * S)⌋₊
  have hM : (M : ℝ) ≤ (2 : ℝ) ^ (((l*2+r : ℕ) : ℝ) * R) := by
    unfold M
    rw [Nat.cast_max]
    exact max_le (by simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by positivity))
      (Nat.floor_le (by positivity))
  have hN : (2 : ℝ) ^ ((l : ℝ) * S - 1) ≤ N := by
    apply (Real.log_le_log_iff (by positivity) (show (0 : ℝ) < N by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))).mp
    rw [Real.log_rpow (by norm_num)]
    exact log_max_one_floor_rpow_two_ge l S
  have hR' : (((l*2+r : ℕ) : ℝ) * R) + 1 ≤ (l : ℝ) * S - 1 := by
    push_cast
    have hr' : (r : ℝ) ≤ 1 := by exact_mod_cast hr
    nlinarith only [hslack, mul_le_mul_of_nonneg_right hr' hR]
  have hle : 2 * (M : ℝ) ≤ N := calc
    _ ≤ 2 * (2 : ℝ) ^ (((l*2+r : ℕ) : ℝ) * R) := mul_le_mul_of_nonneg_left hM (by norm_num)
    _ = (2 : ℝ) ^ ((((l*2+r : ℕ) : ℝ) * R) + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
    _ ≤ (2 : ℝ) ^ ((l : ℝ) * S - 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hR'
    _ ≤ _ := hN
  exact_mod_cast hle

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport
