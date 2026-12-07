import InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Channel
import InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Deficit

open scoped BigOperators

namespace InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

theorem noise_coordinate {q n : ℕ} (r : ℝ) (i : Fin n) (g : Fin q → ℝ)
    (y : Fin n → Fin q) : noise r (fun x : Fin n → Fin q => g (x i)) y = ∑ a, kernel r a (y i) * g a := by
  have hprod (x : Fin n → Fin q) :
    (∏ j : Fin n, kernel r (x j) (y j)) * g (x i) =
      ∏ j : Fin n, kernel r (x j) (y j) * (if j = i then g (x j) else 1) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  unfold noise
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun j a => kernel r a (y j) * (if j = i then g a else 1))]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, kernel_symm r _ (y j), kernel_sum]
  · simp

theorem avg_coordinate {q n : ℕ} [Nonempty (Fin q)] (i : Fin n) (g : Fin q → ℝ) :
    avg (fun x : Fin n → Fin q => g (x i)) = avg g := by
  classical
  have h := avg_noise 0 (fun x : Fin n → Fin q => g (x i))
  have hk (a b : Fin q) : kernel 0 a b = (1 : ℝ) / q := by simp [kernel]
  have hh : noise 0 (fun x : Fin n → Fin q => g (x i)) =
      fun _ => (1 / (q : ℝ)) * ∑ a, g a := by
    funext x
    rw [noise_coordinate 0 i g]
    simp_rw [hk, ← Finset.mul_sum]
  rw [hh] at h
  rw [avg_const] at h
  rw [← h, avg, Fintype.card_fin, one_div_mul_eq_div]

/-- Projection fibers stay exactly at their two-valued comparators under the noise. -/
theorem noise_projection_fiber {q n : ℕ} (i : Fin n) (π : Equiv.Perm (Fin q))
    (z : Fin q) (r : ℝ) (x : Fin n → Fin q) :
    noise r (fiber (fun y => π (y i)) z) x =
      comparator r (1 / q) (fiber (fun y => π (y i)) z) x := by
  have hh (u : Fin q) : π u = z ↔ u = π.symm z := π.eq_symm_apply.symm
  change noise r (fun y => if π (y i) = z then 1 else 0) x = _
  rw [noise_coordinate r i (fun a => if π a = z then 1 else 0)]
  simp_rw [hh, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, comparator, fiber, hh, kernel]
  by_cases h : x i = π.symm z
  · simp [h]; ring
  · simp [h, Ne.symm h]; ring

private theorem avg_projection_fiber {q n : ℕ} [Nonempty (Fin q)] (i : Fin n) (π : Equiv.Perm (Fin q)) (z : Fin q) :
    avg (fiber (fun y => π (y i)) z) = 1 / q := by
  change avg (fun x : Fin n → Fin q => if π (x i) = z then 1 else 0) = _
  rw [avg_coordinate i (fun a => if π a = z then 1 else 0)]
  simp [avg, ← π.eq_symm_apply]

theorem mutualInfoQSC_projection_nats {q n : ℕ} (hq : 2 ≤ q) (α : ℝ) (h0 : 0 ≤ α)
    (h1 : α ≤ 1) (i : Fin n) (π : Equiv.Perm (Fin q)) :
    Real.log 2 * mutualInfoQSC q n hq α h0 h1 (fun x => π (x i)) =
      q * G (1 - (q : ℝ) / (q - 1) * α) (1 / q) := by
  letI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  rw [mutualInfoQSC_eq_fiber_scores]
  have hh (z : Fin q) : ∀ x, fiber (fun y => π (y i)) z x = 0 ∨
      fiber (fun y => π (y i)) z x = 1 := by
    intro x
    unfold fiber
    split_ifs <;> simp
  have hG (z : Fin q) := avg_comparator_phi (1 - (q : ℝ) / (q - 1) * α) (hh z)
  simp_rw [avg_projection_fiber i π] at hG
  simp_rw [avg_projection_fiber i π, noise_projection_fiber i π, hG]
  simp

/-- The one-use projection value equals the expression in the frozen statement. -/
theorem q_mul_G_eq_frozen_rhs {q : ℕ} (hq : 2 ≤ q) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (q : ℝ) * G (1 - (q : ℝ) / (q - 1) * α) (1 / q) =
      Real.log 2 * (log2 (q : ℝ) - binaryEntropy α - α * log2 ((q : ℝ) - 1)) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hqm : 0 < (q : ℝ) - 1 := by linarith
  have ha : 0 < 1 - α := sub_pos.mpr h1
  let s : ℝ := 1 / q
  let r : ℝ := 1 - (q : ℝ) / (q - 1) * α
  have hv₁ : s + r * (1 - s) = 1 - α := by dsimp [r, s]; field_simp; ring
  have hv₀ : s * (1 - r) = α / (q - 1) := by dsimp [r, s]; field_simp; ring
  change (q : ℝ) * G r s = _
  rw [G, hv₁, hv₀]
  have hcal : (q : ℝ) * (s * phi s (1 - α) + (1 - s) * phi s (α / (q - 1))) =
      phi s (1 - α) + ((q : ℝ) - 1) * phi s (α / (q - 1)) := by
    dsimp [s]
    field_simp
  rw [hcal]
  unfold phi binaryEntropy negPLogP log2
  have hs : 0 < s := by dsimp [s]; positivity
  simp only [not_le.mpr h0, not_le.mpr ha, ite_false,
    Real.log_div ha.ne' hs.ne', Real.log_div (div_pos h0 hqm).ne' hs.ne',
    Real.log_div h0.ne' hqm.ne']
  have hlog_s : Real.log s = -Real.log q := by dsimp [s]; rw [one_div, Real.log_inv]
  rw [hlog_s]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  dsimp [s]
  field_simp
  ring

end InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise
