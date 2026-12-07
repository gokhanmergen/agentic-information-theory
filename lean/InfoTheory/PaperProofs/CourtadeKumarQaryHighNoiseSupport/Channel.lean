import InfoTheory.Problems.CourtadeKumarQary
import InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Entropy

open scoped BigOperators

namespace InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

/-- Uniform finite expectation. -/
noncomputable def avg {A : Type*} [Fintype A] (g : A → ℝ) : ℝ :=
  (∑ x, g x) / Fintype.card A

theorem avg_add {A : Type*} [Fintype A] (g h : A → ℝ) :
    avg (fun x => g x + h x) = avg g + avg h := by
  simp [avg, Finset.sum_add_distrib, add_div]

theorem avg_sub {A : Type*} [Fintype A] (g h : A → ℝ) :
    avg (fun x => g x - h x) = avg g - avg h := by
  simp [avg, Finset.sum_sub_distrib, sub_div]

theorem avg_mul_left {A : Type*} [Fintype A] (c : ℝ) (g : A → ℝ) :
    avg (fun x => c * g x) = c * avg g := by
  simp [avg, Finset.mul_sum, ← mul_div_assoc]

theorem avg_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    avg (fun _ : A => c) = c := by
  have h : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [avg, mul_div_cancel_left₀ _ h]

theorem avg_mono {A : Type*} [Fintype A] {g h : A → ℝ} (hle : ∀ x, g x ≤ h x) :
    avg g ≤ avg h :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => hle x)) (by positivity)

theorem eq_zero_of_avg_eq_zero {A : Type*} [Fintype A] [Nonempty A] {g : A → ℝ}
    (hn : ∀ x, 0 ≤ g x) (hz : avg g = 0) (x : A) : g x = 0 := by
  have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hs : ∑ y, g y = 0 := by rwa [avg, div_eq_zero_iff, or_iff_left hcard.ne'] at hz
  have hle := Finset.single_le_sum (fun y _ => hn y) (Finset.mem_univ x)
  exact le_antisymm (hs ▸ hle) (hn x)

theorem avg_sum {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    avg (fun x => ∑ y, f x y) = ∑ y, avg (fun x => f x y) := by
  simp only [avg, Finset.sum_div]
  exact Finset.sum_comm

/-- The uniform-resampling transition kernel, with r the retention probability. -/
noncomputable def kernel {q : ℕ} (r : ℝ) (x y : Fin q) : ℝ :=
  (if x = y then r else 0) + (1 - r) / q

theorem kernel_symm {q : ℕ} (r : ℝ) (x y : Fin q) : kernel r x y = kernel r y x := by
  simp [kernel, eq_comm]

theorem kernel_nonneg {q : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x y : Fin q) :
    0 ≤ kernel r x y := by
  unfold kernel
  apply add_nonneg
  · split_ifs; exact hr0; exact le_rfl
  · positivity

theorem kernel_sum {q : ℕ} (r : ℝ) (x : Fin q) : ∑ y, kernel r x y = 1 := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by have := x.isLt; omega)
  simp [kernel, Finset.sum_add_distrib, Finset.sum_ite_eq, mul_div_cancel₀, hq]

/-- The noise operator on the uniform product space. -/
noncomputable def noise {q n : ℕ} (r : ℝ) (g : (Fin n → Fin q) → ℝ)
    (y : Fin n → Fin q) : ℝ :=
  ∑ x : Fin n → Fin q, (∏ i, kernel r (x i) (y i)) * g x

theorem noise_nonneg {q n : ℕ} {r : ℝ} {g : (Fin n → Fin q) → ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hg : ∀ x, 0 ≤ g x) (y : Fin n → Fin q) :
    0 ≤ noise r g y :=
  Finset.sum_nonneg fun x _ =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => kernel_nonneg hr0 hr1 _ _) (hg x)

theorem avg_noise {q n : ℕ} (r : ℝ) (g : (Fin n → Fin q) → ℝ) :
    avg (noise r g) = avg g := by
  unfold avg noise
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [← Finset.sum_mul, ← Fintype.prod_sum, kernel_sum, Finset.prod_const_one, one_mul]

theorem noise_self_adjoint {q n : ℕ} (r : ℝ) (g h : (Fin n → Fin q) → ℝ) :
    avg (fun x => g x * noise r h x) = avg (fun x => noise r g x * h x) := by
  unfold avg noise
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [show (∏ i, kernel r (x i) (y i)) = (∏ i, kernel r (y i) (x i)) from
    Finset.prod_congr rfl (fun i _ => kernel_symm _ _ _)]
  ring

theorem qarySC_kernel {q : ℕ} (hq : 2 ≤ q) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (x y : Fin q) :
    (qarySC q hq α h0 h1).trans x y = kernel (1 - (q : ℝ) / (q - 1) * α) x y := by
  have hq' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
  by_cases h : x = y
  · subst y
    simp only [qarySC, kernel, if_true]
    field_simp
    ring
  · simp only [qarySC, kernel, h, Ne.symm h, if_false, zero_add]
    field_simp
    ring

/-- Indicator of one output label. -/
noncomputable def fiber {q n : ℕ} (f : (Fin n → Fin q) → Fin q) (z : Fin q) :
    (Fin n → Fin q) → ℝ := fun x => if f x = z then 1 else 0

private theorem nats_mutualInfo {A B : Type*} [Fintype A] [Fintype B]
    (J : ProbDist (A × B)) (w : ℝ) (P : A → B → ℝ) (hw : 0 < w)
    (hJ : ∀ a b, J.pmf (a,b) = w * P a b) (hB : ∀ b, J.snd.pmf b = w) :
    Real.log 2 * mutualInfo J = ∑ a, ∑ b, w * phi (J.fst.pmf a) (P a b) := by
  classical
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hneg : ∀ u : ℝ, 0 ≤ u → Real.log 2 * negPLogP u = -u * Real.log u := by
    intro u hu
    rcases hu.eq_or_lt with rfl | hu
    · simp [negPLogP]
    simp only [negPLogP, not_le.mpr hu, if_false, log2]
    field_simp
  unfold mutualInfo shannonEntropy
  rw [mul_sub, mul_add]
  simp_rw [Finset.mul_sum, hneg _ (J.fst.nonneg _), hneg _ (J.snd.nonneg _), hneg _ (J.nonneg _)]
  rw [Fintype.sum_prod_type]
  have hm : (∑ a, ∑ b, J.pmf (a,b) * Real.log (J.fst.pmf a)) =
      ∑ a, J.fst.pmf a * Real.log (J.fst.pmf a) := by
    simp only [← Finset.sum_mul, ProbDist.fst]
  have hb : (∑ a, ∑ b, J.pmf (a,b) * Real.log w) =
      ∑ b, J.snd.pmf b * Real.log (J.snd.pmf b) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_mul]
    change J.snd.pmf b * Real.log w = _
    simp_rw [hB]
  have he (a : A) (b : B) :
      w * phi (J.fst.pmf a) (P a b) =
      J.pmf (a,b) * Real.log (J.pmf (a,b)) - J.pmf (a,b) * Real.log (J.fst.pmf a) -
      J.pmf (a,b) * Real.log w - J.pmf (a,b) + J.fst.pmf a * w := by
    have hP : 0 ≤ P a b := by
      have hn := J.nonneg (a,b)
      rw [hJ] at hn
      exact nonneg_of_mul_nonneg_right hn hw
    rcases hP.eq_or_lt with hz | hp
    · rw [hJ, ← hz]
      simp [phi, mul_comm w]
    have hm : 0 < J.fst.pmf a := by
      have hh : J.pmf (a,b) ≤ J.fst.pmf a :=
        Finset.single_le_sum (fun b _ => J.nonneg (a,b)) (Finset.mem_univ b)
      rw [hJ] at hh
      exact lt_of_lt_of_le (mul_pos hw hp) hh
    rw [hJ, Real.log_mul hw.ne' hp.ne']
    unfold phi
    rw [Real.log_div hp.ne' hm.ne']
    ring
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsumJ : (∑ a, ∑ b, J.pmf (a,b)) = 1 := by
    rw [← Fintype.sum_prod_type']
    exact J.sum_one
  rw [hm, hb, hsumJ]
  have hsumw : ∑ _ : B, w = 1 := by simpa only [hB] using J.snd.sum_one
  simp_rw [← Finset.mul_sum, hsumw, mul_one, J.fst.sum_one]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

/-- Fiber scores are exactly the frozen mutual information after the bits-to-nats conversion. -/
theorem mutualInfoQSC_eq_fiber_scores (q n : ℕ) (hq : 2 ≤ q) (α : ℝ)
    (h0 : 0 ≤ α) (h1 : α ≤ 1) (f : (Fin n → Fin q) → Fin q) :
    Real.log 2 * mutualInfoQSC q n hq α h0 h1 f =
      ∑ z, avg (fun y => phi (avg (fiber f z))
        (noise (1 - (q : ℝ) / (q - 1) * α) (fiber f z) y)) := by
  classical
  letI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  let X := Fin n → Fin q
  let r := 1 - (q : ℝ) / (q - 1) * α
  let w : ℝ := 1 / Fintype.card X
  let J := (((qarySC q hq α h0 h1).power n).joint ProbDist.uniform).map
    (fun xy => (f xy.1, xy.2))
  have hw : 0 < w := by dsimp [w]; positivity
  have hj (z : Fin q) (y : X) : J.pmf (z,y) = w * noise r (fiber f z) y := by
    simp only [J, ProbDist.map, DMC.joint, DMC.power, ProbDist.uniform]
    rw [Fintype.sum_prod_type]
    simp only [Prod.mk.injEq]
    rw [noise, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hz : f x = z
    · simp [hz, fiber, qarySC_kernel, r, w, X]
    · simp [hz, fiber]
  have hmean (z : Fin q) : J.fst.pmf z = avg (fiber f z) := by
    change (∑ y : X, J.pmf (z,y)) = _
    simp_rw [hj, ← Finset.mul_sum]
    rw [show w = 1 / (Fintype.card X : ℝ) from rfl, one_div_mul_eq_div]
    exact avg_noise _ _
  have hy (y : X) : J.snd.pmf y = w := by
    change (∑ z, J.pmf (z,y)) = w
    simp_rw [hj, ← Finset.mul_sum, noise]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    simp [fiber, ← Fintype.prod_sum, kernel_symm r _ (y _), kernel_sum]
  change Real.log 2 * mutualInfo J = _
  rw [nats_mutualInfo J w (fun z => noise r (fiber f z)) hw hj hy]
  apply Finset.sum_congr rfl
  intro z _
  rw [hmean, ← Finset.mul_sum, show w = 1 / (Fintype.card X : ℝ) from rfl,
    one_div_mul_eq_div]
  rfl

end InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise
