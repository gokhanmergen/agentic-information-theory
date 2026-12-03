import InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.Restricted
import Lean.Util.CollectAxioms

/-!
# Uniform-support test for the frozen two-offset KL risk

These finite-sample identities preserve the random normalizer in the uniform-support test.
Exchangeability reduces the count-dependent part of the expected risk to one symbol.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport

open InfoTheory.Problems.MinimaxKlLargeAlphabet

/-- The probability distribution uniform on a specified nonempty finite support. -/
noncomputable def uniformOnSupport {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) : ProbDist α where
  pmf := fun a => if a ∈ S then (S.card : ℝ)⁻¹ else 0
  nonneg := fun a => by split_ifs <;> positivity
  sum_one := by
    have hfilter : (Finset.univ.filter fun a => a ∈ S) = S := by ext; simp
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hS.card_ne_zero)

/-- Expectation over the product law of a sample in the frozen problem. -/
noncomputable def sampleExpectation {α : Type*} [Fintype α] {n : ℕ}
    (P : ProbDist α) (f : (Fin n → α) → ℝ) : ℝ :=
  ∑ x, (∏ i : Fin n, P.pmf (x i)) * f x

/-- One-symbol weight in the frozen two-offset rule. -/
noncomputable def twoOffsetWeight (u v : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then u else (j : ℝ) + v

/-- Unscaled random normalizer of the frozen two-offset rule. -/
noncomputable def twoOffsetMass {k n : ℕ} (u v : ℝ) (x : Fin n → Fin k) : ℝ :=
  ∑ a, twoOffsetWeight u v (countOcc x a)

theorem twoOffsetWeight_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (j : ℕ) :
    0 < twoOffsetWeight u v j := by
  unfold twoOffsetWeight
  split_ifs
  · exact hu
  · exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) hv

/-- The unrestricted sample likelihood under the uniform-support test. -/
theorem uniformOnSupport_sample_likelihood {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (S : Finset α) (hS : S.Nonempty) (x : Fin n → α) :
    (∏ i : Fin n, (uniformOnSupport S hS).pmf (x i)) =
      if ∀ i, x i ∈ S then ((S.card : ℝ)⁻¹) ^ n else 0 := by
  classical
  by_cases hall : ∀ i, x i ∈ S
  · simp [uniformOnSupport, hall]
  · rw [ite_eq_right hall]
    obtain ⟨i, hi⟩ := not_forall.mp hall
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [uniformOnSupport, hi])

private theorem uniformOnSupport_swap_pmf {k : ℕ} (S : Finset (Fin k)) (hS : S.Nonempty)
    {a b : Fin k} (ha : a ∈ S) (hb : b ∈ S) (c : Fin k) :
    (uniformOnSupport S hS).pmf (Equiv.swap a b c) = (uniformOnSupport S hS).pmf c := by
  by_cases hca : c = a
  · simp [hca, uniformOnSupport, ha, hb]
  by_cases hcb : c = b
  · simp [hcb, uniformOnSupport, ha, hb]
  rw [Equiv.swap_apply_of_ne_of_ne hca hcb]

/-- Any two support symbols have the same marginal count expectation. -/
theorem uniformOnSupport_expectation_count_eq {k n : ℕ} (S : Finset (Fin k))
    (hS : S.Nonempty) {a b : Fin k} (ha : a ∈ S) (hb : b ∈ S) (g : ℕ → ℝ) :
    sampleExpectation (uniformOnSupport S hS) (fun x : Fin n → Fin k => g (countOcc x a)) =
      sampleExpectation (uniformOnSupport S hS) (fun x : Fin n → Fin k => g (countOcc x b)) := by
  classical
  let e : (Fin n → Fin k) ≃ (Fin n → Fin k) := Equiv.piCongrRight fun _ => Equiv.swap a b
  unfold sampleExpectation
  apply Fintype.sum_equiv e
  intro x
  have hc : countOcc (e x) b = countOcc x a := by
    unfold countOcc
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (Equiv.swap a b) (x i) = b ↔ x i = a
    constructor
    · intro hi
      apply (Equiv.swap a b).injective
      simpa using hi
    · intro hi
      simp [hi]
  change (∏ i, (uniformOnSupport S hS).pmf (x i)) * g (countOcc x a) =
    (∏ i, (uniformOnSupport S hS).pmf (e x i)) * g (countOcc (e x) b)
  rw [hc]
  congr 1
  exact Finset.prod_congr rfl (fun i _ => (uniformOnSupport_swap_pmf S hS ha hb (x i)).symm)

/-- Pointwise KL loss in nats for the uniform-support test, with the exact random normalizer. -/
theorem twoOffset_uniformOnSupport_loss {k n : ℕ} (S : Finset (Fin k))
    (hS : S.Nonempty) {u v : ℝ} {est : (Fin n → Fin k) → ProbDist (Fin k)}
    (hest : IsBraessSauerEst u v est) (x : Fin n → Fin k) :
    Real.log 2 * klDivergence (uniformOnSupport S hS) (est x) =
      Real.log (twoOffsetMass u v x / (S.card : ℝ)) -
        (∑ a ∈ S, Real.log (twoOffsetWeight u v (countOcc x a))) / (S.card : ℝ) := by
  have hm : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hz : 0 < twoOffsetMass u v x := by
    obtain ⟨a, _⟩ := hS
    exact Finset.sum_pos (fun b _ => twoOffsetWeight_pos hest.1 hest.2.1 _)
      ⟨a, Finset.mem_univ a⟩
  have hq (a : Fin k) :
      (est x).pmf a = twoOffsetWeight u v (countOcc x a) / twoOffsetMass u v x :=
    hest.2.2 x a
  have hsum :
      Real.log 2 * klDivergence (uniformOnSupport S hS) (est x) =
        ∑ a ∈ S, (S.card : ℝ)⁻¹ *
          (Real.log (twoOffsetMass u v x / S.card) -
            Real.log (twoOffsetWeight u v (countOcc x a))) := by
    rw [klDivergence, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have hweight := twoOffsetWeight_pos hest.1 hest.2.1 (countOcc x a)
      have harg : (S.card : ℝ)⁻¹ / (twoOffsetWeight u v (countOcc x a) / twoOffsetMass u v x) =
          (twoOffsetMass u v x / S.card) / twoOffsetWeight u v (countOcc x a) := by
        field_simp
      simp only [uniformOnSupport, ha, ite_true, not_le.mpr (inv_pos.mpr hm), ite_false,
        hq, log2, harg, Real.log_div (div_pos hz hm).ne' hweight.ne']
      field_simp [(Real.log_pos one_lt_two).ne']
    · intro a _ ha
      simp [uniformOnSupport, ha]
  rw [hsum]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel_left₀ hm.ne',
    ← Finset.mul_sum, mul_comm (S.card : ℝ)⁻¹]
  simp only [div_eq_mul_inv]

/-- The exact expected risk of the second test depends on the expected log normalizer
and the count of any one support symbol. -/
theorem twoOffset_uniformOnSupport_risk {k n : ℕ} (S : Finset (Fin k))
    (hS : S.Nonempty) {a : Fin k} (ha : a ∈ S)
    {u v : ℝ} {est : (Fin n → Fin k) → ProbDist (Fin k)} (hest : IsBraessSauerEst u v est) :
    Real.log 2 * sampleExpectation (uniformOnSupport S hS)
        (fun x => klDivergence (uniformOnSupport S hS) (est x)) =
      sampleExpectation (uniformOnSupport S hS)
        (fun x : Fin n → Fin k => Real.log (twoOffsetMass u v x / (S.card : ℝ))) -
      sampleExpectation (uniformOnSupport S hS)
        (fun x : Fin n → Fin k => Real.log (twoOffsetWeight u v (countOcc x a))) := by
  let P := uniformOnSupport S hS
  let w (x : Fin n → Fin k) := ∏ i : Fin n, P.pmf (x i)
  let g (x : Fin n → Fin k) (b : Fin k) := Real.log (twoOffsetWeight u v (countOcc x b))
  have hm : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  have hcollapse : (∑ b ∈ S, ∑ x, w x * g x b) / S.card = ∑ x, w x * g x a := by
    have hexact (b : Fin k) (hb : b ∈ S) : (∑ x, w x * g x b) = ∑ x, w x * g x a :=
      uniformOnSupport_expectation_count_eq S hS hb ha (fun j => Real.log (twoOffsetWeight u v j))
    rw [Finset.sum_congr rfl hexact, Finset.sum_const, nsmul_eq_mul]
    field_simp
  change Real.log 2 * (∑ x, w x * klDivergence P (est x)) =
    (∑ x, w x * Real.log (twoOffsetMass u v x / (S.card : ℝ))) - ∑ x, w x * g x a
  rw [Finset.mul_sum]
  calc
    (∑ x, Real.log 2 * (w x * klDivergence P (est x))) =
        ∑ x, w x * (Real.log (twoOffsetMass u v x / S.card) - (∑ b ∈ S, g x b) / S.card) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [mul_left_comm, twoOffset_uniformOnSupport_loss S hS hest]
    _ = (∑ x, w x * Real.log (twoOffsetMass u v x / S.card)) -
          (∑ b ∈ S, ∑ x, w x * g x b) / S.card := by
      simp_rw [mul_sub, ← mul_div_assoc, Finset.mul_sum]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_comm]
    _ = _ := by rw [hcollapse]

/-- Exact probability that an iid sample avoids a fixed set of symbols. -/
theorem sampleExpectation_avoids {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : ProbDist α) (T : Finset α) :
    sampleExpectation P (fun x : Fin n → α => if ∀ i, x i ∉ T then 1 else 0) =
      (1 - ∑ a ∈ T, P.pmf a) ^ n := by
  classical
  let outside (a : α) := if a ∉ T then P.pmf a else 0
  have hfilter : (Finset.univ.filter fun a => a ∈ T) = T := by ext; simp
  have houtside : (∑ a, outside a) = 1 - ∑ a ∈ T, P.pmf a := by
    calc
      (∑ a, outside a) = ∑ a, (P.pmf a - (if a ∈ T then P.pmf a else 0)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a ∈ T <;> simp [outside, ha]
      _ = _ := by rw [Finset.sum_sub_distrib, P.sum_one, ← Finset.sum_filter, hfilter]
  unfold sampleExpectation
  calc
    (∑ x : Fin n → α, (∏ i, P.pmf (x i)) * (if ∀ i, x i ∉ T then 1 else 0)) =
        ∑ x : Fin n → α, ∏ i, outside (x i) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : ∀ i, x i ∉ T
      · simp [hx, outside]
      · rw [ite_eq_right hx, mul_zero]
        obtain ⟨i, hi⟩ := not_forall.mp hx
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [outside, hi])).symm
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) a => outside a)]
      simp [houtside]

/-- A count is zero exactly when the symbol is absent at every position. -/
theorem countOcc_zero_iff {k n : ℕ} (x : Fin n → Fin k) (a : Fin k) :
    countOcc x a = 0 ↔ ∀ i, x i ≠ a := by
  unfold countOcc
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp

/-- Exact mean of the unseen indicator under an arbitrary finite source law. -/
theorem sampleExpectation_unseen {k n : ℕ} (P : ProbDist (Fin k)) (a : Fin k) :
    sampleExpectation P (fun x : Fin n → Fin k => if countOcc x a = 0 then 1 else 0) =
      (1 - P.pmf a) ^ n := by
  simpa [countOcc_zero_iff] using (sampleExpectation_avoids (n := n) P {a})

/-- Joint absence probability for two distinct symbols. -/
theorem sampleExpectation_jointUnseen {k n : ℕ} (P : ProbDist (Fin k)) {a b : Fin k}
    (hab : a ≠ b) :
    sampleExpectation P
      (fun x : Fin n → Fin k => if countOcc x a = 0 ∧ countOcc x b = 0 then 1 else 0) =
        (1 - P.pmf a - P.pmf b) ^ n := by
  have hcondition (x : Fin n → Fin k) :
      (∀ i, x i ∉ ({a, b} : Finset (Fin k))) ↔ countOcc x a = 0 ∧ countOcc x b = 0 := by
    simp [countOcc_zero_iff, forall_and]
  have hpair : (∑ c ∈ ({a, b} : Finset (Fin k)), P.pmf c) = P.pmf a + P.pmf b := by
    simp [Finset.sum_insert, hab]
  simpa only [hcondition, hpair, ← sub_sub] using
    (sampleExpectation_avoids (n := n) P {a, b})

/-- The indicators of absence of two distinct symbols have nonpositive covariance. -/
theorem sampleExpectation_jointUnseen_le {k n : ℕ} (P : ProbDist (Fin k)) {a b : Fin k}
    (hab : a ≠ b) :
    sampleExpectation P
      (fun x : Fin n → Fin k => if countOcc x a = 0 ∧ countOcc x b = 0 then 1 else 0) ≤
        (1 - P.pmf a) ^ n * (1 - P.pmf b) ^ n := by
  rw [sampleExpectation_jointUnseen P hab, ← mul_pow]
  have habsum : P.pmf a + P.pmf b ≤ 1 := by
    calc
      P.pmf a + P.pmf b = ∑ c ∈ ({a, b} : Finset (Fin k)), P.pmf c := by
        simp [Finset.sum_insert, hab]
      _ ≤ ∑ c, P.pmf c :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ => P.nonneg c)
      _ = 1 := P.sum_one
  apply pow_le_pow_left₀ (by linarith) _ _
  nlinarith [mul_nonneg (P.nonneg a) (P.nonneg b)]


private theorem sampleExpectation_const {α : Type*} [Fintype α] {n : ℕ}
    (P : ProbDist α) (c : ℝ) :
    sampleExpectation P (fun _ : Fin n → α => c) = c := by
  rw [sampleExpectation, ← Finset.sum_mul,
    InfoTheory.Known.Certificates.MinimaxKlLargeAlphabet.sum_iid_pmf, one_mul]

private theorem sampleExpectation_add {α : Type*} [Fintype α] {n : ℕ}
    (P : ProbDist α) (f g : (Fin n → α) → ℝ) :
    sampleExpectation P (fun x => f x + g x) = sampleExpectation P f + sampleExpectation P g := by
  simp only [sampleExpectation, mul_add, Finset.sum_add_distrib]

private theorem sampleExpectation_sub {α : Type*} [Fintype α] {n : ℕ}
    (P : ProbDist α) (f g : (Fin n → α) → ℝ) :
    sampleExpectation P (fun x => f x - g x) = sampleExpectation P f - sampleExpectation P g := by
  simp only [sampleExpectation, mul_sub, Finset.sum_sub_distrib]

private theorem sampleExpectation_mul_const {α : Type*} [Fintype α] {n : ℕ}
    (P : ProbDist α) (f : (Fin n → α) → ℝ) (c : ℝ) :
    sampleExpectation P (fun x => f x * c) = sampleExpectation P f * c := by
  simp only [sampleExpectation, Finset.sum_mul, mul_assoc]

private theorem sampleExpectation_finset_sum {α β : Type*} [Fintype α] {n : ℕ}
    (P : ProbDist α) (s : Finset β) (f : β → (Fin n → α) → ℝ) :
    sampleExpectation P (fun x => ∑ b ∈ s, f b x) =
      ∑ b ∈ s, sampleExpectation P (f b) := by
  simp only [sampleExpectation, Finset.mul_sum]
  exact Finset.sum_comm

/-- The squared deviation of the number of unseen symbols has mean at most the
number of tested symbols. The center is the exact iid expectation. -/
theorem sampleExpectation_unseenCount_variance_le {k n : ℕ} (P : ProbDist (Fin k))
    (S : Finset (Fin k)) :
    sampleExpectation P (fun x : Fin n → Fin k =>
      (((S.filter fun a => countOcc x a = 0).card : ℝ) -
        ∑ a ∈ S, (1 - P.pmf a) ^ n) ^ 2) ≤ S.card := by
  let I (x : Fin n → Fin k) (a : Fin k) : ℝ := if countOcc x a = 0 then 1 else 0
  let q (a : Fin k) : ℝ := (1 - P.pmf a) ^ n
  let F (a b : Fin k) (x : Fin n → Fin k) := (I x a - q a) * (I x b - q b)
  have hmean (a : Fin k) : sampleExpectation P (fun x => I x a) = q a :=
    sampleExpectation_unseen P a
  have hcross (a b : Fin k) :
      sampleExpectation P (F a b) =
        sampleExpectation P
          (fun x : Fin n → Fin k => if countOcc x a = 0 ∧ countOcc x b = 0 then 1 else 0) -
          q a * q b := by
    have hterm (x : Fin n → Fin k) : F a b x =
        ((if countOcc x a = 0 ∧ countOcc x b = 0 then 1 else 0) : ℝ) -
          I x a * q b - I x b * q a + q a * q b := by
      by_cases ha : countOcc x a = 0 <;> by_cases hb : countOcc x b = 0 <;>
        simp [F, I, ha, hb] <;> ring
    rw [show F a b = _ from funext hterm]
    rw [sampleExpectation_add, sampleExpectation_sub, sampleExpectation_sub,
      sampleExpectation_mul_const, sampleExpectation_mul_const, hmean, hmean,
      sampleExpectation_const]
    ring
  have hbound (a b : Fin k) : sampleExpectation P (F a b) ≤
      if a = b then 1 else 0 := by
    rw [hcross]
    by_cases hab : a = b
    · subst b
      simp only [and_self, ite_true]
      rw [sampleExpectation_unseen]
      change q a - q a * q a ≤ 1
      have hPa := InfoTheory.Bridge.pmf_le_one P a
      have hq : q a ≤ 1 := pow_le_one₀ (by linarith) (by linarith [P.nonneg a])
      nlinarith [sq_nonneg (q a)]
    · rw [ite_eq_right hab]
      exact sub_nonpos.mpr (sampleExpectation_jointUnseen_le P hab)
  have hs (x : Fin n → Fin k) :
      (((S.filter fun a => countOcc x a = 0).card : ℝ) - ∑ a ∈ S, q a) ^ 2 =
        ∑ a ∈ S, ∑ b ∈ S, F a b x := by
    have hcard : ((S.filter fun a => countOcc x a = 0).card : ℝ) = ∑ a ∈ S, I x a := by
      change _ = ∑ a ∈ S, (if countOcc x a = 0 then 1 else 0)
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul]
    rw [hcard, ← Finset.sum_sub_distrib, pow_two, Finset.sum_mul_sum]
  change sampleExpectation P (fun x : Fin n → Fin k =>
    (((S.filter fun a => countOcc x a = 0).card : ℝ) - ∑ a ∈ S, q a) ^ 2) ≤ _
  simp_rw [hs, sampleExpectation_finset_sum]
  calc
    (∑ a ∈ S, ∑ b ∈ S, sampleExpectation P (F a b)) ≤
        ∑ a ∈ S, ∑ b ∈ S, if a = b then 1 else 0 :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hbound a b
    _ = S.card := by simp

/-- A finite one-sided tail bound for the unseen count. A lower-than-usual seen
count is the same event, after subtracting the unseen count from the support size. -/
theorem sampleExpectation_unseenCount_tail_le {k n : ℕ}
    (P : ProbDist (Fin k)) (S : Finset (Fin k)) {r : ℝ} (hr : 0 < r) :
    sampleExpectation P (fun x : Fin n → Fin k =>
      if r ≤ ((S.filter fun a => countOcc x a = 0).card : ℝ) -
          ∑ a ∈ S, (1 - P.pmf a) ^ n then 1 else 0) ≤ (S.card : ℝ) / r ^ 2 := by
  let dev (x : Fin n → Fin k) := ((S.filter fun a => countOcc x a = 0).card : ℝ) -
    ∑ a ∈ S, (1 - P.pmf a) ^ n
  let w (x : Fin n → Fin k) := ∏ i : Fin n, P.pmf (x i)
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  change sampleExpectation P (fun x => if r ≤ dev x then 1 else 0) ≤ _
  calc
    sampleExpectation P (fun x => if r ≤ dev x then 1 else 0) ≤
        sampleExpectation P (fun x => dev x ^ 2 / r ^ 2) := by
      unfold sampleExpectation
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ?_
      · change (if r ≤ dev x then (1 : ℝ) else 0) ≤ dev x ^ 2 / r ^ 2
        split_ifs with h
        · rw [le_div_iff₀ hr2, one_mul]
          exact pow_le_pow_left₀ hr.le h 2
        · exact div_nonneg (sq_nonneg _) hr2.le
      · exact Finset.prod_nonneg (fun i _ => P.nonneg _)
    _ = sampleExpectation P (fun x => dev x ^ 2) / r ^ 2 := by
      change (∑ x, w x * (dev x ^ 2 / r ^ 2)) = (∑ x, w x * dev x ^ 2) / r ^ 2
      simp only [Finset.sum_div, mul_div_assoc]
    _ ≤ _ := div_le_div_of_nonneg_right (sampleExpectation_unseenCount_variance_le P S) hr2.le


/-- On a sample supported by S, the normalizer depends only on how many symbols
in S have appeared. -/
theorem twoOffsetMass_eq_of_support {k n : ℕ} (S : Finset (Fin k)) (u v : ℝ)
    (x : Fin n → Fin k) (hx : ∀ i, x i ∈ S) :
    twoOffsetMass u v x = (n : ℝ) + (k : ℝ) * u +
      (v - u) * ((S.card : ℝ) - ((S.filter fun a => countOcc x a = 0).card : ℝ)) := by
  have hseen : (Finset.univ.filter fun a => countOcc x a ≠ 0) =
      (S.filter fun a => countOcc x a ≠ 0) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ha => ⟨?_, ha⟩, And.right⟩
    by_contra haS
    apply ha
    rw [countOcc_zero_iff]
    intro i hie
    exact haS (hie ▸ hx i)
  have hsplitNat := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin k))) (fun a => countOcc x a = 0)
  rw [hseen, Finset.card_univ, Fintype.card_fin] at hsplitNat
  have hsplitS := Finset.card_filter_add_card_filter_not (s := S) (fun a => countOcc x a = 0)
  have hk : ((Finset.univ.filter fun a => countOcc x a = 0).card : ℝ) +
      ((S.filter fun a => countOcc x a ≠ 0).card : ℝ) = k := by exact_mod_cast hsplitNat
  have hs : ((S.filter fun a => countOcc x a = 0).card : ℝ) +
      ((S.filter fun a => countOcc x a ≠ 0).card : ℝ) = S.card := by exact_mod_cast hsplitS
  have hzero : ((Finset.univ.filter fun a => countOcc x a = 0).card : ℝ) =
      (k : ℝ) - ((S.card : ℝ) - ((S.filter fun a => countOcc x a = 0).card : ℝ)) := by
    linarith
  unfold twoOffsetMass twoOffsetWeight
  rw [twoOffset_normalizer, hzero]
  ring

/-- A fixed symbol is unseen while the total unseen count stays below its mean
plus r with probability at least the marginal absence probability minus the
one-sided tail bound. -/
theorem sampleExpectation_unseen_and_unseenCount_lt {k n : ℕ}
    (P : ProbDist (Fin k)) (S : Finset (Fin k)) (a : Fin k) {r : ℝ} (hr : 0 < r) :
    (1 - P.pmf a) ^ n - (S.card : ℝ) / r ^ 2 ≤
      sampleExpectation P (fun x : Fin n → Fin k =>
        if countOcc x a = 0 ∧ ((S.filter fun b => countOcc x b = 0).card : ℝ) -
          ∑ b ∈ S, (1 - P.pmf b) ^ n < r then 1 else 0) := by
  let dev (x : Fin n → Fin k) := ((S.filter fun b => countOcc x b = 0).card : ℝ) -
    ∑ b ∈ S, (1 - P.pmf b) ^ n
  have hcomp : sampleExpectation P (fun x : Fin n → Fin k =>
        if countOcc x a = 0 then 1 else 0) -
      sampleExpectation P (fun x : Fin n → Fin k => if r ≤ dev x then 1 else 0) ≤
        sampleExpectation P (fun x : Fin n → Fin k =>
          if countOcc x a = 0 ∧ dev x < r then 1 else 0) := by
    rw [← sampleExpectation_sub, sampleExpectation, sampleExpectation]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun i _ => P.nonneg (x i))
    change (if countOcc x a = 0 then (1 : ℝ) else 0) - (if r ≤ dev x then 1 else 0) ≤
      if countOcc x a = 0 ∧ dev x < r then 1 else 0
    by_cases he : r ≤ dev x
    · simp only [he, ite_true, not_lt_of_ge he, and_false, ite_false]
      by_cases ha : countOcc x a = 0 <;> simp [ha]
    · simp only [he, ite_false, lt_of_not_ge he, and_true, sub_zero, le_refl]
  rw [sampleExpectation_unseen] at hcomp
  have htail := sampleExpectation_unseenCount_tail_le (n := n) P S hr
  change _ ≤ sampleExpectation P (fun x : Fin n → Fin k =>
    if countOcc x a = 0 ∧ dev x < r then 1 else 0)
  exact le_trans (sub_le_sub_left htail _) hcomp

end InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport

run_cmd do
  for result in [
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.uniformOnSupport,
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.uniformOnSupport_sample_likelihood,
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.uniformOnSupport_expectation_count_eq,
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.twoOffset_uniformOnSupport_loss,
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.twoOffset_uniformOnSupport_risk,
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.sampleExpectation_avoids,
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.sampleExpectation_unseen,
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.sampleExpectation_jointUnseen,
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.sampleExpectation_jointUnseen_le,
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.sampleExpectation_unseenCount_variance_le,
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.sampleExpectation_unseenCount_tail_le,
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.twoOffsetMass_eq_of_support,
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.sampleExpectation_unseen_and_unseenCount_lt] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
