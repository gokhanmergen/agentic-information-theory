import InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Channel
import InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Projection

open scoped BigOperators

namespace InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

private noncomputable def centeredKernel {q : ℕ} (b : Bool) (x y : Fin q) : ℝ :=
  if b then (if x = y then 1 else 0) - 1 / q else 1 / q

private theorem centeredKernel_symm {q : ℕ} (b : Bool) (x y : Fin q) :
    centeredKernel b x y = centeredKernel b y x := by
  simp [centeredKernel, eq_comm]

private theorem centeredKernel_comp {q : ℕ} (b c : Bool) (x y : Fin q) :
    (∑ z, centeredKernel b x z * centeredKernel c z y) =
      if b = c then centeredKernel b x y else 0 := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by have := x.isLt; omega)
  cases b <;> cases c <;> simp only [centeredKernel, Bool.false_eq_true, Bool.true_eq_false,
    ite_true, ite_false]
  · simp [hq, div_eq_inv_mul]
  · simp_rw [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp [hq, div_eq_inv_mul]
  · simp_rw [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp [hq, div_eq_inv_mul]
  · simp_rw [mul_sub, sub_mul, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq']
    simp [hq, div_eq_inv_mul, eq_comm]

/-- The orthogonal component centered on the coordinates in S and constant elsewhere. -/
noncomputable def component {q n : ℕ} (S : Finset (Fin n)) (F : (Fin n → Fin q) → ℝ)
    (y : Fin n → Fin q) : ℝ :=
  ∑ x : Fin n → Fin q, (∏ i, centeredKernel (decide (i ∈ S)) (x i) (y i)) * F x

theorem component_empty {q n : ℕ} (F : (Fin n → Fin q) → ℝ) (y : Fin n → Fin q) :
    component ∅ F y = avg F := by
  simp only [component, Finset.notMem_empty, decide_false, centeredKernel, Bool.false_eq_true,
    ite_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.mul_sum, avg, div_eq_mul_inv, mul_comm]
  simp [div_eq_mul_inv]

theorem component_self_adjoint {q n : ℕ} (S : Finset (Fin n))
    (F G : (Fin n → Fin q) → ℝ) :
    avg (fun x => F x * component S G x) = avg (fun x => component S F x * G x) := by
  unfold avg component
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [show (∏ i, centeredKernel (decide (i ∈ S)) (x i) (y i)) =
      (∏ i, centeredKernel (decide (i ∈ S)) (y i) (x i)) from
    Finset.prod_congr rfl (fun i _ => centeredKernel_symm _ _ _)]
  ring

theorem component_component {q n : ℕ} (S T : Finset (Fin n))
    (F : (Fin n → Fin q) → ℝ) (y : Fin n → Fin q) :
    component S (component T F) y = if S = T then component S F y else 0 := by
  unfold component
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.prod_mul_distrib]
  have hcomp (x : Fin n → Fin q) :
      (∑ z : Fin n → Fin q, ∏ i,
        centeredKernel (decide (i ∈ S)) (z i) (y i) *
        centeredKernel (decide (i ∈ T)) (x i) (z i)) =
      ∏ i, (if (decide (i ∈ T) : Bool) = decide (i ∈ S) then
        centeredKernel (decide (i ∈ T)) (x i) (y i) else 0) := by
    rw [← Fintype.prod_sum (fun i z =>
      centeredKernel (decide (i ∈ S)) z (y i) * centeredKernel (decide (i ∈ T)) (x i) z)]
    apply Finset.prod_congr rfl
    intro i _
    simp_rw [mul_comm (centeredKernel (decide (i ∈ S)) _ _), centeredKernel_comp]
  simp_rw [hcomp]
  by_cases hST : S = T
  · subst T
    simp [centeredKernel_symm]
  · rw [ite_eq_right hST]
    have hne : ∃ i, (decide (i ∈ T) : Bool) ≠ decide (i ∈ S) := by
      by_contra! h
      apply hST
      ext i
      exact decide_eq_decide.mp (h i).symm
    obtain ⟨i, hi⟩ := hne
    apply Finset.sum_eq_zero
    intro x _
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), zero_mul]

theorem noise_eq_sum_component {q n : ℕ} (r : ℝ)
    (F : (Fin n → Fin q) → ℝ) (y : Fin n → Fin q) :
    noise r F y = ∑ S : Finset (Fin n), r ^ S.card * component S F y := by
  have hk (x z : Fin q) : kernel r x z =
      r * centeredKernel true x z + centeredKernel false x z := by
    by_cases h : x = z <;> simp [kernel, centeredKernel, h, sub_div] <;> ring
  unfold noise component
  simp_rw [hk, Fintype.prod_add, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hprod : (∏ i ∈ S, centeredKernel true (x i) (y i)) *
      (∏ i ∈ Sᶜ, centeredKernel false (x i) (y i)) =
      ∏ i, centeredKernel (decide (i ∈ S)) (x i) (y i) := by
    rw [← Finset.prod_mul_prod_compl S]
    congr 1
    · exact Finset.prod_congr rfl (fun i hi => by simp [hi])
    · exact Finset.prod_congr rfl (fun i hi => by simp [Finset.mem_compl.mp hi])
  rw [← hprod]
  ring

theorem noise_one {q n : ℕ} (F : (Fin n → Fin q) → ℝ) (y : Fin n → Fin q) :
    noise 1 F y = F y := by
  classical
  unfold noise
  rw [Finset.sum_eq_single y]
  · simp [kernel]
  · intro x _ hne
    have hx : ∃ i, x i ≠ y i := Function.ne_iff.mp hne
    obtain ⟨i, hi⟩ := hx
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (show kernel 1 (x i) (y i) = 0 by
      simp [kernel, hi]), zero_mul]
  · simp

theorem sum_components {q n : ℕ} (F : (Fin n → Fin q) → ℝ) (y : Fin n → Fin q) :
    (∑ S : Finset (Fin n), component S F y) = F y := by
  simpa only [one_pow, one_mul, noise_one] using (noise_eq_sum_component 1 F y).symm

/-- Squared norm of the degree-at-least-two part under the uniform product law. -/
noncomputable def highEnergy {q n : ℕ} (F : (Fin n → Fin q) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), if 2 ≤ S.card then avg (fun x => (component S F x)^2) else 0

theorem component_orthogonal {q n : ℕ} {S T : Finset (Fin n)}
    (h : S ≠ T) (F G : (Fin n → Fin q) → ℝ) :
    avg (fun x => component S F x * component T G x) = 0 := by
  rw [← component_self_adjoint]
  simp [component_component, h, avg]

private noncomputable def parts {q n : ℕ} (a : Finset (Fin n) → ℝ)
    (F : (Fin n → Fin q) → ℝ) (x : Fin n → Fin q) : ℝ :=
  ∑ S, a S * component S F x

private theorem avg_parts_mul {q n : ℕ} (a b : Finset (Fin n) → ℝ)
    (F : (Fin n → Fin q) → ℝ) :
    avg (fun x => parts a F x * parts b F x) =
      ∑ S, (a S * b S) * avg (fun x => (component S F x)^2) := by
  unfold parts
  simp_rw [Finset.sum_mul, Finset.mul_sum, avg_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_eq_single S]
  · simp_rw [show ∀ x, a S * component S F x * (b S * component S F x) =
        (a S * b S) * (component S F x)^2 from fun _ => by ring, avg_mul_left]
  · intro T _ hne
    simp_rw [show ∀ x, a S * component S F x * (b T * component T F x) =
        (a S * b T) * (component S F x * component T F x) from fun _ => by ring,
      avg_mul_left, component_orthogonal (Ne.symm hne), mul_zero]
  · simp

theorem component_noise {q n : ℕ} (r : ℝ) (S : Finset (Fin n))
    (F : (Fin n → Fin q) → ℝ) (y : Fin n → Fin q) :
    component S (noise r F) y = r^S.card * component S F y := by
  conv_lhs => unfold component
  simp_rw [noise_eq_sum_component, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm _ (r ^ _), ← Finset.mul_sum]
  change (∑ T : Finset (Fin n), r^T.card * component S (component T F) y) = _
  simp [component_component, mul_ite]

theorem noise_noise {q n : ℕ} (r t : ℝ) (F : (Fin n → Fin q) → ℝ)
    (y : Fin n → Fin q) : noise r (noise t F) y = noise (r*t) F y := by
  rw [noise_eq_sum_component r, noise_eq_sum_component (r*t)]
  simp [component_noise, mul_pow, mul_assoc]

theorem noise_centered_second_moment {q n : ℕ} {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (F : (Fin n → Fin q) → ℝ) :
    avg (fun x => (noise r F x - avg F)^2) ≤ r^2 * avg (fun x => (F x - avg F)^2) := by
  let a : Finset (Fin n) → ℝ := fun S => if S = ∅ then 0 else r^S.card
  let b : Finset (Fin n) → ℝ := fun S => if S = ∅ then 0 else 1
  have ha (x) : noise r F x - avg F = parts a F x := by
    rw [noise_eq_sum_component, parts, ← Finset.sum_erase_add _ _ (Finset.mem_univ ∅)]
    rw [component_empty]
    simp only [Finset.card_empty, pow_zero, one_mul, add_sub_cancel_right]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ∅)]
    simp only [a, ite_true, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun S hS => by simp [Finset.ne_of_mem_erase hS]
  have hb (x) : F x - avg F = parts b F x := by
    simpa [noise_one, a, b, parts] using
      (show noise 1 F x - avg F = parts (fun S => if S = ∅ then 0 else (1 : ℝ)^S.card) F x by
        rw [noise_eq_sum_component, parts, ← Finset.sum_erase_add _ _ (Finset.mem_univ ∅),
          component_empty]
        simp only [Finset.card_empty, pow_zero, one_mul, add_sub_cancel_right]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ∅)]
        simp only [ite_true, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun S hS => by simp [Finset.ne_of_mem_erase hS])
  simp_rw [ha, hb, pow_two, avg_parts_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  have hnon : 0 ≤ avg (fun x => component S F x ^ 2) := by
    unfold avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  by_cases hS : S = ∅
  · simp [a, b, hS]
  · simp only [a, b, hS, if_false, mul_one, one_mul]
    apply mul_le_mul_of_nonneg_right _ hnon
    have hcard : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    rw [← sq]
    have hh : r ^ S.card ≤ r := by simpa using pow_le_pow_of_le_one h0 h1 hcard
    simpa only [pow_two] using pow_le_pow_left₀ (pow_nonneg h0 _) hh 2

private noncomputable def errorCoeff {n : ℕ} (r : ℝ) (S : Finset (Fin n)) : ℝ :=
  if 2 ≤ S.card then r - r^S.card else 0

private theorem noise_comparator_error {q n : ℕ} (r : ℝ)
    (F : (Fin n → Fin q) → ℝ) (x : Fin n → Fin q) :
    (avg F + r * (F x - avg F)) - noise r F x = parts (errorCoeff r) F x := by
  have h (S : Finset (Fin n)) (hS : S ≠ ∅) : errorCoeff r S = r - r^S.card := by
    by_cases hs : 2 ≤ S.card
    · simp [errorCoeff, hs]
    · have hc : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      have hc' : S.card = 1 := by omega
      simp [errorCoeff, hc']
  have hc : (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, component S F x) =
      F x - avg F := by
    have hh := sum_components F x
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ∅), component_empty] at hh
    linarith
  rw [noise_eq_sum_component, parts, ← Finset.sum_erase_add _ _ (Finset.mem_univ ∅),
    ← Finset.sum_erase_add _ (fun S => errorCoeff r S * component S F x)
      (Finset.mem_univ ∅), component_empty]
  simp only [Finset.card_empty, pow_zero, one_mul]
  rw [show errorCoeff r ∅ = 0 by simp [errorCoeff], zero_mul, add_zero]
  rw [← hc]
  rw [show r * (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, component S F x) =
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, r * component S F x from Finset.mul_sum ..]
  rw [show avg F + (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, r * component S F x) -
      ((∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, r^S.card * component S F x) + avg F) =
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
      (r - r^S.card) * component S F x) by simp_rw [sub_mul, Finset.sum_sub_distrib]; ring]
  exact Finset.sum_congr rfl fun S hS => by simp only [h S (Finset.ne_of_mem_erase hS)]

theorem highEnergy_nonneg {q n : ℕ} (F : (Fin n → Fin q) → ℝ) : 0 ≤ highEnergy F := by
  apply Finset.sum_nonneg
  intro S _
  split_ifs
  · unfold avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  · exact le_rfl

/-- The linear and quadratic moments of the difference from the two-valued comparator. -/
theorem noise_comparator_second_moments {q n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (F : (Fin n → Fin q) → ℝ) :
    let H := fun x => (avg F + r * (F x - avg F)) - noise r F x
    r * (1 - r) * highEnergy F ≤ avg (fun x => F x * H x) ∧
      avg (fun x => (H x)^2) ≤ r * avg (fun x => F x * H x) := by
  dsimp only
  simp_rw [noise_comparator_error, pow_two]
  have hF (x) : F x = parts (fun _ => 1) F x := by simp [parts, sum_components]
  rw [show (fun x => F x * parts (errorCoeff r) F x) =
    (fun x => parts (fun _ => 1) F x * parts (errorCoeff r) F x) from
    funext fun x => congrArg (· * parts (errorCoeff r) F x) (hF x)]
  simp_rw [avg_parts_mul, one_mul, highEnergy, Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro S _
  · have h : 0 ≤ avg (fun x => (component S F x)^2) := by
      unfold avg
      exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    by_cases hs : 2 ≤ S.card
    · simp only [errorCoeff, hs, ite_true]
      apply mul_le_mul_of_nonneg_right _ h
      have hp := pow_le_pow_of_le_one hr0 hr1 hs
      nlinarith only [hp]
    · simp [errorCoeff, hs]
  · have h : 0 ≤ avg (fun x => (component S F x)^2) := by
      unfold avg
      exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ h
    by_cases hs : 2 ≤ S.card
    · simp only [errorCoeff, hs, ite_true]
      apply mul_le_mul_of_nonneg_right _ _
      · linarith [pow_nonneg hr0 S.card]
      · have hp := pow_le_pow_of_le_one hr0 hr1 hs
        nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
    · simp [errorCoeff, hs]

/-- Centered one-coordinate conditional expectation. -/
noncomputable def firstPart {q n : ℕ} (F : (Fin n → Fin q) → ℝ) (i : Fin n)
    (a : Fin q) : ℝ := (q : ℝ) * avg (fun x => if x i = a then F x else 0) - avg F

theorem component_singleton {q n : ℕ} [Nonempty (Fin q)] (F : (Fin n → Fin q) → ℝ)
    (i : Fin n) (y : Fin n → Fin q) :
    component {i} F y = firstPart F i (y i) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by simpa using Fintype.card_ne_zero (α := Fin q))
  have hk (x : Fin n → Fin q) (j : Fin n) :
      centeredKernel (decide (j ∈ ({i} : Finset (Fin n)))) (x j) (y j) =
        (1 / (q : ℝ)) * (if j = i then (if x j = y j then (q : ℝ) else 0) - 1 else 1) := by
    by_cases h : j = i
    · subst j
      by_cases hxy : x i = y i <;> simp [centeredKernel, hxy] <;> field_simp
    · simp [centeredKernel, h]
  unfold component
  simp_rw [hk, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod (x : Fin n → Fin q) :
      (∏ j : Fin n, if j = i then (if x j = y j then (q : ℝ) else 0) - 1 else 1) =
        (if x i = y i then (q : ℝ) else 0) - 1 := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  simp_rw [hprod]
  have hcard : (1 / (q : ℝ))^n = 1 / (Fintype.card (Fin n → Fin q) : ℝ) := by
    simp [Fintype.card_fun, div_pow]
  simp_rw [mul_assoc, ← Finset.mul_sum, hcard, one_div_mul_eq_div]
  change avg _ = firstPart F i (y i)
  have hh (x : Fin n → Fin q) :
      ((if x i = y i then (q : ℝ) else 0) - 1) * F x =
        (q : ℝ) * (if x i = y i then F x else 0) - F x := by
    by_cases h : x i = y i <;> simp [h] <;> ring
  simp_rw [hh, avg_sub, avg_mul_left, firstPart]

theorem firstPart_centered {q n : ℕ} [Nonempty (Fin q)]
    (F : (Fin n → Fin q) → ℝ) (i : Fin n) : avg (firstPart F i) = 0 := by
  rw [← avg_coordinate i, ← show (fun x => component {i} F x) =
    (fun x => firstPart F i (x i)) from funext (component_singleton F i)]
  have hh := component_orthogonal (S := {i}) (T := ∅) (by simp) F (fun _ => 1)
  simpa [component_empty, avg_const] using hh

theorem firstPart_abs_le_one {q n : ℕ} [Nonempty (Fin q)] (F : (Fin n → Fin q) → ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (i : Fin n) (a : Fin q) :
    |firstPart F i a| ≤ 1 := by
  have hq : 0 < (q : ℝ) := by
    exact_mod_cast (show 0 < q from lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)
  have hp0 : 0 ≤ avg F := by
    unfold avg
    exact div_nonneg (Finset.sum_nonneg fun x _ => (hF x).1) (by positivity)
  have hp1 : avg F ≤ 1 := by simpa only [avg_const] using avg_mono (fun x => (hF x).2)
  let g : (Fin n → Fin q) → ℝ := fun x => if x i = a then F x else 0
  have hg0 : 0 ≤ avg g := by
    unfold avg
    exact div_nonneg (Finset.sum_nonneg fun x _ => by dsimp [g]; split_ifs; exact (hF x).1; exact le_rfl) (by positivity)
  have hg1 : avg g ≤ 1 / q := by
    calc
      _ ≤ avg (fun x : Fin n → Fin q => if x i = a then 1 else 0) :=
        avg_mono fun x => by dsimp [g]; split_ifs; exact (hF x).2; exact le_rfl
      _ = _ := by rw [avg_coordinate i (fun u => if u = a then 1 else 0)]; simp [avg]
  have hmul := mul_le_mul_of_nonneg_left hg1 hq.le
  rw [mul_one_div_cancel hq.ne'] at hmul
  rw [abs_le]
  change -1 ≤ q * avg g - avg F ∧ q * avg g - avg F ≤ 1
  constructor <;> linarith only [mul_nonneg hq.le hg0, hmul, hp0, hp1]

/-- The component supported on degree at least two. -/
noncomputable def residual {q n : ℕ} (F : (Fin n → Fin q) → ℝ) (x : Fin n → Fin q) : ℝ :=
  parts (fun S => if 2 ≤ S.card then 1 else 0) F x

theorem residual_formula {q n : ℕ} [Nonempty (Fin q)] (F : (Fin n → Fin q) → ℝ)
    (x : Fin n → Fin q) :
    residual F x = F x - avg F - ∑ i, firstPart F i (x i) := by
  have hs : (∑ S : Finset (Fin n), if S.card = 1 then component S F x else 0) =
      ∑ i, component {i} F x := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij (fun S hS => (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2).choose)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_)
    · intro a ha b hb h
      have ha' := (Finset.card_eq_one.mp (Finset.mem_filter.mp ha).2).choose_spec
      have hb' := (Finset.card_eq_one.mp (Finset.mem_filter.mp hb).2).choose_spec
      rw [ha', hb', h]
    · intro i _
      have hi : ({i} : Finset (Fin n)) ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1) := by simp
      refine ⟨{i}, hi, ?_⟩
      simpa using (Finset.card_eq_one.mp (Finset.mem_filter.mp hi).2).choose_spec.symm
    · intro S hS
      exact congrArg (fun T => component T F x) (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2).choose_spec
  have h₀ : (∑ S : Finset (Fin n), if S = ∅ then component S F x else 0) = avg F := by
    simp [component_empty]
  have hS (S : Finset (Fin n)) : component S F x =
      (if S = ∅ then component S F x else 0) +
      (if S.card = 1 then component S F x else 0) +
      (if 2 ≤ S.card then 1 else 0) * component S F x := by
    by_cases he : S = ∅
    · subst S; simp
    · have hn : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
      by_cases h : S.card = 1
      · simp [he, h]
      · have h₂ : 2 ≤ S.card := by omega
        simp [he, h, h₂]
  have hid := sum_components F x
  conv_lhs at hid => arg 2; intro S; rw [hS S]
  simp only [Finset.sum_add_distrib, h₀, hs, component_singleton] at hid
  change avg F + (∑ i, firstPart F i (x i)) + residual F x = F x at hid
  linarith only [hid]

theorem residual_second_moment {q n : ℕ} (F : (Fin n → Fin q) → ℝ) :
    avg (fun x => (residual F x)^2) = highEnergy F := by
  simp only [residual, pow_two]
  rw [avg_parts_mul, highEnergy]
  apply Finset.sum_congr rfl
  intro S _
  split_ifs <;> simp

private theorem component_parts {q n : ℕ} (a : Finset (Fin n) → ℝ)
    (F : (Fin n → Fin q) → ℝ) (S : Finset (Fin n)) (x : Fin n → Fin q) :
    component S (parts a F) x = a S * component S F x := by
  conv_lhs => unfold component
  simp_rw [parts, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm _ (a _), ← Finset.mul_sum]
  change (∑ T, a T * component S (component T F) x) = _
  simp [component_component, mul_ite]

theorem component_residual {q n : ℕ} (F : (Fin n → Fin q) → ℝ)
    (S : Finset (Fin n)) (x : Fin n → Fin q) :
    component S (residual F) x = (if 2 ≤ S.card then 1 else 0) * component S F x :=
  component_parts _ F S x

theorem comparator_error_eq_residual {q n : ℕ} (r : ℝ) (F : (Fin n → Fin q) → ℝ)
    (x : Fin n → Fin q) :
    noise r F x - comparator r (avg F) F x =
      noise r (residual F) x - r * residual F x := by
  have hneg : comparator r (avg F) F x - noise r F x = parts (errorCoeff r) F x :=
    noise_comparator_error r F x
  have hh : r * residual F x - noise r (residual F) x = parts (errorCoeff r) F x := by
    rw [noise_eq_sum_component]
    simp_rw [component_residual]
    rw [residual, parts, Finset.mul_sum, ← Finset.sum_sub_distrib, parts]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hs : 2 ≤ S.card <;> simp [errorCoeff, hs, sub_mul]
  linarith only [hneg, hh]

theorem residual_noise_second_moment_le {q n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (F : (Fin n → Fin q) → ℝ) :
    avg (fun x => (noise r (residual F) x)^2) ≤ r^4 * highEnergy F := by
  have hc (S : Finset (Fin n)) (x : Fin n → Fin q) :
      component S (residual F) x = (if 2 ≤ S.card then 1 else 0) * component S F x := by
    apply component_residual
  have hh (x : Fin n → Fin q) : noise r (residual F) x =
      parts (fun S => r^S.card * (if 2 ≤ S.card then 1 else 0)) F x := by
    rw [noise_eq_sum_component, parts]
    simp_rw [hc, mul_assoc]
  simp_rw [hh, pow_two, avg_parts_mul, highEnergy, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  by_cases h : 2 ≤ S.card
  · simp only [h, ite_true, mul_one]
    have hnon : 0 ≤ avg (fun x => (component S F x)^2) := by
      unfold avg
      exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    apply mul_le_mul_of_nonneg_right _ hnon
    have hp := pow_le_pow_of_le_one hr0 hr1 h
    have hh := pow_le_pow_left₀ (pow_nonneg hr0 S.card) hp 2
    calc
      _ = (r ^ S.card)^2 := by ring
      _ ≤ (r^2)^2 := hh
      _ = r^4 := by ring
  · simp [h]

theorem variance_split {q n : ℕ} [Nonempty (Fin q)]
    (F : (Fin n → Fin q) → ℝ) :
    highEnergy F + (∑ i, avg (fun a => firstPart F i a ^ 2)) =
      avg (fun x => (F x - avg F)^2) := by
  classical
  let b : Finset (Fin n) → ℝ := fun S => if S = ∅ then 0 else 1
  let c : Finset (Fin n) → ℝ := fun S => if 2 ≤ S.card then 1 else 0
  have hb (x : Fin n → Fin q) : F x - avg F = parts b F x := by
    rw [← sum_components F x, parts, ← Finset.sum_erase_add _ _ (Finset.mem_univ ∅),
      ← Finset.sum_erase_add _ (fun S => b S * component S F x) (Finset.mem_univ ∅),
      component_empty]
    simp only [b, ite_true, zero_mul, add_zero, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun S hs => by simp [Finset.ne_of_mem_erase hs]
  have hS (x : Fin n → Fin q) : (∑ i, firstPart F i (x i)) = parts (fun S => b S - c S) F x := by
    have hh := residual_formula F x
    have hparts : parts (fun S => b S - c S) F x = parts b F x - parts c F x := by
      simp only [parts, sub_mul, Finset.sum_sub_distrib]
    rw [hparts, ← hb]
    change _ = F x - avg F - residual F x
    linarith only [hh]
  have horth : avg (fun x => residual F x * ∑ i, firstPart F i (x i)) = 0 := by
    simp_rw [hS, residual, avg_parts_mul]
    apply Finset.sum_eq_zero
    intro S _
    change (c S * (b S - c S)) * avg (fun x => component S F x ^ 2) = 0
    by_cases hs : 2 ≤ S.card
    · have hne : S ≠ ∅ := by rintro rfl; simp at hs
      simp [c, b, hne, hs]
    · simp [c, hs]
  have hcalc (x : Fin n → Fin q) :
      (F x - avg F)^2 = (residual F x)^2 + (∑ i, firstPart F i (x i))^2 +
        2 * (residual F x * ∑ i, firstPart F i (x i)) := by
    rw [residual_formula]
    ring
  simp_rw [hcalc, avg_add, avg_mul_left, horth, mul_zero, add_zero, residual_second_moment]
  congr 1
  simp_rw [pow_two, Finset.mul_sum, Finset.sum_mul, avg_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [avg_coordinate i (fun a => firstPart F i a * firstPart F i a)]
  · intro j _ hji
    simp_rw [← component_singleton]
    apply component_orthogonal
    simpa using hji
  · simp

end InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise
