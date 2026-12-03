import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.ScheduleCapacity
import Mathlib.Algebra.Order.Floor.Semiring

open InfoTheory InfoTheory.Known
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {V W : Type*} [Fintype V] [Fintype W]

private def size {M : ℕ} (i : Fin M) : ℕ := i.val + 1

private noncomputable def repetitions {M : ℕ} (a : Fin M → ℝ) (N : ℕ) (i : Fin M) : ℕ :=
  ⌊(N : ℝ) * a i / size i⌋₊

private noncomputable def excess {M : ℕ} (a : Fin M → ℝ) (N : ℕ) : ℕ :=
  N + 1 - ∑ i, size i * repetitions a N i

private abbrev Blocks {M : ℕ} (a : Fin M → ℝ) (N : ℕ) :=
  Fin (excess a N) ⊕ (Σ i : Fin M, Fin (repetitions a N i))

private noncomputable def degree {M : ℕ} (a : Fin M → ℝ) (N : ℕ) :
    Blocks a N → ℕ := Sum.elim (fun _ => 1) (fun t => size t.1)

private theorem degree_pos {M : ℕ} (a : Fin M → ℝ) (N : ℕ) (i : Blocks a N) :
    0 < degree a N i := by cases i <;> simp [degree, size]

private theorem weighted_repetitions_le {M : ℕ} {a : Fin M → ℝ} {N : ℕ}
    (ha : ∀ i, 0 ≤ a i) (ha₁ : ∑ i, a i = 1) :
    ∑ i, size i * repetitions a N i ≤ N := by
  have hs (i : Fin M) : 0 < (size i : ℝ) := by simp [size]; positivity
  have hterm i : (size i : ℝ) * repetitions a N i ≤ (N : ℝ) * a i := by
    have h : (repetitions a N i : ℝ) ≤ (N : ℝ) * a i / size i :=
      Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg N) (ha i)) (hs i).le)
    have h' := (le_div_iff₀ (hs i)).mp h
    rwa [mul_comm] at h'
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [← Finset.mul_sum, ha₁, mul_one] at h
  exact_mod_cast h

private theorem degree_sum {M : ℕ} {a : Fin M → ℝ} (N : ℕ)
    (ha : ∀ i, 0 ≤ a i) (ha₁ : ∑ i, a i = 1) :
    ∑ i, degree a N i = N + 1 := by
  have h := weighted_repetitions_le (N := N) ha ha₁
  simp only [Fintype.sum_sum_type, degree, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Fintype.sum_sigma]
  change excess a N + (∑ i, repetitions a N i * size i) = N + 1
  have hcomm : (∑ i, repetitions a N i * size i) = ∑ i, size i * repetitions a N i :=
    Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _
  rw [hcomm]
  unfold excess
  omega

private theorem blocks_card_lower {M : ℕ} {a : Fin M → ℝ} (N : ℕ)
    (ha : ∀ i, 0 ≤ a i) (ha₁ : ∑ i, a i = 1) :
    1 + (N : ℝ) * ∑ i, a i / size i ≤ Fintype.card (Blocks a N) := by
  have hweighted := weighted_repetitions_le (N := N) ha ha₁
  have hfloor i : (repetitions a N i : ℝ) ≤ (N : ℝ) * a i / size i :=
    Nat.floor_le (div_nonneg (mul_nonneg (by positivity) (ha i)) (by positivity))
  have hsum : (∑ i, ((size i : ℝ) - 1) * repetitions a N i) ≤
      ∑ i, ((size i : ℝ) - 1) * ((N : ℝ) * a i / size i) := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (hfloor i) (by simp [size])
  have hs i : ((size i : ℝ) - 1) * ((N : ℝ) * a i / size i) =
      (N : ℝ) * a i - (N : ℝ) * (a i / size i) := by
    have hp : (size i : ℝ) ≠ 0 := by change ((i.val + 1 : ℕ) : ℝ) ≠ 0; positivity
    field_simp
    <;> ring
  simp_rw [hs, Finset.sum_sub_distrib, ← Finset.mul_sum, ha₁, mul_one,
    sub_mul, one_mul] at hsum
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  rw [Finset.sum_sub_distrib] at hsum
  push_cast
  rw [excess, Nat.cast_sub (by omega)]
  push_cast
  linarith

private theorem euler_counts {M N : ℕ} {a : Fin M → ℝ} {b : Fin N → ℝ} (k : ℕ)
    (ha : ∀ i, 0 ≤ a i) (ha₁ : ∑ i, a i = 1)
    (hb : ∀ i, 0 ≤ b i) (hb₁ : ∑ i, b i = 1)
    (hEuler : 1 ≤ (∑ i, a i / size i) + ∑ j, b j / size j) :
    k + 1 + 1 ≤ Fintype.card (Blocks a k) + Fintype.card (Blocks b k) := by
  have ha' := blocks_card_lower k ha ha₁
  have hb' := blocks_card_lower k hb hb₁
  have he := mul_le_mul_of_nonneg_left hEuler (show 0 ≤ (k : ℝ) by positivity)
  exact_mod_cast (show (k : ℝ) + 1 + 1 ≤
    (Fintype.card (Blocks a k) : ℝ) + Fintype.card (Blocks b k) by linarith)

private theorem schedule_fin {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph V) (H : SimpleGraph W) (d : L → ℕ) (e : R → ℕ) {K : ℕ}
    (hdpos : ∀ i, 0 < d i) (hepos : ∀ j, 0 < e j)
    (hd : ∑ i, d i = K) (he : ∑ j, e j = K) (hbudget : K + 1 ≤ Fintype.card L + Fintype.card R) :
    (∏ i, indepNumber (strongPower G (d i))) * (∏ j, indepNumber (strongPower H (e j))) ≤
      indepNumber (strongPower (orProd G H) K) := by
  let l := (Fintype.equivFin L).symm
  let r := (Fintype.equivFin R).symm
  have hsumL := Equiv.sum_comp l d
  have hsumR := Equiv.sum_comp r e
  have h := euler_schedule_independence G H (d ∘ l) (e ∘ r)
    (fun i => hdpos (l i)) (fun i => hepos (r i))
    (hsumL.trans hd) (hsumR.trans he) hbudget
  change (∏ i, indepNumber (strongPower G (d (l i)))) *
    (∏ j, indepNumber (strongPower H (e (r j)))) ≤ _ at h
  rwa [Equiv.prod_comp l (fun i => indepNumber (strongPower G (d i))),
    Equiv.prod_comp r (fun j => indepNumber (strongPower H (e j)))] at h

private noncomputable def blockLog (G : SimpleGraph V) (n : ℕ) : ℝ :=
  Real.log (indepNumber (strongPower G n))

private theorem blockIndependence_pos [Nonempty V] (G : SimpleGraph V) (n : ℕ) :
    0 < indepNumber (strongPower G n) := by
  classical
  let x : Fin n → V := fun _ => Classical.choice ‹Nonempty V›
  have h : IsIndepSet (strongPower G n) ({x} : Finset (Fin n → V)) := by
    simp [IsIndepSet]
  exact Nat.succ_le_iff.mp (by simpa using card_le_indepNumber h)

private theorem blockLog_nonneg [Nonempty V] (G : SimpleGraph V) (n : ℕ) : 0 ≤ blockLog G n :=
  Real.log_nonneg (by exact_mod_cast blockIndependence_pos G n)

private theorem sum_block_log_ge [Nonempty V] {M : ℕ} (G : SimpleGraph V)
    (a : Fin M → ℝ) (k : ℕ) :
    (k : ℝ) * (∑ i, a i / size i * blockLog G (size i)) - ∑ i : Fin M, blockLog G (size i) ≤
      ∑ i : Blocks a k, blockLog G (degree a k i) := by
  have h i : ((k : ℝ) * a i / size i - 1) * blockLog G (size i) ≤
      (repetitions a k i : ℝ) * blockLog G (size i) := by
    apply mul_le_mul_of_nonneg_right _ (blockLog_nonneg G _)
    unfold repetitions
    linarith [Nat.lt_floor_add_one ((k : ℝ) * a i / size i)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib] at hsum
  have hl : (∑ i : Fin M, (k * a i / size i) * blockLog G (size i)) =
      (k : ℝ) * ∑ i : Fin M, a i / size i * blockLog G (size i) := by
    simp_rw [Finset.mul_sum, mul_div_assoc, mul_assoc]
  rw [hl] at hsum
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, degree, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact hsum.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (blockLog_nonneg G _)))

private theorem pow_log_capacity_bound [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) {K : ℕ} (hK : 0 < K) {L R : Type*}
    [Fintype L] [Fintype R] (d : L → ℕ) (e : R → ℕ)
    (h : (∏ i, indepNumber (strongPower G (d i))) *
      (∏ j, indepNumber (strongPower H (e j))) ≤ indepNumber (strongPower (orProd G H) K)) :
    (∑ i, blockLog G (d i)) + (∑ j, blockLog H (e j)) ≤
      (K : ℝ) * Real.log (shannonCapacity (orProd G H)) := by
  let P : ℝ := ∏ i, (indepNumber (strongPower G (d i)) : ℝ)
  let Q : ℝ := ∏ j, (indepNumber (strongPower H (e j)) : ℝ)
  have hG i : 0 < (indepNumber (strongPower G (d i)) : ℝ) := by
    exact_mod_cast blockIndependence_pos G (d i)
  have hH j : 0 < (indepNumber (strongPower H (e j)) : ℝ) := by
    exact_mod_cast blockIndependence_pos H (e j)
  have hp : 0 < P := Finset.prod_pos fun i _ => hG i
  have hq : 0 < Q := Finset.prod_pos fun j _ => hH j
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast hK
  have hcap := indepNumber_strongPower_rpow_le_shannonCapacity (orProd G H) hK
  have h' : (P * Q) ^ (1 / (K : ℝ)) ≤ shannonCapacity (orProd G H) := by
    refine (Real.rpow_le_rpow (mul_pos hp hq).le ?_ (by positivity)).trans hcap
    dsimp [P, Q]
    exact_mod_cast h
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (mul_pos hp hq) _) h'
  rw [Real.log_rpow (mul_pos hp hq), Real.log_mul hp.ne' hq.ne', one_div_mul_eq_div] at hlog
  have hpLog : Real.log P = ∑ i, blockLog G (d i) :=
    Real.log_prod (fun i _ => (hG i).ne')
  have hqLog : Real.log Q = ∑ j, blockLog H (e j) :=
    Real.log_prod (fun j _ => (hH j).ne')
  rw [hpLog, hqLog] at hlog
  have h' := (div_le_iff₀ hKpos).mp hlog
  rwa [mul_comm] at h'

/-- Theorem 2(c) for nonempty finite vertex sets and every pair of finitely supported
distributions satisfying the Euler condition. The index `i` represents size `i+1`. -/
private theorem euler_capacity_bound_nonempty [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    {M N : ℕ} (a : Fin M → ℝ) (b : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ha₁ : ∑ i, a i = 1)
    (hb : ∀ i, 0 ≤ b i) (hb₁ : ∑ i, b i = 1)
    (hEuler : 1 ≤ (∑ i, a i / (i.val + 1 : ℕ)) + ∑ j, b j / (j.val + 1 : ℕ)) :
    (∏ i, (indepNumber (strongPower G (i.val + 1)) : ℝ) ^ (a i / (i.val + 1 : ℕ))) *
      (∏ j, (indepNumber (strongPower H (j.val + 1)) : ℝ) ^ (b j / (j.val + 1 : ℕ))) ≤
      shannonCapacity (orProd G H) := by
  let A := ∑ i, a i / size i * blockLog G (size i)
  let B := ∑ j, b j / size j * blockLog H (size j)
  let E := (∑ i : Fin M, blockLog G (size i)) + ∑ j : Fin N, blockLog H (size j)
  let C := Real.log (shannonCapacity (orProd G H))
  have hbound (k : ℕ) : (k : ℝ) * (A + B - C) ≤ C + E := by
    have hf := schedule_fin G H (degree a k) (degree b k)
      (degree_pos a k) (degree_pos b k) (degree_sum k ha ha₁) (degree_sum k hb hb₁)
      (euler_counts k ha ha₁ hb hb₁ hEuler)
    have h := pow_log_capacity_bound G H (Nat.succ_pos k) _ _ hf
    have hA := sum_block_log_ge G a k
    have hB := sum_block_log_ge H b k
    push_cast at h
    dsimp [A, B, E, C]
    linarith
  have hAB : A + B ≤ C := by
    by_contra! h
    obtain ⟨k, hk⟩ := exists_nat_gt ((C + E) / (A + B - C))
    have hf := (div_lt_iff₀ (sub_pos.mpr h)).mp hk
    exact (not_lt_of_ge (hbound k)) (by simpa [mul_comm] using hf)
  have hg i : 0 < (indepNumber (strongPower G (size (i : Fin M))) : ℝ) := by
    exact_mod_cast blockIndependence_pos G (size i)
  have hh j : 0 < (indepNumber (strongPower H (size (j : Fin N))) : ℝ) := by
    exact_mod_cast blockIndependence_pos H (size j)
  have eqG : (∏ i : Fin M, (indepNumber (strongPower G (size i)) : ℝ) ^
      (a i / (size i : ℕ))) = Real.exp A := by
    simp only [A, blockLog, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Real.rpow_def_of_pos (hg i), mul_comm]
  have eqH : (∏ j : Fin N, (indepNumber (strongPower H (size j)) : ℝ) ^
      (b j / (size j : ℕ))) = Real.exp B := by
    simp only [B, blockLog, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro j hj
    rw [Real.rpow_def_of_pos (hh j), mul_comm]
  change (∏ i, (indepNumber (strongPower G (size i)) : ℝ) ^ (a i / size i)) *
    (∏ j, (indepNumber (strongPower H (size j)) : ℝ) ^ (b j / size j)) ≤ _
  rw [eqG, eqH, ← Real.exp_add]
  have hC : 0 < shannonCapacity (orProd G H) := zero_lt_one.trans_le (one_le_shannonCapacity _)
  exact (Real.exp_le_exp.mpr hAB).trans (Real.exp_log hC).le


private theorem capacity_product_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V)
    {M : ℕ} (a : Fin M → ℝ) (ha : ∑ i, a i = 1) :
    (∏ i, (indepNumber (strongPower G (size i)) : ℝ) ^ (a i / (size i : ℕ))) = 0 := by
  have hpos : ∃ i, 0 < a i := by
    by_contra! h
    have hz := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) => h i)
    linarith
  obtain ⟨i, hi⟩ := hpos
  letI : IsEmpty (Fin (size i) → V) := ⟨fun x => isEmptyElim (x ⟨0, Nat.succ_pos _⟩)⟩
  have hz : indepNumber (strongPower G (size i)) = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using indepNumber_le_card (strongPower G (size i)))
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [hz, Nat.cast_zero]
  exact Real.zero_rpow (ne_of_gt (div_pos hi (by dsimp [size]; positivity)))

/-- Theorem 2(c) for all finite factor graphs and every finitely supported pair of
block-size probability laws. Index `i : Fin M` stands for positive size `i.val + 1`. -/
theorem theorem2c_euler_capacity (G : SimpleGraph V) (H : SimpleGraph W)
    {M N : ℕ} (a : Fin M → ℝ) (b : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ha₁ : ∑ i, a i = 1)
    (hb : ∀ j, 0 ≤ b j) (hb₁ : ∑ j, b j = 1)
    (hEuler : 1 ≤ (∑ i, a i / (i.val + 1 : ℕ)) + ∑ j, b j / (j.val + 1 : ℕ)) :
    (∏ i, (indepNumber (strongPower G (i.val + 1)) : ℝ) ^ (a i / (i.val + 1 : ℕ))) *
      (∏ j, (indepNumber (strongPower H (j.val + 1)) : ℝ) ^ (b j / (j.val + 1 : ℕ))) ≤
      shannonCapacity (orProd G H) := by
  change (∏ i, (indepNumber (strongPower G (size i)) : ℝ) ^ (a i / (size i : ℕ))) *
    (∏ j, (indepNumber (strongPower H (size j)) : ℝ) ^ (b j / (size j : ℕ))) ≤ _
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [capacity_product_zero_of_isEmpty G a ha₁, zero_mul]
    exact shannonCapacity_nonneg _
  rcases isEmpty_or_nonempty W with hW | hW
  · rw [capacity_product_zero_of_isEmpty H b hb₁, mul_zero]
    exact shannonCapacity_nonneg _
  exact euler_capacity_bound_nonempty G H a b ha ha₁ hb hb₁ hEuler

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
