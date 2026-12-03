import InfoTheory.PaperProofs.PerfectHashingFourCapacitySupport.SimplexB
import InfoTheory.PaperProofs.PerfectHashingFourCapacitySupport.Thm1B4

/-!
# Theorem 1 for every `b ≥ 4`: `R_(b,4) ≤ R^cc_(b,4)`, and Table II

* `hansel_coupling_psiB` — the averaged Hansel inequality with the per-coordinate functionals.
* `theorem1B` — `R_(b,4) ≤ R^cc_(b,4) = (b-1)²(b-2) log₂(b-1) log₂(b-2) /
  (b (b(b-1) log₂(b-1) + (b-2)² log₂(b-2)))` for every integer `b ≥ 4`.
* `rccB_four` — at `b = 4` this is `9 log₂ 3 / (8 (3 log₂ 3 + 1))`.
* `table2_rcc` — the column `R^cc_(b,4)` of Table II: `< 0.309838, 0.560794, 0.761354, 0.926316,
  1.065613` for `b = 4, …, 8`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.PerfectHashingFourCapacity

namespace InfoTheory.PaperProofs.PerfectHashingFourCapacity

namespace GenB

/-! ### The averaged Hansel inequality -/

lemma card_filter_lt_fin {n m : ℕ} (hmn : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.1 < m)).card = m := by
  let e : Fin m ↪ Fin n := ⟨fun k => ⟨k.1, lt_of_lt_of_le k.2 hmn⟩, fun a b h => by
    exact Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hmap : Finset.univ.map e = Finset.univ.filter (fun i : Fin n => i.1 < m) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, e]
    constructor
    · rintro ⟨k, rfl⟩; exact k.2
    · intro hi; exact ⟨⟨i.1, hi⟩, rfl⟩
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- `(1 - Pr[X = Y]) ((M-2)/M) log₂(M-2) ≤ log₂(b-2) (∑_{i<m} Ψ_sep(p_i) + ∑_{i≥m} Ψ_ind(p_i))`. -/
theorem hansel_coupling_psiB {b n m : ℕ} (hb : 4 ≤ b) (hmn : m ≤ n)
    {C : Finset (Fin n → Fin b)} (hC : IsB4HashCode b n C) (hcard : 3 ≤ C.card) :
    (1 - ∑ x ∈ C, pXY hmn C x x) * ((C.card - 2 : ℝ) / C.card) * log2 (C.card - 2 : ℝ) ≤
      log2 ((b : ℝ) - 2) *
        ∑ i : Fin n, (if i.1 < m then PsiSepB (colFreq C i) else PsiIndB (colFreq C i)) := by
  classical
  have hb2 : 2 ≤ b := by omega
  have hne : C.Nonempty := Finset.card_pos.1 (by omega)
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  have hL2 : 0 ≤ log2 ((b : ℝ) - 2) := by
    have hB : (4 : ℝ) ≤ b := by exact_mod_cast hb
    unfold log2
    exact div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos one_lt_two).le
  have htot : ∑ x ∈ C, ∑ y ∈ C, pXY hmn C x y = 1 := by
    simp only [lemma2B_marginal hb2 hmn hne, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hneq_sum :
      (∑ x ∈ C, ∑ y ∈ C, if x ≠ y then pXY hmn C x y else 0) = 1 - ∑ x ∈ C, pXY hmn C x x := by
    have hsplit : ∀ x ∈ C,
        (∑ y ∈ C, pXY hmn C x y) =
          pXY hmn C x x + ∑ y ∈ C, if x ≠ y then pXY hmn C x y else 0 := by
      intro x hx
      rw [← Finset.add_sum_erase _ _ hx]
      congr 1
      rw [← Finset.add_sum_erase _ _ hx, if_neg (not_not.2 rfl), zero_add]
      exact Finset.sum_congr rfl fun y hy => (if_pos (Ne.symm (Finset.mem_erase.1 hy).1)).symm
    have h1 := Finset.sum_congr rfl hsplit
    rw [Finset.sum_add_distrib, htot] at h1
    linarith
  have havg :
      (1 - ∑ x ∈ C, pXY hmn C x x) * ((C.card - 2 : ℝ) / C.card) * log2 (C.card - 2 : ℝ) ≤
        log2 ((b : ℝ) - 2) * ∑ i : Fin n, hanselTerm hmn C i := by
    have hpair : ∀ x ∈ C, ∀ y ∈ C,
        (if x ≠ y then pXY hmn C x y else 0) *
            (((C.card - 2 : ℝ) / C.card) * log2 (C.card - 2 : ℝ)) ≤
          pXY hmn C x y * (log2 ((b : ℝ) - 2) * ∑ i : Fin n,
            if x i ≠ y i then
              ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card
            else 0) := by
      intro x hx y hy
      by_cases hxy : x ≠ y
      · rw [if_pos hxy]
        exact mul_le_mul_of_nonneg_left (lemma1 hb hC hcard hx hy hxy)
          (pXY_nonneg hb2 hmn hne x y)
      · rw [if_neg hxy, zero_mul]
        exact mul_nonneg (pXY_nonneg hb2 hmn hne x y) (mul_nonneg hL2 (Finset.sum_nonneg
          fun i _ => by split_ifs <;> positivity))
    have hsum := Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpair x hx y hy
    simp only [← Finset.sum_mul, hneq_sum] at hsum
    rw [mul_assoc]
    refine hsum.trans_eq ?_
    unfold hanselTerm
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    have h1 : ∀ x ∈ C,
        (∑ y ∈ C, ∑ i : Fin n, pXY hmn C x y * (log2 ((b : ℝ) - 2) *
            (if x i ≠ y i then
              ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card
             else 0))) =
        ∑ i : Fin n, ∑ y ∈ C, log2 ((b : ℝ) - 2) * (pXY hmn C x y *
            (if x i ≠ y i then
              ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card
             else 0)) := by
      intro x _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine havg.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hL2)
  split_ifs with him
  · exact lemma3B_sep hb hmn hne i him
  · exact lemma3B_ind hb2 hmn hne i

/-- Lemma 4 summed over the coordinates: `≤ v_sep m + v_ind (n - m)`. -/
lemma sum_psi_le {b n m : ℕ} (hb : 4 ≤ b) (hmn : m ≤ n) {C : Finset (Fin n → Fin b)}
    (hne : C.Nonempty) :
    ∑ i : Fin n, (if i.1 < m then PsiSepB (colFreq C i) else PsiIndB (colFreq C i)) ≤
      ((b : ℝ) - 2) * (2 * (b : ℝ) - 3) / ((b : ℝ) ^ 2 * ((b : ℝ) - 1)) * m +
        ((b : ℝ) - 1) * ((b : ℝ) - 2) / (b : ℝ) ^ 2 * ((n : ℝ) - m) := by
  classical
  have hle : ∀ i : Fin n,
      (if i.1 < m then PsiSepB (colFreq C i) else PsiIndB (colFreq C i)) ≤
        if i.1 < m then ((b : ℝ) - 2) * (2 * (b : ℝ) - 3) / ((b : ℝ) ^ 2 * ((b : ℝ) - 1))
        else ((b : ℝ) - 1) * ((b : ℝ) - 2) / (b : ℝ) ^ 2 := by
    intro i
    split_ifs
    · exact lemma4B_sep hb _ (colFreq_nonneg C i) (sum_colFreq hne i)
    · exact lemma4B_ind hb _ (colFreq_nonneg C i) (sum_colFreq hne i)
  refine (Finset.sum_le_sum fun i _ => hle i).trans_eq ?_
  have hcount_lt := card_filter_lt_fin hmn
  have hcount_ge : (Finset.univ.filter (fun i : Fin n => ¬ i.1 < m)).card = n - m := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => i.1 < m)
    rw [hcount_lt, Finset.card_univ, Fintype.card_fin] at hadd
    omega
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcount_lt, hcount_ge, nsmul_eq_mul,
    nsmul_eq_mul, Nat.cast_sub hmn]
  ring

/-! ### The closed form -/

/-- `R^cc_(b,4)` (eq. (rcc_def)). -/
noncomputable def rccB (b : ℕ) : ℝ :=
  ((b : ℝ) - 1) ^ 2 * ((b : ℝ) - 2) * log2 ((b : ℝ) - 1) * log2 ((b : ℝ) - 2) /
    ((b : ℝ) * ((b : ℝ) * ((b : ℝ) - 1) * log2 ((b : ℝ) - 1) +
      ((b : ℝ) - 2) ^ 2 * log2 ((b : ℝ) - 2)))

/-- The balancing prefix fraction `w*`. -/
noncomputable def wstarB (b : ℕ) : ℝ :=
  ((b : ℝ) - 1) ^ 2 * log2 ((b : ℝ) - 2) /
    ((b : ℝ) * ((b : ℝ) - 1) * log2 ((b : ℝ) - 1) + ((b : ℝ) - 2) ^ 2 * log2 ((b : ℝ) - 2))

lemma log2_pos_of_gt_one {x : ℝ} (hx : 1 < x) : 0 < log2 x := by
  unfold log2; exact div_pos (Real.log_pos hx) (Real.log_pos one_lt_two)

section Consts

variable {b : ℕ} (hb : 4 ≤ b)
include hb

lemma B_ge : (4 : ℝ) ≤ b := by exact_mod_cast hb

lemma L1_pos : 0 < log2 ((b : ℝ) - 1) := log2_pos_of_gt_one (by linarith [B_ge hb])

lemma L2_pos : 0 < log2 ((b : ℝ) - 2) := log2_pos_of_gt_one (by linarith [B_ge hb])

lemma den_pos : 0 < (b : ℝ) * ((b : ℝ) - 1) * log2 ((b : ℝ) - 1) +
    ((b : ℝ) - 2) ^ 2 * log2 ((b : ℝ) - 2) := by
  have := B_ge hb; have := L1_pos hb; have := L2_pos hb
  have : 0 < (b : ℝ) - 1 := by linarith
  positivity

lemma wstarB_pos : 0 < wstarB b := by
  have := B_ge hb; have := L2_pos hb; have := den_pos hb
  unfold wstarB
  apply div_pos _ this
  have : 0 < (b : ℝ) - 1 := by linarith
  positivity

lemma wstarB_lt_one : wstarB b < 1 := by
  have hB := B_ge hb; have h1 := L1_pos hb; have h2 := L2_pos hb
  unfold wstarB
  rw [div_lt_one (den_pos hb)]
  -- `(b-1)² L₂ < b(b-1) L₁ + (b-2)² L₂` since `L₂ < L₁` and `(b-1)² < b(b-1) + (b-2)²`
  have hL : log2 ((b : ℝ) - 2) ≤ log2 ((b : ℝ) - 1) := by
    unfold log2
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith))
      (Real.log_pos one_lt_two).le
  nlinarith

/-- Capacity side of the balance equation: `R^cc = w* ((b-2)/b) log₂(b-1)`. -/
lemma rccB_eq_capacity : rccB b = wstarB b * (((b : ℝ) - 2) / b) * log2 ((b : ℝ) - 1) := by
  have hB := B_ge hb
  have hD := (den_pos hb).ne'
  unfold rccB wstarB
  field_simp

/-- Hansel side of the balance equation (balance_eq). -/
lemma rccB_eq_hansel : rccB b = log2 ((b : ℝ) - 2) *
    (wstarB b * (((b : ℝ) - 2) * (2 * (b : ℝ) - 3) / ((b : ℝ) ^ 2 * ((b : ℝ) - 1))) +
      (1 - wstarB b) * (((b : ℝ) - 1) * ((b : ℝ) - 2) / (b : ℝ) ^ 2)) := by
  have hB := B_ge hb
  have hD := (den_pos hb).ne'
  have hB1 : (b : ℝ) - 1 ≠ 0 := by linarith
  have hB0 : (b : ℝ) ≠ 0 := by linarith
  unfold rccB wstarB
  field_simp
  ring

lemma rccB_nonneg : 0 ≤ rccB b := by
  rw [rccB_eq_capacity hb]
  have := wstarB_pos hb; have := L1_pos hb; have := B_ge hb
  have : 0 ≤ ((b : ℝ) - 2) / b := div_nonneg (by linarith) (by linarith)
  positivity

end Consts

/-! ### Real-arithmetic helpers -/

lemma exp_small' {δ y : ℝ} (hδ : 0 < δ) (hy : 1 / δ ≤ y) : Real.exp (-y) ≤ δ := by
  have hypos : 0 < y := lt_of_lt_of_le (by positivity) hy
  have h1 := Real.add_one_le_exp y
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hδ]
  have : 1 / δ = δ⁻¹ := one_div δ
  linarith

lemma rate_arithB {M ξ R c0 K n ε : ℝ} (hM4 : 4 < M) (hξ0 : 0 ≤ ξ)
    (hξ : ξ + 2 / M ≤ ε / (4 * K)) (hK : 0 < K) (hε1 : ε ≤ 1) (hK1 : 1 ≤ K)
    (hLg_le : log2 M ≤ K * n) (hLg_nn : 0 ≤ log2 M)
    (hhan : (1 - ξ) * ((M - 2) / M) * log2 (M - 2) ≤ R * n + c0) :
    log2 M ≤ R * n + c0 + 1 + ε / 4 * n := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM0 : 0 < M := by linarith
  have hlogM2_lb : log2 M - 1 ≤ log2 (M - 2) := by
    have hhalf : M / 2 ≤ M - 2 := by linarith
    have hdiv : log2 (M / 2) = log2 M - 1 := by
      unfold log2
      rw [Real.log_div hM0.ne' (by norm_num), sub_div, div_self hl2.ne']
    rw [← hdiv]
    unfold log2
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hhalf) hl2.le
  have hlogM2_nn : 0 ≤ log2 (M - 2) := by
    unfold log2; exact div_nonneg (Real.log_nonneg (by linarith)) hl2.le
  have h2M : 0 ≤ 2 / M := by positivity
  have hδ : ε / (4 * K) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hfac : 1 - ξ - 2 / M ≤ (1 - ξ) * ((M - 2) / M) := by
    have : (M - 2) / M = 1 - 2 / M := by field_simp
    rw [this]
    have : 0 ≤ ξ * (2 / M) := by positivity
    nlinarith
  have hfac_nn : 0 ≤ 1 - ξ - 2 / M := by linarith
  have step1 : (1 - ξ - 2 / M) * log2 (M - 2) ≤ (1 - ξ) * ((M - 2) / M) * log2 (M - 2) :=
    mul_le_mul_of_nonneg_right hfac hlogM2_nn
  have step2 : (1 - ξ - 2 / M) * (log2 M - 1) ≤ (1 - ξ - 2 / M) * log2 (M - 2) :=
    mul_le_mul_of_nonneg_left hlogM2_lb hfac_nn
  have h3 : 0 ≤ ξ + 2 / M := by positivity
  have h1 : (ξ + 2 / M) * log2 M ≤ ε / (4 * K) * (K * n) :=
    mul_le_mul hξ hLg_le hLg_nn (le_trans h3 hξ)
  have h1' : ε / (4 * K) * (K * n) = ε / 4 * n := by field_simp
  nlinarith

/-! ### Theorem 1 for every `b ≥ 4` -/

set_option maxHeartbeats 1600000 in
lemma theorem1B_eventual {b : ℕ} (hb : 4 ≤ b) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ C : Finset (Fin n → Fin b), C.Nonempty →
      IsB4HashCode b n C → log2 (C.card : ℝ) / (n : ℝ) ≤ rccB b + ε := by
  classical
  have hB := B_ge hb
  have hB0 : (0 : ℝ) < b := by linarith
  have hw0 := wstarB_pos hb
  have hw1 := wstarB_lt_one hb
  have hL1 := L1_pos hb
  have hL2 := L2_pos hb
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K := log2 (b : ℝ) with hKdef
  have hK1 : 1 ≤ K := by
    rw [hKdef]; unfold log2
    rw [le_div_iff₀ hl2, one_mul]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hK : 0 < K := by linarith
  set δ := ε / (8 * K) with hδdef
  have hδ : 0 < δ := by positivity
  set η := ε / (4 * (b : ℝ) * log2 ((b : ℝ) - 1)) with hηdef
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 / (b : ℝ) := by
    have hL1gt : 1 < log2 ((b : ℝ) - 1) := by
      have h3 : (2 : ℝ) < (b : ℝ) - 1 := by linarith
      unfold log2
      rw [lt_div_iff₀ hl2, one_mul]
      exact Real.log_lt_log (by norm_num) h3
    rw [hηdef, div_lt_div_iff₀ (by positivity) hB0]
    nlinarith
  set c0 := log2 ((b : ℝ) - 2) * (((b : ℝ) - 1) * ((b : ℝ) - 2) / (b : ℝ) ^ 2) with hc0def
  have hc0 : 0 ≤ c0 := by
    have : 0 ≤ ((b : ℝ) - 1) * ((b : ℝ) - 2) / (b : ℝ) ^ 2 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    positivity
  have hm_tend : Filter.Tendsto (fun n : ℕ => ⌊wstarB b * (n : ℝ)⌋₊) Filter.atTop Filter.atTop :=
    tendsto_nat_floor_atTop.comp
      (Filter.Tendsto.const_mul_atTop hw0 tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ⌈2 * ((b : ℝ) - 1) / ((b : ℝ) ^ 2 * η ^ 2 * δ)⌉₊ + 1 ≤ ⌊wstarB b * (n : ℝ)⌋₊ ∧
        4 / (δ * ε * Real.log 2) + 4 * (c0 + 1) / ε + 1 ≤ (n : ℝ) :=
    (hm_tend.eventually_ge_atTop _).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N + 1, Nat.succ_pos _, fun n hn C hne hC => ?_⟩
  obtain ⟨hmK, hnT⟩ := hN n (by omega)
  by_contra hgt
  push Not at hgt
  have h4 : 0 ≤ 4 / (δ * ε * Real.log 2) := by positivity
  have h5 : 0 ≤ 4 * (c0 + 1) / ε := by positivity
  have hnR : (0 : ℝ) < n := by linarith
  have hM0 : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  have hLg_gt : (rccB b + ε) * n < log2 (C.card : ℝ) := (lt_div_iff₀ hnR).1 hgt
  have hlogM : Real.log (C.card : ℝ) = log2 (C.card : ℝ) * Real.log 2 := by
    unfold log2; field_simp
  have hrc := rccB_nonneg hb
  have hεn_lt : ε * n < log2 (C.card : ℝ) := by
    have := mul_nonneg hrc hnR.le
    linarith
  have hMexp : Real.exp (ε * n * Real.log 2) < (C.card : ℝ) := by
    have h1 : ε * n * Real.log 2 < Real.log (C.card : ℝ) := by
      rw [hlogM]; exact mul_lt_mul_of_pos_right hεn_lt hl2
    calc Real.exp (ε * n * Real.log 2) < Real.exp (Real.log (C.card : ℝ)) :=
          Real.exp_lt_exp.2 h1
      _ = (C.card : ℝ) := Real.exp_log hM0
  have hexp_lb := Real.add_one_le_exp (ε * n * Real.log 2)
  have hεnl : 4 / δ ≤ ε * n * Real.log 2 := by
    have h : 4 / (δ * ε * Real.log 2) ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    rw [div_le_iff₀ hδ]
    nlinarith
  have hMbig : 4 / δ < (C.card : ℝ) := by linarith
  have hδ1 : δ ≤ 1 / 8 := by
    rw [hδdef, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hM4 : (4 : ℝ) < C.card := by
    have : 32 ≤ 4 / δ := by rw [le_div_iff₀ hδ]; linarith
    linarith
  have hcard3 : 3 ≤ C.card := by
    have h3 : (3 : ℝ) ≤ (C.card : ℝ) := by linarith
    exact_mod_cast h3
  -- the prefix length
  set m := ⌊wstarB b * (n : ℝ)⌋₊ with hmdef
  have hm_le : (m : ℝ) ≤ wstarB b * n := Nat.floor_le (by positivity)
  have hm_gt : wstarB b * n - 1 < (m : ℝ) := by
    have := Nat.lt_floor_add_one (wstarB b * (n : ℝ)); linarith
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ n := by
      have := mul_le_mul_of_nonneg_right hw1.le hnR.le
      linarith
    exact_mod_cast this
  have hm_pos : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
  -- collision bound
  have hcoll := lemma2B_collision hb hmn hm_pos hne hη0 hη1
  have hterm1 : ((b : ℝ) - 1) / ((b : ℝ) ^ 2 * η ^ 2 * m) ≤ δ / 2 := by
    have hKm : 2 * ((b : ℝ) - 1) / ((b : ℝ) ^ 2 * η ^ 2 * δ) ≤ (m : ℝ) := by
      have h1 := Nat.le_ceil (2 * ((b : ℝ) - 1) / ((b : ℝ) ^ 2 * η ^ 2 * δ))
      have h2 : ((⌈2 * ((b : ℝ) - 1) / ((b : ℝ) ^ 2 * η ^ 2 * δ)⌉₊ : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (by omega : ⌈2 * ((b : ℝ) - 1) / ((b : ℝ) ^ 2 * η ^ 2 * δ)⌉₊ ≤ m)
      linarith
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hKm
    nlinarith
  have hterm2 : ((b : ℝ) - 1) ^ ((((b : ℝ) - 2) / b + 2 * η) * m) / C.card ≤ δ / 2 := by
    have hB1 : 0 < (b : ℝ) - 1 := by linarith
    rw [Real.rpow_def_of_pos hB1, div_le_iff₀ hM0]
    have hlogB1 : Real.log ((b : ℝ) - 1) = log2 ((b : ℝ) - 1) * Real.log 2 := by
      unfold log2; field_simp
    have hexpo : Real.log ((b : ℝ) - 1) * ((((b : ℝ) - 2) / b + 2 * η) * m) ≤
        (rccB b + ε / 2) * n * Real.log 2 := by
      rw [hlogB1]
      have hcap := rccB_eq_capacity hb
      have hA : log2 ((b : ℝ) - 1) * ((((b : ℝ) - 2) / b + 2 * η) * m) ≤
          log2 ((b : ℝ) - 1) * ((((b : ℝ) - 2) / b + 2 * η) * (wstarB b * n)) := by
        have : 0 ≤ ((b : ℝ) - 2) / b + 2 * η := by
          have : 0 ≤ ((b : ℝ) - 2) / b := div_nonneg (by linarith) hB0.le
          linarith
        gcongr
      have hB2 : log2 ((b : ℝ) - 1) * ((((b : ℝ) - 2) / b + 2 * η) * (wstarB b * n)) =
          rccB b * n + ε * wstarB b / (2 * b) * n := by
        rw [hcap, hηdef]; field_simp; ring
      have hB3 : ε * wstarB b / (2 * b) * n ≤ ε / 2 * n := by
        apply mul_le_mul_of_nonneg_right _ hnR.le
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      nlinarith
    have hlogM' : (rccB b + ε) * n * Real.log 2 < Real.log (C.card : ℝ) := by
      rw [hlogM]; exact mul_lt_mul_of_pos_right hLg_gt hl2
    calc Real.exp (Real.log ((b : ℝ) - 1) * ((((b : ℝ) - 2) / b + 2 * η) * m))
        ≤ Real.exp (-(ε / 2 * n * Real.log 2) + Real.log (C.card : ℝ)) := by
          apply Real.exp_le_exp.2; nlinarith
      _ = Real.exp (-(ε / 2 * n * Real.log 2)) * C.card := by
          rw [Real.exp_add, Real.exp_log hM0]
      _ ≤ δ / 2 * C.card := by
          apply mul_le_mul_of_nonneg_right _ hM0.le
          apply exp_small' (by positivity)
          rw [one_div_div]
          have e1 : ε / 2 * ↑n * Real.log 2 = (ε * n * Real.log 2) / 2 := by ring
          have e2 : 2 / δ = (4 / δ) / 2 := by ring
          rw [e1, e2]
          linarith
  have hξ0 : 0 ≤ ∑ x ∈ C, pXY hmn C x x :=
    Finset.sum_nonneg fun x _ => pXY_nonneg (by omega) hmn hne x x
  -- Hansel + Lemma 4
  have hhan := hansel_coupling_psiB hb hmn hC hcard3
  have hpsi := sum_psi_le hb hmn hne
  have hrhs : log2 ((b : ℝ) - 2) *
      (((b : ℝ) - 2) * (2 * (b : ℝ) - 3) / ((b : ℝ) ^ 2 * ((b : ℝ) - 1)) * m +
        ((b : ℝ) - 1) * ((b : ℝ) - 2) / (b : ℝ) ^ 2 * ((n : ℝ) - m)) ≤ rccB b * n + c0 := by
    rw [rccB_eq_hansel hb, hc0def]
    have hvd : 0 ≤ ((b : ℝ) - 1) * ((b : ℝ) - 2) / (b : ℝ) ^ 2 -
        ((b : ℝ) - 2) * (2 * (b : ℝ) - 3) / ((b : ℝ) ^ 2 * ((b : ℝ) - 1)) := by
      have hB1 : (b : ℝ) - 1 ≠ 0 := by linarith
      have : ((b : ℝ) - 1) * ((b : ℝ) - 2) / (b : ℝ) ^ 2 -
          ((b : ℝ) - 2) * (2 * (b : ℝ) - 3) / ((b : ℝ) ^ 2 * ((b : ℝ) - 1)) =
          ((b : ℝ) - 2) ^ 3 / ((b : ℝ) ^ 2 * ((b : ℝ) - 1)) := by
        field_simp; ring
      rw [this]
      apply div_nonneg (pow_nonneg (by linarith) 3)
      apply mul_nonneg (by positivity) (by linarith)
    have hvS : 0 ≤ ((b : ℝ) - 2) * (2 * (b : ℝ) - 3) / ((b : ℝ) ^ 2 * ((b : ℝ) - 1)) := by
      apply div_nonneg (mul_nonneg (by linarith) (by linarith))
      apply mul_nonneg (by positivity) (by linarith)
    have hkey : ((b : ℝ) - 2) * (2 * (b : ℝ) - 3) / ((b : ℝ) ^ 2 * ((b : ℝ) - 1)) * m +
        ((b : ℝ) - 1) * ((b : ℝ) - 2) / (b : ℝ) ^ 2 * ((n : ℝ) - m) ≤
        (wstarB b * (((b : ℝ) - 2) * (2 * (b : ℝ) - 3) / ((b : ℝ) ^ 2 * ((b : ℝ) - 1))) +
          (1 - wstarB b) * (((b : ℝ) - 1) * ((b : ℝ) - 2) / (b : ℝ) ^ 2)) * n +
        ((b : ℝ) - 1) * ((b : ℝ) - 2) / (b : ℝ) ^ 2 := by
      nlinarith
    have := mul_le_mul_of_nonneg_left hkey hL2.le
    nlinarith
  have hcard_le : (C.card : ℝ) ≤ (b : ℝ) ^ n := by
    have h := Finset.card_le_univ C
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ] at h
    exact_mod_cast h
  have hLg_le : log2 (C.card : ℝ) ≤ K * n := by
    have h1 : log2 (C.card : ℝ) ≤ log2 ((b : ℝ) ^ n) := by
      unfold log2; gcongr
    have h2 : log2 ((b : ℝ) ^ n) = K * n := by
      rw [hKdef]; unfold log2; rw [Real.log_pow]; ring
    linarith
  have h2M : 2 / (C.card : ℝ) ≤ δ / 2 := by
    rw [div_le_iff₀ hM0]
    have := (div_lt_iff₀ hδ).1 hMbig
    nlinarith
  have hξsum : ∑ x ∈ C, pXY hmn C x x + 2 / (C.card : ℝ) ≤ ε / (4 * K) := by
    have : ε / (4 * K) = 2 * δ := by rw [hδdef]; field_simp; ring
    rw [this]; linarith
  have hfin := rate_arithB hM4 hξ0 hξsum hK hε1 hK1 hLg_le
    (le_of_lt (lt_trans (mul_pos hε hnR) hεn_lt))
    (hhan.trans ((mul_le_mul_of_nonneg_left hpsi hL2.le).trans hrhs))
  have hεn : 4 * (c0 + 1) ≤ ε * n := by
    have : 4 * (c0 + 1) / ε ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ hε] at this; linarith
  nlinarith

/-- **Theorem 1 for every `b ≥ 4`.** `R_(b,4) ≤ R^cc_(b,4)`. -/
theorem theorem1B {b : ℕ} (hb : 4 ≤ b) : b4HashRate b ≤ rccB b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨N, hN, h⟩ := theorem1B_eventual hb hε' (min_le_right _ _)
  have hbdd : BddBelow { r : ℝ | ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ C : Finset (Fin n → Fin b), C.Nonempty → IsB4HashCode b n C →
        log2 (C.card : ℝ) / (n : ℝ) ≤ r } := by
    refine ⟨0, fun r ⟨N, hN, hr⟩ => ?_⟩
    have hb0 : 0 < b := by omega
    let C : Finset (Fin N → Fin b) := {fun _ => ⟨0, hb0⟩}
    have hC : IsB4HashCode b N C := by
      intro x hx y hy _ _ _ _ hxy
      simp only [C, Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    have := hr N le_rfl C (Finset.singleton_nonempty _) hC
    simpa [C, log2] using this
  have hmem : rccB b + min ε 1 ∈ { r : ℝ | ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ C : Finset (Fin n → Fin b), C.Nonempty → IsB4HashCode b n C →
        log2 (C.card : ℝ) / (n : ℝ) ≤ r } := ⟨N, hN, h⟩
  have := csInf_le hbdd hmem
  have hmin : min ε 1 ≤ ε := min_le_left _ _
  unfold b4HashRate
  exact this.trans (by linarith)

/-! ### `b = 4` and Table II -/

lemma log2_four : log2 (4 : ℝ) = 2 := by
  unfold log2
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  field_simp [(Real.log_pos one_lt_two).ne']
  norm_num

lemma log2_two : log2 (2 : ℝ) = 1 := by
  unfold log2; exact div_self (Real.log_pos one_lt_two).ne'

/-- At `b = 4`, `R^cc_(4,4) = 9 log₂ 3 / (8 (3 log₂ 3 + 1))`. -/
theorem rccB_four : rccB 4 = 9 * log2 3 / (8 * (3 * log2 3 + 1)) := by
  unfold rccB
  norm_num [log2_two]
  have := three_halves_lt_log2_three
  have h : (3 * log2 3 + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- `R^cc_(b,4)` is monotone in upper bounds `U₁ ≥ log₂(b-1)`, `U₂ ≥ log₂(b-2)`. -/
lemma rccB_le_of {b : ℕ} (hb : 4 ≤ b) {U1 U2 : ℝ} (h1 : log2 ((b : ℝ) - 1) ≤ U1)
    (h2 : log2 ((b : ℝ) - 2) ≤ U2) :
    rccB b ≤ ((b : ℝ) - 1) ^ 2 * ((b : ℝ) - 2) * U1 * U2 /
      ((b : ℝ) * ((b : ℝ) * ((b : ℝ) - 1) * U1 + ((b : ℝ) - 2) ^ 2 * U2)) := by
  have hB := B_ge hb
  have hL1 := L1_pos hb
  have hL2 := L2_pos hb
  set L1 := log2 ((b : ℝ) - 1)
  set L2 := log2 ((b : ℝ) - 2)
  have hU1 : 0 < U1 := by linarith
  have hU2 : 0 < U2 := by linarith
  have hc1 : 0 < (b : ℝ) * ((b : ℝ) - 1) := by nlinarith
  have hc2 : 0 < ((b : ℝ) - 2) ^ 2 := by have : 0 < (b : ℝ) - 2 := by linarith
                                         positivity
  have hA : 0 ≤ ((b : ℝ) - 1) ^ 2 * ((b : ℝ) - 2) := by
    have : 0 ≤ (b : ℝ) - 2 := by linarith
    positivity
  have hB0' : (0 : ℝ) < b := by linarith
  unfold rccB
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : L1 * L2 * ((b : ℝ) * ((b : ℝ) - 1) * U1 + ((b : ℝ) - 2) ^ 2 * U2) ≤
      U1 * U2 * ((b : ℝ) * ((b : ℝ) - 1) * L1 + ((b : ℝ) - 2) ^ 2 * L2) := by
    have e : U1 * U2 * ((b : ℝ) * ((b : ℝ) - 1) * L1 + ((b : ℝ) - 2) ^ 2 * L2) -
        L1 * L2 * ((b : ℝ) * ((b : ℝ) - 1) * U1 + ((b : ℝ) - 2) ^ 2 * U2) =
        (b : ℝ) * ((b : ℝ) - 1) * L1 * U1 * (U2 - L2) + ((b : ℝ) - 2) ^ 2 * L2 * U2 * (U1 - L1) := by
      ring
    have : 0 ≤ (b : ℝ) * ((b : ℝ) - 1) * L1 * U1 * (U2 - L2) :=
      mul_nonneg (by positivity) (by linarith)
    have : 0 ≤ ((b : ℝ) - 2) ^ 2 * L2 * U2 * (U1 - L1) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have := mul_le_mul_of_nonneg_left key (mul_nonneg hA hB0'.le)
  nlinarith

theorem five_pow_lt_two_pow : (5 : ℕ) ^ 8651 < 2 ^ 20087 := by decide +kernel
theorem seven_pow_lt_two_pow : (7 : ℕ) ^ 2964 < 2 ^ 8321 := by decide +kernel
theorem six_pow_lt_two_pow : (6 : ℕ) ^ 15601 < 2 ^ 40328 := by decide +kernel

lemma log2_five_lt : log2 5 < (20087 : ℝ) / 8651 := by
  have := log2_lt_of_nat_pow_lt (x := 5) (p := 20087) (q := 8651) (by norm_num) (by norm_num)
    five_pow_lt_two_pow
  simpa only [Nat.cast_ofNat] using this

lemma log2_seven_lt : log2 7 < (8321 : ℝ) / 2964 := by
  have := log2_lt_of_nat_pow_lt (x := 7) (p := 8321) (q := 2964) (by norm_num) (by norm_num)
    seven_pow_lt_two_pow
  simpa only [Nat.cast_ofNat] using this

lemma log2_six_lt : log2 6 < (40328 : ℝ) / 15601 := by
  have := log2_lt_of_nat_pow_lt (x := 6) (p := 40328) (q := 15601) (by norm_num) (by norm_num)
    six_pow_lt_two_pow
  simpa only [Nat.cast_ofNat] using this

/-- **Table II, column `R^cc_(b,4)`** (outward-rounded up): `R^cc_(b,4)` is below the printed
value for `b = 4, …, 8`. -/
theorem table2_rcc :
    rccB 4 < (309838 : ℝ) / 1000000 ∧ rccB 5 < (560794 : ℝ) / 1000000 ∧
    rccB 6 < (761354 : ℝ) / 1000000 ∧ rccB 7 < (926316 : ℝ) / 1000000 ∧
    rccB 8 < (1065613 : ℝ) / 1000000 := by
  have l3 := log2_three_lt
  have l5 := log2_five_lt
  have l6 := log2_six_lt
  have l7 := log2_seven_lt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [rccB_four]; exact rcc4_lt.1
  · refine lt_of_le_of_lt (rccB_le_of (b := 5) (by norm_num) (U1 := 2) (U2 := 24727 / 15601)
      (by norm_num [log2_four]) (by norm_num; exact l3.le)) ?_
    norm_num
  · refine lt_of_le_of_lt (rccB_le_of (b := 6) (by norm_num) (U1 := 20087 / 8651) (U2 := 2)
      (by norm_num; exact l5.le) (by norm_num [log2_four])) ?_
    norm_num
  · refine lt_of_le_of_lt (rccB_le_of (b := 7) (by norm_num) (U1 := 40328 / 15601)
      (U2 := 20087 / 8651) (by norm_num; exact l6.le) (by norm_num; exact l5.le)) ?_
    norm_num
  · refine lt_of_le_of_lt (rccB_le_of (b := 8) (by norm_num) (U1 := 8321 / 2964)
      (U2 := 40328 / 15601) (by norm_num; exact l7.le) (by norm_num; exact l6.le)) ?_
    norm_num

end GenB

end InfoTheory.PaperProofs.PerfectHashingFourCapacity
