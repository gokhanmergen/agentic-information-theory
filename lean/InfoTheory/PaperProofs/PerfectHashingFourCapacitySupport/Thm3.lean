import InfoTheory.PaperProofs.PerfectHashingFourCapacitySupport.Thm3Cert

/-!
# Theorem 3: `R₄ ≤ 0.309011`, assuming Aaltonen's `q = 4` MRRW1 bound

`MRRW1Bound4` is the first linear-programming bound for `q = 4` (Aaltonen, *A new upper bound
on nonbinary block codes*, Discrete Math. 83 (1990); the `q`-ary form of McEliece–Rodemich–
Rumsey–Welch), in bits:  for every `δ ∈ (0, 3/4)`,
`limsup_{n → ∞} (1/n) log₂ A₄(n, δn) ≤ H₄(3/4 - δ/2 - √(3δ(1-δ))/2)`, written in `ε`–`N` form.
It enters `theorem3` as an explicit hypothesis.

The averaging over coupling subsets is done over the `n` cyclic shifts of the coordinates
(each coordinate lies in exactly `m` of the shifted prefixes `{k, …, k+m-1}`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.PerfectHashingFourCapacity
open InfoTheory.Solutions.PerfectHashingFourCapacity

namespace InfoTheory.PaperProofs.PerfectHashingFourCapacity

/-- **Aaltonen's `q = 4` first linear-programming (MRRW1) bound**, Discrete Math. 83 (1990),
in bits per coordinate: for `0 < δ < 3/4`,
`limsup_n (1/n) log₂ A₄(n, δ n) ≤ R^{(4)}_{MRRW1}(δ) = H₄(θ(δ))`, i.e. for every `ε > 0`,
eventually every code `C ⊆ [4]^n` with `|C| ≥ 2` and minimum distance `≥ δ n` has
`log₂|C|/n ≤ R^{(4)}_{MRRW1}(δ) + ε`. -/
def MRRW1Bound4 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 3 / 4 → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ C : Finset (Fin n → Fin 4), 2 ≤ C.card →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → δ * n ≤ (hammingDist4 x y : ℝ)) →
        log2 (C.card : ℝ) / n ≤ RMRRW4 δ + ε

/-! ### Cyclic shifts of the coordinates -/

section Shift

variable {n : ℕ} [NeZero n]

/-- `(shiftVec k x)_i = x_{i+k}`. -/
def shiftVec (k : Fin n) (x : Fin n → Fin 4) : Fin n → Fin 4 := fun i => x (i + k)

lemma shiftVec_injective (k : Fin n) : Function.Injective (shiftVec k) := by
  intro x y h
  funext j
  have := congrFun h (j - k)
  simpa [shiftVec] using this

/-- The code with cyclically shifted coordinates. -/
def shiftCode (k : Fin n) (C : Finset (Fin n → Fin 4)) : Finset (Fin n → Fin 4) :=
  C.map ⟨shiftVec k, shiftVec_injective k⟩

lemma card_shiftCode (k : Fin n) (C : Finset (Fin n → Fin 4)) :
    (shiftCode k C).card = C.card := Finset.card_map _

lemma isFourHashCode_shiftCode (k : Fin n) {C : Finset (Fin n → Fin 4)}
    (hC : IsFourHashCode n C) : IsFourHashCode n (shiftCode k C) := by
  intro x hx y hy z hz w hw hxy hxz hxw hyz hyw hzw
  simp only [shiftCode, Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy hz hw
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨w', hw', rfl⟩ := hw
  have ne : ∀ {u v : Fin n → Fin 4}, shiftVec k u ≠ shiftVec k v → u ≠ v :=
    fun h e => h (e ▸ rfl)
  obtain ⟨i, hi⟩ := hC x' hx' y' hy' z' hz' w' hw' (ne hxy) (ne hxz) (ne hxw) (ne hyz)
    (ne hyw) (ne hzw)
  refine ⟨i - k, ?_⟩
  simpa [shiftVec] using hi

lemma colFreq_shiftCode (k : Fin n) (C : Finset (Fin n → Fin 4)) (i : Fin n) (a : Fin 4) :
    colFreq (shiftCode k C) i a = colFreq C (i + k) a := by
  unfold colFreq
  rw [card_shiftCode]
  congr 2
  unfold shiftCode
  rw [Finset.filter_map, Finset.card_map]
  rfl

/-- Each coordinate lies in exactly `m` of the `n` shifted prefixes. -/
lemma sum_shift (m : ℕ) (hmn : m ≤ n) (f g : Fin n → ℝ) :
    ∑ k : Fin n, ∑ i : Fin n, (if i.1 < m then f (i + k) else g (i + k)) =
      m * ∑ j, f j + (n - m : ℝ) * ∑ j, g j := by
  rw [Finset.sum_comm]
  have hin : ∀ i : Fin n, (∑ k : Fin n, if i.1 < m then f (i + k) else g (i + k)) =
      if i.1 < m then ∑ j, f j else ∑ j, g j := by
    intro i
    split_ifs
    · exact Equiv.sum_comp (Equiv.addLeft i) f
    · exact Equiv.sum_comp (Equiv.addLeft i) g
  rw [Finset.sum_congr rfl fun i _ => hin i]
  have hcount_lt : (Finset.univ.filter (fun i : Fin n => i.1 < m)).card = m := by
    let e : Fin m ↪ Fin n := ⟨fun k => ⟨k.1, lt_of_lt_of_le k.2 hmn⟩, fun a b h => by
      exact Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hmap : Finset.univ.map e = Finset.univ.filter (fun i : Fin n => i.1 < m) := by
      ext i
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, e]
      constructor
      · rintro ⟨k, rfl⟩; exact k.2
      · intro hi; exact ⟨⟨i.1, hi⟩, rfl⟩
    rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcount_ge : (Finset.univ.filter (fun i : Fin n => ¬ i.1 < m)).card = n - m := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => i.1 < m)
    rw [hcount_lt, Finset.card_univ, Fintype.card_fin] at hadd
    omega
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcount_lt, hcount_ge, nsmul_eq_mul,
    nsmul_eq_mul, Nat.cast_sub hmn]

end Shift

/-! ### Generic collision and rate arithmetic -/

/-- `3^{(1/2 + ε/4) m}/M ≤ exp(-(ε/2) n log 2)` when `m ≤ w n`, `w log₂ 3 ≤ 2R`, `R ≤ 1`, and
`log M > (R + ε) n log 2`. -/
lemma collision_term2' {n m : ℕ} {ε M R w : ℝ} (hε : 0 < ε) (hM0 : 0 < M) (hR1 : R ≤ 1)
    (hwL : w * log2 3 ≤ 2 * R) (hm_le : (m : ℝ) ≤ w * n)
    (hlogM : (R + ε) * n * Real.log 2 < Real.log M) :
    (3 : ℝ) ^ ((1 / 2 + 2 * (ε / 8)) * m) / M ≤ Real.exp (-(ε / 2) * n * Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hlog3 : Real.log 3 = log2 3 * Real.log 2 := by unfold log2; field_simp
  have hA : Real.log 3 * ((1 / 2 + 2 * (ε / 8)) * m) ≤
      Real.log 3 * ((1 / 2 + 2 * (ε / 8)) * (w * n)) := by
    have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have : 0 ≤ 1 / 2 + 2 * (ε / 8) := by positivity
    gcongr
  have hB : Real.log 3 * ((1 / 2 + 2 * (ε / 8)) * (w * n)) ≤
      (1 + ε / 2) * R * n * Real.log 2 := by
    rw [hlog3]
    have hnl : 0 ≤ (1 / 2 + 2 * (ε / 8)) * (n * Real.log 2) := by positivity
    calc log2 3 * Real.log 2 * ((1 / 2 + 2 * (ε / 8)) * (w * n))
        = (w * log2 3) * ((1 / 2 + 2 * (ε / 8)) * (n * Real.log 2)) := by ring
      _ ≤ (2 * R) * ((1 / 2 + 2 * (ε / 8)) * (n * Real.log 2)) :=
          mul_le_mul_of_nonneg_right hwL hnl
      _ = (1 + ε / 2) * R * n * Real.log 2 := by ring
  have hD : (ε / 2) * R * n * Real.log 2 ≤ (ε / 2) * n * Real.log 2 := by
    have hnl : 0 ≤ (ε / 2) * (n * Real.log 2) := by positivity
    have e1 : (ε / 2) * R * n * Real.log 2 = R * ((ε / 2) * (n * Real.log 2)) := by ring
    have e2 : (ε / 2) * n * Real.log 2 = 1 * ((ε / 2) * (n * Real.log 2)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hR1 hnl
  have hexpo : Real.log 3 * ((1 / 2 + 2 * (ε / 8)) * m) ≤
      -(ε / 2) * n * Real.log 2 + Real.log M := by
    have : (R + ε) * n * Real.log 2 = R * n * Real.log 2 + ε * n * Real.log 2 := by ring
    have : (1 + ε / 2) * R * n * Real.log 2 =
        R * n * Real.log 2 + (ε / 2) * R * n * Real.log 2 := by ring
    linarith
  rw [div_le_iff₀ hM0]
  calc Real.exp (Real.log 3 * ((1 / 2 + 2 * (ε / 8)) * m))
      ≤ Real.exp (-(ε / 2) * n * Real.log 2 + Real.log M) := Real.exp_le_exp.2 hexpo
    _ = Real.exp (-(ε / 2) * n * Real.log 2) * M := by rw [Real.exp_add, Real.exp_log hM0]

/-- `Pr[X = Y] ≤ ε/4` for the prefix coupling, under the rate/length conditions. -/
lemma collision_small {n m : ℕ} (hmn : m ≤ n) (hm : 0 < m) {C : Finset (Fin n → Fin 4)}
    (hne : C.Nonempty) {ε R w : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hR1 : R ≤ 1)
    (hwL : w * log2 3 ≤ 2 * R) (hm_le : (m : ℝ) ≤ w * n)
    (hrate : (R + ε) * n < log2 (C.card : ℝ)) (hmK : 3 / (2 * (ε / 8) ^ 2 * ε) ≤ (m : ℝ))
    (hεn : 32 / ε ≤ ε * n * Real.log 2) :
    ∑ x ∈ C, pXY hmn C x x ≤ ε / 4 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM0 : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hcoll := lemma2_collision hmn hm hne (η := ε / 8) (by positivity) (by linarith)
  have hterm1 : 3 / (16 * (ε / 8) ^ 2 * m) ≤ ε / 8 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hmK
    have : ε / 8 * (16 * (ε / 8) ^ 2 * (m : ℝ)) = (m : ℝ) * (2 * (ε / 8) ^ 2 * ε) := by ring
    linarith
  have hlogM : Real.log (C.card : ℝ) = log2 (C.card : ℝ) * Real.log 2 := by
    unfold log2; field_simp
  have hterm2 := (collision_term2' (m := m) hε hM0 hR1 hwL hm_le
    (by rw [hlogM]; exact mul_lt_mul_of_pos_right hrate hl2)).trans (exp_small hε hεn)
  linarith

/-- Rate arithmetic with a general additive constant `K`. -/
lemma rate_arith' {M ξ ε n R K : ℝ} (hM4 : 4 < M) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ ε / 4)
    (h2M : 2 / M ≤ ε / 8) (hε1 : ε ≤ 1) (hLg_le : log2 M ≤ 2 * n) (hLg_nn : 0 ≤ log2 M)
    (hhan : (1 - ξ) * ((M - 2) / M) * log2 (M - 2) ≤ R * n + K) :
    log2 M ≤ (R + 3 * ε / 4) * n + K + 1 := by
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
  have h1 : (ξ + 2 / M) * log2 M ≤ (3 * ε / 8) * (2 * n) := by
    apply mul_le_mul (by linarith) hLg_le hLg_nn (by linarith)
  have h2 : 0 ≤ ξ + 2 / M := by positivity
  have step3 : log2 M - 1 - (3 * ε / 4) * n ≤ (1 - ξ - 2 / M) * (log2 M - 1) := by
    nlinarith
  nlinarith

/-- `((M-2)/M) log₂(M-2) ≥ log₂ M - 1 - εn/4` under the usual size conditions. -/
lemma X_lb {M ε n : ℝ} (hM4 : 4 < M) (h2M : 2 / M ≤ ε / 8) (hLg_le : log2 M ≤ 2 * n)
    (hLg_nn : 0 ≤ log2 M) :
    log2 M - 1 - ε * n / 4 ≤ ((M - 2) / M) * log2 (M - 2) := by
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
  have hfr : (M - 2) / M = 1 - 2 / M := by field_simp
  have h2M0 : 0 ≤ 2 / M := by positivity
  have hfr_nn : 0 ≤ 1 - 2 / M := by
    have : 2 / M ≤ 1 / 2 := by rw [div_le_iff₀ hM0]; linarith
    linarith
  rw [hfr]
  have step1 : (1 - 2 / M) * (log2 M - 1) ≤ (1 - 2 / M) * log2 (M - 2) :=
    mul_le_mul_of_nonneg_left hlogM2_lb hfr_nn
  have step2 : (2 / M) * log2 M ≤ (ε / 8) * (2 * n) :=
    mul_le_mul h2M hLg_le hLg_nn (by linarith)
  nlinarith

/-! ### Theorem 3 -/

lemma wT3_log2_three : wT3 * log2 3 ≤ 2 * (309011 / 1000000) := by
  have h := log2_three_lt
  have hw : (0 : ℝ) ≤ wT3 := by unfold wT3; norm_num
  have : wT3 * log2 3 ≤ wT3 * (24727 / 15601) := mul_le_mul_of_nonneg_left h.le hw
  have : wT3 * (24727 / 15601) ≤ 2 * (309011 / 1000000) := by unfold wT3; norm_num
  linarith

lemma PsiSep4_nonneg (p : Fin 4 → ℝ) (hp0 : ∀ a, 0 ≤ p a) : 0 ≤ PsiSep4 p := by
  unfold PsiSep4
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs with h
  · unfold phiSep4
    have := hp0 a
    apply div_nonneg
    · apply mul_nonneg (mul_nonneg (mul_nonneg this (by linarith)) (by linarith)) (by linarith)
    · apply mul_nonneg (by linarith) (by linarith)
  · exact le_refl _

lemma PsiInd_nonneg (p : Fin 4 → ℝ) (hp0 : ∀ a, 0 ≤ p a) : 0 ≤ PsiInd p := by
  unfold PsiInd
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs with h
  · unfold phiInd
    have := hp0 a
    apply mul_nonneg (mul_nonneg this (by linarith)) (by linarith)
  · exact le_refl _

/-- Case B of Theorem 3: the shift-averaged coupling bound for a 4-hash code with
`|C| ≥ 3`, collision probability `≤ ξ` for every shift, and `Δ(C) > Δ₀`:
`(1 - ξ) ((M-2)/M) log₂(M-2) ≤ B n + 3/8`. -/
lemma caseB_bound {n m : ℕ} [NeZero n] (hmn : m ≤ n) {C : Finset (Fin n → Fin 4)}
    (hC : IsFourHashCode n C) (hcard : 3 ≤ C.card) {ξ : ℝ} (_hξ1 : ξ ≤ 1)
    (hξ : ∀ k : Fin n, ∑ x ∈ shiftCode k C, pXY hmn (shiftCode k C) x x ≤ ξ)
    (hm_lo : wT3 * n - 1 < (m : ℝ)) (hm_hi : (m : ℝ) ≤ wT3 * n)
    (hΔ : Delta0 < avgExcess C) :
    (1 - ξ) * ((C.card - 2 : ℝ) / C.card) * log2 (C.card - 2 : ℝ) ≤ BT3 * n + 3 / 8 := by
  classical
  have hne : C.Nonempty := Finset.card_pos.1 (by omega)
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set X := ((C.card - 2 : ℝ) / C.card) * log2 (C.card - 2 : ℝ) with hX
  have hX0 : 0 ≤ X := by
    have hc : (3 : ℝ) ≤ C.card := by exact_mod_cast hcard
    have h1 : 0 ≤ ((C.card - 2 : ℝ) / C.card) := div_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ log2 (C.card - 2 : ℝ) := by
      unfold log2
      exact div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos one_lt_two).le
    exact mul_nonneg h1 h2
  set p : Fin n → Fin 4 → ℝ := fun j => colFreq C j with hp
  -- the per-shift bound
  have hk : ∀ k : Fin n, (1 - ξ) * X ≤
      ∑ i : Fin n, (if i.1 < m then PsiSep4 (p (i + k)) else PsiInd (p (i + k))) := by
    intro k
    have hcardk : 3 ≤ (shiftCode k C).card := by rw [card_shiftCode]; exact hcard
    have h := hansel_coupling_psi hmn (isFourHashCode_shiftCode k hC) hcardk
    rw [card_shiftCode] at h
    have hcf : ∀ i : Fin n, colFreq (shiftCode k C) i = p (i + k) := by
      intro i; funext a; exact colFreq_shiftCode k C i a
    simp only [hcf] at h
    have : (1 - ξ) * X ≤ (1 - ∑ x ∈ shiftCode k C, pXY hmn (shiftCode k C) x x) * X :=
      mul_le_mul_of_nonneg_right (by linarith [hξ k]) hX0
    calc (1 - ξ) * X ≤ (1 - ∑ x ∈ shiftCode k C, pXY hmn (shiftCode k C) x x) * X := this
      _ = _ := by rw [hX, ← mul_assoc]
      _ ≤ _ := h
  have hsumk := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
  rw [sum_shift m hmn (fun j => PsiSep4 (p j)) (fun j => PsiInd (p j)), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumk
  -- bounds on the coordinate sums
  set S := ∑ j, PsiSep4 (p j) with hS
  set I := ∑ j, PsiInd (p j) with hI
  have hp0 : ∀ j a, 0 ≤ p j a := fun j a => colFreq_nonneg C j a
  have hp1 : ∀ j, ∑ a : Fin 4, p j a = 1 := fun j => sum_colFreq hne j
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => PsiSep4_nonneg (p j) (hp0 j)
  have hI0 : 0 ≤ I := Finset.sum_nonneg fun j _ => PsiInd_nonneg (p j) (hp0 j)
  have hI38 : I ≤ 3 / 8 * n := by
    calc I ≤ ∑ _j : Fin n, (3 / 8 : ℝ) := Finset.sum_le_sum fun j _ => lemma4_ind (p j) (hp0 j) (hp1 j)
      _ = 3 / 8 * n := by simp; ring
  have hPhi : ∑ j, PhiW wT3 (p j) ≤ n * BT3 - lamT3 * (∑ j, excess (p j) - n * Delta0) := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      lagrangian_bound (p j) (hp0 j) (hp1 j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith
  have hexc : n * Delta0 ≤ ∑ j, excess (p j) := by
    have : ∑ j, excess (p j) = n * avgExcess C := by unfold avgExcess; field_simp; rfl
    rw [this]; exact mul_le_mul_of_nonneg_left hΔ.le hnR.le
  have hlam : 0 ≤ lamT3 := by linarith [lamT3_bounds.1]
  have hPhi' : ∑ j, PhiW wT3 (p j) ≤ n * BT3 := by
    have : 0 ≤ lamT3 * (∑ j, excess (p j) - n * Delta0) := mul_nonneg hlam (by linarith)
    linarith
  have hPhiSum : ∑ j, PhiW wT3 (p j) = wT3 * S + (1 - wT3) * I := by
    unfold PhiW; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- `m S + (n - m) I ≤ n Σ Φ_w + (3/8) n`
  have hmix : (m : ℝ) * S + (n - m : ℝ) * I ≤ n * (wT3 * S + (1 - wT3) * I) + 3 / 8 * n := by
    have h1 : (m : ℝ) * S + (n - m : ℝ) * I =
        n * (wT3 * S + (1 - wT3) * I) + (wT3 * n - m) * (I - S) := by ring
    have h2 : (wT3 * n - m) * (I - S) ≤ (wT3 * n - m) * I := by
      have : 0 ≤ wT3 * n - m := by linarith
      nlinarith
    have h3 : (wT3 * n - m) * I ≤ 1 * (3 / 8 * n) := by
      apply mul_le_mul (by linarith) hI38 hI0 (by norm_num)
    linarith
  rw [← hPhiSum] at hmix
  have hfin : (n : ℝ) * ((1 - ξ) * X) ≤ n * (BT3 * n + 3 / 8) := by
    have := mul_le_mul_of_nonneg_left hPhi' hnR.le
    nlinarith
  calc (1 - ξ) * ((C.card - 2 : ℝ) / C.card) * log2 (C.card - 2 : ℝ) = (1 - ξ) * X := by
        rw [hX, mul_assoc]
    _ ≤ BT3 * n + 3 / 8 := le_of_mul_le_mul_left hfin hnR

set_option maxHeartbeats 1600000 in
/-- For every `ε ∈ (0, 1]`, `0.309011 + ε` is an eventual upper bound, assuming MRRW1. -/
lemma theorem3_eventual (hM : MRRW1Bound4) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ C : Finset (Fin n → Fin 4), C.Nonempty →
      IsFourHashCode n C → log2 (C.card : ℝ) / (n : ℝ) ≤ 309011 / 1000000 + ε := by
  classical
  obtain ⟨NA, hNA⟩ := hM (279467 / 500000) (by norm_num) (by norm_num) (191 / 100000000)
    (by norm_num)
  have hw0 : 0 < wT3 := by unfold wT3; norm_num
  have hw1 : wT3 < 1 := by unfold wT3; norm_num
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm_tend : Filter.Tendsto (fun n : ℕ => ⌊wT3 * (n : ℝ)⌋₊) Filter.atTop Filter.atTop :=
    tendsto_nat_floor_atTop.comp
      (Filter.Tendsto.const_mul_atTop hw0 tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ⌈3 / (2 * (ε / 8) ^ 2 * ε)⌉₊ + 1 ≤ ⌊wT3 * (n : ℝ)⌋₊ ∧
        32 / (ε ^ 2 * Real.log 2) + 14 / ε + 1 ≤ (n : ℝ) ∧ NA ≤ n :=
    (hm_tend.eventually_ge_atTop _).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and (Filter.eventually_ge_atTop NA))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N + 1, Nat.succ_pos _, fun n hn C hne hC => ?_⟩
  obtain ⟨hmK, hnT, hnA⟩ := hN n (by omega)
  by_contra hgt
  push Not at hgt
  have h32 : 0 ≤ 32 / (ε ^ 2 * Real.log 2) := by positivity
  have h14 : 0 ≤ 14 / ε := by positivity
  have hnR : (0 : ℝ) < n := by linarith
  have hn0 : 0 < n := by exact_mod_cast hnR
  have hM0 : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  have hLg_gt : (309011 / 1000000 + ε) * n < log2 (C.card : ℝ) := (lt_div_iff₀ hnR).1 hgt
  have hlogM : Real.log (C.card : ℝ) = log2 (C.card : ℝ) * Real.log 2 := by
    unfold log2; field_simp
  have hεn_lt : ε * n < log2 (C.card : ℝ) := by
    have : 0 ≤ (309011 / 1000000 : ℝ) * n := by positivity
    linarith
  have hMexp : Real.exp (ε * n * Real.log 2) < (C.card : ℝ) := by
    have h1 : ε * n * Real.log 2 < Real.log (C.card : ℝ) := by
      rw [hlogM]; exact mul_lt_mul_of_pos_right hεn_lt hl2
    calc Real.exp (ε * n * Real.log 2) < Real.exp (Real.log (C.card : ℝ)) := Real.exp_lt_exp.2 h1
      _ = (C.card : ℝ) := Real.exp_log hM0
  have hexp_lb := Real.add_one_le_exp (ε * n * Real.log 2)
  have hεnl : 32 / ε ≤ ε * n * Real.log 2 := by
    have h : 32 / (ε ^ 2 * Real.log 2) ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    rw [div_le_iff₀ hε]
    have : ε * (ε * n * Real.log 2) = n * (ε ^ 2 * Real.log 2) := by ring
    linarith
  have hM16 : 16 / ε < (C.card : ℝ) := by
    have : 16 / ε ≤ 32 / ε := by gcongr; norm_num
    linarith
  have hM4 : (4 : ℝ) < C.card := by
    have : 16 ≤ 16 / ε := by rw [le_div_iff₀ hε]; linarith
    linarith
  have hcard3 : 3 ≤ C.card := by
    have h3 : (3 : ℝ) ≤ (C.card : ℝ) := by linarith
    exact_mod_cast h3
  have hcard_le : (C.card : ℝ) ≤ (4 : ℝ) ^ n := by
    have h := Finset.card_le_univ C
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ] at h
    exact_mod_cast h
  have hLg_le : log2 (C.card : ℝ) ≤ 2 * n := by
    have h1 : log2 (C.card : ℝ) ≤ log2 ((4 : ℝ) ^ n) := by
      unfold log2; gcongr
    have h2 : log2 ((4 : ℝ) ^ n) = 2 * n := by
      unfold log2
      rw [Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      field_simp; push_cast; ring
    linarith
  have h2M : 2 / (C.card : ℝ) ≤ ε / 8 := by
    rw [div_le_iff₀ hM0]
    have := (div_lt_iff₀ hε).1 hM16
    linarith
  have hεn : 14 ≤ ε * n := by
    have : 14 / ε ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ hε] at this; linarith
  have hεn0 : 0 < ε * n := mul_pos hε hnR
  by_cases hΔ : avgExcess C ≤ Delta0
  · -- Case A: large minimum distance, contradiction with MRRW1
    have hX := X_lb hM4 h2M hLg_le (by linarith)
    have hXn : (309011 / 1000000 : ℝ) ≤
        ((C.card - 2 : ℝ) / C.card) * log2 (C.card - 2 : ℝ) / n := by
      rw [le_div_iff₀ hnR]; linarith
    have hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        (279467 / 500000 : ℝ) * n ≤ (hammingDist4 x y : ℝ) := by
      intro x hx y hy hxy
      have h5 := lemma5 hn0 hC hcard3 hx hy hxy
      have hD : Delta0 = 29544 / 1000000 := rfl
      rw [hD] at hΔ
      have : (279467 / 500000 : ℝ) ≤ (hammingDist4 x y : ℝ) / n := by linarith
      rwa [le_div_iff₀ hnR] at this
    have hMR := hNA n hnA C (by omega) hdist
    have hlt := RMRRW4_delta0_lt
    have : log2 (C.card : ℝ) / n < 309011 / 1000000 + ε := by linarith
    linarith
  · -- Case B
    push Not at hΔ
    have : NeZero n := ⟨by omega⟩
    have hm_le : ((⌊wT3 * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ wT3 * n := Nat.floor_le (by positivity)
    have hm_gt : wT3 * n - 1 < ((⌊wT3 * (n : ℝ)⌋₊ : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one (wT3 * (n : ℝ)); linarith
    have hmn : ⌊wT3 * (n : ℝ)⌋₊ ≤ n := by
      have : ((⌊wT3 * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ n := by
        have := mul_le_mul_of_nonneg_right hw1.le hnR.le
        linarith
      exact_mod_cast this
    have hm_pos : 0 < ⌊wT3 * (n : ℝ)⌋₊ := by omega
    have hKm : (3 / (2 * (ε / 8) ^ 2 * ε) : ℝ) ≤ ((⌊wT3 * (n : ℝ)⌋₊ : ℕ) : ℝ) := by
      have h1 := Nat.le_ceil (3 / (2 * (ε / 8) ^ 2 * ε))
      have h2 : ((⌈3 / (2 * (ε / 8) ^ 2 * ε)⌉₊ : ℕ) : ℝ) ≤ ((⌊wT3 * (n : ℝ)⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast (by omega : ⌈3 / (2 * (ε / 8) ^ 2 * ε)⌉₊ ≤ ⌊wT3 * (n : ℝ)⌋₊)
      linarith
    have hξk : ∀ k : Fin n, ∑ x ∈ shiftCode k C,
        pXY hmn (shiftCode k C) x x ≤ ε / 4 := by
      intro k
      have hnek : (shiftCode k C).Nonempty := by
        rw [← Finset.card_pos, card_shiftCode]; exact hne.card_pos
      refine collision_small hmn hm_pos hnek hε hε1 (R := 309011 / 1000000) (by norm_num)
        wT3_log2_three hm_le ?_ hKm hεnl
      rw [card_shiftCode]; exact hLg_gt
    have hB := caseB_bound hmn hC hcard3 (by linarith) hξk hm_gt hm_le hΔ
    have hfin := rate_arith' hM4 (by positivity) le_rfl h2M hε1 hLg_le (by linarith) hB
    have hBlt := BT3_lt
    have : BT3 * n ≤ 30901065 / 100000000 * n := mul_le_mul_of_nonneg_right hBlt.le hnR.le
    nlinarith

/-- **Theorem 3.** Assuming Aaltonen's `q = 4` MRRW1 bound (`MRRW1Bound4`, a published
theorem), the zero-error list-of-3 capacity of the 4/3 channel satisfies `R₄ ≤ 0.309011`. -/
theorem theorem3 (hM : MRRW1Bound4) : fourHashRate ≤ 309011 / 1000000 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨N, hN, h⟩ := theorem3_eventual hM hε' (min_le_right _ _)
  have hmem : (309011 / 1000000 : ℝ) + min ε 1 ∈
      InfoTheory.Known.Certificates.PerfectHashingFourCapacity.capSet := ⟨N, hN, h⟩
  have := csInf_le InfoTheory.Known.Certificates.PerfectHashingFourCapacity.capSet_bddBelow hmem
  have hmin : min ε 1 ≤ ε := min_le_left _ _
  exact this.trans (by linarith)

/-- **Theorem 3, numerical ingredients.** `R^{(4)}_{MRRW1}(δ₀) < 0.30900909` at
`δ₀ = 2(0.309011 - 0.029544) = 0.558934`, `λ ∈ [0.0677933, 0.0677934]`, and
`g₀(Δ₀) = B < 0.30901065 < 0.309011`. -/
theorem theorem3_numerics :
    RMRRW4 (279467 / 500000) < 30900909 / 100000000 ∧
      (677933 / 10000000 ≤ lamT3 ∧ lamT3 ≤ 677934 / 10000000) ∧
      BT3 < 30901065 / 100000000 ∧ (30901065 : ℝ) / 100000000 < 309011 / 1000000 :=
  ⟨RMRRW4_delta0_lt, lamT3_bounds, BT3_lt, by norm_num⟩

end InfoTheory.PaperProofs.PerfectHashingFourCapacity
