import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.BinaryTables

/-! Supporting tangents for the homogeneous binary conditional-information bound. -/

open InfoTheory InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity
open scoped BigOperators

namespace InfoTheory.PaperProofs.BinaryMiExactModuli

/-- Homogeneous two-point entropy in nats. -/
noncomputable def entropyPairNat (u v : ℝ) : ℝ :=
  entropyNat u + entropyNat v - entropyNat (u + v)

theorem entropyPairNat_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    entropyPairNat u v = Real.log 2 * G2 u v := by
  unfold entropyPairNat G2
  rw [entropyNat_eq hu, entropyNat_eq hv, entropyNat_eq (add_nonneg hu hv)]
  ring

theorem tableInfoNat_diag (u v : ℝ) : tableInfoNat u 0 0 v = entropyPairNat u v := by
  simp [tableInfoNat, entropyPairNat, entropyNat]
  ring

private lemma weighted_log_le {u a : ℝ} (hu : 0 ≤ u) (ha : 0 < a) :
    u * Real.log (a / u) ≤ a - u := by
  rcases eq_or_lt_of_le hu with rfl | hu
  · simp [ha.le]
  · have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos ha hu)) hu.le
    have hcancel : u * (a / u - 1) = a - u := by field_simp
    rwa [hcancel] at h

/-- The tangent to the homogeneous binary entropy at a positive two-point vector. -/
theorem entropyPairNat_tangent {u v a b : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) (hb : 0 < b) :
    entropyPairNat u v ≤ u * Real.log ((a + b) / a) + v * Real.log ((a + b) / b) := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with hz | hmass
  · have hu' : u = 0 := by linarith
    have hv' : v = 0 := by linarith
    simp [hu', hv', entropyPairNat, entropyNat]
  have h₁ := weighted_log_le hu (a := (u + v) * (a / (a + b))) (by positivity)
  have h₂ := weighted_log_le hv (a := (u + v) * (b / (a + b))) (by positivity)
  have hsum : (u + v) * (a / (a + b)) + (u + v) * (b / (a + b)) = u + v := by
    field_simp [show a + b ≠ 0 by positivity]
  have hlog₁ : u * Real.log ((u + v) * (a / (a + b)) / u) =
      u * (Real.log (u + v) + Real.log a - Real.log (a + b) - Real.log u) := by
    rcases eq_or_lt_of_le hu with rfl | hu
    · simp
    · rw [Real.log_div (by positivity : (u + v) * (a / (a + b)) ≠ 0) hu.ne',
        Real.log_mul hmass.ne' (by positivity : a / (a + b) ≠ 0),
        Real.log_div ha.ne' (by positivity : a + b ≠ 0)]
      ring
  have hlog₂ : v * Real.log ((u + v) * (b / (a + b)) / v) =
      v * (Real.log (u + v) + Real.log b - Real.log (a + b) - Real.log v) := by
    rcases eq_or_lt_of_le hv with rfl | hv
    · simp
    · rw [Real.log_div (by positivity : (u + v) * (b / (a + b)) ≠ 0) hv.ne',
        Real.log_mul hmass.ne' (by positivity : b / (a + b) ≠ 0),
        Real.log_div hb.ne' (by positivity : a + b ≠ 0)]
      ring
  rw [hlog₁] at h₁
  rw [hlog₂] at h₂
  unfold entropyPairNat entropyNat
  rw [Real.log_div (by positivity : a + b ≠ 0) ha.ne',
    Real.log_div (by positivity : a + b ≠ 0) hb.ne']
  linarith only [h₁, h₂, hsum]

theorem entropyPairNat_tangent_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    entropyPairNat a b = a * Real.log ((a + b) / a) + b * Real.log ((a + b) / b) := by
  unfold entropyPairNat entropyNat
  rw [Real.log_div (by positivity : a + b ≠ 0) ha.ne',
    Real.log_div (by positivity : a + b ≠ 0) hb.ne']
  ring

private lemma min_tangent {g L slope x cap : ℝ} (hg : g ≤ L) (hslope : L ≤ g + slope) :
    g * x - L * x + slope * min x cap ≤ (g - L + slope) * cap := by
  rcases le_total x cap with h | h
  · rw [min_eq_left h]
    nlinarith only [mul_nonneg (show 0 ≤ g - L + slope by linarith) (sub_nonneg.mpr h)]
  · rw [min_eq_right h]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr h)]

/-- For fixed diagonal common-part caps (1,z), optimize the entropy tangent
of the first law. The value uses z below r and the actual diagonal above r. -/
theorem diagonal_tangent_upper {u v r z : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 < r) (hr1 : r ≤ 1) (_hz : 0 ≤ z) (hz1 : z ≤ 1) :
    let c := Real.log (1 + r)
    let L := Real.log ((1 + r) / r)
    let K := L - Real.log 2
    let slope := 2 * L - Real.log 2 - c
    entropyPairNat u v - L * (u + v) + slope * (min u 1 + min v z) ≤
      if z ≤ r then K + slope * z else entropyPairNat 1 z + (slope - L) * (1 + z) := by
  dsimp only
  let c := Real.log (1 + r)
  let L := Real.log ((1 + r) / r)
  let K := L - Real.log 2
  let l := 2 * L - Real.log 2 - c
  change entropyPairNat u v - L * (u + v) + l * (min u 1 + min v z) ≤
    if z ≤ r then K + l * z else entropyPairNat 1 z + (l - L) * (1 + z)
  have hcL : c ≤ L := Real.log_le_log (by positivity) (by
    rw [le_div_iff₀ hr]
    nlinarith only [mul_nonneg (show 0 ≤ 1 + r by positivity) (sub_nonneg.mpr hr1)])
  have hK : 0 ≤ K := sub_nonneg.mpr (Real.log_le_log (by norm_num) (by
    rw [le_div_iff₀ hr]
    linarith))
  have hl : 0 ≤ l := by dsimp [l, K] at *; linarith
  by_cases hzr : z ≤ r
  · rw [ite_eq_left hzr]
    have hlog : entropyPairNat u v ≤ c * u + L * v := by
      simpa [c, L, mul_comm] using entropyPairNat_tangent hu hv one_pos hr
    have h₁ := min_tangent (x := u) (cap := 1) hcL (show L ≤ c + l by dsimp [K, l] at *; linarith)
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right v z) hl
    dsimp [K, l] at *
    linarith only [hlog, h₁, h₂]
  · rw [ite_eq_right hzr]
    have hrz : r < z := lt_of_not_ge hzr
    have hz' : 0 < z := hr.trans hrz
    let A := Real.log (1 + z)
    let B := Real.log ((1 + z) / z)
    have hcA : c ≤ A := Real.log_le_log (by positivity) (by linarith)
    have hBc : c ≤ B := Real.log_le_log (by positivity) (by rw [le_div_iff₀ hz']; nlinarith)
    have hAL : A ≤ L := Real.log_le_log (by positivity) (by rw [le_div_iff₀ hr]; nlinarith)
    have hBL : B ≤ L := Real.log_le_log (by positivity) (by
      rw [div_le_div_iff₀ hz' hr]
      nlinarith)
    have hLA : L ≤ A + l := by dsimp [K, l] at *; linarith
    have hLB : L ≤ B + l := by dsimp [K, l] at *; linarith
    have h₁ := min_tangent (x := u) (cap := 1) hAL hLA
    have h₂ := min_tangent (x := v) (cap := z) hBL hLB
    have hlog : entropyPairNat u v ≤ A * u + B * v := by
      simpa [A, B, mul_comm] using entropyPairNat_tangent hu hv one_pos hz'
    have heq : entropyPairNat 1 z = A + B * z := by
      simpa [A, B, mul_comm] using entropyPairNat_tangent_eq one_pos hz'
    rw [heq]
    linarith only [hlog, h₁, h₂]

/-- With symmetric off-diagonal entries, the loss compared to the diagonal
entropy is bounded by the entropy of the total diagonal and off-diagonal masses. -/
theorem symmetric_diagonal_gap_bound {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    entropyPairNat x y - tableInfoNat x t t y ≤
      entropyPairNat (x + y) (2 * t) - 2 * t * Real.log 2 := by
  have hG : entropyPairNat x t + entropyPairNat y t ≤ entropyPairNat (x + y) (2 * t) := by
    have hn : ∀ i : Fin 2, 0 ≤ (![x, y] : Fin 2 → ℝ) i := by
      intro i
      fin_cases i <;> simp [hx, hy]
    have h := G2_sum_le (β := Fin 2) ![x, y] (fun _ => t) hn (fun _ => ht)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [← two_mul t] at h
    rw [entropyPairNat_eq hx ht, entropyPairNat_eq hy ht,
      entropyPairNat_eq (add_nonneg hx hy) (by positivity), ← mul_add]
    exact mul_le_mul_of_nonneg_left h (Real.log_nonneg (by norm_num))
  have hdouble : entropyNat (2 * t) = 2 * entropyNat t - 2 * t * Real.log 2 := by
    rcases eq_or_lt_of_le ht with rfl | ht
    · simp [entropyNat]
    · unfold entropyNat
      rw [Real.log_mul (by norm_num) ht.ne']
      ring
  have hid : entropyPairNat x y - tableInfoNat x t t y =
      2 * (entropyPairNat x t + entropyPairNat y t) -
        entropyPairNat (x + y) (2 * t) - 2 * t * Real.log 2 := by
    unfold entropyPairNat tableInfoNat
    rw [hdouble, show x + t + t + y = x + y + 2 * t by ring, add_comm t y]
    ring
  linarith only [hG, hid]

theorem tableInfoNat_smul {c x a b y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hy : 0 ≤ y) :
    tableInfoNat (c * x) (c * a) (c * b) (c * y) = c * tableInfoNat x a b y := by
  have hp (i) : 0 ≤ tab2 x a b y i := by unfold tab2; split_ifs <;> assumption
  rw [tableInfoNat_eq (mul_nonneg hc hx) (mul_nonneg hc ha) (mul_nonneg hc hb) (mul_nonneg hc hy),
    tab2_smul, block_smul hc _ hp, tableInfoNat_eq hx ha hb hy]
  ring

theorem entropyPairNat_smul {c u v : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    entropyPairNat (c * u) (c * v) = c * entropyPairNat u v := by
  rw [← tableInfoNat_diag, ← tableInfoNat_diag]
  simpa only [mul_zero] using tableInfoNat_smul hc hu (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) hv

/-- The supporting bound on the symmetric cost for the upper range of the
diagonal ratio. This also gives the endpoint for the rational envelope. -/
theorem symmetric_cost_ge_diagonal {r z t : ℝ} (hr : 0 < r) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    let c := Real.log (1 + r)
    let L := Real.log ((1 + r) / r)
    let K := L - Real.log 2
    entropyPairNat 1 z + (K - c) * (1 + z) ≤ tableInfoNat 1 t t z + K * (1 + t + t + z) := by
  dsimp only
  have hgap := symmetric_diagonal_gap_bound zero_le_one hz ht
  have htan := entropyPairNat_tangent (u := 1 + z) (v := 2 * t)
    (by positivity) (by positivity) one_pos hr
  rw [div_one] at htan
  linarith only [hgap, htan]

end InfoTheory.PaperProofs.BinaryMiExactModuli
