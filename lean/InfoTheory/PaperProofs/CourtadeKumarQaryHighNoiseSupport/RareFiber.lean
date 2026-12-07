import InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Comparator
import InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Hypercontractivity
import InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Spectrum

namespace InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

noncomputable def smoothing (q : ℕ) : ℝ := 1 / (2 * Real.sqrt (Real.sqrt q))

theorem smoothing_sq {q : ℕ} (hq : 0 < q) :
    smoothing q ^ 2 = 1 / (4 * Real.sqrt q) := by
  rw [smoothing, div_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  norm_num

theorem smoothing_pos {q : ℕ} (hq : 0 < q) : 0 < smoothing q := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  unfold smoothing
  positivity

theorem noise_fourth_moment_smoothing {q n : ℕ} (hq : 0 < q)
    (F : (Fin n → Fin q) → ℝ) :
    avg (fun x => noise (smoothing q) F x ^ 4) ≤ (avg (fun x => F x^2))^2 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hs : 1 ≤ Real.sqrt (q : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hq'
  have ht : 1 ≤ Real.sqrt (Real.sqrt (q : ℝ)) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hs
  have hs0 : 0 < Real.sqrt (q : ℝ) := by linarith
  have ht0 : 0 < Real.sqrt (Real.sqrt (q : ℝ)) := by linarith
  apply noise_fourth_moment hq _ (smoothing_pos hq).le
  · rw [smoothing_sq hq, div_le_iff₀ (by positivity)]
    linarith
  · rw [pow_succ, smoothing_sq hq]
    have h : smoothing q ≤ 1 / 2 := by
      rw [smoothing, div_le_iff₀ (by positivity)]
      linarith
    have hid : (1 / (4 * Real.sqrt q)) * smoothing q * Real.sqrt q = smoothing q / 4 := by
      field_simp
    rw [hid]
    linarith
  · rw [show smoothing q ^ 4 = (smoothing q ^ 2)^2 by ring, smoothing_sq hq,
      div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (q : ℝ))]
    have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    field_simp
    norm_num

/-- Dual of the fourth-moment bound, specialized to a fiber indicator. -/
theorem smoothing_indicator_second_moment {q n : ℕ} (hq : 0 < q)
    {F : (Fin n → Fin q) → ℝ} (hF : ∀ x, F x = 0 ∨ F x = 1) :
    avg (fun x => noise (smoothing q) F x ^ 2) ≤ avg F * Real.sqrt (avg F) := by
  letI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let U := noise (smoothing q) F
  let V := noise (smoothing q) U
  let d := avg (fun x => U x ^ 2)
  let p := avg F
  have hnon (x) : 0 ≤ F x := (hF x).elim (fun h => h ▸ le_rfl) (fun h => h ▸ zero_le_one)
  have hp : 0 ≤ p := avg_nonneg hnon
  have hd : 0 ≤ d := avg_nonneg fun _ => sq_nonneg _
  have hU : avg (fun x => F x * V x) = d := by
    dsimp [V, d]
    rw [noise_self_adjoint]
    simp [U, pow_two]
  have hsq (x) : F x^2 = F x := by rcases hF x with h | h <;> simp [h]
  have hC₁ := avg_cauchy F (fun x => F x * V x)
  have hC₂ := avg_cauchy F (fun x => V x^2)
  simp_rw [← mul_assoc, hsq, ← pow_two, hsq] at hC₁
  have h₁ : d ≤ Real.sqrt p * Real.sqrt (avg (fun x => F x * V x^2)) := by
    simpa only [mul_pow, hsq, ← pow_two, hU] using hC₁
  have h₂ : avg (fun x => F x * V x^2) ≤ Real.sqrt p * Real.sqrt (avg (fun x => V x^4)) := by
    simpa only [hsq, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using hC₂
  have hJ : 0 ≤ avg (fun x => F x * V x^2) := avg_nonneg fun x =>
    mul_nonneg (hnon x) (sq_nonneg _)
  have h₁' := pow_le_pow_left₀ hd h₁ 2
  rw [mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hJ] at h₁'
  have h₃ : Real.sqrt (avg (fun x => V x^4)) ≤ d := by
    rw [← Real.sqrt_sq hd, Real.sqrt_le_sqrt_iff (sq_nonneg d)]
    exact noise_fourth_moment_smoothing hq U
  have hfinal : d^2 ≤ p * Real.sqrt p * d := by
    calc
      _ ≤ p * avg (fun x => F x * V x^2) := h₁'
      _ ≤ p * (Real.sqrt p * Real.sqrt (avg (fun x => V x^4))) :=
        mul_le_mul_of_nonneg_left h₂ hp
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  change d ≤ p * Real.sqrt p
  rcases hd.eq_or_lt with hz | hd
  · rw [← hz]; positivity
  · apply le_of_mul_le_mul_right _ hd
    simpa only [pow_two] using hfinal

theorem tangent_ge_small {r s p : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hs : 0 < s) (hs2 : s ≤ 1 / 2) (hrs : r / s ≤ 1 / 256)
    (hp : 0 ≤ p) (hps : p ≤ s) :
    r^2 / 5 ≤ tangent r s p := by
  have h₀ := tangent_zero_ge hr hr1 hs
  have hₛ := G_ge_quadratic hr hr1 hs (by linarith)
  have ha : 0 < 1 - r + r / s := by positivity
  have hb : 0 < 1 + r / s := by positivity
  have hs₀ : r^2 / 5 ≤ tangent r s 0 := by
    apply le_trans _ h₀
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [mul_nonneg (show 0 ≤ 5 - 2 * (1 - r + r / s) by linarith) (sq_nonneg r)]
  have hs₁ : r^2 / 5 ≤ tangent r s s := by
    simp only [tangent, sub_self, zero_mul, add_zero]
    apply le_trans _ hₛ
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [mul_nonneg
      (show 0 ≤ 5 * (1 - s) - 2 * (1 + r / s) by linarith) (sq_nonneg r)]
  have hp₀ : 0 ≤ p / s := by positivity
  have hp₁ : p / s ≤ 1 := (div_le_one hs).mpr hps
  have hlin : tangent r s p = (1 - p / s) * tangent r s 0 + (p / s) * tangent r s s := by
    unfold tangent
    field_simp
    ring
  rw [hlin]
  have hh := add_le_add (mul_le_mul_of_nonneg_left hs₀ (sub_nonneg.mpr hp₁))
    (mul_le_mul_of_nonneg_left hs₁ hp₀)
  linarith only [hh]

/-- Information paid by a rare fiber falls below the tangent by an explicit gap. -/
theorem small_fiber_gap {q n : ℕ} (hq : 2 ≤ q) {r : ℝ} (hr : 0 < r)
    (hrq : r ≤ (1 / 131072 : ℝ) / q) {F : (Fin n → Fin q) → ℝ}
    (hF : ∀ x, F x = 0 ∨ F x = 1) (hp : avg F < (1 / 512 : ℝ) / q) :
    r^2 / 80 ≤ tangent r (1 / q) (avg F) -
      avg (fun x => phi (avg F) (noise r F x)) := by
  letI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  let p := avg F
  let s : ℝ := 1 / q
  let t := smoothing q
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have ht : 0 < t := smoothing_pos (by omega)
  have hnon (x) : 0 ≤ F x := (hF x).elim (fun h => h ▸ le_rfl) (fun h => h ▸ zero_le_one)
  have hp0 : 0 ≤ p := avg_nonneg hnon
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs2 : s ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq'
  have hsmall : p ≤ s := hp.le.trans (div_le_div_of_nonneg_right (by norm_num) hq0.le)
  have hrs : r / s ≤ 1 / 256 := by
    apply (div_le_iff₀ hs0).mpr
    dsimp [s]
    rw [show (1 / 256 : ℝ) * (1 / q) = (1 / 256) / q by ring]
    exact hrq.trans (div_le_div_of_nonneg_right (by norm_num) hq0.le)
  have hr1 : r < 1 := by
    have h := (div_le_iff₀ hs0).mp hrs
    nlinarith only [h, hs2]
  have ht2 : r ≤ t^2 := by
    have hsq : Real.sqrt (q : ℝ) ≤ q := by
      apply Real.sqrt_le_left hq0.le |>.mpr
      nlinarith
    rw [smoothing_sq (by omega : 0 < q)]
    refine hrq.trans ?_
    rw [div_le_div_iff₀ hq0 (by positivity)]
    linarith
  have hrt : r / t ≤ 1 := by
    have ht1 : t ≤ 1 := by
      have hs' : 1 ≤ Real.sqrt (q : ℝ) := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ q by linarith)
      have hh : 1 ≤ Real.sqrt (Real.sqrt (q : ℝ)) := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hs'
      dsimp [t, smoothing]
      rw [div_le_one (by positivity)]
      linarith
    exact (div_le_one ht).mpr (ht2.trans (by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]))
  have hl := tangent_ge_small hr.le hr1 hs0 hs2 hrs hp0 hsmall
  rcases hp0.eq_or_lt with hz | hp0
  · have hzero (x) : F x = 0 := eq_zero_of_avg_eq_zero hnon hz.symm x
    have hnzero (x) : noise r F x = 0 := by simp [noise, hzero]
    simp only [hnzero, phi, zero_mul, sub_self, avg_const]
    nlinarith only [hl, hz, sq_nonneg r]
  have hscore : avg (fun x => phi p (noise r F x)) ≤
      avg (fun x => (noise r F x - p)^2) / p := by
    simp_rw [div_eq_inv_mul, ← avg_mul_left]
    exact avg_mono fun x => by
      simpa only [div_eq_inv_mul] using phi_le_chiSquare hp0 (noise_nonneg hr.le hr1.le hnon x)
  let U := noise t F
  have hU : avg U = p := avg_noise t F
  have hvar : avg (fun x => (U x - p)^2) ≤ avg (fun x => U x^2) := by
    simp_rw [show ∀ x, (U x - p)^2 = U x^2 - (2*p) * U x + p^2 from fun _ => by ring,
      avg_add, avg_sub, avg_mul_left, hU, avg_const]
    nlinarith only [sq_nonneg p]
  have hmoment := noise_centered_second_moment (div_nonneg hr.le ht.le) hrt U
  simp_rw [U, noise_noise, div_mul_cancel₀ _ ht.ne'] at hmoment
  rw [hU] at hmoment
  have hpow := smoothing_indicator_second_moment (by omega : 0 < q) hF
  have hbound : avg (fun x => phi p (noise r F x)) ≤ r^2 * (Real.sqrt p / t^2) := by
    have hm : avg (fun x => (noise r F x - p)^2) ≤ (r / t)^2 * (p * Real.sqrt p) :=
      hmoment.trans ((mul_le_mul_of_nonneg_left hvar (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)))
    calc
      _ ≤ _ := hscore
      _ ≤ ((r / t)^2 * (p * Real.sqrt p)) / p := div_le_div_of_nonneg_right hm hp0.le
      _ = _ := by have : p ≠ 0 := hp0.ne'; have : t ≠ 0 := ht.ne'; field_simp
  have hcoeff : Real.sqrt p / t^2 ≤ 3 / 16 := by
    have hsq : 0 ≤ Real.sqrt p * Real.sqrt (q : ℝ) := by positivity
    have hpq := (lt_div_iff₀ hq0).mp hp
    have hprod : (Real.sqrt p * Real.sqrt (q : ℝ))^2 < 1 / 512 := by
      rw [mul_pow, Real.sq_sqrt hp0.le, Real.sq_sqrt hq0.le]
      exact hpq
    have hroot : Real.sqrt p * Real.sqrt (q : ℝ) ≤ 3 / 64 := by
      by_contra! h
      nlinarith only [hprod, mul_pos (sub_pos.mpr h)
        (show 0 < Real.sqrt p * Real.sqrt (q : ℝ) + 3 / 64 by positivity)]
    rw [smoothing_sq (by omega : 0 < q)]
    field_simp
    nlinarith only [hroot]
  have hh := mul_le_mul_of_nonneg_left hcoeff (sq_nonneg r)
  nlinarith only [hl, hbound, hh]

end InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise
