import InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.IndependentSums
import InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.RareFiber

namespace InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

private theorem fourth_to_third {A : Type*} [Fintype A] [Nonempty A] (U : A → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hU : avg (fun x => (U x)^4) ≤ M^2) :
    avg (fun x => |U x|^3) ≤ Real.sqrt M * M := by
  have h₂ : avg (fun x => (U x)^2) ≤ M := by
    have hc := avg_cauchy (fun x => (U x)^2) (fun _ => 1)
    simp only [mul_one, one_pow, avg_const, Real.sqrt_one, ← pow_mul,
      show (2 : ℕ) * 2 = 4 by decide] at hc
    exact hc.trans (by simpa only [Real.sqrt_sq hM] using Real.sqrt_le_sqrt hU)
  have hc := avg_cauchy (fun x => |U x|) (fun x => (U x)^2)
  have hp (x : A) : |U x| * (U x)^2 = |U x|^3 := by rw [← sq_abs (U x)]; ring
  simp only [hp, sq_abs, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide] at hc
  refine hc.trans (mul_le_mul (Real.sqrt_le_sqrt h₂) ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  simpa only [Real.sqrt_sq hM] using Real.sqrt_le_sqrt hU

private theorem abs_sub_cube_le (u v : ℝ) : |u - v|^3 ≤ 4 * (|u|^3 + |v|^3) := by
  calc
    _ ≤ (|u| + |v|)^3 := pow_le_pow_left₀ (abs_nonneg _) (abs_sub u v) _
    _ ≤ _ := by
      nlinarith only [mul_nonneg (sq_nonneg (|u| - |v|))
        (show 0 ≤ |u| + |v| by positivity)]

theorem comparator_cubic_moment {q n : ℕ} (hq : 2 ≤ q) {r : ℝ} (hr : 0 < r)
    (hret : r ≤ 1 / (4 * Real.sqrt q)) {F : (Fin n → Fin q) → ℝ}
    (hF : ∀ x, F x = 0 ∨ F x = 1) :
    avg (fun x => |noise r F x - comparator r (avg F) F x|^3) ≤ 125 * r^3 * highEnergy F := by
  letI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  let p := avg F
  let J := residual F
  let ε := highEnergy F
  let t := smoothing q
  have hq0 : 0 < q := by omega
  have ht : 0 < t := smoothing_pos hq0
  have hr2 : r ≤ t^2 := by simpa only [t, smoothing_sq hq0] using hret
  have ht1 : t ≤ 1 := by
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq0
    have hs : 1 ≤ Real.sqrt (q : ℝ) := by simpa using Real.sqrt_le_sqrt hq'
    have hh : 1 ≤ Real.sqrt (Real.sqrt (q : ℝ)) := by simpa using Real.sqrt_le_sqrt hs
    dsimp [t, smoothing]
    rw [div_le_one (by positivity)]
    linarith
  have hrt : r / t ≤ 1 := by
    apply (div_le_one ht).mpr
    exact hr2.trans (by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht1)])
  have hF' (x) : 0 ≤ F x ∧ F x ≤ 1 := by
    rcases hF x with h | h <;> rw [h] <;> norm_num
  have hp0 : 0 ≤ p := avg_nonneg fun x => (hF' x).1
  have hp1 : p ≤ 1 := by simpa only [avg_const] using avg_mono (fun x => (hF' x).2)
  have hF2 (x) : (F x)^2 = F x := by rcases hF x with h | h <;> simp [h]
  have hvar : avg (fun x => (F x - p)^2) = p * (1 - p) := by
    simp_rw [show ∀ x, (F x - p)^2 = (F x)^2 - (2*p) * F x + p^2 from fun _ => by ring,
      hF2, avg_add, avg_sub, avg_mul_left, avg_const]
    change p - 2*p*p + p^2 = _
    ring
  have hs := variance_split F
  change ε + totalVariance (firstPart F) = avg (fun x => (F x - p)^2) at hs
  rw [hvar] at hs
  have hV : 0 ≤ totalVariance (firstPart F) :=
    Finset.sum_nonneg fun _ _ => avg_nonneg fun _ => sq_nonneg _
  have hε0 : 0 ≤ ε := highEnergy_nonneg F
  have hε1 : ε ≤ 1 := by nlinarith only [hs, hV, sq_nonneg (p - 1/2)]
  have hV1 : totalVariance (firstPart F) ≤ 1 / 4 := by
    nlinarith only [hs, hε0, sq_nonneg (p - 1/2)]
  have hJ : avg (fun x => |J x|^3) ≤ 20 * ε := by
    have hh := residual_third_moment (firstPart F) (firstPart_centered F)
      (firstPart_abs_le_one F hF') hV1 (fun x => F x - p) (fun x => by
        rw [abs_le]
        constructor <;> linarith [(hF' x).1, (hF' x).2])
    have hh' (x : Fin n → Fin q) : (F x - p) - coordSum (firstPart F) x = J x :=
      (residual_formula F x).symm
    simp_rw [hh', show avg (fun x => (J x)^2) = ε from residual_second_moment F] at hh
    exact hh
  have hU := residual_noise_second_moment_le (div_nonneg hr.le ht.le) hrt F
  have hquad : avg (fun x => (noise (r/t) J x)^2) ≤ r^2 * ε := by
    refine hU.trans ?_
    apply mul_le_mul_of_nonneg_right _ hε0
    have hh : (r / t)^2 ≤ r := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos ht)]
      nlinarith only [mul_le_mul_of_nonneg_left hr2 hr.le]
    simpa only [← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using
      pow_le_pow_left₀ (sq_nonneg (r/t)) hh 2
  have hfourt : avg (fun x => (noise r J x)^4) ≤ (r^2 * ε)^2 := by
    have h := noise_fourth_moment_smoothing hq0 (noise (r/t) J)
    change avg (fun x => (noise t (noise (r/t) J) x)^4) ≤ _ at h
    simp_rw [noise_noise, mul_comm t, div_mul_cancel₀ _ ht.ne'] at h
    exact h.trans (pow_le_pow_left₀ (avg_nonneg fun _ => sq_nonneg _) hquad 2)
  have hU3 : avg (fun x => |noise r J x|^3) ≤ r^3 * ε := by
    have hh := fourth_to_third _ (show 0 ≤ r^2 * ε by positivity) hfourt
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le] at hh
    refine hh.trans ?_
    have he : Real.sqrt ε ≤ 1 := by simpa using Real.sqrt_le_sqrt hε1
    have hb := mul_le_mul_of_nonneg_left he (show 0 ≤ r^3 * ε by positivity)
    nlinarith only [hb]
  simp_rw [comparator_error_eq_residual]
  change avg (fun x => |noise r J x - r * J x|^3) ≤ _
  have hh := avg_mono (fun x => abs_sub_cube_le (noise r J x) (r * J x))
  simp_rw [abs_mul, abs_of_pos hr, mul_pow, avg_mul_left, avg_add, avg_mul_left] at hh
  nlinarith only [hh, hU3, mul_le_mul_of_nonneg_left hJ (show 0 ≤ r^3 by positivity),
    show 0 ≤ r^3 * ε by positivity]

end InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise
