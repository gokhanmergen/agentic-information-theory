module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ConverseThresholdCounts

@[expose] public section

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- The operational tube width, including a quarter of the final
threshold for external actions, fits the paired small-ball estimate.
The leading probability term has the manuscript's bound 3/x². -/
theorem converse_tube_probability_arithmetic
    (A x₀ : ℝ) (k : ℕ) (hA : 1 ≤ A) (C₁ C₂ C₃ : ℝ)
    (hC₁ : 0 ≤ C₁) (hA₁ : C₁ ≤ A) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hx : 3 ≤ converseLogScale A x₀ k)
    (hNext : 0 ≤ converseLogScale A x₀ (k+1)) (b : ℝ)
    (hb₀ : 0 ≤ b) (hb : b ≤ Real.exp (converseLogScale A x₀ (k+1))/4) :
    let x := converseLogScale A x₀ k
    let m := Real.exp x
    let d := Real.exp (converseLogScale A x₀ (k+1))
    1 ≤ d+b ∧ d+b ≤ Real.sqrt (m/2) ∧ d+b ≤ m/4 ∧
      C₁*(d+b)/Real.sqrt (m/2)+C₂*(m/2)^(-(1/16):ℝ)+C₃/m ≤
        3/x^2+(C₂*Real.exp (Real.log 2/16)+C₃)*Real.exp (-x/16) := by
  dsimp only
  let x := converseLogScale A x₀ k
  let m := Real.exp x
  let d := Real.exp (converseLogScale A x₀ (k+1))
  have hx0 : 0 < x := by linarith
  have hm0 : 0 < m := Real.exp_pos _
  have hA0 : 0 < A := by linarith
  have hd : d = Real.sqrt m/(A*x^2) := converse_threshold_step A x₀ hA0 k hx0
  have hD : 1 ≤ d := Real.one_le_exp hNext
  have hHalfPos : 0 < Real.sqrt (m/2) := Real.sqrt_pos_of_pos (half_pos hm0)
  have hRoot : Real.sqrt m = Real.sqrt (m/2)*Real.sqrt 2 := by
    rw [← Real.sqrt_mul (half_pos hm0).le]
    congr 1
    ring
  have hSqrt2 : Real.sqrt (2:ℝ) ≤ 2 := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hSq : 4 ≤ x^2 := by nlinarith
  have hDen : 4 ≤ A*x^2 := (le_mul_of_one_le_left (sq_nonneg _) hA).trans' hSq
  have hW : (d+b)/Real.sqrt (m/2) ≤ (5/2)/(A*x^2) := by
    have h := (div_le_div_of_nonneg_right
      (show d+b ≤ 5/4*d by linarith [hb]) hHalfPos.le)
    have he : (5/4*d)/Real.sqrt (m/2) = (5/4*Real.sqrt 2)/(A*x^2) := by
      rw [hd,hRoot]
      field_simp [hA0.ne',hx0.ne',hHalfPos.ne']
    rw [he] at h
    exact h.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hW1 : (d+b)/Real.sqrt (m/2) ≤ 1 := hW.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hWidth : d+b ≤ Real.sqrt (m/2) := by simpa using (div_le_iff₀ hHalfPos).mp hW1
  have hM : 8 ≤ m := by
    have he : Real.exp (3:ℝ) ≤ Real.exp x := (Real.exp_le_exp.mpr hx)
    have h1 := Real.add_one_le_exp (1:ℝ)
    have hx' : Real.exp (3:ℝ) = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hx'] at he
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith : (2:ℝ) ≤ Real.exp 1) 3
    have h8 : (8:ℝ) ≤ Real.exp 1 ^ 3 := by norm_num at hh ⊢; exact hh
    exact h8.trans he
  have hQuart : Real.sqrt (m/2) ≤ m/4 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg (m/2)) (div_nonneg hm0.le (by norm_num))).mp
    rw [Real.sq_sqrt (half_pos hm0).le]
    nlinarith only [mul_nonneg hm0.le (sub_nonneg.mpr hM)]
  refine ⟨by linarith, hWidth,hWidth.trans hQuart,?_⟩
  have hTerm₁ : C₁*(d+b)/Real.sqrt (m/2) ≤ 3/x^2 := by
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left hW hC₁).trans ?_
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos hx0)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hA₁ (sq_nonneg x),mul_pos hA0 (sq_pos_of_pos hx0)]
  have hTerm₂ : (m/2)^(-(1/16):ℝ) = Real.exp (Real.log 2/16)*Real.exp (-x/16) := by
    rw [Real.rpow_def_of_pos (half_pos hm0),Real.log_div hm0.ne' two_ne_zero,
      show m = Real.exp x from rfl,Real.log_exp,← Real.exp_add]
    congr 1
    ring
  have hTerm₃ : 1/m ≤ Real.exp (-x/16) := by
    rw [show m = Real.exp x from rfl, one_div,← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have h3 : C₃/m ≤ C₃*Real.exp (-x/16) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hTerm₃) hC₃
  rw [hTerm₂]
  calc
    _ ≤ 3/x^2+C₂*(Real.exp (Real.log 2/16)*Real.exp (-x/16))+C₃*Real.exp (-x/16) := by
      exact add_le_add (add_le_add hTerm₁ le_rfl) h3
    _ = _ := by ring

/-- With x₀ = ln(cL) and B = 32 ln ln L the converse clock has at
least ln ln L / ln 2 minus a multiple of ln ln ln L stages. -/
theorem eventually_converse_threshold_count (A c : ℝ) (hA : 1 ≤ A) (hc : 0 < c) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ L : ℝ in atTop,
      let x₀ := Real.log (c*L)
      let B := 32*Real.log (Real.log L)
      ∃ K : ℕ, (∀ k ≤ K, B ≤ converseLogScale A x₀ k) ∧
        converseLogScale A x₀ (K+1) < B ∧
        Real.log (Real.log L)/Real.log 2 - C*Real.log (Real.log (Real.log L)) ≤ K ∧
        (K:ℝ) ≤ D*Real.log (Real.log L) := by
  let k := 36+4*Real.log 2+2*Real.log A
  have hk : 1 < k := by
    dsimp [k]
    linarith [Real.log_pos (by norm_num : (1:ℝ) < 2),Real.log_nonneg hA]
  have h₂ : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  let C := 2+Real.log k/Real.log 2+1/Real.log 2
  let D := 1+1/Real.log 2
  have hklog := Real.log_nonneg hk.le
  have hC : 0 < C := by dsimp only [C]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨C,D,hC,hD,?_⟩
  have hlog := Real.tendsto_log_atTop
  have hs := hlog.comp hlog
  have hsmall : Tendsto (fun L : ℝ => Real.log (Real.log L)/Real.log L) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
  filter_upwards [eventually_gt_atTop (1:ℝ),hlog.eventually (eventually_ge_atTop
      (2*|Real.log c|+1)),hs.eventually (eventually_ge_atTop (Real.exp 1)),
      hsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/64))] with L hL hOpen hScale hsmall'
  dsimp only
  let y := Real.log L
  let z := Real.log y
  let x₀ := Real.log (c*L)
  let B := 32*z
  have hy : 0 < y := Real.log_pos hL
  have hz1 : 1 ≤ z := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hScale
  have hzLog : 1 ≤ Real.log z := by
    rw [← Real.log_exp (1:ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hScale
  have hxDef : x₀ = Real.log c+y := Real.log_mul hc.ne' (zero_lt_one.trans hL).ne'
  have hx₁ : y/2 ≤ x₀ := by linarith [neg_abs_le (Real.log c)]
  have hx₂ : x₀ ≤ 2*y := by linarith [le_abs_self (Real.log c)]
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  have hBx : B ≤ x₀ := by
    have hh := (div_lt_iff₀ hy).mp hsmall'
    dsimp [B]
    linarith
  obtain ⟨K,hPrior,hNext,hK,hKup⟩ := converse_threshold_count A x₀ B hA hB1 hBx
  have hLo := Real.log_le_log (half_pos hy) hx₁
  rw [Real.log_div hy.ne' two_ne_zero] at hLo
  have hHi := Real.log_le_log (zero_lt_one.trans_le (hB1.trans hBx)) hx₂
  rw [Real.log_mul two_ne_zero hy.ne'] at hHi
  have hT : B+4*Real.log x₀+2*Real.log A ≤ k*z := by
    dsimp [B,k]
    have hh : 0 ≤ 4*Real.log 2+2*Real.log A :=
      add_nonneg (mul_nonneg (by norm_num) (Real.log_pos (by norm_num)).le)
        (mul_nonneg (by norm_num) (Real.log_nonneg hA))
    nlinarith only [hHi,mul_nonneg hh (sub_nonneg.mpr hz1)]
  have hPos : 0 < B+4*Real.log x₀+2*Real.log A := by
    have hχ := Real.log_nonneg (hB1.trans hBx)
    have ha := Real.log_nonneg hA
    linarith
  have hLogT := Real.log_le_log hPos hT
  rw [Real.log_mul (by linarith : k ≠ 0) (by linarith : z ≠ 0)] at hLogT
  refine ⟨K,hPrior,hNext,?_,?_⟩
  · change z/Real.log 2-C*Real.log z ≤ (K:ℝ)
    have hl := div_le_div_of_nonneg_right hLo h₂.le
    have ht := div_le_div_of_nonneg_right hLogT h₂.le
    rw [sub_div,div_self h₂.ne'] at hl
    rw [add_div] at ht
    have hCz := mul_le_mul_of_nonneg_left hzLog
      (show 0 ≤ 2+Real.log k/Real.log 2 by positivity)
    rw [mul_one] at hCz
    have he : C*Real.log z =
        (2+Real.log k/Real.log 2)*Real.log z+Real.log z/Real.log 2 := by dsimp only [C]; ring
    rw [he]
    linarith only [hK,hl,ht,hCz]
  · change (K:ℝ) ≤ D*z
    have hh := div_le_div_of_nonneg_right hHi h₂.le
    rw [add_div,div_self h₂.ne'] at hh
    calc
      (K:ℝ) ≤ Real.log x₀/Real.log 2 := hKup
      _ ≤ 1+z/Real.log 2 := hh
      _ ≤ z+z/Real.log 2 := add_le_add hz1 le_rfl
      _ = D*z := by dsimp only [D]; ring

/-- Passing to the good event preserves the leading cycle coefficient.
The probability loss of order (z^{-2}) contributes a bounded error
when the deterministic number of epochs is at most linear in (z). -/
theorem switching_converse_coefficient (z K r mu C D R q : ℝ)
    (hz : 1 ≤ z) (hlog : 1 ≤ Real.log z) (hr : 0 ≤ r) (hmu : 0 ≤ mu)
    (hD : 0 ≤ D) (hR : 0 ≤ R) (hq : q ≤ R/z^2)
    (hKmin : r ≤ K) (hLow : z/Real.log 2-C*Real.log z ≤ K) (hUp : K ≤ D*z) :
    (mu/Real.log 2)*z-(mu*C+mu*r+R*mu*D)*Real.log z ≤ (1-q)*(mu*(K-r)) := by
  have hz₀ : 0 < z := by linarith
  have hBase : 0 ≤ mu*(K-r) := mul_nonneg hmu (sub_nonneg.mpr hKmin)
  have hErr : q*(mu*(K-r)) ≤ R*mu*D := by
    calc
      q*(mu*(K-r)) ≤ (R/z^2)*(mu*(K-r)) := mul_le_mul_of_nonneg_right hq hBase
      _ ≤ (R/z^2)*(mu*(D*z)) := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hmu)
        positivity
      _ = R*mu*D/z := by field_simp [hz₀.ne']
      _ ≤ R*mu*D := div_le_self (by positivity) hz
  have hA := mul_le_mul_of_nonneg_left hLow hmu
  have hB := mul_le_mul_of_nonneg_left hlog (show 0 ≤ mu*r+R*mu*D by positivity)
  calc
    _ = mu*(z/Real.log 2-C*Real.log z)-(mu*r+R*mu*D)*Real.log z := by ring
    _ ≤ mu*K-(mu*r+R*mu*D) := by
      rw [mul_one] at hB
      linarith only [hA,hB]
    _ = mu*(K-r)-R*mu*D := by ring
    _ ≤ (1-q)*(mu*(K-r)) := by
      rw [sub_mul,one_mul]
      linarith only [hErr]


end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
