import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.SecondOrderTransfer

/-! Uniform finite threshold bounds for the relay codebook ensemble. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.PrimitiveRelayChannelBsc

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

/-- A concrete small-parameter bound on the mass lost by shifting a binomial
threshold to the left. The shift need not stay fixed as the block grows. -/
theorem bscHitMass_ge_half_threshold_weight
    {p t δ : ℝ} (hp : 0 < p) (hp' : p < 1/2) (ht' : t < p)
    (hδ : δ = log2 ((1-p)/p)*(p-t))
    {n w₀ K : ℕ} (hn : 0 < n) (hK : K ≤ w₀)
    (hw₀ : (w₀:ℝ) ≤ n*t) (hw₁ : (n:ℝ)*t < w₀+1)
    (hgrade : ((K:ℝ)+1)/(n:ℝ) ≤ δ/log2 ((1-p)/p))
    (hshift : (K:ℝ)*(2*δ/(log2 ((1-p)/p)*p*(1-p))) ≤ 1/2) :
    bernoulliWeight p n w₀ / 2 ≤ bscHitMass p n (w₀-K) := by
  have hp₁ : p < 1 := by linarith
  have hb : 0 ≤ bernoulliWeight p n w₀ := by unfold bernoulliWeight; positivity
  by_cases hk : K = 0
  · rw [hk,Nat.sub_zero]
    exact (by linarith only [hb] : bernoulliWeight p n w₀/2 ≤ bernoulliWeight p n w₀).trans
      (bernoulliWeight_le_bscHitMass hp.le hp₁.le le_rfl)
  let c := log2 ((1-p)/p)
  let m := w₀-K
  let E := 2*δ/(c*p*(1-p))
  have hc : 0 < c := positive_log_odds hp hp'
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hq := sub_pos.mpr hp₁
  have hδ₀ : 0 < δ := by rw [hδ]; exact mul_pos hc (sub_pos.mpr ht')
  have hE : 0 < E := div_pos (by positivity) (by positivity)
  have hδt : δ/c = p-t := by rw [hδ,mul_comm, mul_div_cancel_right₀ _ hc.ne']
  have hEp : E*(p*(1-p)) = 2*(p-t) := by
    calc
      _ = (2*δ)/c := by unfold E; field_simp [hc.ne',hp.ne',hq.ne']
      _ = _ := by rw [mul_div_assoc,hδt]
  have hθ : (m:ℝ) < (n:ℝ)*p := by
    exact ((Nat.cast_le.mpr (Nat.sub_le w₀ K)).trans hw₀).trans_lt
      (mul_lt_mul_of_pos_left ht' hn')
  have hm : (m:ℝ) = (w₀:ℝ)-K := Nat.cast_sub hK
  have he : (n:ℝ)*p-m ≤ 2*(p-t)*n := by
    have h := (div_le_iff₀ hn').mp (hgrade.trans_eq hδt)
    nlinarith only [h,hm,hw₁]
  have hβ : 0 ≤ 1-E := by
    have hK₁ : (1:ℝ) ≤ K := Nat.cast_le.mpr (Nat.one_le_iff_ne_zero.mpr hk)
    have hh := mul_le_mul_of_nonneg_right hK₁ hE.le
    linarith only [hh,hshift]
  have hcoef : (1-E)*((n:ℝ)-m)*p ≤ ((m:ℝ)+1)*(1-p) := by
    have hD : (n:ℝ)*p*(1-p) ≤ ((n:ℝ)-m)*p := by
      nlinarith only [mul_le_mul_of_nonneg_right hθ.le hp.le]
    have hMult := mul_le_mul_of_nonneg_left hD hE.le
    have heq : E*((n:ℝ)*p*(1-p)) = 2*(p-t)*n := by
      rw [← hEp]
      ring
    rw [heq] at hMult
    nlinarith only [hMult,he,hq.le]
  have hwn : w₀ ≤ n := by
    exact_mod_cast hw₀.trans (mul_le_of_le_one_right hn'.le (ht'.trans hp₁).le)
  have hmass := bernoulliWeight_shift_lower_finite hp hp₁ hβ hK hwn hcoef
  have hbern := one_add_mul_sub_le_pow (a := 1-E) (by linarith only [hβ]) K
  have hpow : (1/2:ℝ) ≤ (1-E)^K := by linarith only [hbern,hshift]
  have hhit := bernoulliWeight_le_bscHitMass hp.le hp₁.le (n := n) (show w₀-K ≤ w₀-K by rfl)
  exact (by
    have h := mul_le_mul_of_nonneg_right hpow hb
    linarith only [h] : bernoulliWeight p n w₀/2 ≤ (1-E)^K*bernoulliWeight p n w₀).trans
      (hmass.trans hhit)

/-- The tail coefficient in the finite resolvability estimate, expressed
using the same odds and comparison-ratio constants throughout the family. -/
noncomputable def secondOrderResolvabilityCoefficient (p ρ : ℝ) : ℝ :=
  let c := log2 ((1-p)/p)
  (2+c)*c*p + c^3*p^2 + (2:ℝ)^(1+c)*ρ/((1-ρ)*Real.log 2)

/-- A finite, uniform resolvability estimate at the hit scale. -/
theorem bscCodebookMeanOutputKL_le_second_order
    {p t δ ρ : ℝ} (hp : 0 < p) (hp' : p < 1/2) (ht : 0 ≤ t) (ht' : t < p)
    (hδ : δ = log2 ((1-p)/p)*(p-t)) (hδ' : δ ≤ 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    {n M w₀ K : ℕ} [Nonempty (Fin M)] (hn : 0 < n)
    (hM : (2:ℝ)^((n:ℝ)*(1-binaryEntropy p+δ))/2 ≤ M)
    (hw₀ : (w₀:ℝ) ≤ n*t) (hw₁ : (n:ℝ)*t < w₀+1)
    (hratio : ((n:ℝ)-w₀)*p^2 ≤ ρ*((w₀:ℝ)+1)*(1-p)^2)
    (hhalf : bernoulliWeight p n w₀/2 ≤ bscHitMass p n (w₀-K))
    (hsize : 2*secondOrderResolvabilityCoefficient p ρ ≤ (n:ℝ)*δ^4) :
    bscCodebookMeanOutputKL hp hp' n M / ((n:ℝ)*bscHitMass p n (w₀-K)) ≤ δ^2 := by
  let c := log2 ((1-p)/p)
  let ρ₁ := t*(1-p)/((1-t)*p)
  let B := (2:ℝ)^(1+c)*ρ/((1-ρ)*Real.log 2)
  let E := secondOrderResolvabilityCoefficient p ρ
  let a := bscHitMass p n (w₀-K)
  have hp₁ : p < 1 := by linarith
  have hc : 0 < c := positive_log_odds hp hp'
  have hq := sub_pos.mpr hp₁
  have hqt := sub_pos.mpr (ht'.trans hp₁)
  have hδ₀ : 0 < δ := by rw [hδ]; exact mul_pos hc (sub_pos.mpr ht')
  have hx : 0 < (1-t)*p := mul_pos hqt hp
  have hρ₁ : 0 ≤ ρ₁ := div_nonneg (mul_nonneg ht hq.le) hx.le
  have hgap : 1-ρ₁ = (p-t)/((1-t)*p) := by
    unfold ρ₁
    field_simp [hx.ne']
    ring
  have hgap₀ : 0 < 1-ρ₁ := by rw [hgap]; positivity
  have hd : 0 < δ/(c*p) := div_pos hδ₀ (mul_pos hc hp)
  have hle : δ/(c*p) ≤ 1-ρ₁ := by
    have he : δ/(c*p) = (p-t)/p := by
      rw [hδ]
      change c*(p-t)/(c*p) = _
      field_simp [hc.ne',hp.ne']
    rw [he,hgap]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr ht'.le) hx
      (by nlinarith only [mul_nonneg ht hp.le])
  have hterm₁ : (2+c)/(1-ρ₁) ≤ ((2+c)*c*p)/δ^2 := by
    calc
      _ ≤ (2+c)/(δ/(c*p)) :=
        div_le_div_of_nonneg_left (by positivity) hd hle
      _ ≤ _ := by
        rw [div_div_eq_mul_div]
        have hq' : δ^2 ≤ δ := by nlinarith only [mul_nonneg hδ₀.le (sub_nonneg.mpr hδ')]
        simpa [mul_assoc] using div_le_div_of_nonneg_left
          (show 0 ≤ (2+c)*c*p by positivity) (sq_pos_of_pos hδ₀) hq'
  have hterm₂ : c*ρ₁/(1-ρ₁)^2 ≤ c^3*p^2/δ^2 := by
    have he : c/(δ/(c*p))^2 = c^3*p^2/δ^2 := by
      field_simp [hc.ne',hp.ne',hδ₀.ne']
    rw [← he]
    have hq' : (δ/(c*p))^2 ≤ (1-ρ₁)^2 := pow_le_pow_left₀ hd.le hle 2
    calc
      _ ≤ c/(1-ρ₁)^2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        linarith only [mul_nonneg hc.le hgap₀.le]
      _ ≤ _ := div_le_div_of_nonneg_left hc.le (sq_pos_of_pos hd) hq'
  have hterm₃ : B ≤ B/δ^2 := by
    have hB : 0 ≤ B := div_nonneg (mul_nonneg (by positivity) hρ)
      (mul_nonneg (sub_nonneg.mpr hρ'.le) (Real.log_pos one_lt_two).le)
    have hq' : δ^2 ≤ 1 := by nlinarith only [mul_nonneg hδ₀.le (sub_nonneg.mpr hδ'),hδ']
    simpa using div_le_div_of_nonneg_left hB (sq_pos_of_pos hδ₀) hq'
  have hcoeff : (2+c)/(1-ρ₁) + c*ρ₁/(1-ρ₁)^2 + B ≤ E/δ^2 := by
    calc
      _ ≤ (2+c)*c*p/δ^2 + c^3*p^2/δ^2 + B/δ^2 :=
        add_le_add (add_le_add hterm₁ hterm₂) hterm₃
      _ = _ := by change _ = ((2+c)*c*p + c^3*p^2 + B)/δ^2; ring
  have hmass : 0 ≤ bernoulliWeight p n w₀ := by unfold bernoulliWeight; positivity
  have hKL : bscCodebookMeanOutputKL hp hp' n M ≤ bernoulliWeight p n w₀*(E/δ^2) := by
    have hraw := bsc_codebook_resolvability_le_binomial_weight hp hp' ht ht'
      (M := M) (by rwa [← hδ]) hw₀ hw₁ hρ hρ' hratio
    exact hraw.trans (mul_le_mul_of_nonneg_left hcoeff hmass)
  have hnorm : 0 < (n:ℝ)*a := mul_pos (Nat.cast_pos.mpr hn) (bscHitMass_pos hp hp₁ n _)
  have hE : 0 ≤ E := by
    unfold E secondOrderResolvabilityCoefficient
    dsimp only
    have : 0 < log2 ((1-p)/p) := hc
    positivity
  have hs : 2*(E/δ^2) ≤ (n:ℝ)*δ^2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hδ₀)).mpr
    convert hsize using 1
    ring
  apply (div_le_iff₀ hnorm).mpr
  calc
    _ ≤ bernoulliWeight p n w₀*(E/δ^2) := hKL
    _ ≤ a*(2*(E/δ^2)) := by
      have h := mul_le_mul_of_nonneg_right (show bernoulliWeight p n w₀ ≤ 2*a by
        change bernoulliWeight p n w₀/2 ≤ a at hhalf
        linarith only [hhalf]) (div_nonneg hE (sq_nonneg δ))
      convert h using 1
      ring
    _ ≤ a*((n:ℝ)*δ^2) := mul_le_mul_of_nonneg_left hs (bscHitMass_pos hp hp₁ n _).le
    _ = _ := by ring

/-- The two flag entropy penalties at the hit scale. -/
theorem bscHitMass_second_order_flags {p δ D : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hD : D*δ^2 ≤ 1)
    {n w K : ℕ} (hw : 0 < w) (hw' : w < n)
    (hdiv : binaryRelativeEntropy ((w:ℝ)/n) p ≤ D*δ^2)
    (hlogsize : ((Real.log 2)⁻¹ + log2 ((n:ℝ)+1) + log2 ((1-p)/p)*(K:ℝ))/(n:ℝ) ≤ δ^2)
    (hη : (2:ℝ)^(-log2 ((1-p)/p)*(K:ℝ)) ≤ δ^2) :
    let a := bscHitMass p n w
    let η := (2:ℝ)^(-log2 ((1-p)/p)*(K:ℝ))
    binaryEntropy a/((n:ℝ)*a) ≤ (D+1)*δ^2 ∧
      binaryEntropy (η*a)/((n:ℝ)*a) ≤ 2*δ^2 := by
  dsimp only
  let c := log2 ((1-p)/p)
  let η := (2:ℝ)^(-c*(K:ℝ))
  let a := bscHitMass p n w
  let d := binaryRelativeEntropy ((w:ℝ)/n) p
  let t := (Real.log 2)⁻¹ + log2 ((n:ℝ)+1)
  have hp₁ : p < 1 := by linarith
  have hc : 0 < c := positive_log_odds hp hp'
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (hw.trans hw')
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hη₀ : 0 < η := Real.rpow_pos_of_pos (by norm_num) _
  have hδ₀ : δ^2 ≤ 1 := by nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hδ'),hδ']
  have hη₁ : η ≤ 1 := hη.trans hδ₀
  have hH := bscHitMass_scaled_binaryEntropy_le hp hp₁ hw hw' zero_lt_one le_rfl
  have hF := bscHitMass_scaled_binaryEntropy_le hp hp₁ hw hw' hη₀ hη₁
  have ht : t/(n:ℝ) ≤ δ^2 := (div_le_div_of_nonneg_right
    (show t ≤ t+c*K from le_add_of_nonneg_right (by positivity)) hn.le).trans hlogsize
  have hηlog : -log2 η = c*(K:ℝ) := by
    unfold η log2
    rw [Real.log_rpow (by norm_num),mul_div_cancel_right₀ _ hlog.ne']
    ring
  have hh : binaryEntropy a/((n:ℝ)*a) ≤ d+t/(n:ℝ) := by
    simpa only [a,d,t,log2,Real.log_one,zero_div,sub_zero,one_mul] using hH
  have hf : binaryEntropy (η*a)/((n:ℝ)*a) ≤ η*(d+(t+c*K)/(n:ℝ)) := by
    change binaryEntropy (η*a)/((n:ℝ)*a) ≤ η*(d+_/(n:ℝ)) at hF
    convert hF using 4
    unfold t
    rw [sub_eq_add_neg,hηlog]
    ring
  constructor
  · linarith only [hh,hdiv,ht]
  · refine hf.trans ?_
    have hsmall : d+(t+c*K)/(n:ℝ) ≤ 2 := by
      linarith only [hdiv,hD,hlogsize,hδ₀]
    exact (mul_le_mul_of_nonneg_left hsmall hη₀.le).trans
      (by nlinarith only [hη])

private theorem log2_two_pow (x : ℝ) : log2 ((2:ℝ)^x) = x := by
  unfold log2
  rw [Real.log_rpow (by norm_num), mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

/-- Transfer of the type-class hit probability to the exponential lower
bound on the usable pipe rate. -/
theorem secondOrder_pipe_floor {p δ D N L : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (hδ : 0 < δ) (hL : 0 < L) (hD : 0 ≤ D) {n w : ℕ} (hw : 0 < w) (hw' : w < n)
    (hdiv : binaryRelativeEntropy ((w:ℝ)/n) p ≤ D*δ^2)
    (hn : (n:ℝ)*δ^4 ≤ N)
    (hlogsize : log2 (L*((n:ℝ)+1)/δ) ≤ 1/δ^2) :
    (2:ℝ)^(-(N*D+1)/δ^2) ≤ bscHitMass p n w*δ/L := by
  let a := bscHitMass p n w
  let d := binaryRelativeEntropy ((w:ℝ)/n) p
  have hp₁ : p < 1 := by linarith
  have ha : 0 < a := bscHitMass_pos hp hp₁ n w
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (hw.trans hw')
  have htype := bscHitMass_neg_log2_le hp hp₁ hw hw'
  have hsize := mul_le_mul_of_nonneg_right hn hD
  have he : (n:ℝ)*d ≤ N*D/δ^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hn'.le) (sq_nonneg δ)
    nlinarith only [hsize,hh]
  have h₁ : log2 (L*((n:ℝ)+1)/δ) = log2 L+log2 ((n:ℝ)+1)-log2 δ := by
    rw [log2_div_pos (by positivity) hδ,log2_mul_pos hL (by positivity)]
  have h₂ : log2 (a*δ/L) = log2 a+log2 δ-log2 L := by
    rw [log2_div_pos (mul_pos ha hδ) hL,log2_mul_pos ha hδ]
  have h : log2 ((2:ℝ)^(-(N*D+1)/δ^2)) ≤ log2 (a*δ/L) := by
    rw [log2_two_pow,h₂,neg_div,add_div]
    rw [h₁] at hlogsize
    linarith only [htype,he,hlogsize]
  exact (Real.log_le_log_iff (by positivity) (div_pos (mul_pos ha hδ) hL)).mp
    ((div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)).mp h)

end InfoTheory.PaperProofs.PrimitiveBscRelay
