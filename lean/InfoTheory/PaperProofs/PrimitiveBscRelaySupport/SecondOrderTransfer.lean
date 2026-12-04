import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.AuxiliaryReduction

/-! The quantitative transfer and scalar inversion in the second-order bound. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Known.Certificates.PrimitiveRelayChannelBsc (primitiveBscRelayCapacity_zero)

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

private theorem log2_reciprocal_two_rpow (x : ℝ) :
    log2 (1 / (2:ℝ)^(-x)) = x := by
  unfold log2
  rw [Real.log_div one_ne_zero (Real.rpow_pos_of_pos (by norm_num) _).ne', Real.log_one,
    Real.log_rpow (by norm_num)]
  field_simp [ne_of_gt (Real.log_pos one_lt_two)]
  ring

/-- The exact inversion of the line certified for pipe budgets up to
`2 ^ (-A / δ²)`, including the explicit positive constants in the conclusion. -/
theorem logarithmic_second_order_of_lines (C : ℝ → ℝ) (C₀ L A δ₀ : ℝ)
    (hL : 0 < L) (hA : 0 < A) (hδ₀ : 0 < δ₀)
    (h : ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ r, 0 < r → r ≤ (2:ℝ)^(-A / δ^2) →
      C₀ + (1-L*δ)*r ≤ C r) :
    let r₀ := (2:ℝ)^(-A/δ₀^2)
    let K := L*Real.sqrt A
    0 < K ∧ r₀ ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ r ∈ Set.Ioo (0:ℝ) r₀,
        C₀ + r - K*r/Real.sqrt (log2 (1/r)) ≤ C r := by
  let r₀ : ℝ := (2:ℝ)^(-A/δ₀^2)
  dsimp only
  have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hr₁ : r₀ < 1 := by
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by rw [neg_div]; exact neg_lt_zero.mpr (div_pos hA (by positivity)))
  refine ⟨mul_pos hL (Real.sqrt_pos.2 hA),⟨hr₀,hr₁⟩,?_⟩
  rintro r ⟨hr,hr'⟩
  let ell := log2 (1/r)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog₀ : log2 (1/r₀) = A/δ₀^2 := by
    unfold r₀
    rw [neg_div,log2_reciprocal_two_rpow]
  have hell : A/δ₀^2 < ell := by
    rw [← hlog₀]
    apply (div_lt_div_iff_of_pos_right hlog).mpr
    apply Real.log_lt_log (one_div_pos.mpr hr₀)
    exact (one_div_lt_one_div_of_lt hr hr')
  have hell₀ : 0 < ell := (div_pos hA (by positivity)).trans hell
  let δ := Real.sqrt (A/ell)
  have hδ : 0 < δ := Real.sqrt_pos.2 (div_pos hA hell₀)
  have hδsq : δ^2 = A/ell := Real.sq_sqrt (by positivity)
  have hδle : δ ≤ δ₀ := by
    have hlt := (div_lt_iff₀ (by positivity : 0 < δ₀^2)).mp hell
    have hh : A/ell < δ₀^2 := (div_lt_iff₀ hell₀).mpr (by linarith only [hlt])
    nlinarith only [hδsq,hh,hδ,hδ₀]
  have he : A/δ^2 = ell := by rw [hδsq]; field_simp [hA.ne',hell₀.ne']
  have hrEq : r = (2:ℝ)^(-A/δ^2) := by
    have hrw : log2 (1/(2:ℝ)^(-A/δ^2)) = ell := by
      rw [neg_div,log2_reciprocal_two_rpow, he]
    have hlogs : Real.log (1/r) = Real.log (1/(2:ℝ)^(-A/δ^2)) :=
      (div_left_inj₀ hlog.ne').mp hrw.symm
    have hrecip := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (by positivity)) hlogs
    simpa only [one_div,inv_inj] using hrecip
  have hrLine := h δ hδ hδle r hr hrEq.le
  have hδval : δ = Real.sqrt A/Real.sqrt ell := Real.sqrt_div hA.le _
  have hconvert : C₀+r-L*Real.sqrt A*r/Real.sqrt ell = C₀+(1-L*δ)*r := by
    rw [hδval]
    ring
  exact hconvert.trans_le hrLine

/-- The finite positive score of one test supplies both a pipe-budget floor
and an operational rate line for every pipe budget up to that floor. -/
theorem second_order_line_of_block_test
    {p slope e : ℝ} (hp : 0 < p) (hp' : p < 1/2) (kim : BscBlockKimBound hp hp')
    {n : ℕ} (hn : 0 < n) (P : ProbDist (Fin n → Bool))
    {U : Type} [Fintype U] (Q : DMC (Fin n → Bool) U) (hslope : slope < 1) (he : 0 < e) :
    let W := bscRelayBroadcast p p hp.le (by linarith) hp.le (by linarith)
    let B := primitiveBlockChannel W n
    let q := primitiveTestCost B P Q/(n:ℝ)
    let direct := 1-binaryEntropy p
    e ≤ primitiveTestRate B P Q/(n:ℝ) - direct - slope*q →
      e/(1-slope) ≤ q ∧
      ∀ r ∈ Set.Icc 0 (e/(1-slope)), direct+slope*r ≤ primitiveCapacity W r := by
  let hp₁ : p ≤ 1 := by linarith
  let W := bscRelayBroadcast p p hp.le hp₁ hp.le hp₁
  let B := primitiveBlockChannel W n
  let q := primitiveTestCost B P Q/(n:ℝ)
  let R := primitiveTestRate B P Q/(n:ℝ)
  let direct := 1-binaryEntropy p
  let C := primitiveBscRelayCapacity p p hp.le hp₁ hp.le hp₁
  change e ≤ R-direct-slope*q → e/(1-slope) ≤ q ∧
    ∀ r ∈ Set.Icc 0 (e/(1-slope)), direct+slope*r ≤ C r
  intro hscore
  have hq₀ : 0 ≤ q := div_nonneg (condMutualInfo_nonneg _) (Nat.cast_nonneg n)
  have hC : R ≤ C q := by
    have ht := primitiveCapacity_ge_superLetterCf W hn (kim n hn) P Q
    change R ≤ primitiveCapacity W q at ht
    exact ht
  have hcut : C q ≤ direct+q :=
    primitiveBscRelayCapacity_le_destinationCut hp.le hp₁ hp.le hp₁ hq₀
  have hq : e/(1-slope) ≤ q := (div_le_iff₀ (sub_pos.mpr hslope)).mpr (by
    linarith only [hC,hcut,hscore])
  have hq' : 0 < q := (div_pos he (sub_pos.mpr hslope)).trans_le hq
  have hzero : C 0 = direct := primitiveBscRelayCapacity_zero hp.le hp₁ hp.le hp₁
  refine ⟨hq,?_⟩
  rintro r ⟨hr,hr'⟩
  have hrq := hr'.trans hq
  rcases hr.eq_or_lt with hzero' | hpos
  · rw [← hzero',hzero,mul_zero,add_zero]
  · rcases hrq.eq_or_lt with heq | hlt
    · rw [heq]
      linarith only [hscore,hC,he]
    · let k := r/q
      have hk : 0 < k := div_pos hpos hq'
      have hk' : k < 1 := (div_lt_one hq').mpr hlt
      have hkr : k*q = r := div_mul_cancel₀ _ hq'.ne'
      have ht := primitiveBscRelayCapacity_zero_timeShare hp hp' hq₀ hk hk'
      change k*C q+(1-k)*C 0 ≤ C (k*q) at ht
      rw [hkr,hzero] at ht
      have hline : direct+slope*q ≤ C q := by linarith only [hC,hscore,he]
      have hscale := mul_le_mul_of_nonneg_left hline hk.le
      rw [mul_add, show k*(slope*q) = slope*r by rw [← mul_assoc,mul_comm k slope,mul_assoc,hkr]] at hscale
      linarith only [ht,hscale]

/-- A uniform quadratic upper bound for binary relative entropy in bits.
This follows pointwise from the logarithm tangent bound. -/
theorem binaryRelativeEntropy_le_quadratic {p q : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hq : 0 < q) (hq' : q < 1) :
    binaryRelativeEntropy q p ≤ (p-q)^2 / (p*(1-p)*Real.log 2) := by
  have hp₁ := sub_pos.mpr hp'
  have hq₁ := sub_pos.mpr hq'
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq hp)) hq.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq₁ hp₁)) hq₁.le
  have hr : q*(q/p-1) + (1-q)*((1-q)/(1-p)-1) = (p-q)^2/(p*(1-p)) := by
    field_simp [hp.ne',hp₁.ne']
    ring
  have hsum := add_le_add h₁ h₂
  rw [hr] at hsum
  change q*log2 (q/p) + (1-q)*log2 ((1-q)/(1-p)) ≤ _
  unfold log2
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right hsum (Real.log_pos one_lt_two).le

/-- A finite shifted-binomial bound. The comparison of consecutive weights
is uniform over the entire shift, so `K` may vary with the small parameter. -/
theorem bernoulliWeight_shift_lower_finite {p β : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hβ : 0 ≤ β) {n w K : ℕ} (hK : K ≤ w) (hw : w ≤ n)
    (hleft : β*((n:ℝ)-(w-K:ℕ))*p ≤ (((w-K:ℕ):ℝ)+1)*(1-p)) :
    β^K*bernoulliWeight p n w ≤ bernoulliWeight p n (w-K) := by
  have hb (j : ℕ) : 0 ≤ bernoulliWeight p n j := by
    unfold bernoulliWeight
    have := (sub_pos.mpr hp').le
    positivity
  have hstep (i : ℕ) (hi₀ : w-K ≤ i) (hi₁ : i+1 ≤ w) :
      β*bernoulliWeight p n (i+1) ≤ bernoulliWeight p n i := by
    have hi : i < n := by omega
    have hi' : (i:ℝ) < n := by exact_mod_cast hi
    have hlo : (((w-K:ℕ):ℝ)) ≤ i := by exact_mod_cast hi₀
    have hcoef : β*((n:ℝ)-i)*p ≤ ((i:ℝ)+1)*(1-p) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hβ) hp.le).trans
        (hleft.trans (mul_le_mul_of_nonneg_right (by linarith) (sub_pos.mpr hp').le))
    apply (mul_le_mul_iff_right₀ (mul_pos (sub_pos.mpr hi') hp)).mp
    have hrec := bernoulliWeight_succ_mul p hi
    have hh := mul_le_mul_of_nonneg_left hcoef (hb (i+1))
    nlinarith only [hrec,hh]
  have hpower (r : ℕ) (hr : r ≤ K) : β^r*bernoulliWeight p n w ≤ bernoulliWeight p n (w-r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hs := hstep (w-(r+1)) (by omega) (by omega)
      simp only [show w-(r+1)+1 = w-r by omega] at hs
      calc
        _ = β*(β^r*bernoulliWeight p n w) := by rw [pow_succ]; ring
        _ ≤ β*bernoulliWeight p n (w-r) := mul_le_mul_of_nonneg_left (ih (by omega)) hβ
        _ ≤ _ := hs
  exact hpower K le_rfl

/-- Some deterministic codebook attains at least the ensemble-average score. -/
theorem exists_bscCodebook_score_ge_average {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (n M w : ℕ) [Nonempty (Fin M)] (slope : ℝ) :
    ∃ C : RelayCodebook n M, bscEnsembleGain hp hp' n M w -
        bscCodebookMeanOutputKL hp hp' n M - slope*bscEnsembleCost hp hp' n M w ≤
      bscCodebookScore hp hp' w slope C := by
  let P : ProbDist (RelayCodebook n M) := iidDist ProbDist.uniform M
  let f := bscCodebookScore (n := n) (M := M) hp hp' w slope
  have hmean : bscEnsembleGain hp hp' n M w -
      bscCodebookMeanOutputKL hp hp' n M - slope*bscEnsembleCost hp hp' n M w =
      ∑ C, P.pmf C * f C := by
    rw [(bscEnsemble_eq_codebook_average hp hp' n M w).1,
      (bscEnsemble_eq_codebook_average hp hp' n M w).2]
    unfold P f bscCodebookScore bscCodebookMeanOutputKL bscCodebookOutputKL
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 2
    funext C
    ring
  obtain ⟨C,_,hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨C,?_⟩
  rw [hmean]
  calc
    _ ≤ ∑ D, P.pmf D * f C :=
      Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (hmax D (Finset.mem_univ D)) (P.nonneg D)
    _ = _ := by rw [← Finset.sum_mul,P.sum_one,one_mul]

/-- A finite lower bound on the ensemble score produces a certified operational
rate line. The comparison with the destination cut preserves the positive
pipe budget of that line. -/
theorem second_order_line_of_ensemble {p slope e : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (kim : BscBlockKimBound hp hp') {n M w : ℕ} [Nonempty (Fin M)]
    (hn : 0 < n) (hslope : slope < 1) (he : 0 < e)
    (hscore : (n:ℝ)*e ≤ bscEnsembleGain hp hp' n M w -
        bscCodebookMeanOutputKL hp hp' n M - slope*bscEnsembleCost hp hp' n M w) :
    let W := bscRelayBroadcast p p hp.le (by linarith) hp.le (by linarith)
    ∀ r ∈ Set.Icc 0 (e/(1-slope)), 1-binaryEntropy p+slope*r ≤ primitiveCapacity W r := by
  obtain ⟨C,hC⟩ := exists_bscCodebook_score_ge_average hp hp' n M w slope
  let W := bscRelayBroadcast p p hp.le (by linarith) hp.le (by linarith)
  let P := (ProbDist.uniform : ProbDist (Fin M)).map C
  let Q := deterministicRelayTest (fun z => (finSuccEquiv M).symm (thresholdErasureDecoder C w z))
  let B := primitiveBlockChannel W n
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hs := (bscCodebookScore_superLetter_eq hp hp' w slope C).2
  change primitiveTestRate B P Q-(n:ℝ)*(1-binaryEntropy p)-slope*primitiveTestCost B P Q =
    bscCodebookScore hp hp' w slope C at hs
  have h := (hscore.trans hC)
  rw [← hs] at h
  have he' : e ≤ primitiveTestRate B P Q/(n:ℝ) - (1-binaryEntropy p) -
      slope*(primitiveTestCost B P Q/(n:ℝ)) := by
    rw [mul_comm (n:ℝ) e] at h
    apply (le_div_iff₀ hn').2 at h
    rw [sub_div,sub_div,mul_div_cancel_left₀ _ hn'.ne',mul_div_assoc] at h
    exact h
  exact (second_order_line_of_block_test hp hp' kim hn P Q hslope he he').2

set_option maxHeartbeats 2500000 in
/-- Combine the finite Fano, flag entropy and resolvability estimates
without sending the block length to infinity. The estimates are uniform
in the test radius, shift, and codebook size. -/
theorem bsc_ensemble_quantitative_score
    {p δ A : ℝ} (hp : 0 < p) (hp' : p < 1/2) (hδ : 0 < δ)
    (hδ' : δ ≤ 1/4) (hA : 0 ≤ A) (hAslope : (A+13)*δ ≤ 1)
    {n M w K : ℕ} [Nonempty (Fin M)] (hn : 0 < n) (hw : w < n)
    (hgap : (w:ℝ)+K ≤ (n:ℝ)*(p-δ/log2 ((1-p)/p)))
    (hR : 1-binaryEntropy p+δ ≤ 1)
    (hM : (2:ℝ)^((n:ℝ)*(1-binaryEntropy p+δ))/2 ≤ M)
    (hM' : (M:ℝ) ≤ (2:ℝ)^((n:ℝ)*(1-binaryEntropy p+δ)))
    (hinv : ((n:ℝ)⁻¹) ≤ δ^2)
    (hη : (2:ℝ)^(-log2 ((1-p)/p)*(K:ℝ)) ≤ δ^2)
    (hhit : binaryEntropy (bscHitMass p n w) / ((n:ℝ)*bscHitMass p n w) ≤ A*δ^2)
    (hfalse : binaryEntropy ((2:ℝ)^(-log2 ((1-p)/p)*(K:ℝ))*bscHitMass p n w) /
      ((n:ℝ)*bscHitMass p n w) ≤ 2*δ^2)
    (hKL : bscCodebookMeanOutputKL hp hp' n M / ((n:ℝ)*bscHitMass p n w) ≤ δ^2) :
    (n:ℝ)*(bscHitMass p n w*δ^2) ≤
      bscEnsembleGain hp hp' n M w - bscCodebookMeanOutputKL hp hp' n M -
        (1-(A+13)*δ)*bscEnsembleCost hp hp' n M w := by
  let a := bscHitMass p n w
  let η := (2:ℝ)^(-log2 ((1-p)/p)*(K:ℝ))
  let R := 1-binaryEntropy p+δ
  let D := 1-binaryEntropy p
  let b := log2 (M:ℝ)
  let H := relayConditionalEntropy (bscOrdinaryTrial hp hp' n M)
      relayTrialLabel relayTrialSide
  let J := bscCodebookMeanOutputKL hp hp' n M
  let G := bscEnsembleGain hp hp' n M w
  let T := bscEnsembleCost hp hp' n M w
  let v := (n:ℝ)*a
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hp₁ : p < 1 := by linarith
  have ha : 0 < a := bscHitMass_pos hp hp₁ n w
  have ha' : a ≤ 1 := bscHitMass_le_one hp.le hp₁.le hw.le
  have hv : 0 < v := mul_pos hn' ha
  have hη₀ : 0 < η := by dsimp only [η]; positivity
  have hη₂ : η ≤ 1/2 := hη.trans (by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ')])
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogpow (r : ℝ) : log2 ((2:ℝ)^r) = r := by
    unfold log2
    rw [Real.log_rpow (by norm_num),mul_div_cancel_right₀ _ hlog.ne']
  have hlogmono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
    div_le_div_of_nonneg_right (Real.log_le_log hx hxy) hlog.le
  have hM₀ : (0:ℝ) < M := Nat.cast_pos.mpr (by
    obtain ⟨i⟩ := ‹Nonempty (Fin M)›
    exact (Nat.zero_le _).trans_lt i.isLt)
  have hlogupper : b ≤ (n:ℝ)*R := by
    have h := hlogmono hM₀ hM'
    rwa [hlogpow] at h
  have hloglower : (n:ℝ)*R-1 ≤ b := by
    have h := hlogmono (by positivity) hM
    rw [log2_div_pos (by positivity) (by norm_num),hlogpow,← Real.rpow_one (2:ℝ),hlogpow] at h
    exact h
  have hlog₀ : 0 ≤ b := div_nonneg (Real.log_nonneg (by
    exact_mod_cast (Nat.succ_le_iff.mpr (Nat.cast_pos.mp hM₀)))) hlog.le
  have hb₁ : b/(n:ℝ) ≤ 1 := (div_le_one hn').mpr
    (hlogupper.trans (by simpa using mul_le_mul_of_nonneg_left hR hn'.le))
  have hH : H = b-(n:ℝ)*D+J := by
    exact relayTrialLaw_label_conditionalEntropy hp hp₁ ((bsc p hp.le hp₁.le).power n)
  have hJ : 0 ≤ J := bscCodebookMeanOutputKL_nonneg hp hp' n M
  have hJ' : J/(n:ℝ) ≤ δ^2 := by
    have h := (div_le_iff₀ hv).mp hKL
    apply (div_le_iff₀ hn').mpr
    exact h.trans (by
      have hm := mul_le_mul_of_nonneg_left ha' (sq_nonneg δ)
      dsimp only [v]
      nlinarith only [mul_le_mul_of_nonneg_right hm hn'.le])
  have hHbounds : δ-δ^2 ≤ H/(n:ℝ) ∧ H/(n:ℝ) ≤ δ+δ^2 := by
    have he : H/(n:ℝ) = b/(n:ℝ)-D+J/(n:ℝ) := by
      rw [hH,add_div,sub_div,mul_div_cancel_left₀ _ hn'.ne']
    have hbLower : R-(n:ℝ)⁻¹ ≤ b/(n:ℝ) := by
      apply (le_div_iff₀ hn').mpr
      rw [sub_mul,inv_mul_cancel₀ hn'.ne',mul_comm R]
      exact hloglower
    have hbUpper : b/(n:ℝ) ≤ R := (div_le_iff₀ hn').mpr (hlogupper.trans_eq (mul_comm _ _))
    rw [he]
    rw [show R = D+δ from rfl] at hbLower hbUpper
    constructor <;> linarith only [hJ',hbLower,hbUpper,hinv,div_nonneg hJ hn'.le]
  have hηH : binaryEntropy η/(n:ℝ) ≤ δ^2 :=
    (div_le_div_of_nonneg_right (binaryEntropy_le_one hη₀.le (hη₂.trans (by norm_num))) hn'.le).trans
      (by simpa [one_div] using hinv)
  have hηL : η*(b/(n:ℝ)) ≤ δ^2 :=
    (mul_le_of_le_one_right hη₀.le hb₁).trans hη
  have hf := bsc_threshold_relay_fano hp hp' hw hM' hgap hη₂
  dsimp only at hf
  have hf1 : a*(H-binaryEntropy η-η*b)-binaryEntropy (η*a) ≤ G := hf.1
  have hf3 : T ≤ binaryEntropy a+a*(H+binaryEntropy η+η*b)+
      (1-a)*(binaryEntropy (η*a)+η*a*b) := hf.2
  have hGL : δ-5*δ^2 ≤ G/v := by
    have hh := div_le_div_of_nonneg_right hf1 hv.le
    have he : (a*(H-binaryEntropy η-η*b)-binaryEntropy (η*a))/v =
        H/(n:ℝ)-binaryEntropy η/(n:ℝ)-η*(b/(n:ℝ))-binaryEntropy (η*a)/v := by
      unfold v
      field_simp [ha.ne',hn'.ne']
    rw [he] at hh
    change binaryEntropy (η*a)/v ≤ 2*δ^2 at hfalse
    linarith only [hh,hHbounds.1,hηH,hηL,hfalse]
  have hTU : T/v ≤ δ+(A+6)*δ^2 := by
    have han : η*a ≤ 1 :=
      (mul_le_mul_of_nonneg_left ha' hη₀.le).trans (by simpa using (hη₂.trans (by norm_num : (1:ℝ)/2 ≤ 1)))
    have hpos : 0 ≤ binaryEntropy (η*a)+η*a*b :=
      add_nonneg (binaryEntropy_nonneg (mul_nonneg hη₀.le ha.le) han) (by positivity)
    have hf3' : T ≤ binaryEntropy a+a*(H+binaryEntropy η+η*b)+
        (binaryEntropy (η*a)+η*a*b) := hf3.trans (by
      have h := mul_le_of_le_one_left hpos (by linarith only [ha] : 1-a ≤ 1)
      linarith only [h])
    have hh := div_le_div_of_nonneg_right hf3' hv.le
    have he : (binaryEntropy a+a*(H+binaryEntropy η+η*b)+
        (binaryEntropy (η*a)+η*a*b))/v = binaryEntropy a/v +
        (H/(n:ℝ)+binaryEntropy η/(n:ℝ)+η*(b/(n:ℝ))) +
        (binaryEntropy (η*a)/v+η*(b/(n:ℝ))) := by
      unfold v
      field_simp [ha.ne',hn'.ne']
    rw [he] at hh
    change binaryEntropy a/v ≤ A*δ^2 at hhit
    change binaryEntropy (η*a)/v ≤ 2*δ^2 at hfalse
    linarith only [hh,hhit,hHbounds.2,hηH,hηL,hfalse]
  have hS := mul_le_mul_of_nonneg_left hTU (sub_nonneg.mpr hAslope)
  have hSq : 0 ≤ (A+13)*(A+6)*δ^3 := by positivity
  change (n:ℝ)*(a*δ^2) ≤ G-J-(1-(A+13)*δ)*T
  rw [show (n:ℝ)*(a*δ^2) = δ^2*v by dsimp only [v]; ring]
  apply (le_div_iff₀ hv).mp
  rw [sub_div,sub_div,mul_div_assoc]
  change J/v ≤ δ^2 at hKL
  nlinarith only [hGL,hKL,hS,hSq]

end InfoTheory.PaperProofs.PrimitiveBscRelay
