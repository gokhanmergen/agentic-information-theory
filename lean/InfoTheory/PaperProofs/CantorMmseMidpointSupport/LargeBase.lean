import InfoTheory.PaperProofs.CantorMmseMidpointSupport.GaussianClusterTail
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.ProfileCoordinates
import Mathlib.Analysis.Real.Pi.Bounds

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology Asymptotics

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

noncomputable section

/-- For bases at least three the span is at most the cluster gap, so a
single quadratic controls the Gaussian tail error. -/
theorem clusterRiskTail_le_quadratic (γ W gap : ℝ) (hγ : 0 < γ)
    (hW : 0 ≤ W) (hgap : 0 < gap) (hWG : W ≤ gap) :
    let a := √γ*gap/2
    ENNReal.ofReal γ * clusterRiskTail W gap (√γ) ≤
      ENNReal.ofReal (16*(1+a^2)*Real.exp (-a^2/2)) := by
  dsimp only
  let a := √γ*gap/2
  let c := √γ*W
  let p := Real.exp (-a^2/2)
  let m := √(2/Real.pi)*p
  have ha : 0 ≤ a := by positivity
  have hc : 0 ≤ c := by positivity
  have hca : c ≤ 2*a := by
    dsimp [a,c]
    linarith only [mul_le_mul_of_nonneg_left hWG (Real.sqrt_nonneg γ)]
  have hm : m ≤ p := by
    have hcoef : √(2/Real.pi) ≤ 1 := by
      rw [Real.sqrt_le_left zero_le_one, one_pow, div_le_one Real.pi_pos]
      linarith only [Real.pi_gt_three]
    calc
      _ ≤ 1*p := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := one_mul p
  refine (scaled_clusterRiskTail_le _ _ _ hγ hW hgap).trans (ENNReal.ofReal_le_ofReal ?_)
  change 4*(p+a*m)+4*c*m+c^2*p ≤ 16*(1+a^2)*p
  have h₁ := mul_le_mul_of_nonneg_left hm ha
  have h₂ := mul_le_mul_of_nonneg_left hm hc
  have hc₂ := pow_le_pow_left₀ hc hca 2
  have h₃ := mul_le_mul_of_nonneg_right hc₂ (by positivity : 0 ≤ p)
  have h₄ := mul_le_mul_of_nonneg_right hca (by positivity : 0 ≤ p)
  have h₅ := mul_nonneg (sq_nonneg (a-1)) (by positivity : 0 ≤ p)
  nlinarith only [h₁,h₂,h₃,h₄,h₅,show 0 ≤ p by positivity, mul_nonneg (sq_nonneg a) (by positivity : 0 ≤ p)]

theorem quadratic_gaussian_tail_le_inverse {a : ℝ} (ha : 1 ≤ a) :
    16*(1+a^2)*Real.exp (-a^2/2) ≤ 256/a^2 := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hsq : 1 ≤ a^2 := by nlinarith
  have h0 : 0 < a^2/2 := by positivity
  have he := Real.quadratic_le_exp_of_nonneg h0.le
  have he' : a^4/8 ≤ Real.exp (a^2/2) := by
    calc
      _ ≤ 1+a^2/2+(a^2/2)^2/2 := by ring_nf; linarith
      _ ≤ _ := he
  have hinv : Real.exp (-a^2/2) ≤ 8/a^4 := by
    rw [show -a^2/2 = -(a^2/2) by ring, Real.exp_neg]
    calc
      _ ≤ (a^4/8)⁻¹ := (inv_le_inv₀ (Real.exp_pos _) (show 0 < a^4/8 by positivity)).mpr he'
      _ = 8/a^4 := by field_simp
  calc
    _ ≤ 16*(1+a^2)*(8/a^4) := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ ≤ 16*(2*a^2)*(8/a^4) := by gcongr; linarith
    _ = _ := by field_simp; ring

theorem cantor_m0_scaled_mmse_le_quarter {M : ℕ} (hM : 2 ≤ M) {γ : ℝ} (hγ : 0 ≤ γ) :
    ENNReal.ofReal γ * mmse (cantorClusterLaw M 0) γ ≤ ENNReal.ofReal (γ/4) := by
  have hμ : IsProbabilityMeasure (cantorClusterLaw M 0) := by
    unfold cantorClusterLaw cantorLaw
    infer_instance
  have hs := cantorClusterLaw_ae_mem_Icc hM 0
  have hrisk : mmse (cantorClusterLaw M 0) γ ≤ ENNReal.ofReal (1/4) := by
    refine (mmse_le_lintegral _ _ (f := fun _ => (1/2 : ℝ)) measurable_const).trans ?_
    rw [lintegral_prod _ (by fun_prop : Measurable (fun p : ℝ×ℝ =>
      ENNReal.ofReal ((p.1-(1/2:ℝ))^2))).aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    calc
      _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (1/4) ∂cantorClusterLaw M 0 := by
        apply lintegral_mono_ae
        filter_upwards [hs] with x hx
        have hx₀ : 0 ≤ x := hx.1
        have hx₁ : x ≤ 1 := by simpa using hx.2
        exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hx₁)])
      _ = _ := by simp
  simpa only [div_eq_mul_inv, one_mul, ENNReal.ofReal_mul hγ] using mul_le_mul' le_rfl hrisk

private theorem oneDigitLaw (M : ℕ) :
    finiteCantorLaw M 1 0 =
      rademacher.map (fun x => (((M : ℝ)-1)/2)*x+(M : ℝ)/2) := by
  let e : CantorDigitBlocks 1 0 ≃ Bool :=
    (Equiv.prodUnique (Fin 1 → Bool) (Fin 0 → Bool)).trans
      (Equiv.funUnique (Fin 1) Bool)
  have ha (b : Bool) : finiteCantorAtom M 1 0 (e.symm b) =
      ((M : ℝ)-1)*(if b then 1 else 0)+1/2 := by
    have hbit : (e.symm b).1 0 = b := rfl
    simp only [finiteCantorAtom, Fin.sum_univ_one, Fin.sum_univ_zero, Fin.val_zero,
      pow_zero, inv_one, mul_one, add_zero, hbit]
    rfl
  have hsum := Fintype.sum_equiv e
    (fun b => ENNReal.ofReal (finiteCantorMass 1 0 b) • Measure.dirac (finiteCantorAtom M 1 0 b))
    (fun b : Bool => ENNReal.ofReal (1/2) • Measure.dirac (((M : ℝ)-1)*(if b then 1 else 0)+1/2))
    (fun x => by
      have hh := ha (e x)
      rw [e.symm_apply_apply] at hh
      rw [hh]
      norm_num [finiteCantorMass])
  rw [finiteCantorLaw, finiteAtomicLaw, hsum, Fintype.sum_bool]
  let f : ℝ → ℝ := fun x => ((M : ℝ)-1)/2*x+(M : ℝ)/2
  have hf : Measurable f := by dsimp [f]; fun_prop
  change _ = rademacher.map f
  rw [rademacher, Measure.map_smul _ hf.aemeasurable, Measure.map_add _ _ hf,
    Measure.map_dirac' hf 1, Measure.map_dirac' hf (-1)]
  dsimp only [f]
  have hneg : ((M : ℝ)-1)/2*(-1)+(M : ℝ)/2 = 1/2 := by ring
  have hpos : ((M : ℝ)-1)/2*1+(M : ℝ)/2 = ((M : ℝ)-1)+1/2 := by ring
  have hmass : ENNReal.ofReal ((1:ℝ)/2) = (2:ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  rw [hneg,hpos,hmass, smul_add]
  simp


private theorem profile_m0_bound {M : ℕ} (hM : 3 ≤ M) {γ : ℝ} (hγ : 0 < γ) :
    let a := √γ*((M : ℝ)-2)/2
    cantorProfileReal M γ ≤ γ/4 + 16*(1+a^2)*Real.exp (-a^2/2) := by
  dsimp only
  have hM' : (2 : ℝ) < M := by exact_mod_cast (show 2 < M by omega)
  have hM'' : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have ht := cantorClusterProfile_le_cluster_tail hM 0 γ hγ
  simp only [pow_zero,mul_one] at ht
  have he := clusterRiskTail_le_quadratic γ 1 ((M : ℝ)-2) hγ zero_le_one
    (sub_pos.mpr hM') (by linarith only [hM''])
  have hq := cantor_m0_scaled_mmse_le_quarter (show 2 ≤ M by omega) hγ.le
  have h := ht.trans (add_le_add hq he)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private theorem profile_m1_bound {M : ℕ} (hM : 3 ≤ M) {γ C : ℝ} (hγ : 0 < γ)
    (hC : 0 ≤ C)
    (hR : ∀ s > 0, ENNReal.ofReal s* mmse rademacher s ≤ ENNReal.ofReal C) :
    let a := √γ*(((M : ℝ)-2)*M)/2
    cantorProfileReal M γ ≤ C+(γ/4)*(1+γ*(M : ℝ)^2/4)^2+
      16*(1+a^2)*Real.exp (-a^2/2) := by
  dsimp only
  have hM' : (2 : ℝ) < M := by exact_mod_cast (show 2 < M by omega)
  have hM'' : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hM₀ : (0 : ℝ) < M := by linarith
  let V := ⨆ y, posteriorVariance (fun n => gaussianPosteriorMoment (finiteCantorAtom M 1 0)
    (finiteGaussianWeights (finiteCantorMass 1 0)) (√γ) n y)
  let q := γ*(M : ℝ)^2/4
  have hq : 0 ≤ q := by positivity
  have hpos (y : ℝ) := finite_posteriorVariance_mem_Icc (finiteCantorAtom M 1 0)
    (finiteGaussianWeights (finiteCantorMass 1 0))
    (finiteGaussianWeights_pos _ (finiteCantorMass_pos 1 0)) (√γ) y 0 ((M : ℝ)^1)
    (fun i => (finiteCantorAtom_mem_Icc M 1 0 (by omega) i).1)
    (fun i => (finiteCantorAtom_mem_Icc M 1 0 (by omega) i).2)
  have hbdd : BddAbove (Set.range fun y => posteriorVariance
      (fun n => gaussianPosteriorMoment (finiteCantorAtom M 1 0)
        (finiteGaussianWeights (finiteCantorMass 1 0)) (√γ) n y)) :=
    ⟨_, by rintro _ ⟨y,rfl⟩; exact (hpos y).2⟩
  have hv : 0 ≤ V := (hpos 0).1.trans (le_ciSup hbdd 0)
  have hv' : V ≤ (M : ℝ)^2/4 := by
    apply ciSup_le
    intro y
    simpa only [pow_one, sub_zero] using (hpos y).2
  have hterm : max 1 ((γ*V-1)^2) ≤ (1+q)^2 := by
    have hγV : 0 ≤ γ*V := mul_nonneg hγ.le hv
    have hγV' : γ*V ≤ q := by
      unfold q
      linarith only [mul_le_mul_of_nonneg_left hv' hγ.le]
    have hab : |γ*V-1| ≤ 1+q := abs_le.mpr ⟨by linarith, by linarith⟩
    simpa only [sq_abs, one_pow] using
      max_le (pow_le_pow_left₀ zero_le_one (by linarith : 1 ≤ 1+q) 2)
        (pow_le_pow_left₀ (abs_nonneg _) hab 2)
  let A := ((M : ℝ)-1)/2
  have hA : 0 < A := by dsimp [A]; linarith
  have htest : ENNReal.ofReal γ * mmse (finiteCantorLaw M 1 0) γ ≤ ENNReal.ofReal C := by
    rw [oneDigitLaw, mmse_map_affine _ hγ.le hA, ← mul_assoc, ← ENNReal.ofReal_mul hγ.le]
    exact hR (γ*A^2) (by positivity)
  have hfine := (cantorClusterLaw_scaled_mmse_fineTail (show 2 ≤ M by omega) 1 0 γ hγ).2.2.2
  change ENNReal.ofReal γ * mmse (cantorClusterLaw M 1) γ ≤
    ENNReal.ofReal γ * mmse (finiteCantorLaw M 1 0) γ +
      ENNReal.ofReal (γ*(((M : ℝ)-1)/(4*((M : ℝ)+1))) * (((M : ℝ)^0)⁻¹)^2) *
        ENNReal.ofReal (max 1 ((γ*V-1)^2)) at hfine
  have hfineq : γ*(((M : ℝ)-1)/(4*((M : ℝ)+1))) * (((M : ℝ)^0)⁻¹)^2 ≤ γ/4 := by
    simp only [pow_zero, inv_one, one_pow, mul_one]
    rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]
    apply (div_le_iff₀ (show 0 < 4*((M : ℝ)+1) by positivity)).mpr
    nlinarith only [hγ.le]
  have hfine' := hfine.trans (add_le_add htest
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hfineq) (ENNReal.ofReal_le_ofReal hterm)))
  have ht := cantorClusterProfile_le_cluster_tail hM 1 γ hγ
  simp only [pow_one] at ht
  have htail := clusterRiskTail_le_quadratic γ (M : ℝ) (((M : ℝ)-2)*M) hγ hM₀.le
    (mul_pos (sub_pos.mpr hM') hM₀)
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr hM'') hM₀.le])
  have h := ht.trans (add_le_add hfine' htail)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hC (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (by positivity))



private theorem lowerDim_toReal_le_profile {M : ℕ} (hM : 2 ≤ M) {ψ : ℝ → ℝ}
    (hp : WuVerduGaussianProfile M (fun γ => (mmse (cantorLaw M) γ).toReal)
      (lowerMmseDim (cantorLaw M)) (upperMmseDim (cantorLaw M)) ψ)
    {γ : ℝ} (hγ : 0 < γ) : (lowerMmseDim (cantorLaw M)).toReal ≤ cantorProfileReal M γ := by
  let t := 2*Real.log (M : ℝ)
  have hM' : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hT : 0 < t := mul_pos two_pos (Real.log_pos hM')
  have HL : BddBelow (ψ '' Icc 0 t) :=
    ⟨0, by rintro _ ⟨u,_,rfl⟩; exact (hp.2.1 u).1⟩
  have he : ψ (Real.log γ) ∈ ψ '' Icc 0 t := by
    rw [show ψ '' Icc 0 t = Set.range ψ by simpa using hp.1.image_Icc hT 0]
    exact mem_range_self _
  have hS : 0 ≤ sInf (ψ '' Icc 0 t) :=
    le_csInf ⟨_,he⟩ (by rintro _ ⟨u,_,rfl⟩; exact (hp.2.1 u).1)
  rw [cantorProfileReal_eq_logProfile hM hp hγ, hp.2.2.2.2.1,
    ENNReal.toReal_ofReal hS]
  exact csInf_le HL he

private theorem upperDim_toReal_le_of_period {M : ℕ} (hM : 2 ≤ M) {ψ : ℝ → ℝ}
    (hp : WuVerduGaussianProfile M (fun γ => (mmse (cantorLaw M) γ).toReal)
      (lowerMmseDim (cantorLaw M)) (upperMmseDim (cantorLaw M)) ψ)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ γ ∈ Icc 1 ((M : ℝ)^2), cantorProfileReal M γ ≤ C) :
    (upperMmseDim (cantorLaw M)).toReal ≤ C := by
  have hM' : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hM₀ : (0 : ℝ) < M := zero_lt_one.trans hM'
  let t := 2*Real.log (M : ℝ)
  have hT : 0 < t := mul_pos two_pos (Real.log_pos hM')
  have he : Real.exp t = (M : ℝ)^2 := by
    rw [show t = Real.log ((M : ℝ)^2) by unfold t; rw [Real.log_pow]; norm_num,
      Real.exp_log (pow_pos hM₀ _)]
  rw [hp.2.2.2.2.2.1]
  have hs : sSup (ψ '' Icc 0 t) ≤ C := by
    apply csSup_le ⟨ψ 0, mem_image_of_mem _ (show 0 ∈ Icc 0 t from ⟨le_rfl,hT.le⟩)⟩
    rintro _ ⟨u,hu,rfl⟩
    have harg : Real.exp u ∈ Icc 1 ((M : ℝ)^2) := by
      refine ⟨by simpa using Real.exp_le_exp.mpr hu.1, ?_⟩
      rw [← he]
      exact Real.exp_le_exp.mpr hu.2
    simpa only [cantorProfileReal_eq_logProfile hM hp (Real.exp_pos _),Real.log_exp]
      using hbound _ harg
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal hs)).trans_eq
    (ENNReal.toReal_ofReal hC)

/-- The two large-base estimates with explicit universal constants.
The coordinate interval \(M^{-2}\le\gamma\le 1\) is a full period. -/
theorem cantor_dimension_large_base_estimates {M : ℕ} (hM : 4 ≤ M)
    (hlog : 1024 ≤ Real.log (M : ℝ)) {ψ : ℝ → ℝ}
    (hp : WuVerduGaussianProfile M (fun γ => (mmse (cantorLaw M) γ).toReal)
      (lowerMmseDim (cantorLaw M)) (upperMmseDim (cantorLaw M)) ψ)
    {C : ℝ} (hC : 5/16 ≤ C)
    (hR : ∀ s > 0, ENNReal.ofReal s*mmse rademacher s ≤ ENNReal.ofReal C) :
    let L := Real.log (M : ℝ)
    (lowerMmseDim (cantorLaw M)).toReal ≤ 96*L/(M : ℝ)^2 ∧
    (upperMmseDim (cantorLaw M)).toReal ≤ C+8720*L^3/(M : ℝ)^2 := by
  dsimp only
  have hM₂ : 2 ≤ M := by omega
  have hM₃ : 3 ≤ M := by omega
  let x : ℝ := M
  let L : ℝ := Real.log x
  let pivot : ℝ := 16*L/(x-2)^2
  have hx : 4 ≤ x := by
    change (4:ℝ) ≤ (M:ℝ)
    exact_mod_cast hM
  have hx₀ : 0 < x := by linarith
  have hx' : 0 < x-2 := by linarith
  have hL : 1 ≤ L := by change 1 ≤ Real.log (M : ℝ); linarith
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hL' : L ≤ L^3 := by
    have hh : (1 : ℝ)^2 ≤ L^2 := pow_le_pow_left₀ zero_le_one hL 2
    calc
      L = L*1^2 := by ring
      _ ≤ L*L^2 := mul_le_mul_of_nonneg_left hh hL₀.le
      _ = L^3 := by ring
  have hpiv : 0 < pivot := by positivity
  have hx2 : x^2/4 ≤ (x-2)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ x-4 by linarith only [hx]) (show 0 ≤ 3*x-4 by linarith only [hx])]
  have hpivq : pivot ≤ 64*L/x^2 := by
    unfold pivot
    apply (div_le_div_iff₀ (sq_pos_of_pos hx') (sq_pos_of_pos hx₀)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hx2 hL₀.le]
  have hC₀ : 0 ≤ C := by linarith
  constructor
  · have h := profile_m0_bound hM₃ hpiv
    have hdim := lowerDim_toReal_le_profile hM₂ hp hpiv
    let a := √pivot*(x-2)/2
    have hA : a^2 = 4*L := by
      dsimp only [a]
      rw [div_pow, mul_pow, Real.sq_sqrt hpiv.le]
      unfold pivot
      field_simp
      norm_num
    have he : Real.exp (-a^2/2) = (x^2)⁻¹ := by
      rw [hA, show -(4*L)/2 = -(2*L) by ring, Real.exp_neg,
        show 2*L = Real.log (x^2) by unfold L; rw [Real.log_pow]; norm_num,
        Real.exp_log (sq_pos_of_pos hx₀)]
    change (lowerMmseDim (cantorLaw M)).toReal ≤ 96*L/x^2
    calc
      _ ≤ pivot/4+16*(1+a^2)*Real.exp (-a^2/2) := hdim.trans h
      _ ≤ 96*L/x^2 := by
        rw [he,hA]
        field_simp [hx₀.ne']
        nlinarith only [((le_div_iff₀ (sq_pos_of_pos hx₀)).mp hpivq),hL]
  · apply upperDim_toReal_le_of_period hM₂ hp (by positivity)
    intro y hy
    let γ := y/x^2
    have hy₀ := zero_lt_one.trans_le hy.1
    have hγ : 0 < γ := by positivity
    have hγ₁ : γ ≤ 1 := (div_le_one (sq_pos_of_pos hx₀)).mpr hy.2
    have hγ₂ : 1 ≤ γ*x^2 := by
      dsimp [γ]
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hx₀).ne']
      exact hy.1
    have he : cantorProfileReal M y = cantorProfileReal M γ := by
      rw [show y = x^2*γ by dsimp [γ]; field_simp]
      rw [cantorProfileReal_eq_logProfile hM₂ hp (mul_pos (sq_pos_of_pos hx₀) hγ),
        cantorProfileReal_eq_logProfile hM₂ hp hγ,
        Real.log_mul (sq_pos_of_pos hx₀).ne' hγ.ne', Real.log_pow, Nat.cast_ofNat,
        add_comm (2*Real.log x)]
      exact hp.1 (Real.log γ)
    rw [he]
    by_cases hg : γ ≤ pivot
    · let a := √γ*((x-2)*x)/2
      have ha₀ : 0 ≤ a := by positivity
      have ha₂ : a^2 = (γ*x^2)*((x-2)^2)/4 := by
        dsimp only [a]
        rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt hγ.le]
        ring
      have hab : x^2/16 ≤ a^2 := by
        rw [ha₂]
        nlinarith only [hx2, mul_nonneg (sub_nonneg.mpr hγ₂) (sq_nonneg (x-2))]
      have ha₁ : 1 ≤ a := by
        by_contra! hn
        have hlt : a^2 < (1:ℝ)^2 := pow_lt_pow_left₀ hn ha₀ two_ne_zero
        nlinarith only [hab,hlt,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hx 2]
      have htail := (quadratic_gaussian_tail_le_inverse ha₁).trans
        (show 256/a^2 ≤ 4096/x^2 by
          apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos hx₀)).mpr
          linarith only [hab])
      have hγb := hg.trans hpivq
      have hγb' := (le_div_iff₀ (sq_pos_of_pos hx₀)).mp hγb
      have hγq : (γ/4)*(1+γ*x^2/4)^2 ≤ 4624*L^3/x^2 := by
        have hq : 1+γ*x^2/4 ≤ 17*L := by linarith only [hγb',hL]
        have hq₀ : 0 ≤ 1+γ*x^2/4 := by positivity
        calc
          _ ≤ (16*L/x^2)*(17*L)^2 := by
            apply mul_le_mul
              (by apply (le_div_iff₀ (sq_pos_of_pos hx₀)).mpr; linarith only [hγb'])
              (pow_le_pow_left₀ hq₀ hq 2) (by positivity) (by positivity)
          _ = _ := by ring
      calc
        _ ≤ C+((γ/4)*(1+γ*x^2/4)^2)+16*(1+a^2)*Real.exp (-a^2/2) :=
          profile_m1_bound hM₃ hγ hC₀ hR
        _ ≤ C+4624*L^3/x^2+4096/x^2 := add_le_add (add_le_add le_rfl hγq) htail
        _ ≤ _ := by
          have hL'' : 1 ≤ L^3 := hL.trans hL'
          change C+4624*L^3/x^2+4096/x^2 ≤ C+8720*L^3/x^2
          field_simp [hx₀.ne']
          linarith only [hL'']
    · let a := √γ*(x-2)/2
      have ha₀ : 0 ≤ a := by positivity
      have ha₂ : a^2 = γ*(x-2)^2/4 := by
        dsimp only [a]
        rw [div_pow,mul_pow,Real.sq_sqrt hγ.le]
        norm_num
      have hge : 4*L ≤ a^2 := by
        rw [ha₂]
        have hg' := mul_le_mul_of_nonneg_right (le_of_not_ge hg) (sq_nonneg (x-2))
        have heq : pivot*(x-2)^2 = 16*L := by dsimp [pivot]; field_simp
        rw [heq] at hg'
        linarith
      have ha₁ : 1 ≤ a := by
        by_contra! hb
        have hlt : a^2 < (1:ℝ)^2 := pow_lt_pow_left₀ hb ha₀ two_ne_zero
        nlinarith only [hlt, hge, hL]
      have htail := (quadratic_gaussian_tail_le_inverse ha₁).trans
        (show 256/a^2 ≤ 64/L by
          apply (div_le_div_iff₀ (by positivity) hL₀).mpr
          linarith only [hge])
      have hnum : 64/L ≤ 1/16 := (div_le_iff₀ hL₀).mpr (by linarith only [hlog])
      calc
        _ ≤ γ/4+16*(1+a^2)*Real.exp (-a^2/2) := profile_m0_bound hM₃ hγ
        _ ≤ 1/4+1/16 :=
          add_le_add (div_le_div_of_nonneg_right hγ₁ (by norm_num)) (htail.trans hnum)
        _ ≤ _ := by linarith only [hC, show 0 ≤ 8720*L^3/x^2 by positivity]



private theorem log_pow_over_base_sq_tendsto_zero (k : ℕ) :
    Tendsto (fun M : ℕ => (Real.log (M : ℝ))^k/(M : ℝ)^2) atTop (𝓝 0) := by
  have hlog : Tendsto (fun M : ℕ => Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₂ := (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (hlog.const_mul_atTop two_pos)
  have h := h₂.const_mul ((2:ℝ)^k)⁻¹
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hm
  have hm' : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  simp only [Function.comp_apply]
  rw [Real.exp_neg, show Real.exp (2*Real.log (M:ℝ)) = (M:ℝ)^2 by
    rw [show 2*Real.log (M:ℝ) = Real.log ((M:ℝ)^2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (pow_pos hm' _)]]
  rw [mul_pow]
  field_simp

/-- Both quantitative rates and the limiting midpoint bias. The
Rademacher bound \(C\) is supplied by the explicitly defined supremum. -/
theorem cantor_large_base_rates_and_midpoint_limit
    (hp : ∀ M : ℕ, 3 ≤ M → ∃ ψ,
      WuVerduGaussianProfile M (fun γ => (mmse (cantorLaw M) γ).toReal)
        (lowerMmseDim (cantorLaw M)) (upperMmseDim (cantorLaw M)) ψ)
    {C : ℝ} (hC : 5/16 ≤ C)
    (hR : ∀ s > 0, ENNReal.ofReal s*mmse rademacher s ≤ ENNReal.ofReal C)
    (hU : ∀ M : ℕ, 3 ≤ M → C ≤ (upperMmseDim (cantorLaw M)).toReal) :
    (fun M : ℕ => (lowerMmseDim (cantorLaw M)).toReal) =O[atTop]
      (fun M => Real.log (M : ℝ)/(M : ℝ)^2) ∧
    (fun M : ℕ => (upperMmseDim (cantorLaw M)).toReal-C) =O[atTop]
      (fun M => (Real.log (M : ℝ))^3/(M : ℝ)^2) ∧
    Tendsto (fun M : ℕ => ((lowerMmseDim (cantorLaw M)).toReal +
      (upperMmseDim (cantorLaw M)).toReal)/2 - Real.log 2/Real.log (M : ℝ))
      atTop (𝓝 (C/2)) := by
  have hlog : Tendsto (fun M : ℕ => Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hE : ∀ᶠ M : ℕ in atTop, 4 ≤ M ∧ 1024 ≤ Real.log (M : ℝ) :=
    (eventually_ge_atTop 4).and (hlog.eventually_ge_atTop (1024 : ℝ))
  have hrate : ∀ᶠ M : ℕ in atTop,
      (lowerMmseDim (cantorLaw M)).toReal ≤ 96*Real.log (M : ℝ)/(M : ℝ)^2 ∧
      0 ≤ (upperMmseDim (cantorLaw M)).toReal-C ∧
        (upperMmseDim (cantorLaw M)).toReal-C ≤ 8720*(Real.log (M : ℝ))^3/(M : ℝ)^2 := by
    filter_upwards [hE] with M hM
    obtain ⟨ψ,hψ⟩ := hp M (by omega)
    obtain ⟨hl,hu⟩ := cantor_dimension_large_base_estimates hM.1 hM.2 hψ hC hR
    exact ⟨hl,sub_nonneg.mpr (hU M (by omega)),by linarith only [hu]⟩
  constructor
  · apply Asymptotics.isBigO_iff.mpr
    refine ⟨96,?_⟩
    filter_upwards [hrate,hE] with M hM hMP
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg (by positivity)]
    rw [← mul_div_assoc]
    exact hM.1
  constructor
  · apply Asymptotics.isBigO_iff.mpr
    refine ⟨8720,?_⟩
    filter_upwards [hrate,hE] with M hM hMP
    rw [Real.norm_of_nonneg hM.2.1, Real.norm_of_nonneg (by positivity)]
    rw [← mul_div_assoc]
    exact hM.2.2
  have h0₁ := (log_pow_over_base_sq_tendsto_zero 1).const_mul 96
  have h0₃ := (log_pow_over_base_sq_tendsto_zero 3).const_mul 8720
  rw [mul_zero] at h0₁ h0₃
  simp only [pow_one, ← mul_div_assoc] at h0₁
  simp only [← mul_div_assoc] at h0₃
  have hl := squeeze_zero'
    (Eventually.of_forall (fun M => ENNReal.toReal_nonneg (a := lowerMmseDim (cantorLaw M))))
    (hrate.mono fun _ h => h.1) h0₁
  have hu' := squeeze_zero' (hrate.mono fun _ h => h.2.1) (hrate.mono fun _ h => h.2.2) h0₃
  have hu := hu'.add_const C
  simp only [zero_add, sub_add_cancel] at hu
  have hdim := (tendsto_inv_atTop_zero.comp hlog).const_mul (Real.log 2)
  simp only [mul_zero] at hdim
  simpa only [zero_add, sub_zero, div_eq_mul_inv, Function.comp_apply] using
    ((hl.add hu).mul_const ((2:ℝ)⁻¹)).sub hdim


end
end InfoTheory.PaperProofs.CantorMmseMidpoint
