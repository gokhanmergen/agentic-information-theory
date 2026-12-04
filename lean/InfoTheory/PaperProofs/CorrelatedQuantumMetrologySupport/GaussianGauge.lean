import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.GaussianChannel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The translated Gaussian dilation and its strong derivative. -/

open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem lp_norm_sq_eq_integral (v : Lp E 2 μ) :
    ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner v v)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => (norm_sq_eq_re_inner (𝕜 := ℂ) (v x)).symm)

/-- A locally square-integrable envelope for the pointwise derivatives upgrades
coordinate differentiation of representatives to differentiation in (L^2). -/
theorem hasDerivAt_L2_of_envelope (t₀ : ℝ) (f g : ℝ → X → E) (F : ℝ → Lp E 2 μ)
    (hF : ∀ t, F t =ᵐ[μ] f t) (himg : AEStronglyMeasurable (g t₀) μ)
    (bound : X → ℝ) (hb : Integrable (fun x => bound x ^ 2) μ)
    (hd : ∀ t x, HasDerivAt (fun u => f u x) (g t x) t)
    (hbound : ∀ t ∈ Set.Icc (t₀-1) (t₀+1), ∀ x, ‖g t x‖ ≤ bound x) :
    ∃ G : Lp E 2 μ, G =ᵐ[μ] g t₀ ∧ HasDerivAt F G t₀ := by
  have ht₀ : t₀ ∈ Set.Icc (t₀-1) (t₀+1) := ⟨by linarith, by linarith⟩
  have hg : MemLp (g t₀) 2 μ :=
    (memLp_two_iff_integrable_sq_norm himg).2 <| hb.mono'
      (himg.norm.pow 2) (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound t₀ ht₀ x) 2)
  let G := hg.toLp _
  have hG : G =ᵐ[μ] g t₀ := hg.coeFn_toLp
  refine ⟨G, hG, hasDerivAt_iff_tendsto_slope.mpr ?_⟩
  let r (t : ℝ) (x : X) : E := ((t-t₀)⁻¹ : ℝ) • (f t x - f t₀ x) - g t₀ x
  have hr (t : ℝ) : (slope F t₀ t - G : Lp E 2 μ) =ᵐ[μ] r t := by
    unfold r
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_sub (((t-t₀)⁻¹ : ℝ) • (F t-F t₀)) G,
      Lp.coeFn_smul ((t-t₀)⁻¹ : ℝ) (F t-F t₀), Lp.coeFn_sub (F t) (F t₀),
      hF t, hF t₀, hG] with x hsub hsmul hdiff ht h₀ hd'
    simp only [Pi.sub_apply, Pi.smul_apply] at hsub hsmul hdiff
    rw [hsub, hsmul, hdiff, ht, h₀, hd']
  have hsquare (t : ℝ) : ‖slope F t₀ t - G‖ ^ 2 = ∫ x, ‖r t x‖^2 ∂μ := by
    rw [lp_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [hr t] with x hx
    rw [hx]
  have htend : Tendsto (fun t => ∫ x, ‖r t x‖ ^ 2 ∂μ) (𝓝[≠] t₀) (𝓝 0) := by
    rw [← integral_zero X ℝ]
    apply tendsto_integral_filter_of_dominated_convergence (fun x => 4 * (bound x)^2)
    · exact Filter.Eventually.of_forall fun t =>
        (((Lp.aestronglyMeasurable (slope F t₀ t - G)).congr (hr t)).norm.pow 2)
    · have hl : ∀ᶠ t in 𝓝[≠] t₀, t ∈ Set.Ioo (t₀-1) (t₀+1) :=
        mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
      filter_upwards [hl] with t ht
      refine Filter.Eventually.of_forall fun x => ?_
      have hne : t-t₀ ≠ 0 ∨ t = t₀ := by rw [sub_ne_zero]; exact (em _).symm
      have hB : 0 ≤ bound x := (norm_nonneg _).trans (hbound t₀ ht₀ x)
      have hdiff : ‖r t x‖ ≤ 2 * bound x := by
        refine (norm_sub_le _ _).trans ?_
        have hder : ‖((t-t₀)⁻¹ : ℝ) • (f t x - f t₀ x)‖ ≤ bound x := by
          rcases hne with hne | rfl
          · have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (fun u _ => (hd u x).hasDerivWithinAt) (fun u hu => hbound u hu x)
              (convex_Icc ..) ht₀ (Set.Ioo_subset_Icc_self ht)
            rw [norm_smul, norm_inv]
            calc
              _ ≤ ‖t-t₀‖⁻¹ * (bound x * ‖t-t₀‖) :=
                mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (norm_nonneg _))
              _ = bound x := by field_simp
          · simpa using hB
        linarith [hbound t₀ ht₀ x]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [pow_le_pow_left₀ (norm_nonneg (r t x)) hdiff 2]
    · exact hb.const_mul 4
    · refine Filter.Eventually.of_forall fun x => ?_
      have h := (hd t₀ x).tendsto_slope.sub_const (g t₀ x)
      have hh := h.norm.pow 2
      simpa only [slope_def_module, r, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using hh
  have hS := htend.sqrt
  simp_rw [← hsquare, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hS
  have hdiff := tendsto_zero_iff_norm_tendsto_zero.mpr hS
  simpa using hdiff.add_const G

variable {S K : Type*} [Fintype K]

/-- The positive square root of the standard Gaussian product density. -/
def diagonalGaussianAmplitude (ξ : K → ℝ) : ℝ :=
  Real.sqrt ((1 / Real.sqrt (2 * Real.pi)) ^ Fintype.card K) *
    Real.exp (-(∑ k, (ξ k)^2) / 4)

theorem diagonalGaussianAmplitude_nonneg (ξ : K → ℝ) : 0 ≤ diagonalGaussianAmplitude ξ := by
  unfold diagonalGaussianAmplitude
  positivity

theorem diagonalGaussianAmplitude_sq (ξ : K → ℝ) :
    diagonalGaussianAmplitude ξ ^ 2 = diagonalGaussianDensity ξ := by
  unfold diagonalGaussianAmplitude
  rw [diagonalGaussianDensity_formula, mul_pow, Real.sq_sqrt (by positivity),
    ← Real.exp_nat_mul]
  push_cast
  congr 2
  ring

/-- The displacement of the Gaussian environment coordinates. -/
def gaussianGaugeShift (τ ω₀ ω : ℝ) (α : K → ℝ) : K → ℝ :=
  fun k => Real.sqrt τ * (ω-ω₀) * α k

/-- The effective signal obtained by shifting the environmental coordinates. -/
def gaugedSignal (h : S → ℝ) (J : K → S → ℝ) (α : K → ℝ) (s : S) : ℝ :=
  h s - ∑ k, α k * J k s

/-- The coordinate of the gauged Stinespring representative with respect to
Lebesgue measure in the environmental basis. -/
def gaugedGaussianEntry (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ ω : ℝ) (α ξ : K → ℝ) (s : S) : ℂ :=
  let η := ξ - gaussianGaugeShift τ ω₀ ω α
  (diagonalGaussianAmplitude η : ℂ) * diagonalGaussianUnitaryEntry h J ω τ η s

private theorem displacedAmplitude_hasDerivAt (τ ω₀ : ℝ) (α ξ : K → ℝ) :
    HasDerivAt (fun ω => diagonalGaussianAmplitude (ξ - gaussianGaugeShift τ ω₀ ω α))
      ((Real.sqrt τ/2 * ∑ k, α k * ξ k) * diagonalGaussianAmplitude ξ) ω₀ := by
  have hcoordinate (k : K) : HasDerivAt (fun ω => (ξ - gaussianGaugeShift τ ω₀ ω α) k)
      (-(Real.sqrt τ * α k)) ω₀ := by
    unfold gaussianGaugeShift
    have hh := ((((hasDerivAt_id ω₀).sub_const ω₀).const_mul (Real.sqrt τ)).mul_const (α k))
      |>.const_sub (ξ k)
    convert hh using 1 <;> simp [Pi.sub_apply]
  have hsq (k : K) : HasDerivAt (fun ω => ((ξ - gaussianGaugeShift τ ω₀ ω α) k)^2)
      (-(2*Real.sqrt τ)*(α k*ξ k)) ω₀ := by
    convert (hcoordinate k).pow 2 using 1
    simp [gaussianGaugeShift, Pi.sub_apply]
    ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hsq k
  have hexp := (hsum.neg.div_const 4).exp.const_mul
    (Real.sqrt ((1 / Real.sqrt (2 * Real.pi)) ^ Fintype.card K))
  unfold diagonalGaussianAmplitude
  convert hexp using 1
  have hshift : gaussianGaugeShift τ ω₀ ω₀ α = 0 := by
    funext k
    simp [gaussianGaugeShift]
  simp only [Pi.neg_apply, hshift, sub_zero, ← Finset.mul_sum]
  ring

private theorem diagonalGaussianPhase_gauge (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ ω : ℝ) (hτ : 0 ≤ τ) (α ξ : K → ℝ) (s : S) :
    diagonalGaussianPhase h J ω τ (ξ - gaussianGaugeShift τ ω₀ ω α) s =
      diagonalGaussianPhase h J ω₀ τ ξ s + (ω-ω₀)*(τ*gaugedSignal h J α s) := by
  have hsum : (∑ k, (ξ - gaussianGaugeShift τ ω₀ ω α) k * J k s) =
      (∑ k, ξ k*J k s) - (Real.sqrt τ*(ω-ω₀))*(∑ k, α k*J k s) := by
    simp only [gaussianGaugeShift, Pi.sub_apply, sub_mul, mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hs : Real.sqrt τ * ((Real.sqrt τ*(ω-ω₀))*(∑ k, α k*J k s)) =
      τ * (ω-ω₀) * (∑ k, α k*J k s) := by
    calc
      _ = (Real.sqrt τ)^2 * (ω-ω₀) * (∑ k, α k*J k s) := by ring
      _ = _ := by rw [Real.sq_sqrt hτ]
  unfold diagonalGaussianPhase gaugedSignal
  rw [hsum,mul_sub,hs]
  ring

/-- Derivative of the gauged Stinespring representative at the operating
point, at every environment coordinate. -/
theorem gaugedGaussianEntry_hasDerivAt (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ : ℝ) (hτ : 0 ≤ τ) (α ξ : K → ℝ) (s : S) :
    HasDerivAt (fun ω => gaugedGaussianEntry h J τ ω₀ ω α ξ s)
      ((((Real.sqrt τ/2 * ∑ k, α k*ξ k : ℝ) : ℂ) -
        (τ*gaugedSignal h J α s : ℝ)*Complex.I) * gaugedGaussianEntry h J τ ω₀ ω₀ α ξ s) ω₀ := by
  have hphase : HasDerivAt
      (fun ω => diagonalGaussianPhase h J ω τ (ξ - gaussianGaugeShift τ ω₀ ω α) s)
      (τ*gaugedSignal h J α s) ω₀ := by
    simp_rw [diagonalGaussianPhase_gauge h J τ ω₀ _ hτ α ξ s]
    simpa using (((hasDerivAt_id ω₀).sub_const ω₀).mul_const (τ*gaugedSignal h J α s))
      |>.const_add (diagonalGaussianPhase h J ω₀ τ ξ s)
  have ham := (displacedAmplitude_hasDerivAt τ ω₀ α ξ).ofReal_comp
  have hu := ((hphase.ofReal_comp.neg).mul_const Complex.I).cexp
  have hh := ham.mul hu
  unfold gaugedGaussianEntry diagonalGaussianUnitaryEntry
  convert hh using 1
  have hshift : gaussianGaugeShift τ ω₀ ω₀ α = 0 := by
    funext k
    simp [gaussianGaugeShift]
  simp only [Pi.neg_apply, hshift, sub_zero, Complex.ofReal_mul]
  ring

/-- Taking the reduced output of the gauged representative preserves the
channel, by translation invariance of Lebesgue measure. -/
theorem gaugedGaussian_reduced_apply (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ ω : ℝ) (hτ : 0 ≤ τ) (α : K → ℝ) (ρ : Matrix S S ℂ) (s s' : S) :
    (∫ ξ : K → ℝ, gaugedGaussianEntry h J τ ω₀ ω α ξ s * ρ s s' *
      star (gaugedGaussianEntry h J τ ω₀ ω α ξ s')) = diagonalDephasingStep h J ω τ ρ s s' := by
  let f (ξ : K → ℝ) := (diagonalGaussianDensity ξ : ℂ) *
    (diagonalGaussianUnitaryEntry h J ω τ ξ s * ρ s s' *
      star (diagonalGaussianUnitaryEntry h J ω τ ξ s'))
  let d := gaussianGaugeShift τ ω₀ ω α
  calc
    _ = ∫ ξ, f (ξ-d) := by
      apply integral_congr_ae
      filter_upwards with ξ
      unfold gaugedGaussianEntry f d
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← diagonalGaussianAmplitude_sq,
        Complex.ofReal_pow]
      ring
    _ = ∫ ξ, f ξ := integral_sub_right_eq_self f d
    _ = _ := diagonalGaussian_randomUnitary_apply h J ω τ hτ ρ s s'

/-- Squared-norm preservation for the gauged dilation, for every input vector. -/
theorem gaugedGaussian_norm_sq_integral [Fintype S] (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ ω : ℝ) (α : K → ℝ) (v : S → ℂ) :
    (∫ ξ : K → ℝ, ∑ s, ‖gaugedGaussianEntry h J τ ω₀ ω α ξ s * v s‖^2) =
      ∑ s, ‖v s‖^2 := by
  let d := gaussianGaugeShift τ ω₀ ω α
  have hpoint (ξ : K → ℝ) : (∑ s, ‖gaugedGaussianEntry h J τ ω₀ ω α ξ s * v s‖^2) =
      diagonalGaussianDensity (ξ-d) * ∑ s, ‖v s‖^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [gaugedGaussianEntry, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (diagonalGaussianAmplitude_nonneg _), norm_diagonalGaussianUnitaryEntry,
      mul_one, mul_pow, diagonalGaussianAmplitude_sq, d]
  simp_rw [hpoint]
  rw [integral_mul_const, integral_sub_right_eq_self, integral_diagonalGaussianDensity, one_mul]

/-- A representative of the gauged Gaussian dilation applied to an input vector. -/
def gaugedGaussianVector [Fintype S] (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ ω : ℝ) (α : K → ℝ) (v : EuclideanSpace ℂ S) (ξ : K → ℝ) :
    EuclideanSpace ℂ S :=
  WithLp.toLp 2 (fun s => gaugedGaussianEntry h J τ ω₀ ω α ξ s * v s)

private theorem gaugedGaussianVector_memLp [Fintype S] (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ ω : ℝ) (α : K → ℝ) (v : EuclideanSpace ℂ S) :
    MemLp (gaugedGaussianVector h J τ ω₀ ω α v) 2 volume := by
  have hc : Continuous (gaugedGaussianVector h J τ ω₀ ω α v) := by
    unfold gaugedGaussianVector
    apply (PiLp.continuous_toLp 2 (fun _ : S => ℂ)).comp
    apply continuous_pi
    intro s
    unfold gaugedGaussianEntry diagonalGaussianAmplitude diagonalGaussianUnitaryEntry
      diagonalGaussianPhase
    simp only [Pi.sub_apply]
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
  by_cases hv : v = 0
  · subst v
    have hz : gaugedGaussianVector h J τ ω₀ ω α (0 : EuclideanSpace ℂ S) = 0 := by
      funext ξ
      apply WithLp.ofLp_injective
      funext s
      exact mul_zero _
    simp [hz]
  · apply Integrable.of_integral_ne_zero
    simp only [EuclideanSpace.norm_sq_eq, gaugedGaussianVector]
    rw [gaugedGaussian_norm_sq_integral]
    rw [← EuclideanSpace.norm_sq_eq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hv)

private def gaugedGaussianLp [Fintype S] (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ ω : ℝ) (α : K → ℝ) (v : EuclideanSpace ℂ S) :
    Lp (EuclideanSpace ℂ S) 2 (volume : Measure (K → ℝ)) :=
  (gaugedGaussianVector_memLp h J τ ω₀ ω α v).toLp _

private theorem gaugedGaussianLp_ae [Fintype S] (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ ω : ℝ) (α : K → ℝ) (v : EuclideanSpace ℂ S) :
    gaugedGaussianLp h J τ ω₀ ω α v =ᵐ[volume] gaugedGaussianVector h J τ ω₀ ω α v :=
  (gaugedGaussianVector_memLp h J τ ω₀ ω α v).coeFn_toLp

/-- The translated Gaussian dilation as a complex linear isometry into the
Lebesgue square-integrable environment. -/
def gaugedGaussianIsometry [Fintype S] (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ ω : ℝ) (α : K → ℝ) :
    EuclideanSpace ℂ S →ₗᵢ[ℂ] Lp (EuclideanSpace ℂ S) 2 (volume : Measure (K → ℝ)) where
  toFun := gaugedGaussianLp h J τ ω₀ ω α
  map_add' v w := by
    apply Lp.ext
    filter_upwards [gaugedGaussianLp_ae h J τ ω₀ ω α (v+w),
      gaugedGaussianLp_ae h J τ ω₀ ω α v,
      gaugedGaussianLp_ae h J τ ω₀ ω α w,
      Lp.coeFn_add (gaugedGaussianLp h J τ ω₀ ω α v) (gaugedGaussianLp h J τ ω₀ ω α w)]
      with ξ hsum hv hw hpoint
    change gaugedGaussianLp h J τ ω₀ ω α (v+w) ξ =
      (gaugedGaussianLp h J τ ω₀ ω α v + gaugedGaussianLp h J τ ω₀ ω α w) ξ
    rw [hsum, hpoint]
    change _ = gaugedGaussianLp h J τ ω₀ ω α v ξ + gaugedGaussianLp h J τ ω₀ ω α w ξ
    rw [hv, hw]
    apply WithLp.ofLp_injective
    funext s
    exact mul_add ..
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [gaugedGaussianLp_ae h J τ ω₀ ω α (c • v),
      gaugedGaussianLp_ae h J τ ω₀ ω α v,
      Lp.coeFn_smul c (gaugedGaussianLp h J τ ω₀ ω α v)] with ξ hcv hv hpoint
    change gaugedGaussianLp h J τ ω₀ ω α (c • v) ξ = (c • gaugedGaussianLp h J τ ω₀ ω α v) ξ
    rw [hcv, hpoint]
    change _ = c • gaugedGaussianLp h J τ ω₀ ω α v ξ
    rw [hv]
    apply WithLp.ofLp_injective
    funext s
    change gaugedGaussianEntry h J τ ω₀ ω α ξ s * (c * v s) =
      c * (gaugedGaussianEntry h J τ ω₀ ω α ξ s * v s)
    ring
  norm_map' v := by
    change ‖gaugedGaussianLp h J τ ω₀ ω α v‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    apply Complex.ofReal_injective
    let w := gaugedGaussianLp h J τ ω₀ ω α v
    change ((‖w‖^2 : ℝ) : ℂ) = ((‖v‖^2 : ℝ) : ℂ)
    have ha := gaugedGaussianLp_ae h J τ ω₀ ω α v
    calc
      _ = ⟪w, w⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      _ = ∫ ξ, ⟪w ξ, w ξ⟫_ℂ := MeasureTheory.L2.inner_def w w
      _ = (↑(∫ ξ, ‖gaugedGaussianVector h J τ ω₀ ω α v ξ‖^2) : ℂ) := by
        rw [← integral_complex_ofReal]
        apply integral_congr_ae
        filter_upwards [ha] with ξ hξ
        change w ξ = _ at hξ
        rw [hξ, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      _ = _ := by
        simp only [EuclideanSpace.norm_sq_eq, gaugedGaussianVector]
        rw [gaugedGaussian_norm_sq_integral]

/-- The square-integrable dilation has the specified pointwise vector as
its representative, up to equality almost everywhere. -/
theorem gaugedGaussianIsometry_apply_ae [Fintype S] (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ ω : ℝ) (α : K → ℝ) (v : EuclideanSpace ℂ S) :
    (gaugedGaussianIsometry h J τ ω₀ ω α v :
        Lp (EuclideanSpace ℂ S) 2 (volume : Measure (K → ℝ))) =ᵐ[volume]
      gaugedGaussianVector h J τ ω₀ ω α v :=
  gaugedGaussianLp_ae h J τ ω₀ ω α v

/-- The coordinate formula for the Gaussian tangent at any parameter, with
the coordinates translated by the gauge displacement at that parameter. -/
def gaugedGaussianTangentEntry (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ t : ℝ) (α ξ : K → ℝ) (s : S) : ℂ :=
  let η := ξ - gaussianGaugeShift τ ω₀ t α
  ((((Real.sqrt τ / 2 * ∑ k, α k * η k : ℝ) : ℂ) -
    (τ * gaugedSignal h J α s : ℝ) * Complex.I) * gaugedGaussianEntry h J τ ω₀ t α ξ s)

private theorem gaugedGaussianEntry_hasDerivAt_general (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ t : ℝ) (hτ : 0 ≤ τ) (α ξ : K → ℝ) (s : S) :
    HasDerivAt (fun u => gaugedGaussianEntry h J τ ω₀ u α ξ s)
      (gaugedGaussianTangentEntry h J τ ω₀ t α ξ s) t := by
  let η := ξ - gaussianGaugeShift τ ω₀ t α
  have he (u : ℝ) : gaugedGaussianEntry h J τ ω₀ u α ξ s =
      gaugedGaussianEntry h J τ t u α η s := by
    have hh : ξ - gaussianGaugeShift τ ω₀ u α = η - gaussianGaugeShift τ t u α := by
      funext k
      dsimp [η, gaussianGaugeShift, Pi.sub_apply]
      ring
    unfold gaugedGaussianEntry
    rw [hh]
  have hd := gaugedGaussianEntry_hasDerivAt h J τ t hτ α η s
  simp_rw [← he] at hd
  exact hd

private def gaussianEnvelope (ξ : K → ℝ) : ℝ :=
  Real.exp (-(∑ k, (ξ k)^2) / 16)

private theorem integrable_gaussianEnvelope_sq :
    Integrable (fun ξ : K → ℝ => gaussianEnvelope ξ ^ 2) volume := by
  apply Integrable.of_integral_ne_zero
  have he (ξ : K → ℝ) : gaussianEnvelope ξ ^ 2 = ∏ k, Real.exp (-(1/8 : ℝ) * (ξ k)^2) := by
    unfold gaussianEnvelope
    rw [← Real.exp_nat_mul, ← Real.exp_sum]
    congr 1
    rw [← Finset.mul_sum]
    norm_num
    ring
  rw [show (fun ξ : K → ℝ => gaussianEnvelope ξ ^ 2) =
       (fun ξ => ∏ k, Real.exp (-(1/8 : ℝ) * (ξ k)^2)) from funext he,
    integral_fintype_prod_volume_eq_prod (fun (_ : K) (x : ℝ) =>
      Real.exp (-(1/8 : ℝ) * x^2))]
  simp_rw [integral_gaussian]
  positivity

private def gaussianTangentBound (h : S → ℝ) (J : K → S → ℝ) (τ : ℝ)
    (α : K → ℝ) (s : S) : ℝ :=
  let M := ∑ k, (Real.sqrt τ * α k)^2
  Real.sqrt ((1 / Real.sqrt (2 * Real.pi)) ^ Fintype.card K) *
    (M / 4 + |τ * gaugedSignal h J α s| + 2) * Real.exp (M / 8)

private theorem gaussianTangentBound_nonneg (h : S → ℝ) (J : K → S → ℝ) (τ : ℝ)
    (α : K → ℝ) (s : S) : 0 ≤ gaussianTangentBound h J τ α s := by
  unfold gaussianTangentBound
  dsimp
  positivity

private theorem gaugedGaussianTangentEntry_bound (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ t : ℝ) (α ξ : K → ℝ) (s : S) (ht : |t-ω₀| ≤ 1) :
    ‖gaugedGaussianTangentEntry h J τ ω₀ t α ξ s‖ ≤
      gaussianTangentBound h J τ α s * gaussianEnvelope ξ := by
  let c (k : K) := Real.sqrt τ * α k
  let M : ℝ := ∑ k, c k ^ 2
  let η := ξ - gaussianGaugeShift τ ω₀ t α
  let a : ℝ := ∑ k, η k ^ 2
  let b : ℝ := ∑ k, ξ k ^ 2
  let l := |τ * gaugedSignal h J α s|
  let p := Real.sqrt ((1 / Real.sqrt (2 * Real.pi)) ^ Fintype.card K)
  have hη (k : K) : η k = ξ k - (t-ω₀)*c k := by
    simp only [η, Pi.sub_apply, gaussianGaugeShift, c]
    ring
  have hd (k : K) : ((t-ω₀)*c k)^2 ≤ c k ^ 2 := by
    have hb := pow_le_pow_left₀ (abs_nonneg (t-ω₀)) ht 2
    rw [sq_abs, one_pow] at hb
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hb
  have hab : b / 2 - M ≤ a := by
    change (∑ k, ξ k ^ 2) / 2 - (∑ k, c k ^ 2) ≤ ∑ k, η k ^ 2
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hη]
    nlinarith [hd k, sq_nonneg (ξ k - 2*((t-ω₀)*c k))]
  have hbnd : |Real.sqrt τ / 2 * ∑ k, α k * η k| ≤ (M+a)/4 := by
    have hs : Real.sqrt τ / 2 * (∑ k, α k * η k) = (∑ k, c k * η k)/2 := by
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by dsimp [c]; ring
    rw [hs, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_le_iff₀ (by norm_num)]
    have hs' : |∑ k, c k * η k| ≤ (M+a)/2 := by
      calc
        _ ≤ ∑ k, |c k * η k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k, (c k ^ 2 + η k ^ 2)/2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          nlinarith [sq_nonneg (|c k|-|η k|), sq_abs (c k), sq_abs (η k)]
        _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib]
    linarith
  have hcoef : ‖(((Real.sqrt τ / 2 * ∑ k, α k * η k : ℝ) : ℂ) -
      (τ*gaugedSignal h J α s : ℝ) * Complex.I)‖ ≤ (M+a)/4 + l := by
    let x : ℝ := Real.sqrt τ / 2 * ∑ k, α k * η k
    let y : ℝ := τ * gaugedSignal h J α s
    change ‖(x : ℂ) - (y : ℂ)*Complex.I‖ ≤ _
    calc
      _ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ)*Complex.I‖ := norm_sub_le _ _
      _ = |x| + l := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ _ := add_le_add hbnd le_rfl
  have ha : 0 ≤ a := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hMl : 0 ≤ M/4+l := by dsimp [M,l]; positivity
  have hpoly : (M+a)/4 + l ≤ (M/4+l+2) * Real.exp (a/8) := by
    have he := Real.add_one_le_exp (a/8)
    have he' : 1 ≤ Real.exp (a/8) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left he' hMl]
  have hnorm : ‖gaugedGaussianEntry h J τ ω₀ t α ξ s‖ = p * Real.exp (-a/4) := by
    unfold gaugedGaussianEntry
    rw [norm_mul, norm_diagonalGaussianUnitaryEntry, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (diagonalGaussianAmplitude_nonneg _)]
    rfl
  unfold gaugedGaussianTangentEntry
  change ‖_ * gaugedGaussianEntry h J τ ω₀ t α ξ s‖ ≤ _
  rw [norm_mul, hnorm]
  calc
    _ ≤ ((M+a)/4+l) * (p * Real.exp (-a/4)) :=
      mul_le_mul_of_nonneg_right hcoef (by dsimp [p]; positivity)
    _ ≤ ((M/4+l+2)*Real.exp (a/8)) * (p * Real.exp (-a/4)) :=
      mul_le_mul_of_nonneg_right hpoly (by dsimp [p]; positivity)
    _ = (p*(M/4+l+2)) * Real.exp (-a/8) := by
      rw [show -a/8 = a/8 + (-a/4) by ring, Real.exp_add]
      ring
    _ ≤ (p*(M/4+l+2)) * Real.exp (M/8-b/16) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by
        have hp : 0 ≤ p := Real.sqrt_nonneg _
        positivity)
    _ = _ := by
      change (p*(M/4+l+2))*Real.exp (M/8-b/16) =
        (p*(M/4+l+2)*Real.exp (M/8))*Real.exp (-b/16)
      rw [sub_eq_add_neg, Real.exp_add]
      ring

/-- The representative of the derivative of the translated Gaussian
dilation, applied to a probe vector. -/
def gaugedGaussianTangentVector [Fintype S] (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ t : ℝ) (α : K → ℝ) (v : EuclideanSpace ℂ S) (ξ : K → ℝ) :
    EuclideanSpace ℂ S :=
  WithLp.toLp 2 (fun s => gaugedGaussianTangentEntry h J τ ω₀ t α ξ s * v s)

/-- Strong (L^2) differentiation of the Gaussian Stinespring isometry,
with the exact translated-coordinate tangent as its representative. -/
theorem gaugedGaussianIsometry_hasDerivAt [Fintype S] (h : S → ℝ) (J : K → S → ℝ)
    (τ ω₀ : ℝ) (hτ : 0 ≤ τ) (α : K → ℝ) (v : EuclideanSpace ℂ S) :
    ∃ w : Lp (EuclideanSpace ℂ S) 2 (volume : Measure (K → ℝ)),
      w =ᵐ[volume] gaugedGaussianTangentVector h J τ ω₀ ω₀ α v ∧
      HasDerivAt (fun t => gaugedGaussianIsometry h J τ ω₀ t α v) w ω₀ := by
  let C := Real.sqrt (∑ s, (gaussianTangentBound h J τ α s * ‖v s‖)^2)
  refine hasDerivAt_L2_of_envelope ω₀ (gaugedGaussianVector h J τ ω₀ · α v)
    (gaugedGaussianTangentVector h J τ ω₀ · α v)
    (fun t => gaugedGaussianIsometry h J τ ω₀ t α v)
    (fun t => gaugedGaussianIsometry_apply_ae h J τ ω₀ t α v)
    ?_ (fun ξ => C * gaussianEnvelope ξ) ?_ ?_ ?_
  · have hC : Continuous (gaugedGaussianTangentVector h J τ ω₀ ω₀ α v) := by
      unfold gaugedGaussianTangentVector
      apply (PiLp.continuous_toLp 2 (fun _ : S => ℂ)).comp
      apply continuous_pi
      intro s
      unfold gaugedGaussianTangentEntry gaugedGaussianEntry diagonalGaussianAmplitude
        diagonalGaussianUnitaryEntry diagonalGaussianPhase
      simp only [Pi.sub_apply]
      fun_prop
    exact hC.aestronglyMeasurable
  · simp_rw [mul_pow]
    exact integrable_gaussianEnvelope_sq.const_mul _
  · intro t ξ
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : S => ℂ)).symm.toContinuousLinearMap
    have hd : HasDerivAt (fun u s => gaugedGaussianEntry h J τ ω₀ u α ξ s * v s)
        (fun s => gaugedGaussianTangentEntry h J τ ω₀ t α ξ s * v s) t :=
      hasDerivAt_pi.mpr (fun s =>
        (gaugedGaussianEntry_hasDerivAt_general h J τ ω₀ t hτ α ξ s).mul_const (v s))
    exact L.hasFDerivAt.comp_hasDerivAt t hd
  · intro t ht ξ
    have ht' : |t-ω₀| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hC : 0 ≤ C := Real.sqrt_nonneg _
    have he : 0 ≤ gaussianEnvelope ξ := Real.exp_nonneg _
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC he)).mp
    unfold gaugedGaussianTangentVector
    dsimp only [C]
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity), Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    have hs := mul_le_mul_of_nonneg_right
      (gaugedGaussianTangentEntry_bound h J τ ω₀ t α ξ s ht') (norm_nonneg (v s))
    simp only [norm_mul]
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity) _ 2
    convert hs using 1 <;> ring

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
