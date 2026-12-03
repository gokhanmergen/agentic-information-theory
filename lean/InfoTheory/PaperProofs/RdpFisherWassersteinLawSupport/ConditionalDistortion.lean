import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.Real.Sqrt

open MeasureTheory
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

private theorem conditional_scalar_distortion {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (μ : @Measure Ω m₀) [IsProbabilityMeasure μ] (X Y : Ω → ℝ)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (hyM : AEStronglyMeasurable[m] Y μ) :
    let M := μ[X | m]
    (∫ z, (X z-Y z)^2 ∂μ) = (∫ z, (X z-M z)^2 ∂μ) + ∫ z, (M z-Y z)^2 ∂μ := by
  dsimp only
  let M := μ[X | m]
  let A := X-M
  let B := M-Y
  have hM : MemLp M 2 μ := hx.condExp (by norm_num)
  have iX : Integrable X μ := memLp_one_iff_integrable.mp (hx.mono_exponent (by norm_num))
  have iM : Integrable M μ := integrable_condExp
  have hMs : StronglyMeasurable[m] M := stronglyMeasurable_condExp
  have hA : MemLp A 2 μ := hx.sub hM
  have hB : MemLp B 2 μ := hM.sub hy
  have hBm : AEStronglyMeasurable[m] B μ :=
    hMs.aestronglyMeasurable.sub hyM
  have hAZ : μ[A | m] =ᵐ[μ] (0 : Ω → ℝ) := by
    have h := condExp_sub iX iM m
    change μ[A | m] =ᵐ[μ] M-μ[M | m] at h
    rw [condExp_of_stronglyMeasurable (μ := μ) hm hMs iM] at h
    simpa only [sub_self] using h
  have hAB : Integrable (A*B) μ := hA.integrable_mul hB
  have hpull := condExp_mul_of_aestronglyMeasurable_right hBm hAB
    (memLp_one_iff_integrable.mp (hA.mono_exponent (by norm_num)))
  have hzero : (∫ z, A z*B z ∂μ) = 0 := by
    calc
      _ = ∫ z, μ[A*B | m] z ∂μ := (integral_condExp hm).symm
      _ = ∫ z, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hpull,hAZ] with z h₁ h₂
        rw [h₁]
        simp [h₂]
      _ = _ := by simp
  have ha : Integrable (fun z => A z^2) μ := hA.integrable_sq
  have hb : Integrable (fun z => B z^2) μ := hB.integrable_sq
  have hab : Integrable (fun z => 2*(A z*B z)) μ := hAB.const_mul 2
  have hsum := integral_add (ha.add hab) hb
  have hsum' := integral_add ha hab
  have hpt (z : Ω) : (X z-Y z)^2 = A z^2 + 2*(A z*B z) + B z^2 := by
    dsimp only [A,B,Pi.sub_apply]
    ring
  simp only [Pi.add_apply] at hsum
  simp_rw [hpt]
  rw [hsum, hsum', integral_const_mul, hzero, mul_zero, add_zero]
  rfl

/-- The posterior-mean Pythagorean identity in the finite Euclidean
coordinate model of the rate-distortion-perception law. The total
distortion is the sum of conditional residual and marginal displacement
energies for the same source and reconstruction. -/
theorem conditional_distortion_decomposition {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {ι : Type*} [Fintype ι] (μ : @Measure Ω m₀) [IsProbabilityMeasure μ]
    (X Y : Ω → ι → ℝ)
    (hx : ∀ i, MemLp (fun z => X z i) 2 μ)
    (hy : ∀ i, MemLp (fun z => Y z i) 2 μ)
    (hyM : ∀ i, AEStronglyMeasurable[m] (fun z => Y z i) μ) :
    let M (z : Ω) (i : ι) := μ[(fun x => X x i) | m] z
    (∑ i, ∫ z, (X z i-Y z i)^2 ∂μ) =
      (∑ i, ∫ z, (X z i-M z i)^2 ∂μ) + ∑ i, ∫ z, (M z i-Y z i)^2 ∂μ := by
  let M (z : Ω) (i : ι) := μ[(fun x => X x i) | m] z
  change (∑ i, ∫ z, (X z i-Y z i)^2 ∂μ) =
    (∑ i, ∫ z, (X z i-M z i)^2 ∂μ) + ∑ i, ∫ z, (M z i-Y z i)^2 ∂μ
  calc
    _ = ∑ i, ((∫ z, (X z i-M z i)^2 ∂μ) + (∫ z, (M z i-Y z i)^2 ∂μ)) :=
      Finset.sum_congr rfl fun i _ => conditional_scalar_distortion (m₀ := m₀) (m := m)
        hm μ (fun z => X z i) (fun z => Y z i) (hx i) (hy i) (hyM i)
    _ = _ := Finset.sum_add_distrib

variable {ι : Type*} [Fintype ι]

/-- Squared Euclidean distance written in finite coordinates. -/
def squaredError (x y : ι → ℝ) : ℝ := ∑ i, (x i-y i)^2

/-- The reconstruction's sigma algebra is the one used in the conditional
mean in Lemma 3. Each coordinate is a real conditional expectation. -/
def reconstructionPosteriorMean (μ : @Measure Ω m₀) (X Y : Ω → ι → ℝ) (z : Ω) (i : ι) : ℝ :=
  μ[(fun x => X x i) | MeasurableSpace.comap Y inferInstance] z

omit [Fintype ι] in
private theorem posterior_memLp (μ : @Measure Ω m₀) (X Y : Ω → ι → ℝ)
    (hx : ∀ i, MemLp (fun z => X z i) 2 μ) (i : ι) :
    MemLp (fun z => reconstructionPosteriorMean μ X Y z i) 2 μ :=
  (hx i).condExp (by norm_num)

omit [Fintype ι] in
private theorem posterior_measurable (μ : @Measure Ω m₀) (X Y : Ω → ι → ℝ)
    (hY : Measurable Y) : Measurable (reconstructionPosteriorMean μ X Y) := by
  apply measurable_pi_iff.mpr
  intro i
  have h : StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
      (fun z => reconstructionPosteriorMean μ X Y z i) := stronglyMeasurable_condExp
  exact h.measurable.mono hY.comap_le le_rfl

private theorem integral_squaredError_eq_sum (μ : @Measure Ω m₀) (X Y : Ω → ι → ℝ)
    (hx : ∀ i, MemLp (fun z => X z i) 2 μ) (hy : ∀ i, MemLp (fun z => Y z i) 2 μ) :
    (∫ z, squaredError (X z) (Y z) ∂μ) = ∑ i, ∫ z, (X z i-Y z i)^2 ∂μ := by
  unfold squaredError
  exact integral_finsetSum Finset.univ fun i _ => ((hx i).sub (hy i)).integrable_sq

/-- Conditional orthogonality for the actual reconstruction sigma algebra
in the information–transport lemma. -/
theorem reconstruction_distortion_decomposition (μ : @Measure Ω m₀) [IsProbabilityMeasure μ]
    (X Y : Ω → ι → ℝ) (hY : Measurable Y)
    (hx : ∀ i, MemLp (fun z => X z i) 2 μ) (hy : ∀ i, MemLp (fun z => Y z i) 2 μ) :
    let M := reconstructionPosteriorMean μ X Y
    (∫ z, squaredError (X z) (Y z) ∂μ) =
      (∫ z, squaredError (X z) (M z) ∂μ) + ∫ z, squaredError (M z) (Y z) ∂μ := by
  let M := reconstructionPosteriorMean μ X Y
  have hyM (i : ι) : AEStronglyMeasurable[MeasurableSpace.comap Y inferInstance]
      (fun z => Y z i) μ :=
    ((measurable_pi_apply i).comp (comap_measurable Y)).stronglyMeasurable.aestronglyMeasurable
  change (∫ z, squaredError (X z) (Y z) ∂μ) =
    (∫ z, squaredError (X z) (M z) ∂μ) + ∫ z, squaredError (M z) (Y z) ∂μ
  rw [integral_squaredError_eq_sum μ X Y hx hy,
    integral_squaredError_eq_sum μ X M hx (posterior_memLp μ X Y hx),
    integral_squaredError_eq_sum μ M Y (posterior_memLp μ X Y hx) hy]
  exact conditional_distortion_decomposition (m₀ := m₀)
    (m := MeasurableSpace.comap Y inferInstance) hY.comap_le μ X Y hx hy hyM

/-- The exact scaled residual moment in Lemma 3, with the same dimension,
distortion parameter, and conditional bias as in the manuscript. -/
theorem scaled_reconstruction_residual_moment (μ : @Measure Ω m₀) [IsProbabilityMeasure μ]
    (X Y : Ω → ι → ℝ) (hY : Measurable Y)
    (hx : ∀ i, MemLp (fun z => X z i) 2 μ) (hy : ∀ i, MemLp (fun z => Y z i) 2 μ)
    {D : ℝ} (hD : 0 < D) :
    let d : ℝ := Fintype.card ι
    let M := reconstructionPosteriorMean μ X Y
    let Z (z : Ω) (i : ι) := Real.sqrt (d/D) * (X z i-M z i)
    (∫ z, squaredError (Z z) 0 ∂μ) / 2 =
      d/(2*D) * ((∫ z, squaredError (X z) (Y z) ∂μ) - ∫ z, squaredError (M z) (Y z) ∂μ) := by
  dsimp only
  let M := reconstructionPosteriorMean μ X Y
  let d : ℝ := Fintype.card ι
  have hs : Real.sqrt (d/D)^2 = d/D := Real.sq_sqrt (by dsimp [d]; positivity)
  have he (z : Ω) : squaredError (fun i => Real.sqrt (d/D) * (X z i-M z i)) 0 =
      (d/D) * squaredError (X z) (M z) := by
    simp only [squaredError, Pi.zero_apply, sub_zero, mul_pow, hs, Finset.mul_sum]
  change (∫ z, squaredError (fun i => Real.sqrt (d/D) * (X z i-M z i)) 0 ∂μ) / 2 =
    d/(2*D) * ((∫ z, squaredError (X z) (Y z) ∂μ) - ∫ z, squaredError (M z) (Y z) ∂μ)
  simp_rw [he]
  rw [integral_const_mul, reconstruction_distortion_decomposition μ X Y hY hx hy,
    add_sub_cancel_right]
  ring

private theorem squaredError_nonneg (x y : ι → ℝ) : 0 ≤ squaredError x y :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i - y i)

private theorem integrable_squaredError (μ : @Measure Ω m₀) (X Y : Ω → ι → ℝ)
    (hx : ∀ i, MemLp (fun z => X z i) 2 μ) (hy : ∀ i, MemLp (fun z => Y z i) 2 μ) :
    Integrable (fun z => squaredError (X z) (Y z)) μ := by
  unfold squaredError
  exact integrable_finsetSum Finset.univ fun i _ => ((hx i).sub (hy i)).integrable_sq

/-- The squared Wasserstein transport cost, as the infimum of the nonnegative
Euclidean quadratic costs over probability couplings with the prescribed
marginals. This formulation also allows infinite costs. -/
def squaredWassersteinCost (source target : Measure (ι → ℝ)) : ℝ≥0∞ :=
  ⨅ π : {π : Measure ((ι → ℝ) × (ι → ℝ)) //
    IsProbabilityMeasure π ∧ π.map Prod.fst = source ∧ π.map Prod.snd = target},
      ∫⁻ p, ENNReal.ofReal (squaredError p.1 p.2) ∂π.val

/-- The posterior mean and reconstruction give a feasible transport plan.
This is the (B^2 ge W_2^2(P_M,P_{\widehat X})) step in Lemma 3. -/
theorem squaredWassersteinCost_le_reconstruction_bias
    (μ : @Measure Ω m₀) [IsProbabilityMeasure μ] (X Y : Ω → ι → ℝ) (hY : Measurable Y)
    (hx : ∀ i, MemLp (fun z => X z i) 2 μ) (hy : ∀ i, MemLp (fun z => Y z i) 2 μ) :
    let M := reconstructionPosteriorMean μ X Y
    (squaredWassersteinCost (μ.map M) (μ.map Y)).toReal ≤
      ∫ z, squaredError (M z) (Y z) ∂μ := by
  let M := reconstructionPosteriorMean μ X Y
  let j (z : Ω) := (M z, Y z)
  let joint := μ.map j
  have hj : Measurable j := (posterior_measurable μ X Y hY).prodMk hY
  have hprob : IsProbabilityMeasure joint :=
    (Measure.isProbabilityMeasure_map_iff (μ := μ) hj.aemeasurable).mpr inferInstance
  have hfirst : joint.map Prod.fst = μ.map M := Measure.map_map measurable_fst hj
  have hsecond : joint.map Prod.snd = μ.map Y := Measure.map_map measurable_snd hj
  have hcost : Measurable (fun p : (ι → ℝ) × (ι → ℝ) => ENNReal.ofReal (squaredError p.1 p.2)) := by
    apply ENNReal.measurable_ofReal.comp
    unfold squaredError
    exact Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd)).pow_const 2
  have hb : (∫ z, squaredError (M z) (Y z) ∂μ) ≥ 0 :=
    integral_nonneg fun z => squaredError_nonneg (M z) (Y z)
  have hbound : squaredWassersteinCost (μ.map M) (μ.map Y) ≤
      ENNReal.ofReal (∫ z, squaredError (M z) (Y z) ∂μ) := by
    unfold squaredWassersteinCost
    refine le_trans (iInf_le _ ⟨joint, hprob, hfirst, hsecond⟩) ?_
    change (∫⁻ p, ENNReal.ofReal (squaredError p.1 p.2) ∂(μ.map j)) ≤ _
    rw [lintegral_map hcost hj]
    exact (ofReal_integral_eq_lintegral_ofReal
      (integrable_squaredError μ M Y (posterior_memLp μ X Y hx) hy)
      (Filter.Eventually.of_forall fun z => squaredError_nonneg (M z) (Y z))).ge
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rwa [ENNReal.toReal_ofReal hb] at hreal

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
