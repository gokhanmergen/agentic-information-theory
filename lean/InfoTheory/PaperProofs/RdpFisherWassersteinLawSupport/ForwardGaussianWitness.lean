import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianEntropy
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.NearInfimalConverse
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Deterministic post-processing of the forward Gaussian observation

The witness has the actual source marginal and finite mutual information.
The distortion and perception estimates are expressed for its actual
law, so the witness can be inserted in the rate infimum.
-/

open MeasureTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

/-- Joint source and reconstruction law of a deterministic Gaussian-channel decoder. -/
def forwardGaussianWitness (ξ : Measure (Coordinates d)) (t : ℝ) (m : Coordinates d → Coordinates d) :
    Measure (Coordinates d × Coordinates d) :=
  (forwardGaussianJoint ξ t).map (Prod.map id m)

theorem forwardGaussianWitness_fst (ξ : Measure (Coordinates d)) (t : ℝ)
    {m : Coordinates d → Coordinates d} (hm : Measurable m) :
    (forwardGaussianWitness ξ t m).map Prod.fst = ξ := by
  rw [forwardGaussianWitness, Measure.map_map measurable_fst (measurable_id.prodMap hm)]
  exact forwardGaussianJoint_fst ξ t

theorem forwardGaussianWitness_snd (ξ : Measure (Coordinates d)) (t : ℝ)
    {m : Coordinates d → Coordinates d} (hm : Measurable m) :
    (forwardGaussianWitness ξ t m).map Prod.snd = (forwardGaussianLaw ξ t).map m := by
  rw [forwardGaussianWitness, Measure.map_map measurable_snd (measurable_id.prodMap hm),
    forwardGaussianLaw, Measure.map_map hm measurable_snd]
  rfl

private theorem klDiv_prod_swap (μ ν : Measure (Coordinates d × Coordinates d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map Prod.swap) (ν.map Prod.swap) = klDiv μ ν := by
  have hswap : Measurable (Prod.swap : Coordinates d × Coordinates d → _) := measurable_swap
  refine le_antisymm (klDiv_map_le μ ν hswap) ?_
  have h := klDiv_map_le (μ.map Prod.swap) (ν.map Prod.swap) hswap
  simpa only [Measure.map_map hswap hswap, Prod.swap_swap_eq, Measure.map_id] using h

/-- Data processing in the joint orientation used by the constrained rate infimum. -/
theorem forwardGaussianWitness_information_le (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (t : ℝ) {m : Coordinates d → Coordinates d} (hm : Measurable m) :
    let π := forwardGaussianWitness ξ t m
    klDiv (π.map (fun p => (p.2, p.1))) ((π.map Prod.snd).prod ξ) ≤
      forwardGaussianInformation ξ t := by
  let μ := forwardGaussianJoint ξ t
  let ν := forwardGaussianLaw ξ t
  let π := forwardGaussianWitness ξ t m
  letI : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMap hm).aemeasurable).mpr inferInstance
  change klDiv (π.map Prod.swap) ((π.map Prod.snd).prod ξ) ≤ klDiv μ (ξ.prod ν)
  have hmap : (ξ.prod ν).map (Prod.map id m) = ξ.prod (ν.map m) := by
    simpa only [Measure.map_id] using (Measure.map_prod_map ξ ν measurable_id hm).symm
  have hswap : (ξ.prod (ν.map m)).map Prod.swap = (ν.map m).prod ξ := Measure.prod_swap
  rw [forwardGaussianWitness_snd ξ t hm, ← hswap, klDiv_prod_swap, ← hmap]
  exact klDiv_map_le μ (ξ.prod ν) (measurable_id.prodMap hm)

/-- The exact distortion split, conditioned on the raw noisy observation
that is common to both reconstruction maps. -/
theorem forwardGaussianWitness_distortion (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    (t : ℝ) {m : Coordinates d → Coordinates d} (hm : Measurable m)
    (hm₂ : ∀ i, MemLp (fun y => m y i) 2 (forwardGaussianLaw ξ t)) :
    (∫ p, squaredError p.1 p.2 ∂(forwardGaussianWitness ξ t m)) = forwardGaussianMMSE ξ t +
      ∫ p, squaredError (reconstructionPosteriorMean (forwardGaussianJoint ξ t) Prod.fst Prod.snd p)
        (m p.2) ∂(forwardGaussianJoint ξ t) := by
  let μ := forwardGaussianJoint ξ t
  let M := reconstructionPosteriorMean μ Prod.fst Prod.snd
  let X : Coordinates d × Coordinates d → Coordinates d := Prod.fst
  let Y (p : Coordinates d × Coordinates d) := m p.2
  have hx (i : Fin d) : MemLp (fun p => X p i) 2 μ := (forwardGaussianJoint_memLp ξ hξ t i).1
  have hy (i : Fin d) : MemLp (fun p => Y p i) 2 μ := (hm₂ i).comp_of_map measurable_snd.aemeasurable
  have hme (i : Fin d) : AEStronglyMeasurable[MeasurableSpace.comap Prod.snd inferInstance]
      (fun p => Y p i) μ :=
    (((measurable_pi_apply i).comp hm).comp (comap_measurable Prod.snd)).aestronglyMeasurable
  have hM (i : Fin d) : MemLp (fun p => M p i) 2 μ := (hx i).condExp (by norm_num)
  have hh := conditional_distortion_decomposition measurable_snd.comap_le μ X Y hx hy hme
  have hMeas : Measurable (fun p : Coordinates d × Coordinates d => squaredError p.1 p.2) := by
    unfold squaredError
    exact Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd)).pow_const 2
  rw [forwardGaussianWitness, integral_map (measurable_id.prodMap hm).aemeasurable hMeas.aestronglyMeasurable]
  change (∫ p, squaredError (X p) (Y p) ∂μ) = (∫ p, squaredError (X p) (M p) ∂μ) +
    ∫ p, squaredError (M p) (Y p) ∂μ
  unfold squaredError
  have hxy (i : Fin d) : Integrable (fun p => (X p i - Y p i)^2) μ :=
    ((hx i).sub (hy i)).integrable_sq
  have hxM (i : Fin d) : Integrable (fun p => (X p i - M p i)^2) μ :=
    ((hx i).sub (hM i)).integrable_sq
  have hMy (i : Fin d) : Integrable (fun p => (M p i - Y p i)^2) μ :=
    ((hM i).sub (hy i)).integrable_sq
  rw [integral_finsetSum _ (fun i _ => hxy i), integral_finsetSum _ (fun i _ => hxM i),
    integral_finsetSum _ (fun i _ => hMy i)]
  exact hh

/-- A map transporting the observation back to the source gives the
coupling used to bound the perception of a post-processed reconstruction. -/
theorem forwardGaussianWitness_perception_le (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (t : ℝ) {T m : Coordinates d → Coordinates d} (hT : Measurable T) (hm : Measurable m)
    (hmap : (forwardGaussianLaw ξ t).map T = ξ) :
    squaredWassersteinCost ξ ((forwardGaussianWitness ξ t m).map Prod.snd) ≤
      ∫⁻ y, ENNReal.ofReal (squaredError (T y) (m y)) ∂(forwardGaussianLaw ξ t) := by
  let ν := forwardGaussianLaw ξ t
  let F (y : Coordinates d) := (T y, m y)
  have hf : Measurable F := hT.prodMk hm
  let π := ν.map F
  have hprob : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hfst : π.map Prod.fst = ξ := (Measure.map_map measurable_fst hf).trans hmap
  have hsnd : π.map Prod.snd = ν.map m := Measure.map_map measurable_snd hf
  have hme : Measurable (fun p : Coordinates d × Coordinates d =>
      ENNReal.ofReal (squaredError p.1 p.2)) := by
    apply ENNReal.measurable_ofReal.comp
    unfold squaredError
    exact Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd)).pow_const 2
  rw [forwardGaussianWitness_snd ξ t hm]
  let c (p : {π : Measure (Coordinates d × Coordinates d) //
      IsProbabilityMeasure π ∧ π.map Prod.fst = ξ ∧ π.map Prod.snd = ν.map m}) :=
    ∫⁻ z, ENNReal.ofReal (squaredError z.1 z.2) ∂p.val
  calc
    _ ≤ c ⟨π, hprob, hfst, hsnd⟩ := iInf_le c _
    _ = _ := lintegral_map hme hf

/-- The deterministic Tweedie reconstruction as a function of the observation. -/
def forwardGaussianPosteriorMap (ξ : Measure (Coordinates d)) (t : ℝ) (y : Coordinates d) :
    Coordinates d :=
  y + t • forwardGaussianScore ξ t y

theorem forwardGaussianPosteriorMap_measurable (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) {t : ℝ} (ht : 0 < t) :
    Measurable (forwardGaussianPosteriorMap ξ t) := by
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun y => y i + t * forwardGaussianScore ξ t y i)
  exact (measurable_pi_apply i).add
    (((measurable_pi_apply i).comp (forwardGaussianScore_measurable ξ hξ ht)).const_mul t)

/-- A linear interpolation between the source-return map and the forward
posterior mean. -/
def forwardGaussianInterpolant (ξ : Measure (Coordinates d)) (t a : ℝ)
    (T : Coordinates d → Coordinates d) (y : Coordinates d) : Coordinates d :=
  (1 - a) • T y + a • forwardGaussianPosteriorMap ξ t y

/-- The squared disagreement between the two reconstructions of the
same observation, evaluated under its true law. -/
def forwardGaussianTransportBias (ξ : Measure (Coordinates d)) (t : ℝ)
    (T : Coordinates d → Coordinates d) : ℝ :=
  ∫ y, squaredError (T y) (forwardGaussianPosteriorMap ξ t y) ∂forwardGaussianLaw ξ t

theorem forwardGaussianPosteriorMap_memLp (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) {t : ℝ} (ht : 0 < t) (i : Fin d) :
    MemLp (fun y => forwardGaussianPosteriorMap ξ t y i) 2 (forwardGaussianLaw ξ t) := by
  let μ := forwardGaussianJoint ξ t
  let M := reconstructionPosteriorMean μ Prod.fst Prod.snd
  let m := forwardGaussianPosteriorMap ξ t
  have hme : Measurable m := forwardGaussianPosteriorMap_measurable ξ hξ ht
  have hM : MemLp (fun p => M p i) 2 μ :=
    ((forwardGaussianJoint_memLp ξ hξ t i).1).condExp (by norm_num)
  have he : (fun p => M p i) =ᵐ[μ] fun p => m p.2 i :=
    (forwardGaussianPosterior_ae_tweedie ξ hξ ht).mono fun p hp => congrFun hp i
  exact (memLp_map_measure_iff ((measurable_pi_apply i).comp hme).aestronglyMeasurable
    measurable_snd.aemeasurable).mpr (hM.ae_eq he)

/-- Both exact distortion terms and the perception bound for the
manuscript's interpolating Gaussian reconstruction. -/
theorem forwardGaussianInterpolant_costs (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) {t : ℝ} (ht : 0 < t) (a : ℝ)
    {T : Coordinates d → Coordinates d} (hT : Measurable T)
    (hmap : (forwardGaussianLaw ξ t).map T = ξ) :
    let m := forwardGaussianInterpolant ξ t a T
    let π := forwardGaussianWitness ξ t m
    let Q := forwardGaussianTransportBias ξ t T
    (∫ p, squaredError p.1 p.2 ∂π) = forwardGaussianMMSE ξ t + (1-a)^2 * Q ∧
      squaredWassersteinCost ξ (π.map Prod.snd) ≤ ENNReal.ofReal (a^2 * Q) := by
  let ν := forwardGaussianLaw ξ t
  let μ := forwardGaussianJoint ξ t
  let M := forwardGaussianPosteriorMap ξ t
  let m := forwardGaussianInterpolant ξ t a T
  let Q := forwardGaussianTransportBias ξ t T
  have hM : Measurable M := forwardGaussianPosteriorMap_measurable ξ hξ ht
  have hm : Measurable m := by
    apply measurable_pi_iff.mpr
    intro i
    change Measurable (fun y => (1-a) * T y i + a * M y i)
    exact (((measurable_pi_apply i).comp hT).const_mul (1-a)).add
      (((measurable_pi_apply i).comp hM).const_mul a)
  have hT₂ (i : Fin d) : MemLp (fun y => T y i) 2 ν := by
    apply (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hT.aemeasurable).mp
    rw [hmap]
    exact hξ i
  have hM₂ (i : Fin d) : MemLp (fun y => M y i) 2 ν := forwardGaussianPosteriorMap_memLp ξ hξ ht i
  have hm₂ (i : Fin d) : MemLp (fun y => m y i) 2 ν :=
    ((hT₂ i).const_mul (1-a)).add ((hM₂ i).const_mul a)
  have hTMono (y : Coordinates d) : squaredError (T y) (m y) = a^2 * squaredError (T y) (M y) := by
    unfold squaredError
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (T y i - ((1-a) * T y i + a * M y i)) ^ 2 = a^2 * (T y i - M y i)^2
    ring
  have hMMono (y : Coordinates d) :
      squaredError (M y) (m y) = (1-a)^2 * squaredError (T y) (M y) := by
    unfold squaredError
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (M y i - ((1-a) * T y i + a * M y i)) ^ 2 = (1-a)^2 * (T y i - M y i)^2
    ring
  have hQ (y : Coordinates d) : 0 ≤ squaredError (T y) (M y) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQm : Measurable (fun y => squaredError (T y) (M y)) := by
    unfold squaredError
    exact Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp hT).sub ((measurable_pi_apply i).comp hM)).pow_const 2
  have hQ₁ : Integrable (fun y => squaredError (T y) (M y)) ν :=
    integrable_finsetSum _ fun i _ => ((hT₂ i).sub (hM₂ i)).integrable_sq
  constructor
  · rw [forwardGaussianWitness_distortion ξ hξ t hm hm₂]
    congr 1
    calc
      _ = ∫ p, (1-a)^2 * squaredError (T p.2) (M p.2) ∂μ :=
        integral_congr_ae ((forwardGaussianPosterior_ae_tweedie ξ hξ ht).mono fun p hp => by
          change reconstructionPosteriorMean μ Prod.fst Prod.snd p = M p.2 at hp
          rw [hp, hMMono])
      _ = (1-a)^2 * Q := by
        rw [integral_const_mul]
        change (1-a)^2 * (∫ p, squaredError (T p.2) (M p.2) ∂μ) =
          (1-a)^2 * (∫ y, squaredError (T y) (M y) ∂(μ.map Prod.snd))
        rw [integral_map measurable_snd.aemeasurable hQm.aestronglyMeasurable]
  · refine (forwardGaussianWitness_perception_le ξ t hT hm hmap).trans_eq ?_
    simp_rw [hTMono]
    rw [← ofReal_integral_eq_lintegral_ofReal (hQ₁.const_mul (a^2))
      (ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (hQ y)), integral_const_mul]
    rfl

/-- The actual distortion of a joint law bounds the squared transport
cost of its marginals. This makes a perception budget of `D` redundant
for a distortion budget of `D`. -/
theorem squaredWassersteinCost_le_joint_distortion (π : Measure (Coordinates d × Coordinates d))
    [IsProbabilityMeasure π] (hI : Integrable (fun p => squaredError p.1 p.2) π) :
    squaredWassersteinCost (π.map Prod.fst) (π.map Prod.snd) ≤
      ENNReal.ofReal (∫ p, squaredError p.1 p.2 ∂π) := by
  let c (j : {j : Measure (Coordinates d × Coordinates d) //
      IsProbabilityMeasure j ∧ j.map Prod.fst = π.map Prod.fst ∧ j.map Prod.snd = π.map Prod.snd}) :=
    ∫⁻ p, ENNReal.ofReal (squaredError p.1 p.2) ∂j.val
  calc
    _ ≤ c ⟨π, inferInstance, rfl, rfl⟩ := iInf_le c _
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hI
      (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm

/-- In the finite-information representation, the unconstrained rate
gap is the same infimum with the redundant budget `P = D`. -/
def unconstrainedRateGap (ξ : Measure (Coordinates d)) (D : ℝ) : ℝ :=
  perceptualRateGap ξ D D

theorem feasiblePerceptualJointLaws_at_distortion_budget
    (ξ : Measure (Coordinates d)) (D : ℝ) :
    feasiblePerceptualJointLaws ξ D D =
      {π | IsProbabilityMeasure π ∧ π.map Prod.fst = ξ ∧
        Integrable (fun p => squaredError p.1 p.2) π ∧
        (∫ p, squaredError p.1 p.2 ∂π) ≤ D ∧
        klDiv (π.map (fun p => (p.2, p.1))) ((π.map Prod.snd).prod ξ) ≠ ⊤} := by
  ext π
  constructor
  · rintro ⟨hprob, hx, hI, hD, hinfo, _⟩
    exact ⟨hprob, hx, hI, hD, hinfo⟩
  · rintro ⟨hprob, hx, hI, hD, hinfo⟩
    letI := hprob
    refine ⟨hprob, hx, hI, hD, hinfo, ?_⟩
    rw [← hx]
    exact (squaredWassersteinCost_le_joint_distortion π hI).trans (ENNReal.ofReal_le_ofReal hD)

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
