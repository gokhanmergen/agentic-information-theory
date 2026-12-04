import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianFisherLimit
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianWeakScore
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianWitness
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Monotonicity and the Lipschitz rate for the heat Fisher information

The second smoothing retains only the conditional projection of the
first score. Continuity of the convolution densities turns equality of
the laws into equality of the chosen pointwise densities.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

/-- The canonical convolution density is continuous for positive variance. -/
theorem forwardGaussianDensity_continuous (ξ : Measure (Coordinates d)) [IsFiniteMeasure ξ]
    {t : ℝ} (ht : 0 < t) : Continuous (forwardGaussianDensity ξ t) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  unfold ContinuousAt forwardGaussianDensity
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ => (1 / Real.sqrt (2 * Real.pi * t)) ^ d) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun z =>
      ((heatKernel_continuous t).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun z => ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (heatKernel_pos ht (z-x)).le]
      exact heatKernel_le_scale ht _
  · exact ae_of_all _ fun x =>
      ((heatKernel_continuous t).comp (continuous_id.sub continuous_const)).continuousAt

theorem forwardGaussianFisher_nonneg (ξ : Measure (Coordinates d)) (t : ℝ) :
    0 ≤ forwardGaussianFisher ξ t :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem forwardGaussianScore_memLp (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) {t : ℝ} (ht : 0 < t) (i : Fin d) :
    MemLp (fun y => forwardGaussianScore ξ t y i) 2 (forwardGaussianLaw ξ t) := by
  have hm : MemLp (fun y => forwardGaussianBayes ξ t (fun x => x i) y) 2
      (forwardGaussianLaw ξ t) := by
    simp_rw [forwardGaussianBayes_eq_score ξ hξ ht]
    exact forwardGaussianPosteriorMap_memLp ξ hξ ht i
  have hy := forwardGaussianLaw_memLp ξ hξ t i
  convert (hm.sub hy).const_mul (1 / t) using 1
  funext y
  change forwardGaussianScore ξ t y i = (1/t) * (forwardGaussianBayes ξ t (fun x => x i) y - y i)
  rw [forwardGaussianBayes_eq_score ξ hξ ht]
  field_simp
  ring

/-- Heat information is antitone for strictly positive Gaussian times. -/
theorem forwardGaussianFisher_antitone (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) :
    AntitoneOn (forwardGaussianFisher ξ) (Set.Ioi 0) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hab
  · rfl
  let ν := forwardGaussianLaw ξ a
  have hc : a + (b-a) = b := by ring
  have hba : 0 < b-a := sub_pos.mpr hab
  have hν : forwardGaussianLaw ν (b-a) = forwardGaussianLaw ξ b := by
    exact (forwardGaussianLaw_semigroup ξ ha.le hba.le).trans (congrArg (forwardGaussianLaw ξ) hc)
  have hP (τ : ℝ) (μ : Measure (Coordinates d)) [IsFiniteMeasure μ] :
      Measurable (fun y => ENNReal.ofReal (forwardGaussianDensity μ τ y)) :=
    ENNReal.measurable_ofReal.comp (forwardGaussianDensity_measurable μ τ)
  have hp : forwardGaussianDensity ν (b-a) = forwardGaussianDensity ξ b := by
    apply (Continuous.ae_eq_iff_eq volume (forwardGaussianDensity_continuous ν hba)
      (forwardGaussianDensity_continuous ξ hb)).mp
    have he := (withDensity_eq_iff_of_sigmaFinite
      (hP (b-a) ν).aemeasurable (hP b ξ).aemeasurable).mp (by
        rw [← forwardGaussianLaw_eq_density ν hba, ← forwardGaussianLaw_eq_density ξ hb, hν])
    filter_upwards [he] with y hy
    have he' := congrArg ENNReal.toReal hy
    simpa only [ENNReal.toReal_ofReal (forwardGaussianDensity_pos ν hba y).le,
      ENNReal.toReal_ofReal (forwardGaussianDensity_pos ξ hb y).le] using he'
  have hs : forwardGaussianScore ν (b-a) = forwardGaussianScore ξ b := by
    funext y i
    unfold forwardGaussianScore
    rw [hp]
  have hF : forwardGaussianFisher ν (b-a) = forwardGaussianFisher ξ b := by
    unfold forwardGaussianFisher
    rw [hs, hν]
  have h := forwardGaussianFisher_le ν (forwardGaussianScore ξ a)
    (forwardGaussian_hasWeakScore ξ ha) (forwardGaussianScore_memLp ξ hξ ha) hba
    (forwardGaussianScore_measurable ξ hξ ha)
  rwa [hF] at h

/-- The squared Lipschitz condition is in the manuscript's Euclidean
coordinates and uses the norm squared given by the transport cost. -/
def HasEuclideanLipschitzScore (L : ℝ) (s : Coordinates d → Coordinates d) : Prop :=
  ∀ x y, squaredError (s x) (s y) ≤ L^2 * squaredError x y

private theorem coordinate_square_le_error (x y : Coordinates d) (i : Fin d) :
    (x i - y i)^2 ≤ squaredError x y :=
  Finset.single_le_sum (f := fun j => (x j - y j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem HasEuclideanLipschitzScore.measurable {L : ℝ} {s : Coordinates d → Coordinates d}
    (hL : HasEuclideanLipschitzScore L s) : Measurable s := by
  apply measurable_pi_iff.mpr
  intro i
  let K := (|L| * Real.sqrt (d : ℝ)).toNNReal
  have hK : (K : ℝ) = |L| * Real.sqrt (d : ℝ) := Real.coe_toNNReal _ (by positivity)
  apply (show LipschitzWith K (fun x => s x i) from ?_).continuous.measurable
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, dist_eq_norm, hK]
  have hE : squaredError x y ≤ (d : ℝ) * ‖x-y‖^2 := by
    unfold squaredError
    calc
      _ ≤ ∑ _ : Fin d, ‖x-y‖^2 := Finset.sum_le_sum fun j _ => by
        have hj := norm_le_pi_norm (x-y) j
        change ‖x j - y j‖ ≤ _ at hj
        simpa only [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg (x j - y j)) hj 2
      _ = _ := by simp [nsmul_eq_mul]
  have hB := (coordinate_square_le_error (s x) (s y) i).trans
    ((hL x y).trans (mul_le_mul_of_nonneg_left hE (sq_nonneg L)))
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  simpa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), mul_assoc] using hB

private theorem lipschitz_score_memLp
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    (hμ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 μ)
    {s : Coordinates d → Coordinates d} (hms : Measurable s) {L : ℝ}
    (hL : HasEuclideanLipschitzScore L s) (i : Fin d) : MemLp (fun z => s z i) 2 μ := by
  have h : MemLp (fun z : Coordinates d => ∑ j : Fin d, |z j|) 2 μ :=
    memLp_finsetSum Finset.univ
      (f := fun j : Fin d => fun z : Coordinates d => |z j|) (fun j _ => (hμ j).norm)
  have hbound : MemLp (fun z : Coordinates d => |s 0 i| + |L| * (∑ j : Fin d, |z j|)) 2 μ :=
    (memLp_const _).add (h.const_mul |L|)
  refine hbound.mono' ((measurable_pi_apply i).comp hms).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  have hx (j : Fin d) : |z j| ≤ ∑ k : Fin d, |z k| :=
    Finset.single_le_sum (f := fun k : Fin d => |z k|) (fun k _ => abs_nonneg (z k)) (Finset.mem_univ j)
  have hq : squaredError z 0 ≤ (∑ k : Fin d, |z k|)^2 := by
    unfold squaredError
    simp only [Pi.zero_apply, sub_zero]
    calc
      ∑ k : Fin d, (z k)^2 = ∑ k : Fin d, |z k| * |z k| := by simp [← pow_two]
      _ ≤ ∑ k : Fin d, |z k| * (∑ j : Fin d, |z j|) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, pow_two]
  have hle := (coordinate_square_le_error (s z) (s 0) i).trans ((hL z 0).trans
    (mul_le_mul_of_nonneg_left hq (sq_nonneg _)))
  have hab : |s z i - s 0 i| ≤ |L| * ∑ j : Fin d, |z j| := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))).mp
    simpa [mul_pow] using hle
  have hp := abs_add_le (s z i - s 0 i) (s 0 i)
  rw [sub_add_cancel] at hp
  linarith

/-- A globally Lipschitz source score loses at most `d * L^2 * t` Fisher
information at variance `t`. -/
theorem forwardGaussianFisher_lipschitz_bound
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    {s : Coordinates d → Coordinates d} (hweak : HasWeakScore ξ s)
    (hs : ∀ i, MemLp (fun x => s x i) 2 ξ) (hms : Measurable s) {L t : ℝ}
    (hL : HasEuclideanLipschitzScore L s) (ht : 0 < t) :
    0 ≤ (∫ x, squaredError (s x) 0 ∂ξ) - forwardGaussianFisher ξ t ∧
      (∫ x, squaredError (s x) 0 ∂ξ) - forwardGaussianFisher ξ t ≤ (d : ℝ) * L^2 * t := by
  let μ := forwardGaussianJoint ξ t
  have hs' := lipschitz_score_memLp (forwardGaussianLaw ξ t)
    (forwardGaussianLaw_memLp ξ hξ t) hms hL
  have hp := forwardGaussianScore_projection ξ s hweak hs ht hms hs'
  have he := forwardGaussianFisher_energy ξ s hweak hs ht hms
  have hnon : 0 ≤ ∫ p, squaredError (forwardGaussianScore ξ t p.2) (s p.2) ∂μ :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hI₁ : Integrable (fun p => squaredError (s p.1) (s p.2)) μ := by
    have h₁ : MeasurePreserving Prod.fst μ ξ := ⟨measurable_fst, forwardGaussianJoint_fst ξ t⟩
    have h₂ : MeasurePreserving Prod.snd μ (forwardGaussianLaw ξ t) := ⟨measurable_snd, rfl⟩
    exact integrable_finsetSum _ fun i _ =>
      (((hs i).comp_measurePreserving h₁).sub ((hs' i).comp_measurePreserving h₂)).integrable_sq
  have hI₂ : Integrable (fun p => squaredError p.1 p.2) μ := integrable_finsetSum _ fun i _ =>
    (((forwardGaussianJoint_memLp ξ hξ t i).1).sub
      ((forwardGaussianJoint_memLp ξ hξ t i).2)).integrable_sq
  have hQ := integral_mono hI₁ (hI₂.const_mul (L^2)) (fun p => hL p.1 p.2)
  rw [integral_const_mul, forwardGaussianJoint_raw_distortion ξ ht] at hQ
  dsimp only at hp
  constructor
  · exact sub_nonneg.mpr (forwardGaussianFisher_le ξ s hweak hs ht hms)
  · linarith only [hp, he, hnon, hQ]

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
