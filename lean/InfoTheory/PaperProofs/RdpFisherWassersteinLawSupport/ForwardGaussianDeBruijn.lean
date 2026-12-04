import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianEntropy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# From the classical de Bruijn derivative to its integrated form

The two imported literature statements concern only the classical forward
Gaussian entropy path, and occur as explicit theorem arguments. The
interval integrability and exact finite-time entropy increment are proved
from them and the Fisher contraction and monotonicity estimates.
-/

open MeasureTheory Filter
open scoped ENNReal Topology Interval

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

/-- The standard-white-noise case of O. Rioul, “Information Theoretic
Proofs of Entropy Power Inequalities,” IEEE Trans. Inf. Theory 57(1),
2011, pp. 33–55, Eq. (41b), at strictly positive times. The law and its
score here are the actual Gaussian convolution and log-density score.
The inputs are restricted to the finite-covariance, finite-entropy laws
used in the manuscript. -/
def RioulPositiveTimeDeBruijn (d : ℕ) : Prop :=
  ∀ (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ],
    ξ ≪ volume → Integrable (llr ξ volume) ξ →
    (∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) →
    ∀ t > 0, HasDerivAt (forwardGaussianEntropy ξ) (forwardGaussianFisher ξ t / 2) t

/-- The standard-Gaussian specialization of O. Rioul, “Information Theoretic
Proofs of Entropy Power Inequalities,” IEEE Trans. Inf. Theory 57(1),
2011, Lemma 3, Eq. (52), in the equivalent entropy-difference form given
by Lemma 1 and the paragraph following (51), p. 43. Both laws in the
reference have finite covariance and differential entropy. The standard
Gaussian supplies the fixed independent second law. -/
def RioulGaussianEntropyEndpoint (d : ℕ) : Prop :=
  ∀ (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ],
    ξ ≪ volume → Integrable (llr ξ volume) ξ →
    (∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) →
    Tendsto (forwardGaussianEntropy ξ) (𝓝[>] (0 : ℝ)) (𝓝 (entropyRelativeTo ξ volume))

theorem forwardGaussianFisher_intervalIntegrable
    (ξ : Measure (Coordinates d)) (hmono : AntitoneOn (forwardGaussianFisher ξ) (Set.Ioi 0))
    {J : ℝ} (hJ : ∀ t > 0, forwardGaussianFisher ξ t ≤ J) {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (forwardGaussianFisher ξ) volume 0 t := by
  let K := fun r : ℝ => if 0 < r then forwardGaussianFisher ξ r else J
  have hK : AntitoneOn K (Set.uIcc (0:ℝ) t) := by
    rw [Set.uIcc_of_le ht.le]
    intro x hx y hy hxy
    by_cases hx' : 0 < x
    · have hy' := hx'.trans_le hxy
      simpa only [K, if_pos hx', if_pos hy'] using hmono hx' hy' hxy
    · by_cases hy' : 0 < y <;> simp [K, hx', hy', hJ]
  have hKI : IntervalIntegrable K volume 0 t := hK.intervalIntegrable
  refine (intervalIntegrable_congr_ae ?_).mp hKI
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [Set.uIoc_of_le ht.le] at hr
  simp [K, hr.1]

/-- Integrate the positive-time de Bruijn derivative and pass to time
zero. The bound and monotonicity of the forward Fisher information are
used to obtain interval integrability, including the initial endpoint. -/
theorem forwardGaussianDeBruijn_integral (hD : RioulPositiveTimeDeBruijn d)
    (hE : RioulGaussianEntropyEndpoint d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hac : ξ ≪ volume) (hent : Integrable (llr ξ volume) ξ)
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    (hmono : AntitoneOn (forwardGaussianFisher ξ) (Set.Ioi 0))
    {J : ℝ} (hJ : ∀ t > 0, forwardGaussianFisher ξ t ≤ J) {t : ℝ} (ht : 0 < t) :
    forwardGaussianEntropy ξ t - entropyRelativeTo ξ volume =
      (1/2) * ∫ r in (0:ℝ)..t, forwardGaussianFisher ξ r := by
  have hJ' := forwardGaussianFisher_intervalIntegrable ξ hmono hJ ht
  have hJ'' : IntervalIntegrable (fun r => forwardGaussianFisher ξ r / 2) volume 0 t :=
    hJ'.div_const 2
  have hderiv (r : ℝ) (hr : r ∈ Set.Ioo (0:ℝ) t) :
      HasDerivAt (forwardGaussianEntropy ξ) (forwardGaussianFisher ξ r / 2) r :=
    hD ξ hac hent hξ r hr.1
  have h₀ := hE ξ hac hent hξ
  have ht' := (hD ξ hac hent hξ t ht).continuousAt.continuousWithinAt (s := Set.Iio t)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht hderiv hJ'' h₀ ht'
  rw [← hh, intervalIntegral.integral_div]
  ring

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
