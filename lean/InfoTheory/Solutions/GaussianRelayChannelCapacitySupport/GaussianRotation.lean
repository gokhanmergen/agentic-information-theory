import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.LinearMoments
import Mathlib.Probability.Distributions.Gaussian.Multivariate

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

noncomputable def rotateGaussian {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin n → ℝ)).trans
    (b.repr.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm)

theorem rotateGaussian_map {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (awgnNoise n 1).map (rotateGaussian b) = awgnNoise n 1 := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let f := b.repr.toHomeomorph.toMeasurableEquiv
  have he : (awgnNoise n 1).map e = stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    simp only [awgnNoise, Real.toNNReal_one, e, MeasurableEquiv.coe_toLp]
    exact map_pi_eq_stdGaussian
  have hf : (stdGaussian (EuclideanSpace ℝ (Fin n))).map f =
      stdGaussian (EuclideanSpace ℝ (Fin n)) := stdGaussian_map b.repr
  have h1 : ((awgnNoise n 1).map e).map e.symm = awgnNoise n 1 := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp only [MeasurableEquiv.symm_comp_self, Measure.map_id]
  calc
    _ = (((awgnNoise n 1).map e).map f).map e.symm := by
      rw [Measure.map_map f.measurable e.measurable,
        Measure.map_map e.symm.measurable (f.measurable.comp e.measurable)]
      rfl
    _ = (stdGaussian (EuclideanSpace ℝ (Fin n))).map e.symm := by rw [he,hf]
    _ = _ := by rw [← he,h1]

theorem rotateGaussian_add {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (x y : Fin n → ℝ) :
    rotateGaussian b (x + y) = rotateGaussian b x + rotateGaussian b y := by
  change ofLp (b.repr (toLp 2 (x + y))) = _
  rw [show toLp 2 (x + y) = toLp 2 x + toLp 2 y from rfl, map_add]
  rfl

theorem rotateGaussian_eigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x : Fin n → ℝ) :
    rotateGaussian hA.eigenvectorBasis x = star (hA.eigenvectorUnitary : Matrix _ _ ℝ) *ᵥ x := by
  ext i
  change hA.eigenvectorBasis.repr (toLp 2 x) i =
    (star (hA.eigenvectorUnitary : Matrix _ _ ℝ) *ᵥ x) i
  rw [hA.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp [Matrix.mulVec, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    hA.eigenvectorUnitary_apply]

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport
