module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.WeightedDeficit

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {I J A : Type*} {Y : Type u} [Fintype I] [Fintype J] [DecidableEq I] [MeasurableSpace A]
    [MeasurableSpace Y]

/-- A canonical coordinate increments by the negative inverse-matrix
combination of observation log-likelihood ratios. -/
def canonicalCoordinateReward (B : I → J → ℝ) (ratio : A → J → Y → ℝ)
    (i : I) (action : A) (obs : Y) : ℝ :=
  -∑ j, B i j*ratio action j obs

/-- The initial action-time coordinates are the basic optimal action
counts scaled by the log confidence. -/
theorem canonicalCoordinates_initial (B : I → J → ℝ) (D : I → J → ℝ)
    (optimalCount : I → ℝ) (L : ℝ)
    (tight : ∀ j, ∑ b, D b j*optimalCount b = 1)
    (inverse : ∀ a b, ∑ j, B a j*D b j = if a=b then 1 else 0) (a : I) :
    (∑ j, B a j*L) = L*optimalCount a := by
  have hid : (∑ j, B a j) = optimalCount a := calc
    _ = ∑ j, B a j*(∑ b, D b j*optimalCount b) := by simp [tight]
    _ = ∑ j, ∑ b, B a j*(D b j*optimalCount b) := by simp only [Finset.mul_sum]
    _ = ∑ b, ∑ j, B a j*(D b j*optimalCount b) := Finset.sum_comm
    _ = ∑ b, (∑ j, B a j*D b j)*optimalCount b := by
      simp only [Finset.sum_mul,mul_assoc]
    _ = _ := by simp [inverse]
  rw [← Finset.sum_mul,hid,mul_comm]

/-- Under any support action, the canonical drift is minus one in the
corresponding coordinate and zero in its other coordinates. -/
theorem canonicalCoordinateReward_mean (P : Kernel A Y) [IsMarkovKernel P]
    (action : I → A) (B : I → J → ℝ) (D : I → J → ℝ)
    (ratio : A → J → Y → ℝ)
    (hInt : ∀ b j, Integrable (ratio (action b) j) (P (action b)))
    (hMean : ∀ b j, (∫ y, ratio (action b) j y ∂P (action b)) = D b j)
    (inverse : ∀ a b, ∑ j, B a j*D b j = if a=b then 1 else 0) (a b : I) :
    (∫ y, canonicalCoordinateReward B ratio a (action b) y ∂P (action b)) =
      -(if a=b then 1 else 0) := by
  unfold canonicalCoordinateReward
  rw [integral_neg,integral_finsetSum _]
  · simp only [integral_const_mul,hMean,inverse]
  · intro j _
    exact (hInt b j).const_mul _

/-- Centering a support-action update subtracts exactly its
deterministic one-coordinate drift. -/
theorem canonicalCoordinateReward_centered_mean (P : Kernel A Y) [IsMarkovKernel P]
    (action : I → A) (B : I → J → ℝ) (D : I → J → ℝ)
    (ratio : A → J → Y → ℝ)
    (hInt : ∀ b j, Integrable (ratio (action b) j) (P (action b)))
    (hMean : ∀ b j, (∫ y, ratio (action b) j y ∂P (action b)) = D b j)
    (inverse : ∀ a b, ∑ j, B a j*D b j = if a=b then 1 else 0) (a b : I) :
    (∫ y, canonicalCoordinateReward B ratio a (action b) y+(if a=b then 1 else 0)
      ∂P (action b)) = 0 := by
  have hIntR : Integrable (canonicalCoordinateReward B ratio a (action b)) (P (action b)) :=
    (integrable_finsetSum _ fun j _ => (hInt b j).const_mul (B a j)).neg
  rw [integral_add hIntR (integrable_const _),
    canonicalCoordinateReward_mean P action B D ratio hInt hMean inverse,
    integral_const,probReal_univ,one_smul,neg_add_cancel]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
