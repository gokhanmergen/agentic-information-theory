import InfoTheory.Problems.GaussianMimoBcCommonMessage

/-!
# Certificate for `InfoTheory.Problems.GaussianMimoBcCommonMessage`

The frozen statement asks whether the capacity region of the three-receiver Gaussian MIMO
broadcast channel with a common message and three private messages equals the closed convex hull
of the Gaussian superposition + dirty-paper-coding region with rate transfer.

## Certified (about exactly these objects)
* `halfLogDet_zero` : the Gaussian rate of a zero covariance is `0`.
* `inGaussianRegion_zero`, `zero_mem_gaussianRegion` : the zero rate vector is in the Gaussian
  region (formula side non-empty), with all covariances `0` and any order.
* `isAchievable_zero`, `zero_mem_capacityRegion` : the zero rate vector is operationally
  achievable (single-message code with constant decoders and zero error), so the operational
  side is non-empty.

The deep known facts in the module docstring (Weingarten–Steinberg–Shamai 2006 for private
messages; Geng–Nair 2014 for two receivers with a common message) are not formalized here.
-/

open scoped BigOperators ENNReal Matrix
open MeasureTheory

namespace InfoTheory.Known.Certificates.GaussianMimoBcCommonMessage

open InfoTheory.Problems.GaussianMimoBcCommonMessage

theorem halfLogDet_zero {r t : ℕ} (G : Matrix (Fin r) (Fin t) ℝ) :
    halfLogDet G 0 = 0 := by
  simp [halfLogDet, log2]

theorem laterCov_zero {t : ℕ} (π : Equiv.Perm (Fin 3)) (k : Fin 3) :
    laterCov π (fun _ => (0 : Matrix (Fin t) (Fin t) ℝ)) k = 0 := by
  simp [laterCov]

theorem inGaussianRegion_zero {r t : ℕ} (H : Gains r t) {P : ℝ} (hP : 0 ≤ P) :
    InGaussianRegion H P 0 := by
  refine ⟨1, 0, fun _ => 0, fun _ => 0, Matrix.PosSemidef.zero, fun _ => Matrix.PosSemidef.zero,
    ?_, le_rfl, ?_, ?_⟩
  · simpa using hP
  · intro k
    refine ⟨le_rfl, le_rfl, ?_⟩
    simp [privateRate, laterCov_zero, halfLogDet_zero]
  · intro k
    simp [cloudRate, halfLogDet_zero]

theorem zero_mem_gaussianRegion {r t : ℕ} (H : Gains r t) {P : ℝ} (hP : 0 ≤ P) :
    (0 : Rates) ∈ gaussianRegion H P :=
  subset_closure (subset_convexHull ℝ _ (inGaussianRegion_zero H hP))

theorem msgCount_zero (n : ℕ) : msgCount n 0 = 1 := by
  simp [msgCount]

/-- The single-message code: all-zero input, constant decoders. -/
def zeroCode (n t r : ℕ) : Code n t r 1 (fun _ => 1) where
  enc := fun _ _ _ _ => 0
  dec := fun _ _ => (0, 0)
  measurable_dec := fun _ => measurable_const

theorem isAchievable_zero {r t : ℕ} (H : Gains r t) {P : ℝ} (hP : 0 ≤ P) :
    IsAchievable H P 0 := by
  refine ⟨fun _ => le_rfl, fun δ _ => ⟨0, fun n _ => ?_⟩⟩
  have h0 : msgCount n ((0 : Rates) 0) = 1 := msgCount_zero n
  have hk : (fun k : Fin 3 => msgCount n ((0 : Rates) k.succ)) = fun _ => 1 := by
    funext k; exact msgCount_zero n
  rw [h0, hk]
  refine ⟨zeroCode n t r, ?_, ?_⟩
  · intro m₀ m
    simp only [zeroCode]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact mul_nonneg (Nat.cast_nonneg n) hP
  · intro k
    have : ∀ (m₀ : Fin 1) (m : ∀ j : Fin 3, Fin ((fun _ => 1) j)),
        (zeroCode n t r).errorProb H k m₀ m = 0 := by
      intro m₀ m
      have hm₀ : m₀ = 0 := Subsingleton.elim _ _
      have hmk : m k = 0 := Subsingleton.elim _ _
      simp [Code.errorProb, zeroCode, hm₀, hmk]
    simp [Code.avgErrorProb, this]

theorem zero_mem_capacityRegion {r t : ℕ} (H : Gains r t) {P : ℝ} (hP : 0 ≤ P) :
    (0 : Rates) ∈ capacityRegion H P :=
  subset_closure (isAchievable_zero H hP)

end InfoTheory.Known.Certificates.GaussianMimoBcCommonMessage
