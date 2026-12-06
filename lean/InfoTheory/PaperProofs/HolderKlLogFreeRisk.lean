import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.Entropy
import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.HolderLower

/-! # Log-free forward KL risk for Hölder densities

For probability densities on the unit cube with Hölder smoothness β, the
forward KL minimax risk is at most a constant times n^(-β/(β+d)) without a
density floor. The corresponding pointwise redundancy bound follows from a
normalized product mixture. When a density with radius slack is zero on an
open cube, a family of disjoint smooth bumps yields the matching risk lower bound.

The Hölder condition bounds increments of the top-order coordinate partial
derivatives. At integral smoothness β, the derivatives of order β-1 are
Lipschitz. The reference measure is Lebesgue measure on the unit cube.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

/-- Use the convention that the fractional part belongs to (0,1]. -/
noncomputable def holderOrder (β : ℝ) : ℕ := ⌈β⌉₊ - 1

noncomputable def holderFraction (β : ℝ) : ℝ := β - (holderOrder β : ℝ)

private theorem holderFraction_pos {β : ℝ} (hβ : 0 < β) : 0 < holderFraction β := by
  have hceil : 0 < ⌈β⌉₊ := Nat.ceil_pos.mpr hβ
  have hlt := Nat.ceil_lt_add_one hβ.le
  unfold holderFraction holderOrder
  rw [Nat.cast_sub hceil, Nat.cast_one]
  linarith

private theorem holderFraction_le_one {β : ℝ} (hβ : 0 < β) : holderFraction β ≤ 1 := by
  have hceil : 0 < ⌈β⌉₊ := Nat.ceil_pos.mpr hβ
  have hle := Nat.le_ceil β
  unfold holderFraction holderOrder
  rw [Nat.cast_sub hceil, Nat.cast_one]
  linarith

private theorem holderOrder_add_fraction (β : ℝ) :
    (holderOrder β : ℝ) + holderFraction β = β := by
  unfold holderFraction
  ring

/-- Densities of smoothness β and radius L on the d-dimensional unit cube. -/
noncomputable def holderClass (d : ℕ) (β L : ℝ) : Set (UnitCube d → ℝ) :=
  holderDensities d (holderOrder β) (holderFraction β) L

/-- Log-free minimax upper bound for every positive smoothness and radius. -/
theorem minimax_forwardKL_upper {d : ℕ} {β L : ℝ} (hd : 0 < d) (hβ : 0 < β) (hL : 0 < L) :
    ∃ C > 0, ∀ n : ℕ, 0 < n →
      minimaxForwardRisk (cubeMeasure d) (holderClass d β L) n ≤
        ENNReal.ofReal (C * (n : ℝ)^(-(β/(β+d)))) := by
  have hα := holderFraction_pos hβ
  obtain ⟨K,hK,hCover⟩ := holderDensities_uniformEntropy
    (l := holderOrder β) (α := holderFraction β) hd hα hL
  let C := K*2^((d : ℝ)/β)+1/2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,fun n hn => ?_⟩
  have h := holderRisk_of_uniformEntropy hd hα hCover n
  rw [holderOrder_add_fraction] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hn) (by exact_mod_cast Nat.le_succ n)
  exact neg_nonpos.mpr (by positivity)

/-- A normalized joint density has worst-case pointwise log redundancy
bounded by C times N^(d/(β+d)). The domination inequality includes words
where the target likelihood vanishes. -/
theorem pointwise_redundancy_upper {d : ℕ} {β L : ℝ} (hd : 0 < d) (hβ : 0 < β) (hL : 0 < L) :
    ∃ C > 0, ∀ N : ℕ, 0 < N →
      ∃ Q : Word (UnitCube d) N → ℝ, IsDensity (iid (cubeMeasure d) N) Q ∧
        ∀ f ∈ holderClass d β L, ∀ w, likelihood f N w ≤
          Real.exp (C * (N : ℝ)^((d : ℝ)/(β+d))) * Q w := by
  have hα := holderFraction_pos hβ
  obtain ⟨K,hK,hCover⟩ := holderDensities_uniformEntropy
    (l := holderOrder β) (α := holderFraction β) hd hα hL
  refine ⟨K*2^((d : ℝ)/β)+1/2,by positivity,fun N hN => ?_⟩
  simpa only [holderClass, holderOrder_add_fraction] using
    holderRedundancy_of_uniformEntropy hd hα hCover hN

/-- Matching minimax lower rate when the class contains a density with
radius slack that vanishes on an open cube of positive side length. -/
theorem minimax_forwardKL_lower {d : ℕ} {β L L₀ : ℝ} (hd : 0 < d) (hβ : 0 < β)
    (hL₀ : 0 ≤ L₀) (hL : L₀ < L) (base : UnitCube d → ℝ) (hbase : base ∈ holderClass d β L₀)
    (a : Ambient d) {s : ℝ} (hs : 0 < s) (ha : ball a s ⊆ cube d)
    (hz : ∀ x : UnitCube d, (x : Ambient d) ∈ ball a s → base x = 0) :
    ∃ c > 0, ∀ n : ℕ, 0 < n →
      ENNReal.ofReal (c * (n : ℝ)^(-(β/(β+d)))) ≤
        minimaxForwardRisk (cubeMeasure d) (holderClass d β L) n := by
  simpa only [holderClass,holderOrder_add_fraction] using
    holderRisk_lower_of_zeroCube hd (holderFraction_pos hβ) (holderFraction_le_one hβ)
      hL₀ hL base hbase a hs ha hz

run_cmd do
  for result in #[``minimax_forwardKL_upper, ``pointwise_redundancy_upper, ``minimax_forwardKL_lower] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
