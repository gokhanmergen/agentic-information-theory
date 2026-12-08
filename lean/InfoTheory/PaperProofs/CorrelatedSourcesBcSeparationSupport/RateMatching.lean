import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.Regions
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.EntropyBounds

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

open InfoTheory.Problems.CorrelatedSourcesOverBc
open scoped BigOperators

/-- Two-phase common/private rate point, per source pair. -/
noncomputable def twoPhasePoint (i a b θ : ℝ) : Rates :=
  rates (i + min (θ * a) ((1 - θ) * b)) ((1 - θ) * a) (θ * b)

/-- The combined private-point and two-phase extraction conclusions at a given scale. -/
def ExtractedRates (C : Set Rates) (scale i a b : ℝ) : Prop :=
  (∀ r₁ r₂, 0 ≤ r₁ → 0 ≤ r₂ → r₁ ≤ i + a → r₂ ≤ i + b → r₁ + r₂ ≤ i + a + b →
    scale • rates 0 r₁ r₂ ∈ C) ∧
  (∀ θ ∈ Set.Icc (0 : ℝ) 1, scale • twoPhasePoint i a b θ ∈ C)

variable {U V : Type*} [Fintype U] [Fintype V]

private theorem trivialVertices_eq (P : ProbDist (U × V)) {i a b : ℝ}
    (h₁ : shannonEntropy P.fst = i + a) (h₂ : shannonEntropy P.snd = i + b)
    (h₁₂ : shannonEntropy P = i + a + b) :
    trivialVertices P = ![rates 0 (i + a) (i + b), rates (i + a) 0 b, rates (i + b) a 0] := by
  have ha : shannonEntropy P - shannonEntropy P.snd = a := by linarith
  have hb : shannonEntropy P - shannonEntropy P.fst = b := by linarith
  funext j
  rw [trivialVertices, ha, hb, h₁, h₂]

private theorem privateFactor_feasible (P : ProbDist (U × V)) {C : Set Rates}
    {scale i a b : ℝ} (hs : 0 ≤ scale) (hi : 0 ≤ i) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 0 < i + a + b) (h₁ : shannonEntropy P.fst = i + a)
    (h₂ : shannonEntropy P.snd = i + b) (he : ExtractedRates C scale i a b) :
    scale * privateFactor i a b ∈ feasibleRatios (trivialSplitRegion P) C := by
  let r := privateFactor i a b
  have hd : 0 < 2 * i + a + b := by linarith
  have hr₀ : 0 ≤ r := div_nonneg h.le hd.le
  have hr₁ : r ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hsum : r * (i + a) + r * (i + b) = i + a + b := by
    rw [← mul_add, show i + a + (i + b) = 2 * i + a + b by ring]
    exact div_mul_cancel₀ _ hd.ne'
  refine ⟨mul_nonneg hs hr₀, trivialVertices P 0, trivialVertex_mem_trivialSplitRegion P 0, ?_⟩
  have hh := he.1 (r * (i + a)) (r * (i + b)) (by positivity) (by positivity)
    (mul_le_of_le_one_left (by positivity) hr₁) (mul_le_of_le_one_left (by positivity) hr₁) hsum.le
  convert hh using 1
  funext j
  rw [show trivialVertices P 0 = rates 0 (i + a) (i + b) by simp [trivialVertices, h₁, h₂]]
  fin_cases j <;> simp [rates, r] <;> ring

private theorem jointFactor_feasible (P : ProbDist (U × V)) {C : Set Rates}
    {scale i a b : ℝ} (hs : 0 ≤ scale) (hi : 0 ≤ i) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : shannonEntropy P.fst = i + a) (h₂ : shannonEntropy P.snd = i + b)
    (h₁₂ : shannonEntropy P = i + a + b) (he : ExtractedRates C scale i a b) :
    scale * jointFactor i a b ∈ feasibleRatios (trivialSplitRegion P) C := by
  have hv := trivialVertices_eq P h₁ h₂ h₁₂
  by_cases hab : a = 0 ∨ b = 0
  · rw [jointFactor, ite_eq_left hab, mul_one]
    rcases hab with ha' | hb'
    · refine ⟨hs, trivialVertices P 1, trivialVertex_mem_trivialSplitRegion P 1, ?_⟩
      rw [hv]
      simpa [twoPhasePoint, ha', min_eq_left (show (0 : ℝ) ≤ 0 by rfl)] using
        he.2 1 ⟨zero_le_one, le_rfl⟩
    · refine ⟨hs, trivialVertices P 2, trivialVertex_mem_trivialSplitRegion P 2, ?_⟩
      rw [hv]
      simpa [twoPhasePoint, hb'] using he.2 0 ⟨le_rfl, zero_le_one⟩
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm (not_or.mp hab).1)
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm (not_or.mp hab).2)
  let s := a + b
  let θ := b / s
  let r₀ := a^2 * b^2 / ((i + a) * (i + b) * s^2)
  let r₁ := θ - r₀ * (i + b) / b
  let r₂ := 1 - θ - r₀ * (i + a) / a
  have hsum : 0 < s := by dsimp [s]; positivity
  have h₁pos : 0 < i + a := by positivity
  have h₂pos : 0 < i + b := by positivity
  have ht₀ : 0 ≤ θ := by dsimp [θ]; positivity
  have ht₁ : θ ≤ 1 := (div_le_one hsum).mpr (by dsimp [s]; linarith)
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hr₁ : 0 ≤ r₁ := by
    have he₁ : r₁ = b / s * (1 - a^2 / ((i + a) * s)) := by
      dsimp [r₁, r₀, θ]
      field_simp <;> ring
    rw [he₁]
    refine mul_nonneg ht₀ (sub_nonneg.mpr ((div_le_one (by positivity)).mpr ?_))
    dsimp [s]
    nlinarith [mul_nonneg hi ha, mul_nonneg hi hb, mul_nonneg ha hb]
  have hr₂ : 0 ≤ r₂ := by
    have he₂ : r₂ = a / s * (1 - b^2 / ((i + b) * s)) := by
      dsimp [r₂, r₀, θ, s]
      have hh : 0 < a + b := by positivity
      field_simp
      ring
    rw [he₂]
    refine mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one (by positivity)).mpr ?_))
    dsimp [s]
    nlinarith [mul_nonneg hi ha, mul_nonneg hi hb, mul_nonneg ha hb]
  let γ := r₀ + r₁ + r₂
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hfactor : γ = jointFactor i a b := by
    rw [jointFactor_eq_original hi ha' hb']
    dsimp [γ, r₁, r₂, r₀, θ, s]
    have hh : 0 < a + b := by positivity
    field_simp
    ring
  have hmin : θ * a = (1 - θ) * b := by
    dsimp [θ, s]
    field_simp [show a + b ≠ 0 by positivity]
    ring
  let T := twoPhasePoint i a b θ
  let w : Rates := rates r₀ r₁ r₂
  have hmatch (j : Fin 3) : ∑ l, w l * trivialVertices P l j = T j := by
    rw [hv]
    simp only [Fin.sum_univ_three, w, T, twoPhasePoint, min_eq_left hmin.le]
    fin_cases j <;> simp [rates] <;> dsimp [r₁, r₂, r₀, θ, s] <;>
      have hh : 0 < a + b := by positivity
    all_goals field_simp <;> ring
  have hw (l : Fin 3) : 0 ≤ w l := by
    fin_cases l
    · exact hr₀.le
    · exact hr₁
    · exact hr₂
  rw [← hfactor]
  refine ⟨mul_nonneg hs hγ.le, γ⁻¹ • T, ⟨fun l => w l / γ, ?_, ?_, ?_⟩, ?_⟩
  · intro l
    exact div_nonneg (hw l) hγ.le
  · rw [← Finset.sum_div]
    have hh : ∑ l, w l = γ := by simp [Fin.sum_univ_three, w, rates, γ]
    rw [hh, div_self hγ.ne']
  · intro j
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    simp_rw [mul_comm _ γ⁻¹, mul_assoc, ← Finset.mul_sum, hmatch]
    exact le_rfl
  · have hc := he.2 θ ⟨ht₀, ht₁⟩
    change _ • _ ∈ C at hc
    convert hc using 1
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hγ.ne', mul_one]

variable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]

/-- The separation lower bound from the two extracted operating modes, including the
functional endpoints. The hypotheses explicitly isolate the operational extraction. -/
theorem trivialSeparationRatio_ge_of_extracted (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {scale i a b : ℝ} (hs : 0 < scale) (hi : 0 ≤ i) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 0 < i + a + b) (h₁ : shannonEntropy P.fst = i + a)
    (h₂ : shannonEntropy P.snd = i + b) (h₁₂ : shannonEntropy P = i + a + b)
    (he : ExtractedRates (commonPrivateCapacity W) scale i a b)
    (hbounded : BddAbove (feasibleRatios (trivialSplitRegion P) (commonPrivateCapacity W))) :
    max (privateFactor i a b) (jointFactor i a b) ≤ trivialSeparationRatio P W / scale := by
  apply max_le
  · apply (le_div_iff₀ hs).mpr
    rw [mul_comm]
    exact le_csSup hbounded (privateFactor_feasible P hs.le hi ha hb h h₁ h₂ he)
  · apply (le_div_iff₀ hs).mpr
    rw [mul_comm]
    exact le_csSup hbounded (jointFactor_feasible P hs.le hi ha hb h₁ h₂ h₁₂ he)

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
