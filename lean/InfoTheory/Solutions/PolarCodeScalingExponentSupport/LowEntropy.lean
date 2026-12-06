import InfoTheory.Solutions.PolarCodeScalingExponentSupport.BhattacharyyaCoset
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.HammingTails

/-! A polynomially small child entropy at the noiseless endpoint. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

/-- A kernel with no small-weight encoded difference in the current
suffix coset has a geometric overlap tail. -/
theorem child_entropy_le_of_coset_distance {ℓ D : ℕ}
    (G : Fin ℓ → Fin ℓ → ZMod 2) (hG : Function.Injective (kernelWord G))
    (W : FiniteBMS) (a : Fin ℓ)
    (hsmall : (ℓ : ℝ) * W.bhattacharyya ≤ 1 / 2)
    (hdist : ∀ d, laterCoset a d → D ≤ binaryWeight (kernelWord G d)) :
    (W.child G a).entropy ≤ 4 * ((ℓ : ℝ) * W.bhattacharyya) ^ D := by
  classical
  let U := Finset.univ.filter (laterCoset a)
  let f : (Fin ℓ → ZMod 2) ↪ (Fin ℓ → ZMod 2) := ⟨kernelWord G, hG⟩
  have h := child_entropy_le_coset G W a
  rw [← Finset.sum_filter] at h
  have hs : ∀ d ∈ U.map f, D ≤ binaryWeight d := by
    intro d hd
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hd
    exact hdist v (Finset.mem_filter.mp hv).2
  have ht := binaryWeight_geometric_tail (U.map f) D W.bhattacharyya W.bhattacharyya_nonneg
    (by simpa only [Fintype.card_fin] using hsmall) hs
  rw [Finset.sum_map, Fintype.card_fin] at ht
  change (∑ d ∈ U, W.bhattacharyya ^ binaryWeight (kernelWord G d)) ≤ _ at ht
  exact h.trans (by linarith)

/-- In the small-entropy regime the geometric tail is linear in parent
entropy, with a multiplier that decreases polynomially in kernel size. -/
theorem child_entropy_le_of_low_entropy {ℓ D : ℕ} (hℓ : 1 ≤ ℓ) (hD : 2 ≤ D)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (hG : Function.Injective (kernelWord G))
    (W : FiniteBMS) (a : Fin ℓ)
    (hH : (ℓ : ℝ) ^ 4 * W.entropy ≤ 1 / 8)
    (hdist : ∀ d, laterCoset a d → D ≤ binaryWeight (kernelWord G d)) :
    (W.child G a).entropy ≤ (8 * (ℓ : ℝ) ^ 2 * W.entropy) * ((ℓ : ℝ)⁻¹) ^ (D - 2) := by
  let n : ℝ := ℓ
  let x := n * W.bhattacharyya
  have hn : 1 ≤ n := by change (1 : ℝ) ≤ (ℓ : ℝ); exact_mod_cast hℓ
  have hn₀ : 0 < n := by linarith
  have hx : 0 ≤ x := mul_nonneg hn₀.le W.bhattacharyya_nonneg
  have hsq : x ^ 2 ≤ n ^ 2 * (2 * W.entropy) := by
    change (n * W.bhattacharyya) ^ 2 ≤ _
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left W.bhattacharyya_sq_le_entropy_twice (sq_nonneg _)
  have hnx : x * n ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right hsq (sq_nonneg n)
    have j : (x * n) ^ 2 ≤ 1 / 4 := by
      rw [mul_pow]
      exact h.trans (by change n ^ 4 * W.entropy ≤ _ at hH; nlinarith only [hH])
    have hnn : 0 ≤ x * n := mul_nonneg hx hn₀.le
    nlinarith
  have hxsmall : x ≤ 1 / 2 := (le_mul_of_one_le_right hx hn).trans hnx
  have hxinv : x ≤ n⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hn₀).mpr (hnx.trans (by norm_num))
  have hp : x ^ (D - 2) ≤ n⁻¹ ^ (D - 2) := pow_le_pow_left₀ hx hxinv _
  refine (child_entropy_le_of_coset_distance G hG W a hxsmall hdist).trans ?_
  change 4 * x ^ D ≤ (8 * n ^ 2 * W.entropy) * n⁻¹ ^ (D - 2)
  conv_lhs => rw [show D = 2 + (D - 2) by omega, pow_add]
  have hh := mul_le_mul hsq hp (pow_nonneg hx _) (by
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) W.entropy_mem_Icc.1))
  nlinarith only [hh]

run_cmd do
  for decl in [``child_entropy_le_of_coset_distance, ``child_entropy_le_of_low_entropy] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
