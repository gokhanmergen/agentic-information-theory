import InfoTheory.Solutions.GaussianMultipleDescriptions3Support.Projection
import InfoTheory.Solutions.GaussianMultipleDescriptions3Support.FiniteInformation

/-! A mutual-information lower bound for the inner product of two Gaussian reconstructions. -/

open MeasureTheory
open scoped BigOperators ENNReal
namespace InfoTheory.GaussianMD3Converse

variable {n : ℕ} {A B : Type*}
  [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]

set_option maxHeartbeats 1000000 in
lemma pair_correlation {f : (Fin n → ℝ) → A} {g : (Fin n → ℝ) → B}
    (hf : Measurable f) (hg : Measurable g) :
    (∫ x, blockDot (blockCellMean f (f x)) (blockCellMean g (g x)) ∂blockLaw n) / 16 -
      (n : ℝ) / 510 ≤ mutualInfo (pairLaw (blockLaw n) hf hg) * Real.log 2 := by
  let μ := blockLaw n
  let : Nonempty B := ⟨g 0⟩
  let F := sourceLaw μ hf
  let G := sourceLaw μ hg
  let P := pairLaw μ hf hg
  let T : A → B → ℝ := fun a b => blockDot (blockCellMean f a) (blockCellMean g b) / 16
  let Z : ℝ := ∑ a, ∑ b, F.pmf a * G.pmf b * Real.exp (T a b)
  have hZpos : 0 < Z := by
    obtain ⟨a, ha⟩ := Known.GaussianAchievability.exists_pmf_pos F
    obtain ⟨b, hb⟩ := Known.GaussianAchievability.exists_pmf_pos G
    refine Finset.sum_pos' (fun a' _ => Finset.sum_nonneg fun b' _ => ?_)
      ⟨a, Finset.mem_univ _, ?_⟩
    · exact mul_nonneg (mul_nonneg (F.nonneg a') (G.nonneg b')) (Real.exp_pos _).le
    · exact Finset.sum_pos' (fun b' _ =>
        mul_nonneg (mul_nonneg (F.nonneg a) (G.nonneg b')) (Real.exp_pos _).le)
        ⟨b, Finset.mem_univ _, mul_pos (mul_pos ha hb) (Real.exp_pos _)⟩
  have hZle : Z ≤ (Real.sqrt (1 - (1 : ℝ) / 256))⁻¹ ^ n := by
    have hin (a : A) :
        (∑ b, G.pmf b * Real.exp (T a b)) ≤
          Real.exp (((1 : ℝ) / 256) * blockEnergy (blockCellMean f a) / 2) := by
      have h := average_exp_blockDot hg (fun j => blockCellMean f a j / 16)
      have hd (b : B) : blockDot (fun j => blockCellMean f a j / 16) (blockCellMean g b) =
          T a b := by
        unfold T blockDot
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      have he : blockEnergy (fun j => blockCellMean f a j / 16) =
          ((1 : ℝ) / 256) * blockEnergy (blockCellMean f a) := by
        unfold blockEnergy
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      change (∑ b, cellMass (blockLaw n) (f := g) b * Real.exp (T a b)) ≤ _
      simpa only [hd, he] using h
    have hout := average_exp_cellMeanEnergy hf (1 / 256) (by norm_num) (by norm_num)
    unfold Z
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hin a) (F.nonneg a)).trans hout
  have hlogZ : Real.log Z ≤ (n : ℝ) / 510 := by
    have hlog := Real.log_le_log hZpos hZle
    rw [Real.log_pow, Real.log_inv, Real.log_sqrt (by norm_num)] at hlog
    have hl := Real.log_le_sub_one_of_pos (by norm_num : 0 < (256 : ℝ) / 255)
    have hrecip : (256 : ℝ) / 255 = (1 - 1 / 256)⁻¹ := by norm_num
    rw [hrecip, Real.log_inv] at hl
    have hn := mul_le_mul_of_nonneg_left hl (show 0 ≤ (n : ℝ) / 2 by positivity)
    linarith
  have hdv := joint_dv P T
  rw [show P.fst = F from pairLaw_fst μ hf hg, show P.snd = G from pairLaw_snd μ hf hg,
    ← integral_pairLaw μ hf hg T] at hdv
  have he : (∫ x, T (f x) (g x) ∂μ) =
      (∫ x, blockDot (blockCellMean f (f x)) (blockCellMean g (g x)) ∂μ) / 16 := by
    exact integral_div _ _
  change (∫ x, T (f x) (g x) ∂μ) - Real.log Z ≤ mutualInfo P * Real.log 2 at hdv
  rw [he] at hdv
  linarith

end InfoTheory.GaussianMD3Converse
