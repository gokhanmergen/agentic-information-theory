import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.PredictorRisk
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {F : Set (X → ℝ)}

/-- A proper uniform-norm cover, with natural-log cardinality bound. -/
def UniformEntropy (F : Set (X → ℝ)) (a C : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
    ∃ (T : ℕ), 0 < T ∧ ∃ g : Fin T → X → ℝ,
      (∀ i, g i ∈ F) ∧ Real.log T ≤ C * δ ^ (-a) ∧
      ∀ f ∈ F, ∃ i, ∀ x, |f x - g i x| ≤ δ

private theorem coverScale {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 0 < N) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ δ ^ (-a) = 2 ^ a * (N : ℝ) ^ (a/(1+a)) ∧
      (N : ℝ)*δ = (N : ℝ) ^ (a/(1+a))/2 := by
  have hnr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hn1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have han : 0 < 1+a := by positivity
  let δ := (2 : ℝ)⁻¹ * (N : ℝ) ^ (-(1/(1+a)))
  refine ⟨δ, mul_pos (by norm_num) (Real.rpow_pos_of_pos hnr _), ?_, ?_, ?_⟩
  · have hz : (N : ℝ) ^ (-(1/(1+a))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1
      (neg_nonpos.mpr (div_nonneg zero_le_one han.le))
    dsimp [δ]
    linarith only [mul_le_mul_of_nonneg_left hz (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
  · dsimp [δ]
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (Real.rpow_nonneg hnr.le _), Real.inv_rpow (by norm_num : 0 ≤ (2 : ℝ)),
      ← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), neg_neg, ← Real.rpow_mul hnr.le]
    congr 2
    ring
  · dsimp [δ]
    rw [mul_left_comm]
    rw [show (N : ℝ) * (N : ℝ) ^ (-(1/(1+a))) = (N : ℝ) ^ (a/(1+a)) by
      rw [mul_comm, ← Real.rpow_add_one hnr.ne']; congr 1; field_simp; ring]
    rw [inv_mul_eq_div]

private theorem coverCosts {a C : ℝ} (ha : 0 < a) (hCover : UniformEntropy F a C)
    {N : ℕ} (hN : 0 < N) :
    ∃ (δ : ℝ) (T : ℕ), 0 < δ ∧ 0 < T ∧ ∃ g : Fin T → X → ℝ,
      (∀ i, g i ∈ F) ∧ (∀ f ∈ F, ∃ i, ∀ x, |f x - g i x| ≤ δ) ∧
      Real.log ((T : ℝ)*(1+δ)^N) ≤ (C * 2^a + 1/2) * (N : ℝ) ^ (a/(1+a)) := by
  obtain ⟨δ, hδ, hδ₂, hδpow, hNδ⟩ := coverScale ha hN
  obtain ⟨T, hT, g, hg, hlog, hnet⟩ := hCover δ hδ hδ₂
  refine ⟨δ,T,hδ,hT,g,hg,hnet,?_⟩
  have hpos : 0 < 1+δ := by positivity
  rw [Real.log_mul (Nat.cast_ne_zero.mpr hT.ne') (pow_ne_zero _ hpos.ne'), Real.log_pow]
  have hlogδ : Real.log (1+δ) ≤ δ := by
    linarith only [Real.log_le_sub_one_of_pos hpos]
  rw [hδpow] at hlog
  linarith only [hlog, mul_le_mul_of_nonneg_left hlogδ (Nat.cast_nonneg N), hNδ]

/-- Pointwise redundancy from proper covers, including words of zero likelihood. -/
theorem blockRedundancy_of_uniformEntropy {a C : ℝ} (ha : 0 < a)
    (hCover : UniformEntropy F a C) (hd : ∀ f ∈ F, IsDensity μ f) {N : ℕ} (hN : 0 < N) :
    ∃ Q : Word X N → ℝ, IsDensity (iid μ N) Q ∧ ∀ f ∈ F, ∀ w,
      likelihood f N w ≤ Real.exp ((C * 2^a + 1/2) * (N : ℝ) ^ (a/(1+a))) * Q w := by
  obtain ⟨δ,T,hδ,hT,g,hg,hnet,hcost⟩ := coverCosts ha hCover hN
  letI : Nonempty (Fin T) := ⟨⟨0,hT⟩⟩
  let q := fun i => smoothCenter δ (g i)
  have hq (i : Fin T) : IsDensity μ (q i) := smoothCenter_density (hd _ (hg i)) hδ
  refine ⟨blockMixture q N, blockMixture_density hq N, fun f hf w => ?_⟩
  have hpos : 0 < (T : ℝ)*(1+δ)^N := by positivity
  have hcost' := Real.exp_monotone hcost
  rw [Real.exp_log hpos] at hcost'
  obtain ⟨i, hi⟩ := hnet f hf
  have hDom := blockMixture_smooth_dominates (hd f hf) (fun i => hd _ (hg i)) hδ i hi N w
  rw [Fintype.card_fin] at hDom
  exact hDom.trans (mul_le_mul_of_nonneg_right hcost' ((blockMixture_density hq N).nonneg w))

/-- Expected forward risk from proper covers, without a lower bound on the true density. -/
theorem minimaxRisk_of_uniformEntropy {a C B : ℝ} (ha : 0 < a)
    (hCover : UniformEntropy F a C) (hd : ∀ f ∈ F, IsDensity μ f)
    (hB : ∀ f ∈ F, ∀ x, f x ≤ B) (n : ℕ) :
    minimaxForwardRisk μ F n ≤
      ENNReal.ofReal ((C * 2^a + 1/2) * ((n+1 : ℕ) : ℝ) ^ (-(1/(1+a)))) := by
  obtain ⟨δ,T,hδ,hT,g,hg,hnet,hcost⟩ := coverCosts ha hCover (Nat.succ_pos n)
  letI : Nonempty (Fin T) := ⟨⟨0,hT⟩⟩
  let q := fun i => smoothCenter δ (g i)
  have hq (i : Fin T) : IsDensity μ (q i) := smoothCenter_density (hd _ (hg i)) hδ
  have hpos : 0 < 1+δ := by positivity
  have hl : 0 < δ/(1+δ) := div_pos hδ hpos
  have hqu (i : Fin T) (x : X) : δ/(1+δ) ≤ q i x ∧ q i x ≤ (B+δ)/(1+δ) :=
    ⟨(smoothCenter_floor (hd _ (hg i)) hδ x).2,
      div_le_div_of_nonneg_right (add_le_add_left (hB _ (hg i) x) δ) hpos.le⟩
  have hest : IsEstimator μ n (prefixAverage q n) := ⟨measurable_prefixAverage hq n,
    prefixAverage_density hq (fun i x => hl.trans_le (hqu i x).1) n⟩
  unfold minimaxForwardRisk
  refine iInf_le_of_le (prefixAverage q n) (iInf_le_of_le hest ?_)
  refine iSup_le fun f => ?_
  have hK : 0 < (T : ℝ)*(1+δ)^(n+1) := by positivity
  refine (risk_le_of_block_domination (hd f f.property) (hB f f.property) hq hl hqu n hK
    (fun w => by
      obtain ⟨i, hi⟩ := hnet f f.property
      simpa only [Fintype.card_fin] using blockMixture_smooth_dominates (hd f f.property)
        (fun i => hd _ (hg i)) hδ i hi (n+1) w)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hn : (0 : ℝ) < (n : ℝ)+1 := by positivity
  refine (div_le_div_of_nonneg_right hcost hn.le).trans_eq ?_
  push_cast
  rw [mul_div_assoc]
  congr 1
  rw [← Real.rpow_sub_one hn.ne']
  congr 1
  field_simp
  ring

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
