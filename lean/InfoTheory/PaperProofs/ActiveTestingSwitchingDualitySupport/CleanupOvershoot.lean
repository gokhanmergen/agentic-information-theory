module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.CleanupVisits
public import Mathlib.Probability.Independence.Integration

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory ENNReal Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The nonnegative overshoot at a step that crosses the level from below.
The first-passage overshoot is at most the sum of these rewards. -/
noncomputable def cleanupCrossingReward (X : ℕ → Ω → ℝ) (x : ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  if epochWalk X n ω < x then ENNReal.ofReal (epochWalk X (n+1) ω - x) else 0

private theorem crossing_reward_step (s : ℝ) (hs : 0 < s) (y gap : ℝ) (j : ℕ)
    (hj : (j : ℝ) ≤ gap) :
    ENNReal.ofReal (y-gap) ≤ ENNReal.ofReal (Real.exp (-s)^j) *
      ENNReal.ofReal (Real.exp (s*y)/s) := by
  rw [← ENNReal.ofReal_mul (pow_nonneg (Real.exp_nonneg _) _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc, le_div_iff₀ hs, ← Real.exp_nat_mul, ← Real.exp_add]
  calc
    _ ≤ Real.exp ((y-gap)*s) := by linarith only [Real.add_one_le_exp ((y-gap)*s)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hj hs.le
      linarith

private theorem epochWalk_indep_next (X : ℕ → Ω → ℝ) (hX : ∀ j, Measurable (X j))
    (hInd : iIndepFun X μ) (n : ℕ) :
    IndepFun (epochWalk X n) (X n) μ := by
  change IndepFun (fun ω => ∑ j ∈ Finset.range n, X j ω) (X n) μ
  have h := hInd.indepFun_finsetSum_of_notMem hX (s := Finset.range n) (i := n) (by simp)
  rw [show (fun ω => ∑ j ∈ Finset.range n, X j ω) = ∑ j ∈ Finset.range n, X j
    from funext fun ω => (Finset.sum_apply ω _ _).symm]
  exact h

private theorem cleanup_crossing_integral_bound [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ j, Measurable (X j)) (hInd : iIndepFun X μ)
    (hIdent : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (s x : ℝ) (hs : 0 < s) (hExp : Integrable (fun ω => Real.exp (s*X 0 ω)) μ)
    (n : ℕ) :
    (∫⁻ ω, cleanupCrossingReward X x n ω ∂μ) ≤
      ∑' j : ℕ, ENNReal.ofReal (Real.exp (-s)^j) *
        μ {ω | epochWalk X n ω ∈ Icc (x-(j+1)) (x-j)} *
        ENNReal.ofReal (mgf (X 0) μ s/s) := by
  classical
  let E (j : ℕ) := Icc (x-((j : ℝ)+1)) (x-(j : ℝ))
  let f (j : ℕ) (r : ℝ) := (E j).indicator
    (fun _ => ENNReal.ofReal (Real.exp (-s)^j)) r
  let g (r : ℝ) := ENNReal.ofReal (Real.exp (s*r)/s)
  have hf j : Measurable (f j) := measurable_const.indicator measurableSet_Icc
  have hg : Measurable g := (((measurable_const_mul s).exp).div_const s).ennreal_ofReal
  have hW := epochWalk_measurable X hX n
  have hGin : Integrable (fun ω => Real.exp (s * X n ω) / s) μ :=
    (((hIdent n).comp ((measurable_const_mul s).exp)).integrable_iff.mpr hExp).div_const s
  have hGval : (∫⁻ ω, g (X n ω) ∂μ) = ENNReal.ofReal (mgf (X 0) μ s / s) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hGin
      (ae_of_all _ fun _ => div_nonneg (Real.exp_nonneg _) hs.le), integral_div,
      ← mgf, mgf_congr_of_identDistrib _ _ (hIdent n)]
  have hPoint (ω : Ω) : cleanupCrossingReward X x n ω ≤
      ∑' j : ℕ, f j (epochWalk X n ω) * g (X n ω) := by
    unfold cleanupCrossingReward
    by_cases h : epochWalk X n ω < x
    · rw [if_pos h, epochWalk_add_one, Pi.add_apply]
      let z := x-epochWalk X n ω
      let j := ⌊z⌋₊
      have hz : 0 ≤ z := sub_nonneg.mpr h.le
      have hj₁ : (j : ℝ) ≤ z := Nat.floor_le hz
      have hj₂ : z ≤ (j : ℝ)+1 := (Nat.lt_floor_add_one z).le
      have hWmem : epochWalk X n ω ∈ E j := by
        change x-((j : ℝ)+1) ≤ epochWalk X n ω ∧ epochWalk X n ω ≤ x-(j : ℝ)
        dsimp [z] at hj₁ hj₂
        exact ⟨by linarith,by linarith⟩
      refine le_trans ?_ (ENNReal.le_tsum j)
      rw [show f j (epochWalk X n ω) = ENNReal.ofReal (Real.exp (-s)^j) from
        indicator_of_mem hWmem _]
      rw [show epochWalk X n ω+X n ω-x = X n ω-z by dsimp [z]; ring]
      exact crossing_reward_step s hs _ _ j hj₁
    · rw [if_neg h]
      exact zero_le
  refine (lintegral_mono hPoint).trans_eq ?_
  have hMeas (j : ℕ) : AEMeasurable (fun ω => f j (epochWalk X n ω) * g (X n ω)) μ :=
    (((hf j).comp hW).mul (hg.comp (hX n))).aemeasurable
  rw [lintegral_tsum hMeas]
  apply tsum_congr
  intro j
  have hi := (epochWalk_indep_next X hX hInd n).comp (hf j) hg
  have he := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    ((hf j).comp hW).aemeasurable (hg.comp (hX n)).aemeasurable hi
  change (∫⁻ ω, f j (epochWalk X n ω) * g (X n ω) ∂μ) =
    (∫⁻ ω, f j (epochWalk X n ω) ∂μ) * (∫⁻ ω, g (X n ω) ∂μ) at he
  rw [he, hGval]
  change (∫⁻ ω, (E j).indicator (fun _ => ENNReal.ofReal (Real.exp (-s)^j))
    (epochWalk X n ω) ∂μ) * _ = _
  rw [lintegral_indicator_const_comp hW measurableSet_Icc]
  rfl

private theorem cleanup_tsum_finset_comm (f : ℕ → ℕ → ℝ≥0∞) (N : ℕ) :
    ∑ n ∈ Finset.range N, ∑' j, f n j = ∑' j, ∑ n ∈ Finset.range N, f n j := by
  induction N with
  | zero => simp
  | succ N ih => simp only [Finset.sum_range_succ, ih, ENNReal.tsum_add]

/-- Uniform first-passage overshoot bound, stated for the stronger sum over
all upward crossings below a deterministic cap. All constants depend
only on the increment law. -/
theorem cleanup_overshoot_uniform [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ j, Measurable (X j)) (hInd : iIndepFun X μ)
    (hIdent : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hExp : 0 ∈ interior (integrableExpSet (X 0) μ))
    (hMean : 0 < ∫ ω, X 0 ω ∂μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ) (N : ℕ),
      (∑ n ∈ Finset.range N, ∫⁻ ω, cleanupCrossingReward X x n ω ∂μ) ≤ ENNReal.ofReal C := by
  obtain ⟨t, ht, q, hq, hTail⟩ := cleanup_walk_chernoff X hX hInd hIdent hExp hMean
  have hsMem : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ interior (integrableExpSet (X 0) μ) :=
    (isOpen_interior.eventually_mem hExp).filter_mono nhdsWithin_le_nhds
  have hsPos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hMem⟩ := (hsPos.and hsMem).exists
  have hInt : Integrable (fun ω => Real.exp (s*X 0 ω)) μ := interior_subset hMem
  let A := Real.exp (-t)/(1-q)
  let B := mgf (X 0) μ s/s
  let z := Real.exp (-s)
  have hA : 0 ≤ A := div_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr hq.2.le)
  have hB : 0 ≤ B := div_nonneg mgf_nonneg hs.le
  have hz₀ : 0 ≤ z := Real.exp_nonneg _
  have hz₁ : z < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs)
  refine ⟨A*B*(1-z)⁻¹, by positivity, fun x N => ?_⟩
  let E (n j : ℕ) : Set Ω := {ω | epochWalk X n ω ∈ Icc (x-((j : ℝ)+1)) (x-(j : ℝ))}
  have hOcc (j : ℕ) : ∑ n ∈ Finset.range N, μ (E n j) ≤ ENNReal.ofReal A := by
    have he : x-((j : ℝ)+1)+1 = x-(j : ℝ) := by ring
    have hh := cleanup_walk_occupation X hX hInd t q hq
      (fun k n => by simpa only [mul_one] using hTail k n 1) (x-((j : ℝ)+1)) N
    rw [he] at hh
    change ∑ n ∈ Finset.range N, μ (E n j) ≤ _
    calc
      _ = ENNReal.ofReal (∑ n ∈ Finset.range N, μ.real (E n j)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
        exact Finset.sum_congr rfl fun n _ => (ofReal_measureReal (measure_ne_top μ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hh
  let f (n j : ℕ) := ENNReal.ofReal (z^j) * μ (E n j) * ENNReal.ofReal B
  have hf (j : ℕ) : ∑ n ∈ Finset.range N, f n j ≤
      ENNReal.ofReal ((A*B)*z^j) := by
    change ∑ n ∈ Finset.range N, _ * _ * _ ≤ _
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    calc
      _ ≤ (ENNReal.ofReal (z^j) * ENNReal.ofReal A) * ENNReal.ofReal B := by gcongr; exact hOcc j
      _ = _ := by
        rw [ENNReal.ofReal_mul (mul_nonneg hA hB), ENNReal.ofReal_mul hA]
        ac_rfl
  calc
    _ ≤ ∑ n ∈ Finset.range N, ∑' j, f n j :=
      Finset.sum_le_sum fun n _ => cleanup_crossing_integral_bound X hX hInd hIdent s x hs hInt n
    _ = ∑' j, ∑ n ∈ Finset.range N, f n j := cleanup_tsum_finset_comm f N
    _ ≤ ∑' j, ENNReal.ofReal ((A*B)*z^j) := ENNReal.tsum_le_tsum hf
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        ((summable_geometric_of_lt_one hz₀ hz₁).mul_left (A*B)), tsum_mul_left,
        tsum_geometric_of_lt_one hz₀ hz₁]

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
