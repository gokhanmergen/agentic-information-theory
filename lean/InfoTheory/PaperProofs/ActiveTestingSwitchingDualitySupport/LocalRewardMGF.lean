module

public import Mathlib.Probability.Moments.MGFAnalytic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem exists_symmetric_exp_neighborhood {X : Ω → ℝ}
    (h : 0 ∈ interior (integrableExpSet X μ)) :
    ∃ b > (0 : ℝ), Icc (-b) b ⊆ interior (integrableExpSet X μ) := by
  obtain ⟨l,u,hm,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds h)
  let b := (min (-l) u)/2
  have hb : 0 < b := half_pos (lt_min (neg_pos.mpr hm.1) hm.2)
  have hl : b < -l := (half_lt_self (lt_min (neg_pos.mpr hm.1) hm.2)).trans_le (min_le_left _ _)
  have hu : b < u := (half_lt_self (lt_min (neg_pos.mpr hm.1) hm.2)).trans_le (min_le_right _ _)
  refine ⟨b,hb,fun t ht => hsub ⟨?_,ht.2.trans_lt hu⟩⟩
  have hh : -(-l) < -b := neg_lt_neg hl
  simpa using hh.trans_le ht.1

theorem reward_exp_interior_add (X Y : Ω → ℝ)
    (hX : 0 ∈ interior (integrableExpSet X μ)) (hY : 0 ∈ interior (integrableExpSet Y μ)) :
    0 ∈ interior (integrableExpSet (X+Y) μ) := by
  obtain ⟨bx,hbx,hx⟩ := exists_symmetric_exp_neighborhood hX
  obtain ⟨by',hby,hy⟩ := exists_symmetric_exp_neighborhood hY
  let b := min bx by' / 2
  have hb : 0 < b := half_pos (lt_min hbx hby)
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
    (isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-b) b from ⟨neg_lt_zero.mpr hb,hb⟩)) ?_)
  intro t ht
  have hx' : (2*t) ∈ Icc (-bx) bx := by
    have hh : 2*b ≤ bx := by
      dsimp [b]
      linarith [min_le_left bx by']
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hy' : (2*t) ∈ Icc (-by') by' := by
    have hh : 2*b ≤ by' := by
      dsimp [b]
      linarith [min_le_right bx by']
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hIntX := integrable_of_mem_integrableExpSet (interior_subset (hx hx'))
  have hIntY := integrable_of_mem_integrableExpSet (interior_subset (hy hy'))
  have hInt := (hIntX.add hIntY).div_const 2
  change Integrable (fun ω => Real.exp (t*(X ω+Y ω))) μ
  have hm := (aemeasurable_of_mem_interior_integrableExpSet hX).add
    (aemeasurable_of_mem_interior_integrableExpSet hY)
  refine hInt.mono' ((hm.const_mul t).exp.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  change ‖Real.exp (t*(X ω+Y ω))‖ ≤
    (Real.exp (2*t*X ω)+Real.exp (2*t*Y ω))/2
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),mul_add,Real.exp_add,
    show 2*t*X ω = t*X ω+t*X ω by ring,show 2*t*Y ω = t*Y ω+t*Y ω by ring,
    Real.exp_add,Real.exp_add]
  nlinarith only [sq_nonneg (Real.exp (t*X ω)-Real.exp (t*Y ω))]

theorem reward_exp_interior_smul (X : Ω → ℝ) (a : ℝ)
    (hX : 0 ∈ interior (integrableExpSet X μ)) :
    0 ∈ interior (integrableExpSet (fun ω => a*X ω) μ) := by
  have hCont : Continuous (fun t : ℝ => t*a) := continuous_id.mul continuous_const
  have he : (fun t : ℝ => t*a) ⁻¹' interior (integrableExpSet X μ) ⊆
      integrableExpSet (fun ω => a*X ω) μ := by
    intro t ht
    have hInt := integrable_of_mem_integrableExpSet (interior_subset ht)
    change Integrable (fun ω => Real.exp (t*(a*X ω))) μ
    simpa only [mul_assoc] using hInt
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
    ((isOpen_interior.preimage hCont).mem_nhds (by simpa using hX)) he)

theorem reward_exp_interior_const [IsFiniteMeasure μ] (b : ℝ) :
    0 ∈ interior (integrableExpSet (fun _ : Ω => b) μ) := by
  have he : integrableExpSet (fun _ : Ω => b) μ = univ := by
    ext t
    exact iff_true_intro (integrable_const _)
  rw [he, interior_univ]
  exact mem_univ _

theorem reward_exp_interior_finsetSum {ι : Type*} (s : Finset ι) (X : ι → Ω → ℝ)
    (hX : ∀ j ∈ s, 0 ∈ interior (integrableExpSet (X j) μ)) [IsFiniteMeasure μ] :
    0 ∈ interior (integrableExpSet (∑ j ∈ s, X j) μ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change 0 ∈ interior (integrableExpSet (fun _ : Ω => (0:ℝ)) μ)
    exact reward_exp_interior_const (μ := μ) 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact reward_exp_interior_add _ _ (hX j (Finset.mem_insert_self _ _))
      (ih (fun i hi => hX i (Finset.mem_insert_of_mem hi)))

private theorem centered_reward_mgf_positive [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : 0 ∈ interior (integrableExpSet X μ)) (hMean : (∫ ω, X ω ∂μ) = 0) :
    ∃ b > (0 : ℝ), ∃ K > (0 : ℝ), ∀ t ∈ Icc 0 b,
      Integrable (fun ω => Real.exp (t*X ω)) μ ∧ mgf X μ t ≤ Real.exp (K*t^2) := by
  obtain ⟨b,hb,hbInt⟩ := exists_symmetric_exp_neighborhood hX
  have ha : Icc (0:ℝ) b ⊆ interior (integrableExpSet X μ) :=
    fun _ ht => hbInt ⟨(neg_nonpos.mpr hb.le).trans ht.1,ht.2⟩
  let f := iteratedDeriv 2 (cgf X μ)
  have hf : ContinuousOn f (Icc 0 b) := by
    intro t ht
    have h := ((analyticAt_cgf (ha ht)).iterated_deriv 2).continuousAt
    rw [← iteratedDeriv_eq_iterate] at h
    exact h.continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hf
  let K := max 1 (C/2)
  refine ⟨b,hb,K,(zero_lt_one : (0:ℝ) < 1).trans_le (le_max_left _ _),?_⟩
  intro t ht
  have hInt := integrable_of_mem_integrableExpSet (interior_subset (ha ht))
  refine ⟨hInt,?_⟩
  rcases ht.1.eq_or_lt with hz | hp
  · subst t
    simp [mgf_zero]
  have hSub : Icc (0:ℝ) t ⊆ interior (integrableExpSet X μ) :=
    fun _ hy => ha ⟨hy.1,hy.2.trans ht.2⟩
  obtain ⟨u,hu,he⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul hp hMean hSub
  have hBound : f u ≤ C := hC (mem_image_of_mem _ ⟨hu.1.le,hu.2.le.trans ht.2⟩)
  have hc : cgf X μ t ≤ K*t^2 := by
    rw [he]
    have hK : f u / 2 ≤ K := (div_le_div_of_nonneg_right hBound (by norm_num)).trans (le_max_right _ _)
    change iteratedDeriv 2 (cgf X μ) u * t^2 / 2 ≤ _
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hK (sq_nonneg t)
  calc
    mgf X μ t = Real.exp (cgf X μ t) := (exp_cgf hInt).symm
    _ ≤ _ := Real.exp_le_exp.mpr hc

/-- Centered rewards with an MGF around zero have a two-sided quadratic
exponential bound on an interval about zero. -/
theorem centered_reward_mgf_local [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : 0 ∈ interior (integrableExpSet X μ)) (hMean : (∫ ω, X ω ∂μ) = 0) :
    ∃ b > (0 : ℝ), ∃ K > (0 : ℝ), ∀ t ∈ Icc 0 b,
      (Integrable (fun ω => Real.exp (t*X ω)) μ ∧ mgf X μ t ≤ Real.exp (K*t^2)) ∧
      (Integrable (fun ω => Real.exp (-t*X ω)) μ ∧ mgf X μ (-t) ≤ Real.exp (K*t^2)) := by
  obtain ⟨bp,hbp,Kp,hKp,hp⟩ := centered_reward_mgf_positive X hX hMean
  have hExpNeg : 0 ∈ interior (integrableExpSet (-X) μ) := by
    change 0 ∈ interior (integrableExpSet (fun ω => -X ω) μ)
    simpa only [neg_one_mul] using reward_exp_interior_smul X (-1) hX
  have hMeanNeg : (∫ ω, (-X) ω ∂μ) = 0 := by simp [integral_neg,hMean]
  obtain ⟨bn,hbn,Kn,hKn,hn⟩ := centered_reward_mgf_positive (-X) hExpNeg hMeanNeg
  refine ⟨min bp bn,lt_min hbp hbn,max Kp Kn,hKp.trans_le (le_max_left _ _),?_⟩
  intro t ht
  obtain ⟨hip,hp'⟩ := hp t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  obtain ⟨hin,hn'⟩ := hn t ⟨ht.1,ht.2.trans (min_le_right _ _)⟩
  refine ⟨⟨hip,hp'.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg t)))⟩,?_⟩
  rw [mgf_neg] at hn'
  refine ⟨?_,hn'.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg t)))⟩
  simpa only [Pi.neg_apply,mul_neg,neg_mul] using hin

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
