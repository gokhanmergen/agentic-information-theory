import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Probability.Independence.Basic

/-!
# Threshold random coding with an expected deadline

Independent codewords and fresh channel noise give a one-shot threshold
coding bound on measurable alphabets. The selection step retains the
prescribed number of messages and checks expected duration and error
simultaneously.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators ENNReal

namespace InfoTheory.Solutions.TimingChannelGeneralQueueSupport

section Selection

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A strict bound on the sum of the two normalized expectations gives a
single point meeting both budgets, also in any prescribed full-measure set. -/
theorem exists_joint_le_of_lintegrals (cost loss : Ω → ℝ≥0∞)
    (hcost : Measurable cost) (hloss : Measurable loss) {D E : ℝ≥0∞}
    (hD₀ : D ≠ 0) (hDtop : D ≠ ⊤) (hE₀ : E ≠ 0) (hEtop : E ≠ ⊤)
    {good : Ω → Prop} (hgood : ∀ᵐ x ∂μ, good x)
    (hbound : (∫⁻ x, cost x ∂μ) / D + (∫⁻ x, loss x ∂μ) / E < 1) :
    ∃ x, good x ∧ cost x ≤ D ∧ loss x ≤ E := by
  by_contra h
  have hpoint : ∀ᵐ x ∂μ, 1 ≤ cost x / D + loss x / E := by
    filter_upwards [hgood] with x hx
    by_cases hc : cost x ≤ D
    · have he : E ≤ loss x := (lt_of_not_ge (fun he => h ⟨x, hx, hc, he⟩)).le
      have hlo : 1 ≤ loss x / E :=
        (ENNReal.le_div_iff_mul_le (Or.inl hE₀) (Or.inl hEtop)).2 (by simpa)
      exact hlo.trans (le_add_of_nonneg_left zero_le)
    · have hlo : 1 ≤ cost x / D :=
        (ENNReal.le_div_iff_mul_le (Or.inl hD₀) (Or.inl hDtop)).2
          (by simpa using (lt_of_not_ge hc).le)
      exact hlo.trans (le_add_of_nonneg_right zero_le)
  have hsum : 1 ≤ (∫⁻ x, cost x ∂μ) / D + (∫⁻ x, loss x ∂μ) / E := by
    calc
      1 = ∫⁻ _ : Ω, 1 ∂μ := by simp
      _ ≤ ∫⁻ x, cost x / D + loss x / E ∂μ := lintegral_mono_ae hpoint
      _ = _ := by
        simp only [div_eq_mul_inv]
        rw [lintegral_add_left (hcost.mul_const _) _, lintegral_mul_const _ hcost,
          lintegral_mul_const _ hloss]
  exact (not_lt_of_ge hsum) hbound

end Selection

section Decoder

variable {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y] {M : ℕ}

/-- Outputs for which exactly one specified codeword passes the threshold. -/
private def uniqueThresholdRegion (T : Set (A × Y)) (code : Fin M → A)
    (m : Fin M) : Set Y :=
  {y | (code m, y) ∈ T} ∩ ⋂ k : Fin M, {y | k = m ∨ (code k, y) ∉ T}

private theorem uniqueThresholdRegion_measurable {T : Set (A × Y)} (hT : MeasurableSet T)
    (code : Fin M → A) (m : Fin M) : MeasurableSet (uniqueThresholdRegion T code m) := by
  have hp (k : Fin M) : MeasurableSet {y | (code k, y) ∈ T} :=
    hT.preimage (measurable_const.prodMk measurable_id)
  apply (hp m).inter
  refine MeasurableSet.iInter fun k => ?_
  by_cases he : k = m
  · simp [he]
  · have hs : MeasurableSet {y | (code k, y) ∉ T} := (hp k).compl
    simpa only [he, false_or] using hs

omit [MeasurableSpace A] [MeasurableSpace Y] in
private theorem uniqueThresholdRegion_unique {T : Set (A × Y)} {code : Fin M → A}
    {m k : Fin M} {y : Y} (hm : y ∈ uniqueThresholdRegion T code m)
    (hk : y ∈ uniqueThresholdRegion T code k) : k = m :=
  (Set.mem_iInter.mp hm.2 k).resolve_right (not_not_intro hk.1)

/-- Decode to the only codeword passing the threshold, using message zero
when there is none or when more than one passes. -/
noncomputable def thresholdDecoder (hM : 0 < M) (T : Set (A × Y))
    (code : Fin M → A) (y : Y) : Fin M := by
  classical
  exact if h : ∃ m, y ∈ uniqueThresholdRegion T code m then Classical.choose h else ⟨0, hM⟩

omit [MeasurableSpace A] [MeasurableSpace Y] in
private theorem thresholdDecoder_eq_of_mem_region (hM : 0 < M) {T : Set (A × Y)}
    {code : Fin M → A} {m : Fin M} {y : Y} (hm : y ∈ uniqueThresholdRegion T code m) :
    thresholdDecoder hM T code y = m := by
  classical
  unfold thresholdDecoder
  rw [dite_eq_left ⟨m, hm⟩]
  exact uniqueThresholdRegion_unique hm (Classical.choose_spec (p :=
    fun j => y ∈ uniqueThresholdRegion T code j) ⟨m, hm⟩)

omit [MeasurableSpace A] [MeasurableSpace Y] in
theorem thresholdDecoder_eq_of_unique (hM : 0 < M) {T : Set (A × Y)}
    {code : Fin M → A} {m : Fin M} {y : Y}
    (hm : (code m, y) ∈ T) (hother : ∀ k, k ≠ m → (code k, y) ∉ T) :
    thresholdDecoder hM T code y = m :=
  thresholdDecoder_eq_of_mem_region hM ⟨hm, Set.mem_iInter.mpr fun k =>
    (em (k = m)).imp_right (hother k)⟩

theorem thresholdDecoder_measurable (hM : 0 < M) {T : Set (A × Y)}
    (hT : MeasurableSet T) (code : Fin M → A) : Measurable (thresholdDecoder hM T code) := by
  classical
  let G := uniqueThresholdRegion T code
  let z : Fin M := ⟨0, hM⟩
  have hG (m : Fin M) : MeasurableSet (G m) := uniqueThresholdRegion_measurable hT code m
  have hnone : MeasurableSet (⋃ m, G m)ᶜ := (MeasurableSet.iUnion hG).compl
  apply measurable_to_countable'
  intro m
  have hf : (thresholdDecoder hM T code) ⁻¹' {m} =
      G m ∪ (if m = z then (⋃ i, G i)ᶜ else ∅) := by
    ext y
    by_cases hy : y ∈ ⋃ i, G i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
      have hd : thresholdDecoder hM T code y = i := thresholdDecoder_eq_of_mem_region hM hi
      have hr : y ∉ (if m = z then (⋃ j, G j)ᶜ else ∅) := by
        split_ifs
        · exact fun hh => hh hy
        · simp
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hd, Set.mem_union, hr, or_false]
      exact ⟨fun h => h ▸ hi, fun h => uniqueThresholdRegion_unique h hi⟩
    · have he : ¬ ∃ i, y ∈ G i := fun ⟨i, hi⟩ => hy (Set.mem_iUnion.mpr ⟨i, hi⟩)
      have hd : thresholdDecoder hM T code y = z := dite_eq_right he
      have hm : y ∉ G m := fun hm => he ⟨m, hm⟩
      by_cases h : m = z
      · subst m
        simp [hd, hm, show ∀ i, y ∉ G i from fun i hi => he ⟨i, hi⟩]
      · simp [hd, hm, h, Ne.symm h]
  rw [hf]
  exact (hG m).union (by split_ifs; exact hnone; exact MeasurableSet.empty)

end Decoder

section Ensemble

variable {A S Y : Type*} [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Y]
variable {μ : Measure A} {ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {T : Set (A × Y)} {receive : A × S → Y} {M : ℕ}

private noncomputable def thresholdMiss (ν : Measure S) (T : Set (A × Y))
    (receive : A × S → Y) (a : A) : ℝ≥0∞ :=
  ν {s | (a, receive (a, s)) ∉ T}

private noncomputable def thresholdCross (ν : Measure S) (T : Set (A × Y))
    (receive : A × S → Y) (ab : A × A) : ℝ≥0∞ :=
  ν {s | (ab.2, receive (ab.1, s)) ∈ T}

private theorem thresholdMiss_measurable (hT : MeasurableSet T) (hr : Measurable receive) :
    Measurable (thresholdMiss ν T receive) := by
  have hJ : MeasurableSet {z : A × S | (z.1, receive z) ∉ T} :=
    (hT.preimage (measurable_fst.prodMk hr)).compl
  exact measurable_measure_prodMk_left hJ

private theorem thresholdCross_measurable (hT : MeasurableSet T) (hr : Measurable receive) :
    Measurable (thresholdCross ν T receive) := by
  have hf : Measurable (fun z : (A × A) × S => (z.1.1, z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hg : Measurable (fun z : (A × A) × S => (z.1.2, receive (z.1.1, z.2))) :=
    (measurable_snd.comp measurable_fst).prodMk (hr.comp hf)
  exact measurable_measure_prodMk_left (hT.preimage hg)

private theorem lintegral_thresholdCross_le (hT : MeasurableSet T) (hr : Measurable receive)
    {δ : ℝ≥0∞} (hfalse : ∀ᵐ z : A × S ∂μ.prod ν, μ {b | (b, receive z) ∈ T} ≤ δ) :
    (∫⁻ ab, thresholdCross ν T receive ab ∂μ.prod μ) ≤ δ := by
  have hsec : Measurable (fun y : Y => μ {b | (b, y) ∈ T}) :=
    measurable_measure_prodMk_right hT
  have hsec' : Measurable (fun z : A × S => μ {b | (b, receive z) ∈ T}) := hsec.comp hr
  have hswap (a : A) :
      (∫⁻ b, thresholdCross ν T receive (a,b) ∂μ) =
        ∫⁻ s, μ {b | (b, receive (a,s)) ∈ T} ∂ν := by
    let U : Set (A × S) := {z | (z.1, receive (a,z.2)) ∈ T}
    have hm : MeasurableSet U := hT.preimage
      (measurable_fst.prodMk (hr.comp (measurable_const.prodMk measurable_snd)))
    exact (Measure.prod_apply hm).symm.trans (Measure.prod_apply_symm hm)
  calc
    _ = ∫⁻ a, ∫⁻ b, thresholdCross ν T receive (a,b) ∂μ ∂μ :=
      lintegral_prod _ (thresholdCross_measurable hT hr).aemeasurable
    _ = ∫⁻ a, ∫⁻ s, μ {b | (b, receive (a,s)) ∈ T} ∂ν ∂μ :=
      lintegral_congr hswap
    _ = ∫⁻ z : A × S, μ {b | (b, receive z) ∈ T} ∂μ.prod ν :=
      (lintegral_prod _ hsec'.aemeasurable).symm
    _ ≤ ∫⁻ _ : A × S, δ ∂μ.prod ν := lintegral_mono_ae hfalse
    _ = δ := by simp

private theorem measurePreserving_codebook_pair {m k : Fin M} (hmk : m ≠ k) :
    MeasurePreserving (fun code : Fin M → A => (code m, code k))
      (Measure.pi (fun _ : Fin M => μ)) (μ.prod μ) := by
  let P : Measure (Fin M → A) := Measure.pi (fun _ => μ)
  have hm : Measurable (fun code : Fin M → A => code m) := measurable_pi_apply m
  have hk : Measurable (fun code : Fin M → A => code k) := measurable_pi_apply k
  have hi : IndepFun (fun code : Fin M → A => code m) (fun code => code k) P :=
    (iIndepFun_pi (μ := fun _ : Fin M => μ) (X := fun _ => id)
      (fun _ => aemeasurable_id)).indepFun hmk
  refine ⟨hm.prodMk hk, ?_⟩
  simpa only [P, (measurePreserving_eval (fun _ : Fin M => μ) m).map_eq,
    (measurePreserving_eval (fun _ : Fin M => μ) k).map_eq] using
    hi.map_prod_eq_prod_map_map hm.aemeasurable hk.aemeasurable

omit [IsProbabilityMeasure ν] in
private theorem thresholdDecoder_error_le (hM : 0 < M) (code : Fin M → A) (m : Fin M) :
    ν {s | thresholdDecoder hM T code (receive (code m,s)) ≠ m} ≤
      thresholdMiss ν T receive (code m) +
        ∑ k ∈ Finset.univ.erase m, thresholdCross ν T receive (code m, code k) := by
  let miss : Set S := {s | (code m, receive (code m,s)) ∉ T}
  let cross (k : Fin M) : Set S := {s | (code k, receive (code m,s)) ∈ T}
  have hsub : {s | thresholdDecoder hM T code (receive (code m,s)) ≠ m} ⊆
      miss ∪ ⋃ k ∈ Finset.univ.erase m, cross k := by
    intro s hs
    by_cases h : (code m, receive (code m,s)) ∈ T
    · right
      by_contra hbad
      apply hs
      refine thresholdDecoder_eq_of_unique hM h fun k hk hpass => ?_
      exact hbad (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr
        ⟨Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, hpass⟩⟩)
    · exact Or.inl h
  calc
    _ ≤ ν (miss ∪ ⋃ k ∈ Finset.univ.erase m, cross k) := measure_mono hsub
    _ ≤ ν miss + ν (⋃ k ∈ Finset.univ.erase m, cross k) := measure_union_le _ _
    _ ≤ _ := add_le_add le_rfl (measure_biUnion_finset_le _ _)

/-- Threshold coding with a simultaneous expected deadline. The false alarm
assumption is needed only almost surely for the transmitted input and noise.
The selected code has exactly the prescribed message set, and every codeword
can be required to lie in any full-input-measure admissible set. -/
theorem exists_continuous_codebook (hM : 0 < M) (hT : MeasurableSet T)
    (hr : Measurable receive) (duration : A → ℝ≥0∞) (hduration : Measurable duration)
    {admissible : A → Prop} (hadmissible : ∀ᵐ a ∂μ, admissible a)
    {deadline ε δmiss δfalse : ℝ≥0∞} (hD₀ : deadline ≠ 0) (hDtop : deadline ≠ ⊤)
    (hE₀ : ε ≠ 0) (hEtop : ε ≠ ⊤)
    (hmiss : (∫⁻ a, ν {s | (a, receive (a,s)) ∉ T} ∂μ) ≤ δmiss)
    (hfalse : ∀ᵐ z : A × S ∂μ.prod ν, μ {a | (a, receive z) ∈ T} ≤ δfalse)
    (hslack : (∫⁻ a, duration a ∂μ) / deadline +
      (δmiss + ((M-1 : ℕ) : ℝ≥0∞)*δfalse) / ε < 1) :
    ∃ (code : Fin M → A) (decode : Y → Fin M),
      Measurable decode ∧
      (∀ m, admissible (code m)) ∧
      (∑ m, duration (code m)) ≤ (M : ℝ≥0∞)*deadline ∧
      (∑ m, ν {s | decode (receive (code m,s)) ≠ m}) ≤ (M : ℝ≥0∞)*ε := by
  let P : Measure (Fin M → A) := Measure.pi (fun _ => μ)
  let cost (code : Fin M → A) : ℝ≥0∞ := ∑ m, duration (code m)
  let miss (m : Fin M) (code : Fin M → A) := thresholdMiss ν T receive (code m)
  let cross (m k : Fin M) (code : Fin M → A) := thresholdCross ν T receive (code m, code k)
  let err (code : Fin M → A) : ℝ≥0∞ :=
    ∑ m, (miss m code + ∑ k ∈ Finset.univ.erase m, cross m k code)
  have hcostParts (m : Fin M) : Measurable (fun code : Fin M → A => duration (code m)) :=
    hduration.comp (measurable_pi_apply m)
  have hmissParts (m : Fin M) : Measurable (miss m) :=
    (thresholdMiss_measurable hT hr).comp (measurable_pi_apply m)
  have hcrossParts (m k : Fin M) : Measurable (cross m k) :=
    (thresholdCross_measurable hT hr).comp
      ((measurable_pi_apply m).prodMk (measurable_pi_apply k))
  have herrParts (m : Fin M) : Measurable (fun code : Fin M → A =>
      miss m code + ∑ k ∈ Finset.univ.erase m, cross m k code) :=
    (hmissParts m).add (Finset.measurable_fun_sum _ fun k _ => hcrossParts m k)
  have hcostM : Measurable cost := Finset.measurable_fun_sum _ fun m _ => hcostParts m
  have herrM : Measurable err := Finset.measurable_fun_sum _ fun m _ => herrParts m
  have hECost : (∫⁻ code, cost code ∂P) = (M : ℝ≥0∞)*(∫⁻ a, duration a ∂μ) := by
    unfold cost
    rw [lintegral_finsetSum _ (fun m _ => hcostParts m)]
    calc
      _ = ∑ _ : Fin M, ∫⁻ a, duration a ∂μ := Finset.sum_congr rfl fun m _ =>
        (measurePreserving_eval (fun _ : Fin M => μ) m).lintegral_comp hduration
      _ = _ := by simp [nsmul_eq_mul]
  have hEMiss (m : Fin M) : (∫⁻ code, miss m code ∂P) ≤ δmiss := by
    exact ((measurePreserving_eval (fun _ : Fin M => μ) m).lintegral_comp
      (thresholdMiss_measurable hT hr)).trans_le hmiss
  have hECross (m k : Fin M) (hmk : m ≠ k) : (∫⁻ code, cross m k code ∂P) ≤ δfalse :=
    ((measurePreserving_codebook_pair (μ := μ) hmk).lintegral_comp
      (thresholdCross_measurable hT hr)).trans_le (lintegral_thresholdCross_le hT hr hfalse)
  have hEErr : (∫⁻ code, err code ∂P) ≤
      (M : ℝ≥0∞) * (δmiss + ((M-1 : ℕ) : ℝ≥0∞)*δfalse) := by
    unfold err
    rw [lintegral_finsetSum _ (fun m _ => herrParts m)]
    calc
      _ ≤ ∑ m : Fin M, (δmiss + ∑ _k ∈ Finset.univ.erase m, δfalse) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [lintegral_add_left (hmissParts m) _, lintegral_finsetSum _
          (fun k _ => hcrossParts m k)]
        exact add_le_add (hEMiss m) (Finset.sum_le_sum fun k hk =>
          hECross m k (Finset.mem_erase.mp hk).1.symm)
      _ = _ := by simp [Finset.card_erase_of_mem, nsmul_eq_mul, mul_add]
  have hbook_good : ∀ᵐ (code : Fin M → A) ∂P, ∀ m, admissible (code m) :=
    ae_all_iff.mpr fun m =>
      (measurePreserving_eval (fun _ : Fin M => μ) m).quasiMeasurePreserving.ae hadmissible
  have hM₀ : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM.ne'
  have hMtop : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hbound : (∫⁻ code, cost code ∂P) / ((M : ℝ≥0∞)*deadline) +
      (∫⁻ code, err code ∂P) / ((M : ℝ≥0∞)*ε) < 1 := by
    rw [hECost, ENNReal.mul_div_mul_left _ _ hM₀ hMtop]
    have h := ENNReal.div_le_div_right hEErr ((M : ℝ≥0∞)*ε)
    rw [ENNReal.mul_div_mul_left _ _ hM₀ hMtop] at h
    exact (add_le_add le_rfl h).trans_lt hslack
  obtain ⟨code, hgood, hc, he⟩ := exists_joint_le_of_lintegrals cost err hcostM herrM
    (mul_ne_zero hM₀ hD₀) (ENNReal.mul_ne_top hMtop hDtop)
    (mul_ne_zero hM₀ hE₀) (ENNReal.mul_ne_top hMtop hEtop) hbook_good hbound
  refine ⟨code, thresholdDecoder hM T code, thresholdDecoder_measurable hM hT code, hgood, hc, ?_⟩
  exact (Finset.sum_le_sum fun m _ => thresholdDecoder_error_le hM code m).trans he

end Ensemble

end InfoTheory.Solutions.TimingChannelGeneralQueueSupport
