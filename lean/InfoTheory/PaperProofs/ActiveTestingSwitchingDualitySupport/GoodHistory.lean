module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroConverseBounds

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

variable {Ω I J : Type*} [MeasurableSpace Ω]

/-- The four simultaneous continuation conditions on the switch branch
of the macroscopic converse. The rival index ranges over ordered pairs
with the true hypothesis in the current class. -/
def macroscopicGoodHistories (E : Set Ω) (err : I → Ω → ℝ) (cost : Ω → ℝ)
    (weighted fluctuation : J → Ω → ℝ) (β : J → ℝ) (ε B η δ L : ℝ) : Set Ω :=
  {ω ∈ E | (∀ i, err i ω ≤ Real.sqrt ε) ∧ cost ω ≤ B/η ∧
    (∀ j, weighted j ω ≤ β j/η) ∧ ∀ j, fluctuation j ω ≤ δ*L}

/-- The good histories form a measurable event whenever the four tests
are measurable functions of the prefix. -/
theorem measurableSet_macroscopicGoodHistories [Fintype I] [Fintype J]
    {E : Set Ω} (hE : MeasurableSet E) {err : I → Ω → ℝ} {cost : Ω → ℝ}
    {weighted fluctuation : J → Ω → ℝ} (β : J → ℝ) (ε B η δ L : ℝ)
    (he : ∀ i, Measurable (err i)) (hc : Measurable cost)
    (hw : ∀ j, Measurable (weighted j)) (hf : ∀ j, Measurable (fluctuation j)) :
    MeasurableSet (macroscopicGoodHistories E err cost weighted fluctuation β ε B η δ L) := by
  have heq : macroscopicGoodHistories E err cost weighted fluctuation β ε B η δ L =
      (((E ∩ (⋂ i, {ω | err i ω ≤ Real.sqrt ε})) ∩ {ω | cost ω ≤ B/η}) ∩
        (⋂ j, {ω | weighted j ω ≤ β j/η})) ∩ (⋂ j, {ω | fluctuation j ω ≤ δ*L}) := by
    ext ω
    simp only [macroscopicGoodHistories, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact (((hE.inter (MeasurableSet.iInter fun i => measurableSet_le (he i) measurable_const)).inter
    (measurableSet_le hc measurable_const)).inter (MeasurableSet.iInter fun j =>
      measurableSet_le (hw j) measurable_const)).inter
      (MeasurableSet.iInter fun j => measurableSet_le (hf j) measurable_const)

private theorem restricted_strict_tail_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {E : Set Ω} (hE : MeasurableSet E) {f : Ω → ℝ} (hf : IntegrableOn f E μ)
    (hn : 0 ≤ᵐ[μ.restrict E] f) {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hI : (∫ ω in E, f ω ∂μ) ≤ C*t) : μ.real (E ∩ {ω | t < f ω}) ≤ C := by
  rw [Set.inter_comm, ← measureReal_restrict_apply' hE]
  by_cases hz : t = 0
  · subst t
    have hInt0 : (∫ ω in E, f ω ∂μ) = 0 := by
      apply le_antisymm _ (integral_nonneg_of_ae hn)
      simpa using hI
    have hf0 := (integral_eq_zero_iff_of_nonneg_ae hn hf).mp hInt0
    have hNull : ∀ᵐ ω ∂μ.restrict E, ¬ 0 < f ω := by
      filter_upwards [hf0] with ω hw
      have he : f ω = 0 := hw
      simp [he]
    rw [ae_iff] at hNull
    have h0 : (μ.restrict E) {ω | 0 < f ω} = 0 := by simpa only [not_not] using hNull
    simpa only [measureReal_def, h0, ENNReal.toReal_zero] using hC
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
    have hdiv : Integrable (fun ω => f ω / t) (μ.restrict E) := hf.div_const t
    have hnn : 0 ≤ᵐ[μ.restrict E] (fun ω => f ω / t) :=
      hn.mono fun _ hω => div_nonneg hω ht
    have hM := hdiv.measure_le_integral hnn (s := {ω | t < f ω}) fun ω hw =>
      (le_div_iff₀ htp).mpr (by simpa only [one_mul] using (show t < f ω from hw).le)
    have hNN : 0 ≤ ∫ ω in E, f ω / t ∂μ := integral_nonneg_of_ae hnn
    calc
      _ ≤ ∫ ω in E, f ω / t ∂μ := by
        simpa only [measureReal_def, ENNReal.toReal_ofReal hNN] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
      _ = (∫ ω in E, f ω ∂μ)/t := integral_div _ _
      _ ≤ _ := (div_le_iff₀ htp).mpr hI

private theorem finite_history_union_le [Fintype I] (μ : Measure Ω)
    (E : I → Set Ω) {c : ℝ} (h : ∀ i, μ.real (E i) ≤ c) :
    μ.real (⋃ i, E i) ≤ (Fintype.card I : ℝ)*c := by
  calc
    _ ≤ ∑ i, μ.real (E i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : I, c := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp [nsmul_eq_mul]

/-- Markov and Chebyshev applied to the four actual bad-history tests.
The integral of the squared centered prefix over all histories may be
bounded by `V`. Zero error budgets are allowed. -/
theorem macroscopic_bad_history_bound [Fintype I] [Fintype J]
    (μ : Measure Ω) [IsFiniteMeasure μ] {E : Set Ω} (hE : MeasurableSet E)
    (err : I → Ω → ℝ) (cost : Ω → ℝ) (weighted fluctuation : J → Ω → ℝ) (β : J → ℝ)
    {ε B η δ L V : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B) (hη : 0 < η)
    (hδ : 0 < δ) (hL : 0 < L) (hV : 0 ≤ V) (hβ : ∀ j, 0 ≤ β j)
    (he : ∀ i, IntegrableOn (err i) E μ) (he₀ : ∀ i, 0 ≤ᵐ[μ.restrict E] err i)
    (heI : ∀ i, (∫ ω in E, err i ω ∂μ) ≤ ε)
    (hc : IntegrableOn cost E μ) (hc₀ : 0 ≤ᵐ[μ.restrict E] cost)
    (hcI : (∫ ω in E, cost ω ∂μ) ≤ B)
    (hw : ∀ j, IntegrableOn (weighted j) E μ) (hw₀ : ∀ j, 0 ≤ᵐ[μ.restrict E] weighted j)
    (hwI : ∀ j, (∫ ω in E, weighted j ω ∂μ) ≤ β j)
    (hf : ∀ j, Integrable (fun ω => (fluctuation j ω)^2) μ)
    (hfI : ∀ j, (∫ ω, (fluctuation j ω)^2 ∂μ) ≤ V) :
    μ.real (E \ macroscopicGoodHistories E err cost weighted fluctuation β ε B η δ L) ≤
      (Fintype.card I : ℝ)*Real.sqrt ε + η + (Fintype.card J : ℝ)*η +
        (Fintype.card J : ℝ) * (V/(δ*L)^2) := by
  classical
  let E₁ (i : I) := E ∩ {ω | Real.sqrt ε < err i ω}
  let E₂ := E ∩ {ω | B/η < cost ω}
  let E₃ (j : J) := E ∩ {ω | β j/η < weighted j ω}
  let E₄ (j : J) := E ∩ {ω | δ*L < fluctuation j ω}
  have hsplit : E \ macroscopicGoodHistories E err cost weighted fluctuation β ε B η δ L =
      (((⋃ i, E₁ i) ∪ E₂) ∪ (⋃ j, E₃ j)) ∪ (⋃ j, E₄ j) := by
    ext ω
    simp only [macroscopicGoodHistories, E₁,E₂,E₃,E₄, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, not_and_or, not_forall, not_le]
    by_cases hm : ω ∈ E <;> simp [hm, or_assoc]
  have hbd₁ (i : I) : μ.real (E₁ i) ≤ Real.sqrt ε :=
    restricted_strict_tail_le hE (he i) (he₀ i) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by
      simpa only [Real.mul_self_sqrt hε] using heI i)
  have hbd₂ : μ.real E₂ ≤ η :=
    restricted_strict_tail_le hE hc hc₀ (div_nonneg hB hη.le) hη.le (by
      rw [mul_comm η, div_mul_cancel₀ _ hη.ne']
      exact hcI)
  have hbd₃ (j : J) : μ.real (E₃ j) ≤ η :=
    restricted_strict_tail_le hE (hw j) (hw₀ j) (div_nonneg (hβ j) hη.le) hη.le (by
      rw [mul_comm η, div_mul_cancel₀ _ hη.ne']
      exact hwI j)
  have hδL : 0 < δ*L := mul_pos hδ hL
  have hbd₄ (j : J) : μ.real (E₄ j) ≤ V/(δ*L)^2 := by
    have hj : E₄ j ⊆ E ∩ {ω | (δ*L)^2 < (fluctuation j ω)^2} := by
      intro ω hw₄
      exact ⟨hw₄.1, pow_lt_pow_left₀ hw₄.2 hδL.le (by decide : (2:ℕ) ≠ 0)⟩
    apply (measureReal_mono hj).trans
    apply restricted_strict_tail_le hE (hf j).integrableOn (ae_of_all _ fun _ => sq_nonneg _)
      (sq_nonneg _) (div_nonneg hV (sq_nonneg _))
    rw [div_mul_cancel₀ V (pow_ne_zero _ hδL.ne')]
    exact (setIntegral_le_integral (hf j) (ae_of_all _ fun _ => sq_nonneg _)).trans (hfI j)
  rw [hsplit]
  have h₁ := finite_history_union_le μ E₁ hbd₁
  have h₃ := finite_history_union_le μ E₃ hbd₃
  have h₄ := finite_history_union_le μ E₄ hbd₄
  linarith only [h₁,hbd₂,h₃,h₄,
    measureReal_union_le (μ := μ) (⋃ i, E₁ i) E₂,
    measureReal_union_le (μ := μ) ((⋃ i, E₁ i) ∪ E₂) (⋃ j, E₃ j),
    measureReal_union_le (μ := μ) (((⋃ i, E₁ i) ∪ E₂) ∪ (⋃ j, E₃ j)) (⋃ j, E₄ j)]

/-- The good-history estimate with the paper's class and rival counts and
its stopped-variance constant. -/
theorem macroscopic_bad_history_bound_paper [Fintype I] [Fintype J]
    (μ : Measure Ω) [IsFiniteMeasure μ] {E : Set Ω} (hE : MeasurableSet E)
    (err : I → Ω → ℝ) (cost : Ω → ℝ) (weighted fluctuation : J → Ω → ℝ) (β : J → ℝ)
    {M : ℕ} (hI : Fintype.card I ≤ M) (hJ : Fintype.card J ≤ M^2)
    {ε B η δ L σ π s : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B) (hη : 0 < η)
    (hδ : 0 < δ) (hL : 0 < L) (hπ : 0 < π) (hs : 0 < s) (hβ : ∀ j, 0 ≤ β j)
    (he : ∀ i, IntegrableOn (err i) E μ) (he₀ : ∀ i, 0 ≤ᵐ[μ.restrict E] err i)
    (heI : ∀ i, (∫ ω in E, err i ω ∂μ) ≤ ε)
    (hc : IntegrableOn cost E μ) (hc₀ : 0 ≤ᵐ[μ.restrict E] cost)
    (hcI : (∫ ω in E, cost ω ∂μ) ≤ B)
    (hw : ∀ j, IntegrableOn (weighted j) E μ) (hw₀ : ∀ j, 0 ≤ᵐ[μ.restrict E] weighted j)
    (hwI : ∀ j, (∫ ω in E, weighted j ω ∂μ) ≤ β j)
    (hf : ∀ j, Integrable (fun ω => (fluctuation j ω)^2) μ)
    (hfI : ∀ j, (∫ ω, (fluctuation j ω)^2 ∂μ) ≤ σ^2*B*L/(π*s)) :
    μ.real (E \ macroscopicGoodHistories E err cost weighted fluctuation β ε B η δ L) ≤
      (M:ℝ)*Real.sqrt ε + η + (M:ℝ)^2*η + (M:ℝ)^2*σ^2*B/(π*s*δ^2*L) := by
  let V := σ^2*B*L/(π*s)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hbound := macroscopic_bad_history_bound μ hE err cost weighted fluctuation β
    hε hB hη hδ hL hV hβ he he₀ heI hc hc₀ hcI hw hw₀ hwI hf hfI
  have hI' : (Fintype.card I:ℝ) ≤ (M:ℝ) := by exact_mod_cast hI
  have hJ' : (Fintype.card J:ℝ) ≤ (M:ℝ)^2 := by exact_mod_cast hJ
  apply hbound.trans
  calc
    _ ≤ (M:ℝ)*Real.sqrt ε + η + (M:ℝ)^2*η + (M:ℝ)^2*(V/(δ*L)^2) := by gcongr
    _ = _ := by
      congr 1
      dsimp [V]
      field_simp [hπ.ne',hs.ne',hδ.ne',hL.ne']

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
