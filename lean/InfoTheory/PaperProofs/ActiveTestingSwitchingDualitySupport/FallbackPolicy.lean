module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PolicyRealization
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.BlockSchedule

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {R Y : Type u} [MeasurableSpace R] [MeasurableSpace Y]

namespace StoppedPolicy

/-- Apply a measurable decision at the end of a fixed horizon. -/
def atHorizon {Ω : Type*} [MeasurableSpace Ω] (tr : CausalTrace Ω R Y) (n : ℕ)
    (report : CausalHistory R Y n → ℕ) (hm : Measurable report) : StoppedPolicy tr where
  time := fun _ => n
  report := report ∘ tr.atTime n
  time_slice := fun _ => @MeasurableSet.const _ _ _
  report_slice := fun k i => by
    by_cases h : n = k
    · subst k
      simpa only [true_and, eq_self, Set.preimage, Function.comp_apply,
        Set.mem_singleton_iff] using
        ((hm.comp (comap_measurable (tr.atTime n))) (measurableSet_singleton i))
    · have he : {ω | n = k ∧ report (tr.atTime n ω) = i} = ∅ := by simp [h]
      change MeasurableSet[tr.historySigma k] {ω | n = k ∧ report (tr.atTime n ω) = i}
      rw [he]
      exact @MeasurableSet.empty Ω (tr.historySigma k)

end StoppedPolicy

namespace MacroscopicExperiment

variable {H A : Type u} [Fintype H] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (M : MacroscopicExperiment H A Y)

/-- Finitely many distinguishing actions give a single strict
half-likelihood contraction for all the competing pairs. -/
theorem exists_uniform_affinity :
    ∃ q : ℝ≥0∞, 0 < q ∧ q < 1 ∧ ∀ i j, i ≠ j →
      ∃ a, CausalPolicy.halfAffinity (M.law i) (M.law j) a ≤ q := by
  classical
  let I := {ij : H × H // ij.1 ≠ ij.2}
  let best (ij : I) := (M.distinguishable ij.val.1 ij.val.2 ij.property).choose
  let ρ (ij : I) := CausalPolicy.halfAffinity (M.law ij.val.1) (M.law ij.val.2) (best ij)
  have h (ij : I) : ρ ij < 1 := by
    obtain ⟨hle,heq⟩ := CausalPolicy.halfAffinity_le_one _ _ _
      (M.absolutelyContinuous ij.val.1 ij.val.2 _) (M.absolutelyContinuous ij.val.2 ij.val.1 _)
    exact lt_of_le_of_ne hle fun he => (M.distinguishable _ _ ij.property).choose_spec (heq he)
  let q := max (ENNReal.ofReal (1/2)) ((Finset.univ : Finset I).sup ρ)
  refine ⟨q, (ENNReal.ofReal_pos.mpr (by norm_num)).trans_le (le_max_left _ _), ?_, ?_⟩
  · exact max_lt
      ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num) |>.trans_eq ENNReal.ofReal_one)
      ((Finset.sup_lt_iff (by simp : (⊥:ℝ≥0∞) < 1)).mpr (fun i _ => h i))
  · intro i j hij
    refine ⟨best ⟨(i,j),hij⟩,?_⟩
    exact (Finset.le_sup (f := ρ) (Finset.mem_univ (⟨(i,j),hij⟩ : I))).trans (le_max_right _ _)

/-- A globally reliable, finite deterministic-sampling fallback with
cost at most linear in the log-confidence. -/
theorem exists_fallback_policy [Nonempty H] (a₀ : A) (label : H → ℕ) :
    ∃ B : ℝ, ∀ L ≥ 1,
      ∃ policy : CausalPolicy PUnit Y A,
        ∃ d : StoppedPolicy (CausalTrace.realizedTrace (R := PUnit) (Y := Y)),
          ∀ i, let μ := policy.realizedLaw (M.law i)
          IsProbabilityMeasure μ ∧
          Integrable (M.normalizedCost CausalTrace.realizedTrace policy d a₀ L) μ ∧
          (∫ ω, M.normalizedCost CausalTrace.realizedTrace policy d a₀ L ω ∂μ) ≤ B ∧
          μ.real {ω | d.report ω ≠ label i} ≤ Real.exp (-L) := by
  classical
  letI : MeasurableSpace H := ⊤
  letI : MeasurableSingletonClass H := ⟨fun _ => trivial⟩
  obtain ⟨q,hq₀,hq₁,hSep⟩ := M.exists_uniform_affinity
  let t := -Real.log q.toReal
  have hqf : q ≠ ⊤ := (hq₁.trans ENNReal.one_lt_top).ne
  have hqR₀ : 0 < q.toReal := ENNReal.toReal_pos hq₀.ne' hqf
  have hqR₁ : q.toReal < 1 := by simpa using ENNReal.toReal_lt_toReal hqf ENNReal.one_ne_top |>.mpr hq₁
  have ht : 0 < t := neg_pos.mpr (Real.log_neg hqR₀ hqR₁)
  let smax := ∑ a, M.sampling a
  have hs₀ : 0 ≤ smax := Finset.sum_nonneg fun a _ => (M.samplingPositive a).le
  let wmax := ∑ p : A × A, M.κ*M.transition p.1 p.2
  have hw₀ : 0 ≤ wmax :=
    Finset.sum_nonneg fun p _ => mul_nonneg M.κPositive.le (M.transition_nonneg _ _)
  let h := (Fintype.card H : ℝ)
  have hh : 1 ≤ h := by
    change (1:ℝ) ≤ (Fintype.card H : ℝ)
    exact_mod_cast Fintype.card_pos
  have hlog : 0 ≤ Real.log h := Real.log_nonneg hh
  let actions := (Finset.univ : Finset A).toList
  let B := (actions.length:ℝ)*(( (1+Real.log h)/t+1)*smax + wmax)
  refine ⟨B,fun L hL => ?_⟩
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let N := ⌈(L+Real.log h)/t⌉₊
  have hN : (L+Real.log h)/t ≤ N := Nat.le_ceil _
  have hNp : 0 < N := by exact_mod_cast (div_pos (add_pos_of_pos_of_nonneg hLp hlog) ht).trans_le hN
  have hNup : (N:ℝ) ≤ ((1+Real.log h)/t+1)*L := by
    have hu := Nat.ceil_lt_add_one (show 0 ≤ (L+Real.log h)/t by positivity)
    apply hu.le.trans
    have hm : Real.log h ≤ Real.log h*L := le_mul_of_one_le_right hlog hL
    have he : (L+Real.log h)/t ≤ ((1+Real.log h)/t)*L := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ ht.le
      nlinarith only [hm]
    rw [add_mul,one_mul]
    exact add_le_add he hL
  let seed : Measure PUnit := Measure.dirac PUnit.unit
  let base : CausalPolicy PUnit Y A := ⟨seed,inferInstance,fun _ _ => a₀,fun _ => measurable_const⟩
  let p := base.schedulePolicy (blockSchedule a₀ actions N)
  let n := N*actions.length
  let tr := CausalTrace.realizedTrace (R := PUnit) (Y := Y)
  obtain ⟨decide,hDec,hErr⟩ := exists_blockSchedule_decision base M.law M.absolutelyContinuous
    a₀ actions N (Classical.choice inferInstance) hq₁.le
    (fun i j h => by
      obtain ⟨a,ha⟩ := hSep i j h
      exact ⟨a,by simp [actions],ha⟩)
  let d := StoppedPolicy.atHorizon tr n (label ∘ decide)
    ((measurable_of_countable label).comp hDec)
  refine ⟨p,d,fun i => ⟨inferInstance,?_,?_,?_⟩⟩
  · change Integrable (fun _ => actionCost M.sampling (M.price L) a₀
        (blockSchedule a₀ actions N) n / L) (p.realizedLaw (M.law i))
    exact integrable_const _
  · let s := M.sampling
    have hs a : s a ≤ smax :=
      Finset.single_le_sum (fun b _ => (M.samplingPositive b).le) (Finset.mem_univ a)
    have hw a b : M.price L a b ≤ wmax*L :=
      mul_le_mul_of_nonneg_right (Finset.single_le_sum
        (fun p _ => mul_nonneg M.κPositive.le (M.transition_nonneg p.1 p.2))
        (Finset.mem_univ (a,b))) hLp.le
    have hC := blockSchedule_cost_le a₀ actions hNp s (M.price L) a₀ hs hw
      (M.price_diagonal L) (mul_nonneg hw₀ hLp.le)
    change (∫ (_ : ((n : ℕ) → CausalHistory PUnit Y n)),
      actionCost s (M.price L) a₀ (blockSchedule a₀ actions N) n / L
        ∂p.realizedLaw (M.law i)) ≤ B
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    have hb : (n:ℝ)*smax + (actions.length:ℝ)*(wmax*L) ≤ B*L := by
      dsimp only [B,n]
      rw [Nat.cast_mul]
      have huh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hNup (Nat.cast_nonneg actions.length)) hs₀
      nlinarith only [huh]
    exact (div_le_iff₀ hLp).mpr (hC.trans hb)
  · let E := {x | decide x ≠ i}
    have hEm : MeasurableSet E := (hDec (measurableSet_singleton i)).compl
    have hBound : (p.realizedLaw (M.law i)).real {ω | d.report ω ≠ label i} ≤
        (p.historyLaw (M.law i) n).real E := by
      have hsub : {ω | d.report ω ≠ label i} ⊆ tr.atTime n ⁻¹' E := by
        intro ω hω he
        exact hω (congrArg label he)
      apply (measureReal_mono hsub).trans_eq
      rw [measureReal_def, measureReal_def, ← Measure.map_apply (tr.measurable_atTime n) hEm,
        (p.realizedLaw_hasCausalLaw (M.law i)).map_atTime]
    have hCard : (Fintype.card {j // j ≠ i} : ℝ) ≤ h := by
      change (Fintype.card {j // j ≠ i} : ℝ) ≤ Fintype.card H
      exact_mod_cast Fintype.card_le_of_injective _ Subtype.val_injective
    have hQ : (q^N).toReal ≤ Real.exp (-L-Real.log h) := by
      rw [ENNReal.toReal_pow, ← Real.exp_log hqR₀, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hCount := (div_le_iff₀ ht).mp hN
      change L + Real.log h ≤ (N:ℝ) * -Real.log q.toReal at hCount
      linarith only [hCount]
    apply hBound.trans
    have hMass := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top hqf)) (hErr i)
    refine hMass.trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    calc
      _ ≤ h * Real.exp (-L-Real.log h) :=
        mul_le_mul hCard hQ ENNReal.toReal_nonneg (zero_le_one.trans hh)
      _ = Real.exp (-L) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log h),
          Real.exp_log (zero_lt_one.trans_le hh)]
        field_simp [(zero_lt_one.trans_le hh).ne']

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
