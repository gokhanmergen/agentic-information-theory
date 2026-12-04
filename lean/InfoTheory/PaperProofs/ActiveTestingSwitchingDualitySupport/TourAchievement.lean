module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TourRates

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [Fintype A] [DecidableEq H] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]

namespace MacroscopicExperiment

variable (M : MacroscopicExperiment H A Y) {a₀ : A} (t : AdaptiveTree M.divergence a₀)

def traversalTest (q : ℝ≥0∞) (ε L : ℝ) (initial : H) (label : H → ℕ) : M.OperationalTest := by
  let T := t.deploy (t.tourCount q ε L) (AdaptiveTree.tourFallback q L) initial
      (AdaptiveTree.tourThreshold (H := H) L)
  let tr := CausalTrace.realizedTrace (R := PUnit.{u+1}) (Y := Y)
  let policy := (T.controller M.law initial label).policy (Measure.dirac PUnit.unit)
  exact
    { Outcomes := (n : ℕ) → CausalHistory PUnit.{u+1} Y n
      Seed := PUnit.{u+1}
      outcomeMeasurable := inferInstance
      seedMeasurable := inferInstance
      trace := tr
      policy := policy
      stopped := (T.controller M.law initial label).stopped tr
      law := fun i => policy.realizedLaw (M.law i)
      law_probability := fun _ => inferInstance
      causal := fun i => policy.realizedLaw_hasCausalLaw (M.law i) }

theorem traversalTest_reliable {q : ℝ≥0∞} (hq : 0 < q) (hql : q < 1)
    (hAff : ∀ i j a, M.law i a ≠ M.law j a → CausalPolicy.halfAffinity (M.law i) (M.law j) a ≤ q)
    {ε : ℝ} (hε : 0 ≤ ε) (initial : H) (label : H → ℕ) :
    ∀ᶠ L : ℝ in atTop, (M.traversalTest t q ε L initial label).reliable label (Real.exp (-L)) := by
  classical
  obtain ⟨B,hB,hCap⟩ := t.exists_tour_duration_bounds hq hql hε initial
  let m := (Fintype.card H:ℝ)
  have hm : 0 < m := by
    haveI : Nonempty H := ⟨initial⟩
    change (0:ℝ) < (Fintype.card H:ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card H)
  have h₁ : Tendsto (fun L : ℝ => L*Real.exp (-L)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h₀ : Tendsto (fun L : ℝ => Real.exp (-L)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have hSmall : ∀ᶠ L : ℝ in atTop, (B*L+1)*Real.exp (-L) < 1/(2*m) := by
    have hlim : Tendsto (fun L : ℝ => (B*L+1)*Real.exp (-L)) atTop (𝓝 0) := by
      convert (h₁.const_mul B).add h₀ using 1
      · funext L
        ring
      · simp
    exact hlim.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop (1:ℝ),hSmall] with L hL hTail
  intro i
  let N := tourFallbackBudget q L
  let F := AdaptiveTree.tourFallback (A := A) q L
  let c := t.tourCount q ε L
  let th := AdaptiveTree.tourThreshold (H := H) L
  let T := t.deploy c F initial th
  let X := M.traversalTest t q ε L initial label
  have hb : (T.durationBound initial:ℝ) ≤ B*L := (hCap L hL).1
  have hSep j (hij : j ≠ i) : ∃ a, N ≤ F.count a ∧
      CausalPolicy.halfAffinity (M.law i) (M.law j) a ≤ q := by
    obtain ⟨a,ha⟩ := M.distinguishable i j hij.symm
    exact ⟨a,AdaptiveTree.tourFallback_occurs q L a,hAff i j a ha⟩
  let seed : Measure PUnit.{u+1} := Measure.dirac PUnit.unit
  letI : IsProbabilityMeasure seed := by dsimp [seed]; infer_instance
  let tr := CausalTrace.realizedTrace (R := PUnit.{u+1}) (Y := Y)
  let p := (T.controller M.law initial label).policy seed
  let μ (j : H) := p.realizedLaw (M.law j)
  letI (j : H) : IsProbabilityMeasure (μ j) := inferInstanceAs
    (IsProbabilityMeasure (p.realizedLaw (M.law j)))
  have hLaw j : tr.HasCausalLaw (μ j) p (M.law j) :=
    p.realizedLaw_hasCausalLaw (M.law j)
  have hErr := M.deployed_error_le t c F initial th label tr (μ := μ)
    seed hLaw i N hql.le hSep
  have hfin : (Fintype.card H:ℝ≥0∞) *
      (ENNReal.ofReal (Real.exp (-th)) + ((T.durationBound initial+1:ℕ):ℝ≥0∞)*q^N) ≠ ⊤ := by
    apply ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    apply ENNReal.add_ne_top.mpr
    exact ⟨ENNReal.ofReal_ne_top,ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top (hql.trans ENNReal.one_lt_top).ne)⟩
  have h := ENNReal.toReal_mono hfin hErr
  change (X.law i).real {ω | X.stopped.report ω ≠ label i} ≤ _
  refine h.trans ?_
  have hMass : 0 ≤ Real.exp (-th) := Real.exp_nonneg _
  have hCeil : Real.exp (-th) = Real.exp (-L)/(2*m) := by
    change Real.exp (-(L+Real.log (2*m))) = _
    rw [neg_add,Real.exp_add,Real.exp_neg (Real.log (2*m)),Real.exp_log (by positivity)]
    ring
  rw [ENNReal.toReal_mul,ENNReal.toReal_add _ _,ENNReal.toReal_mul,
    ENNReal.toReal_natCast,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hMass]
  · have hfb := tourFallback_error_le hq hql L
    have hB' : (T.durationBound initial:ℝ)+1 ≤ B*L+1 := by linarith
    have hNon : 0 ≤ (q^N).toReal := ENNReal.toReal_nonneg
    have hCapTail : ((T.durationBound initial:ℝ)+1)*(q^N).toReal ≤
        (B*L+1)*Real.exp (-2*L) :=
      mul_le_mul hB' hfb hNon (by positivity)
    simp only [Nat.cast_add,Nat.cast_one]
    rw [hCeil]
    change m*(Real.exp (-L)/(2*m)+_) ≤ _
    have he : Real.exp (-2*L) = Real.exp (-L)*Real.exp (-L) := by
      rw [← Real.exp_add]
      congr 1 <;> ring
    rw [he] at hCapTail
    have hh := (mul_lt_mul_of_pos_right hTail (Real.exp_pos (-L))).le
    have he₂ : ((T.durationBound initial:ℝ)+1)*(q^N).toReal ≤ Real.exp (-L)/(2*m) := by
      calc
        _ ≤ (B*L+1)*(Real.exp (-L)*Real.exp (-L)) := hCapTail
        _ ≤ (1/(2*m))*Real.exp (-L) := by simpa only [mul_assoc] using hh
        _ = _ := by ring
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl he₂) hm.le).trans_eq ?_
    field_simp [hm.ne'] <;> ring
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top (hql.trans ENNReal.one_lt_top).ne)

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
