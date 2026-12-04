module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ConverseUniform

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal BigOperators ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A Y Ω R : Type u}
  [Fintype H] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  [MeasurableSpace Ω] [MeasurableSpace R]

namespace MacroscopicExperiment

variable (M : MacroscopicExperiment H A Y)

/-- The manuscript's deterministic adaptive switching tree value. -/
def macroTreeValue (a : A) : ℝ :=
  requiredTreeValue M.prior M.sampling M.transition M.κ
    (id : H → H) M.divergence a (fun _ _ => 1)

theorem macroTreeValue_nonneg (a : A) : 0 ≤ M.macroTreeValue a := by
  let g : H → H → ℝ := fun _ _ => 1
  have hne := M.exists_requiredTree id a g (fun _ _ => le_rfl)
  have h := cappedRequiredTreeValue_le_value M.prior M.sampling M.transition M.κ
    (fun i => (M.priorPositive i).le) (fun b => (M.samplingPositive b).le)
    M.transition_nonneg M.κPositive.le (cap := 0) le_rfl hne
  rwa [cappedRequiredTreeValue_zero M.prior M.sampling M.transition M.κ
    (fun b => (M.samplingPositive b).le) M.transition_nonneg M.κPositive.le hne] at h

/-- A fixed depth cap saturates the value of all observational classes
at the initial action. A single feasible full tree bounds all these values. -/
theorem exists_saturating_depth (a : A) {πmin floor : ℝ} (hπ : 0 < πmin) (hf : 0 < floor) :
    ∃ r : ℕ, 0 < r ∧ ∀ q : M.lawClasses id a,
      requiredTreeValue M.prior M.sampling M.transition M.κ
        (fun i : {i // M.classOf id a i = q} => i.val) M.divergence a (fun _ _ => 1)
        ≤ πmin * ((r:ℝ)*floor) := by
  classical
  let t : AdaptiveTree M.divergence a :=
    Classical.choice (tree_exists_of_identifiability M.divergence a M.divergence_nonneg fun i j h => by
      obtain ⟨b,hb⟩ := M.distinguishable i j h
      exact ⟨b,(M.divergence_pos_iff b i j).mpr hb⟩)
  let full : RequiredTree (id : H → H) M.divergence a (fun _ _ => 1) :=
    t.restrictRequirements (fun _ _ => le_rfl)
  let B := ∑ i, M.prior i * full.cost M.sampling M.transition M.κ i
  obtain ⟨r,hr⟩ := exists_nat_gt (B/(πmin*floor))
  have hB : B ≤ πmin * (((r+1:ℕ):ℝ)*floor) := by
    have h := (div_lt_iff₀ (mul_pos hπ hf)).mp hr
    rw [Nat.cast_succ]
    nlinarith only [h, mul_nonneg hπ.le hf.le]
  refine ⟨r+1,Nat.succ_pos _,fun q => ?_⟩
  let child := full.restrictRoutes (Subtype.val : {i // M.classOf id a i = q} → H)
  have hle : requiredTreeValue M.prior M.sampling M.transition M.κ
      (fun i : {i // M.classOf id a i = q} => i.val) M.divergence a (fun _ _ => 1) ≤
      ∑ i : {i // M.classOf id a i = q}, M.prior i.val * child.cost M.sampling M.transition M.κ i := by
    unfold requiredTreeValue
    refine csInf_le ?_ (Set.mem_range_self child)
    refine ⟨0,?_⟩
    rintro _ ⟨s,rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (M.priorPositive _).le
      (s.cost_nonneg (fun a => (M.samplingPositive a).le) M.transition_nonneg M.κPositive.le _)
  let term (i : H) := M.prior i * full.cost M.sampling M.transition M.κ i
  have hBelow : (∑ i : {i // M.classOf id a i = q}, term i.val) ≤ ∑ i, term i := by
    rw [← sum_classes (M.classOf id a) term]
    exact Finset.single_le_sum
      (f := fun k : M.lawClasses id a => ∑ i : {i // M.classOf id a i = k}, term i.val)
      (fun k _ => Finset.sum_nonneg fun i _ => mul_nonneg (M.priorPositive i.val).le
        (full.cost_nonneg (fun a => (M.samplingPositive a).le)
          M.transition_nonneg M.κPositive.le i.val)) (Finset.mem_univ q)
  exact hle.trans (hBelow.trans hB)

set_option maxHeartbeats 1000000 in
/-- The sum of the capped operational converses on the initial
observational classes yields the root converse with explicit defects. -/
theorem macroscopic_root_converse
    {η δ L σmax πmin smin floor : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) (hδ : 0 < δ) (hL : 0 < L)
    (hπ : 0 < πmin) (hs : 0 < smin) (hFloor : 0 ≤ floor)
    (hPrice : ∀ a b, a ≠ b → floor ≤ M.κ*M.transition a b)
    (hπmin : ∀ i, πmin ≤ M.prior i) (hsmin : ∀ b, smin ≤ M.sampling b)
    (hVar : ∀ i j b, variance (llr (M.law i b) (M.law j b)) (M.law i b) ≤ σmax^2)
    (r : ℕ) (hρ : 4*(Fintype.card H:ℝ)^2*(r:ℝ)*η ≤ 1) (hγ : 0 < 1-2*(r:ℝ)*δ)
    (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A) (d : StoppedPolicy tr) (a : A)
    (hLarge : ∀ q : M.lawClasses id a,
      requiredTreeValue M.prior M.sampling M.transition M.κ
        (fun i : {i // M.classOf id a i = q} => i.val) M.divergence a (fun _ _ => 1)
        ≤ πmin * ((r:ℝ)*floor))
    (label : H → ℕ) (μ : H → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (hLaw : ∀ i, tr.HasCausalLaw (μ i) policy (M.law i))
    {B ε ζ : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (hζ : 0 ≤ ζ)
    (hReady : converseReady η δ L σmax (πmin*smin) r B ε ζ)
    (hCost : ∀ i, Integrable (M.normalizedCost tr policy d a L) (μ i))
    (hBudget : M.bayesianCost tr policy d a L id μ ≤ B)
    (hErr : ∀ i, (μ i).real {ω | d.report ω ≠ label i} ≤ ε)
    (hReport : ∀ i j, i ≠ j →
      (μ j).real {ω | d.report ω = label i} ≤ Real.exp (-L+ζ)) :
    (1-4*(Fintype.card H:ℝ)^2*(r:ℝ)*η)*(1-2*(r:ℝ)*δ)*M.macroTreeValue a -
      (Fintype.card H:ℝ)*converseLoss (Fintype.card H:ℝ) σmax (πmin*smin) η δ L floor r B ε ≤
      M.bayesianCost tr policy d a L id μ := by
  classical
  let Q := M.lawClasses id a
  let classOf := M.classOf id a
  letI (q : Q) : Fintype {i // classOf i = q} := Fintype.ofFinite _
  let γ := 1-2*(r:ℝ)*δ
  let k := 1-4*(Fintype.card H:ℝ)^2*(r:ℝ)*η
  let ξ := converseLoss (Fintype.card H:ℝ) σmax (πmin*smin) η δ L floor r B ε
  let child (q : Q) := M.bayesianCost tr policy d a L (fun i : {i // classOf i = q} => i.val) μ
  let val (q : Q) := cappedRequiredTreeValue M.prior M.sampling M.transition M.κ
    (fun i : {i // classOf i = q} => i.val) M.divergence a (fun _ _ => γ) ((r:ℝ)*floor)
  have hsum : ∑ q, child q = M.bayesianCost tr policy d a L id μ :=
    sum_classes classOf (fun i => M.prior i * ∫ ω, M.normalizedCost tr policy d a L ω ∂μ i)
  have hChild (q : Q) : k * val q - ξ ≤ child q := by
    obtain ⟨i₀,hi₀⟩ := M.classOf_surjective id a q
    have he (i : {i // classOf i = q}) : M.law i₀ a = M.law i.val a :=
      congrArg Subtype.val (hi₀.trans i.property.symm)
    have hb : child q ≤ B := (Finset.single_le_sum (f := child)
      (fun _ _ => M.bayesianCost_nonneg tr policy d a L _ μ hL.le) (Finset.mem_univ q)).trans
        (hsum.trans_le hBudget)
    have h := M.macroscopic_converse_depth hη hη₁ hδ hL hπ hs hFloor hPrice hπmin hsmin hVar r hρ
      tr policy d a (fun i : {i // classOf i = q} => i.val) Subtype.val_injective ⟨i₀,hi₀⟩
      label he μ hLaw (fun _ _ => 1) (fun _ _ => ⟨zero_le_one,le_rfl⟩)
      hB hε hζ hReady (fun i => hCost i.val) hb (fun i => hErr i.val)
      (fun i j hij => by simpa only [neg_one_mul] using hReport i.val j hij)
    simpa only [val, k, ξ, γ, max_eq_left hγ.le] using h
  have hVal : γ*M.macroTreeValue a ≤ ∑ q, val q := by
    simpa only [macroTreeValue, val, γ, id_eq, mul_one] using
      (cappedRequiredTreeValue_initial_partition_ge classOf (M.classOf_separates id a)
        (fun _ _ => zero_le_one) (M.exists_requiredTree id a (fun _ _ => 1) (fun _ _ => le_rfl))
        M.prior (fun i => (M.priorPositive i).le) M.sampling M.transition M.κ
        (fun a => (M.samplingPositive a).le) M.transition_nonneg M.κPositive.le (M.transitionZero a)
        hγ (sub_le_self _ (by positivity)) (by positivity) hπmin hLarge)
  have ht := Finset.sum_le_sum fun q (_ : q ∈ (Finset.univ : Finset Q)) => hChild q
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hsum] at ht
  have hCard : (Fintype.card Q : ℝ) ≤ Fintype.card H := by
    exact_mod_cast Fintype.card_le_of_surjective classOf (M.classOf_surjective id a)
  have hk : 0 ≤ k := sub_nonneg.mpr hρ
  have hξ : 0 ≤ ξ := converseLoss_nonneg (Nat.cast_nonneg _) (mul_nonneg hπ.le hs.le)
    hη.le hL.le hFloor r hB
  change k*γ*M.macroTreeValue a - (Fintype.card H:ℝ)*ξ ≤ _
  rw [mul_assoc k γ]
  exact (sub_le_sub (mul_le_mul_of_nonneg_left hVal hk)
    (mul_le_mul_of_nonneg_right hCard hξ)).trans ht


set_option maxHeartbeats 1100000 in
/-- Uniform lower half of macroscopic switching-tree duality. For
large log-confidence, every reliable causal strategy pays at least
the deterministic tree value up to any specified positive tolerance. -/
theorem macroscopic_uniform_lower
    {σmax πmin smin floor : ℝ}
    (hπ : 0 < πmin) (hs : 0 < smin) (hf : 0 < floor)
    (hPrice : ∀ a b, a ≠ b → floor ≤ M.κ*M.transition a b)
    (hπmin : ∀ i, πmin ≤ M.prior i) (hsmin : ∀ b, smin ≤ M.sampling b)
    (hVar : ∀ i j b, variance (llr (M.law i b) (M.law j b)) (M.law i b) ≤ σmax^2)
    (a : A) (label : H → ℕ) (hLabel : Function.Injective label) {e : ℝ} (he : 0 < e) :
    ∀ᶠ L : ℝ in atTop,
      ∀ {T U : Type u} [MeasurableSpace T] [MeasurableSpace U]
        (tr : CausalTrace T U Y) (policy : CausalPolicy U Y A) (d : StoppedPolicy tr)
        (μ : H → Measure T) [∀ i, IsProbabilityMeasure (μ i)],
        (∀ i, tr.HasCausalLaw (μ i) policy (M.law i)) →
        (∀ i, Integrable (M.normalizedCost tr policy d a L) (μ i)) →
        (∀ i, (μ i).real {ω | d.report ω ≠ label i} ≤ Real.exp (-L)) →
        M.macroTreeValue a - e ≤ M.bayesianCost tr policy d a L id μ := by
  classical
  obtain ⟨r,hr,hLarge⟩ := M.exists_saturating_depth a hπ hf
  let V := M.macroTreeValue a
  let B := V+1
  let m := (Fintype.card H : ℝ)
  let x := 4*m^2*(r:ℝ)
  let y := 2*(r:ℝ)
  let u := min (e/(8*(V+1))) (1/4)
  let η := u/(x+1)
  let δ := u/(y+1)
  have hV : 0 ≤ V := M.macroTreeValue_nonneg a
  have hB : 0 < B := by dsimp [B]; positivity
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hu : 0 < u := lt_min (div_pos he (by positivity)) (by norm_num)
  have hu₁ : u ≤ 1/4 := min_le_right _ _
  have hη : 0 < η := div_pos hu (by positivity)
  have hδ : 0 < δ := div_pos hu (by positivity)
  have hη₁ : η ≤ 1 := (div_le_self hu.le (by linarith only [hx])).trans (hu₁.trans (by norm_num))
  have hX : x*η ≤ u := by
    dsimp [η]
    rw [← mul_div_assoc, div_le_iff₀ (show 0 < x+1 by positivity)]
    nlinarith only [hu]
  have hY : y*δ ≤ u := by
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ (show 0 < y+1 by positivity)]
    nlinarith only [hu]
  have hρ : x*η ≤ 1 := hX.trans (hu₁.trans (by norm_num))
  have hγ : 0 < 1-y*δ := by linarith only [hY,hu₁]
  have huV : 8*u*(V+1) ≤ e := by
    have h := (le_div_iff₀ (show 0 < 8*(V+1) by positivity)).mp
      (min_le_left (e/(8*(V+1))) (1/4))
    nlinarith only [h]
  have hprod : V-e/2 ≤ (1-x*η)*(1-y*δ)*V := by
    have h1 := mul_le_mul_of_nonneg_right hX hV
    have h2 := mul_le_mul_of_nonneg_right hY hV
    have h3 := mul_nonneg (mul_nonneg (mul_nonneg hx hη.le) (mul_nonneg hy hδ.le)) hV
    have hu2 : 2*u*V ≤ e/2 := by nlinarith only [huV,hu.le,he]
    calc
      _ ≤ V-2*u*V := by linarith only [hu2]
      _ ≤ V-x*η*V-y*δ*V := by nlinarith only [h1,h2]
      _ ≤ _ := by nlinarith only [h3]
  let eps (L : ℝ) := Real.exp (-L)
  have hEps : Tendsto eps atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have hRd := eventually_converseReady (B := B) (ζ := fun _ : ℝ => (0:ℝ))
    (v := σmax) (K := πmin*smin) hB.le (mul_pos hπ hs) hη hδ tendsto_id hEps
    (by simpa only [zero_div] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) atTop (𝓝 0))) r
  have hTend : Tendsto (fun L => m *
      converseLoss m σmax (πmin*smin) η δ L floor r B (eps L)) atTop (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      (tendsto_converseLoss (m := m) (v := σmax) (K := πmin*smin) (η := η)
        (δ := δ) (B := B) (floor := floor) tendsto_id hEps r).const_mul m
  filter_upwards [eventually_gt_atTop (0:ℝ),hRd,hTend.eventually_lt_const (by positivity : 0 < e/2)]
    with L hL hReady hLoss
  intro T U _ _ tr policy d μ _ hLaw hCost hError
  by_cases hBudget : M.bayesianCost tr policy d a L id μ ≤ B
  · have hReport (i j : H) (hij : i ≠ j) :
        (μ j).real {ω | d.report ω = label i} ≤ Real.exp (-L+(0:ℝ)) := by
      have hsub : {ω | d.report ω = label i} ⊆ {ω | d.report ω ≠ label j} :=
        fun ω h hi => hij (hLabel (h.symm.trans hi))
      simpa only [add_zero] using (measureReal_mono hsub).trans (hError j)
    have hc := M.macroscopic_root_converse hη hη₁ hδ hL hπ hs hf.le hPrice hπmin hsmin hVar r
      hρ hγ tr policy d a hLarge label μ hLaw hB.le (Real.exp_pos _).le le_rfl hReady
      hCost hBudget hError hReport
    change (1-x*η)*(1-y*δ)*V-m*converseLoss m σmax (πmin*smin) η δ L floor r B (eps L) ≤ _ at hc
    change V-e ≤ _
    linarith only [hc,hprod,hLoss]
  · change V-e ≤ _
    linarith only [not_le.mp hBudget, he, show B = V+1 from rfl]


private theorem positive_uniform_lower {T : Type*} [Fintype T] (f : T → ℝ) (h : ∀ i, 0 < f i) :
    ∃ b : ℝ, 0 < b ∧ ∀ i, b ≤ f i := by
  classical
  by_cases ht : Nonempty T
  · obtain ⟨i⟩ := ht
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ f ⟨i,Finset.mem_univ i⟩
    exact ⟨f j,h j,fun k => hj k (Finset.mem_univ k)⟩
  · exact ⟨1,zero_lt_one,fun i => (ht ⟨i⟩).elim⟩

/-- The uniform lower bound stated at error probability `α`,
with confidence normalization `ln(1/α)` and no supplied bounding
constants. -/
theorem macroscopic_lower_at_small_error
    (a : A) (label : H → ℕ) (hLabel : Function.Injective label) {e : ℝ} (he : 0 < e) :
    ∀ᶠ α : ℝ in 𝓝[>] (0:ℝ),
      ∀ {T U : Type u} [MeasurableSpace T] [MeasurableSpace U]
        (tr : CausalTrace T U Y) (policy : CausalPolicy U Y A) (d : StoppedPolicy tr)
        (μ : H → Measure T) [∀ i, IsProbabilityMeasure (μ i)],
        (∀ i, tr.HasCausalLaw (μ i) policy (M.law i)) →
        (∀ i, Integrable (M.normalizedCost tr policy d a (Real.log (1/α))) (μ i)) →
        (∀ i, (μ i).real {ω | d.report ω ≠ label i} ≤ α) →
        M.macroTreeValue a - e ≤ M.bayesianCost tr policy d a (Real.log (1/α)) id μ := by
  classical
  obtain ⟨πmin,hπ,hπmin⟩ := positive_uniform_lower M.prior M.priorPositive
  obtain ⟨smin,hs,hsmin⟩ := positive_uniform_lower M.sampling M.samplingPositive
  let f (c : {q : A × A // q.1 ≠ q.2}) := M.κ*M.transition c.val.1 c.val.2
  obtain ⟨floor,hf,hPrice⟩ := positive_uniform_lower f
    (fun c => mul_pos M.κPositive (M.transitionPositive _ _ c.property))
  let v (x : H × H × A) :=
    |variance (llr (M.law x.1 x.2.2) (M.law x.2.1 x.2.2)) (M.law x.1 x.2.2)|
  let σmax := Real.sqrt (∑ x, v x)
  have hsq : σmax^2 = ∑ x, v x := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hVar (i j : H) (b : A) :
      variance (llr (M.law i b) (M.law j b)) (M.law i b) ≤ σmax^2 := by
    rw [hsq]
    exact (le_abs_self _).trans
      (Finset.single_le_sum (f := v) (fun x _ => abs_nonneg _) (Finset.mem_univ (i,j,b)))
  have h := M.macroscopic_uniform_lower hπ hs hf (fun a b h => hPrice ⟨(a,b),h⟩)
    hπmin hsmin hVar a label hLabel he
  have hlog : Tendsto (fun α => Real.log (1/α)) (𝓝[>] (0:ℝ)) atTop := by
    have h' := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    apply h'.congr'
    filter_upwards [self_mem_nhdsWithin] with α hα
    change 0 < α at hα
    rw [Function.comp_apply, Real.log_div one_ne_zero hα.ne', Real.log_one, zero_sub]
  filter_upwards [hlog.eventually h,self_mem_nhdsWithin] with α hbound hα
  change 0 < α at hα
  intro T U _ _ tr policy d μ _ hLaw hCost hError
  have hexp : Real.exp (-Real.log (1/α)) = α := by
    rw [Real.log_div one_ne_zero hα.ne', Real.log_one, zero_sub, neg_neg, Real.exp_log hα]
  exact hbound tr policy d μ hLaw hCost (fun i => hexp.symm ▸ hError i)

theorem macroTreeValue_eq_tree_objective (a : A) :
    M.macroTreeValue a =
      sInf (Set.range fun t : AdaptiveTree M.divergence a =>
        t.bayesCost M.prior M.sampling M.transition M.κ) :=
  requiredTreeValue_full M.prior M.sampling M.transition M.κ

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
