module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.OperationalStep

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal BigOperators ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

/-- The two terms in the bad-history probability that vanish with the
confidence parameter, at a fixed depth and fixed cutoffs. -/
def switchingException (m v K δ L B ε : ℝ) : ℝ :=
  m * Real.sqrt ε + m^2 * v^2 * B / (K*δ^2*L)

/-- The stop-branch condition, checked at each depth for the revised
budget, error and likelihood slack. -/
def converseReady (η δ L v K : ℝ) : ℕ → ℝ → ℝ → ℝ → Prop
  | 0, _, _, _ => True
  | r+1, B, ε, ζ => ε ≤ η/2 ∧ stoppedDwellSlack ε η L ζ (v^2*B*L/K) ≤ 2*δ ∧
      converseReady η δ L v K r (B/η) (Real.sqrt ε) (ζ+Real.log (1/η))

/-- The accumulated cost lost by omitting bad histories in the
finite-depth Bellman induction. -/
def converseLoss (m v K η δ L floor : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | r+1, B, ε =>
      m*converseLoss m v K η δ L floor r (B/η) (Real.sqrt ε) +
        switchingException m v K δ L B ε*((r:ℝ)+1)*floor

theorem converseLoss_nonneg {m v K η δ L floor : ℝ}
    (hm : 0 ≤ m) (hK : 0 ≤ K) (hη : 0 ≤ η) (hL : 0 ≤ L) (hf : 0 ≤ floor)
    (r : ℕ) {B ε : ℝ} (hB : 0 ≤ B) :
    0 ≤ converseLoss m v K η δ L floor r B ε := by
  induction r generalizing B ε with
  | zero => exact le_rfl
  | succ r ih =>
    have h := ih (ε := Real.sqrt ε) (div_nonneg hB hη)
    rw [converseLoss]
    unfold switchingException
    positivity

namespace MacroscopicExperiment

variable {H A Y : Type u} [Fintype H] [Fintype A] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSingletonClass A]
    (M : MacroscopicExperiment H A Y)

set_option maxHeartbeats 2400000 in
/-- The operational macroscopic converse at any finite Bellman depth.
The observations, competing decisions, expected costs and switched
continuations are all taken under the given adaptive policy. -/
theorem macroscopic_converse_depth
    {η δ L σmax πmin smin floor : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) (hδ : 0 < δ) (hL : 0 < L)
    (hπ : 0 < πmin) (hs : 0 < smin) (hFloor : 0 ≤ floor)
    (hPrice : ∀ a b, a ≠ b → floor ≤ M.κ*M.transition a b)
    (hπmin : ∀ i, πmin ≤ M.prior i) (hsmin : ∀ b, smin ≤ M.sampling b)
    (hVar : ∀ i j b, variance (llr (M.law i b) (M.law j b)) (M.law i b) ≤ σmax^2)
    (r : ℕ) (hρ : 4*(Fintype.card H:ℝ)^2*(r:ℝ)*η ≤ 1)
    {Ω R I : Type u} [MeasurableSpace Ω] [MeasurableSpace R] [Fintype I]
    (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A) (d : StoppedPolicy tr) (a : A)
    (hyp : I → H) (hinj : Function.Injective hyp) (i₀ : I) (label : H → ℕ)
    (ha : ∀ i, M.law (hyp i₀) a = M.law (hyp i) a)
    (μ : H → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (hLaw : ∀ i, tr.HasCausalLaw (μ i) policy (M.law i))
    (g : I → H → ℝ) (hg : ∀ i j, 0 ≤ g i j ∧ g i j ≤ 1)
    {B ε ζ : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (hζ : 0 ≤ ζ)
    (hReady : converseReady η δ L σmax (πmin*smin) r B ε ζ)
    (hCost : ∀ i, Integrable (M.normalizedCost tr policy d a L) (μ (hyp i)))
    (hBudget : M.bayesianCost tr policy d a L hyp μ ≤ B)
    (hErr : ∀ i, (μ (hyp i)).real {ω | d.report ω ≠ label (hyp i)} ≤ ε)
    (hReport : ∀ i j, hyp i ≠ j →
      (μ j).real {ω | d.report ω = label (hyp i)} ≤ Real.exp (-g i j*L+ζ)) :
    let m := (Fintype.card H : ℝ)
    (1-4*m^2*(r:ℝ)*η)*cappedRequiredTreeValue M.prior M.sampling M.transition M.κ
      hyp M.divergence a (fun i j => max (g i j-2*(r:ℝ)*δ) 0) ((r:ℝ)*floor) -
        converseLoss m σmax (πmin*smin) η δ L floor r B ε ≤
      M.bayesianCost tr policy d a L hyp μ := by
  classical
  induction r generalizing Ω R I a B ε ζ with
  | zero =>
    have hne := M.exists_requiredTree hyp a (fun i j => max (g i j - 2*(0:ℝ)*δ) 0) fun i j =>
      max_le ((sub_le_self _ (by positivity)).trans (hg i j).2) zero_le_one
    have hZ := cappedRequiredTreeValue_zero M.prior M.sampling M.transition M.κ
      (fun b => (M.samplingPositive b).le) M.transition_nonneg M.κPositive.le hne
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero] at hZ
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, one_mul, converseLoss, hZ]
    exact M.bayesianCost_nonneg tr policy d a L hyp μ hL.le
  | succ r ih =>
    rcases hReady with ⟨hεη,hSlack,hReady'⟩
    let m := (Fintype.card H : ℝ)
    have hcard : 1 ≤ Fintype.card H := Fintype.card_pos_iff.mpr ⟨hyp i₀⟩
    have hm : 1 ≤ m := by
      change (1:ℝ) ≤ (Fintype.card H : ℝ)
      exact_mod_cast hcard
    let K := πmin*smin
    let cap := ((r:ℝ)+1)*floor
    let req (i : I) (j : H) := max (g i j-2*((r:ℝ)+1)*δ) 0
    let F := cappedRequiredTreeValue M.prior M.sampling M.transition M.κ hyp M.divergence a req cap
    let q := switchingException m σmax K δ L B ε
    let ξ := converseLoss m σmax K η δ L floor r (B/η) (Real.sqrt ε)
    let σ := tr.initialRunExit policy d.time a
    let S := tr.switching policy d.time a
    let G := M.goodSwitches tr policy d a hyp label μ ε B η δ L
    let ref := hyp i₀
    let C (ω : Ω) := (∑ i, M.prior (hyp i))*M.normalizedPrefix tr policy d a L ω +
      ∑ i, M.prior (hyp i)*(M.expectedTail tr policy d a L (hyp i) ω).toReal
    have hC := M.bayesianCost_eq_integral tr policy d a L hyp ref ha μ hLaw hL hCost i₀
    have hCpos (ω : Ω) : 0 ≤ C ω :=
      add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => (M.priorPositive _).le)
        (M.normalizedPrefix_nonneg tr policy d a L hL.le ω))
        (Finset.sum_nonneg fun _ _ => mul_nonneg (M.priorPositive _).le ENNReal.toReal_nonneg)
    have hGs := M.goodSwitches_subset tr policy d a hyp label μ ε B η δ L
    have hGm := M.measurableSet_goodSwitches tr policy d a hyp label μ ε B η δ L
    have hbad := M.operational_bad_history_bound tr policy d a hyp hinj label ref ha μ hLaw
      hε hB hη hδ hL hπ hs (fun i => hπmin (hyp i)) hsmin hVar hCost hBudget hErr
    have hρr : 4*m^2*(r:ℝ)*η ≤ 1 := by
      have h := mul_nonneg (mul_nonneg (show 0 ≤ (4:ℝ) from by norm_num) (sq_nonneg m)) hη.le
      rw [Nat.cast_succ] at hρ
      nlinarith only [h,hρ]
    have hcap : 0 ≤ cap := by dsimp [cap]; positivity
    have hreq (i : I) (j : H) : req i j ≤ 1 :=
      max_le ((sub_le_self _ (by positivity)).trans (hg i j).2) zero_le_one
    have hF := cappedRequiredTreeValue_bounds M.prior M.sampling M.transition M.κ
      (fun i => (M.priorPositive i).le) (fun b => (M.samplingPositive b).le)
      M.transition_nonneg M.κPositive.le hcap (M.priorSum_le_one hyp hinj)
      (M.exists_requiredTree hyp a req hreq)
    have hq : 0 ≤ q := by dsimp [q, switchingException, K]; positivity
    have hξ : 0 ≤ ξ :=
      converseLoss_nonneg (zero_le_one.trans hm) (mul_nonneg hπ.le hs.le) hη.le hL.le hFloor r
        (div_nonneg hB hη.le)
    have hCostPhysical (i : I) :
        Integrable (tr.policyCost policy M.sampling (M.price L) a d.time) (μ (hyp i)) := by
      simpa only [normalizedCost, div_mul_cancel₀ _ hL.ne'] using (hCost i).mul_const L
    have hDuration (i : I) := tr.expected_policy_duration_le policy M.sampling (M.price L) a d.time
      d.measurable_time (M.prior ∘ hyp) (μ ∘ hyp) hs hπ hsmin (M.price_nonneg hL.le)
      (fun i => hπmin (hyp i)) hL hCostPhysical
      (by simpa only [bayesianCost, normalizedCost, Function.comp_apply, integral_div, mul_div_assoc] using hBudget) i
    have hMoment (i : I) : σmax^2 * (∫ ω, (σ ω : ℝ) ∂μ (hyp i)) ≤ σmax^2*B*L/K := by
      have hσ_le : (∫ ω, (σ ω : ℝ) ∂μ (hyp i)) ≤ B*L/K :=
        (integral_mono_of_nonneg (ae_of_all _ fun _ => Nat.cast_nonneg _) (hDuration i).1
          (ae_of_all _ fun ω => by
            change (tr.initialRunExit policy d.time a ω : ℝ) ≤ (d.time ω : ℝ)
            exact_mod_cast tr.initialRunExit_le_stop policy d.time a ω)).trans
          (hDuration i).2
      exact (mul_le_mul_of_nonneg_left hσ_le (sq_nonneg σmax)).trans_eq (by ring)
    have hStop := M.retained_stop_prefix_value_le tr policy d a hyp label g hg ref ha μ hLaw
      hε hεη hη hL hζ hδ.le hVar (fun i => (hDuration i).1) hMoment hReport hErr hSlack hcap (r+1)
      (Nat.succ_pos _)
    have hStop' : (μ ref).real (retainedStopHistories (μ ref) Sᶜ η) * F - 0 ≤
        ∫ ω in retainedStopHistories (μ ref) Sᶜ η, C ω ∂μ ref := by
      rw [sub_zero]
      simp only [Nat.cast_succ] at hStop
      apply hStop.trans
      have hpi := (M.normalizedCost_integral_eq_prefix_tail tr policy d a L hL
        (ha i₀) (hLaw ref) (hLaw (hyp i₀)) (hCost i₀)).1
      apply integral_mono (hpi.const_mul _).integrableOn hC.1.integrableOn
      exact fun _ => le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (M.priorPositive _).le ENNReal.toReal_nonneg)
    have hAeTerm : ∀ᵐ ω ∂μ ref, ∀ i,
        let n := σ ω
        (policy.trajectoryRestart (M.law i) n (tr.atTime n ω)) (d.announcedRule.futurePaths n)ᶜ = 0 := by
      apply ae_all_iff.mpr
      intro i
      exact tr.ae_initialRunExit_restart_terminates policy (M.law ref) (M.law i)
        (hLaw ref) (hLaw i) (M.absolutelyContinuous _ _) (M.absolutelyContinuous _ _)
        d.time d.report d.time_slice d.announcedRule d.announce_eq a
    have hSwitch : ∀ᵐ ω ∂(μ ref).restrict G, (1-4*m^2*(r:ℝ)*η)*F - m*ξ ≤ C ω := by
      filter_upwards [ae_restrict_mem hGm, ae_restrict_of_ae hAeTerm,
        ae_restrict_of_ae hC.2.1] with ω hω hTerm hFin
      let n := σ ω
      let x := tr.atTime n ω
      let b := tr.exitAction policy d.time a ω
      let dt := (n:ℝ)/L
      let rr := d.announcedRule
      let t := rr.futureTrace n
      let p := policy.restartAt n x
      let stop := rr.futureDecision n
      let ν := fun i => rr.futureLaw n (policy.trajectoryRestart (M.law i) n x)
      let g' (i : I) (j : H) := max (g i j - dt*M.divergence a (hyp i) j - 2*δ) 0
      let classOf := M.classOf hyp b
      let Q := M.lawClasses hyp b
      letI (k : Q) : Fintype {i // classOf i = k} := Fintype.ofFinite _
      have hdt : 0 ≤ dt := div_nonneg (Nat.cast_nonneg _) hL.le
      have hba : a ≠ b := Ne.symm (tr.exitAction_ne_of_switching policy d.time a (hGs hω))
      obtain ⟨hLaw',hProb',hCost',hEq',hB',hErr',hRep'⟩ :=
        M.goodSwitch_future_budgets tr policy d a hyp label μ g hη hη₁ hδ.le hL hζ
          hReport hω hTerm hFin
      letI (i : H) : IsProbabilityMeasure (ν i) := hProb' i
      let oldCharge := (∑ i, M.prior (hyp i))*(M.sampling a*dt + M.κ*M.transition a b)
      let value (k : Q) :=
        cappedRequiredTreeValue M.prior M.sampling M.transition M.κ
          (fun i : {i // classOf i = k} => hyp i.val) M.divergence b
          (fun i j => max (req i.val j - dt*M.divergence a (hyp i.val) j) 0) ((r:ℝ)*floor)
      let remain (k : Q) :=
        M.bayesianCost t p stop b L (fun i : {i // classOf i = k} => hyp i.val) ν
      have hsum : (∑ k, remain k) = M.bayesianCost t p stop b L hyp ν :=
        sum_classes classOf (fun i => M.prior (hyp i)*∫ y, M.normalizedCost t p stop b L y ∂ν (hyp i))
      have hgn (i : I) (j : H) : 0 ≤ g' i j ∧ g' i j ≤ 1 := by
        have hdrift := mul_nonneg hdt (M.divergence_nonneg a (hyp i) j)
        have hmax : g i j - dt*M.divergence a (hyp i) j - 2*δ ≤ 1 :=
          by linarith only [(hg i j).2,hdrift,hδ.le]
        exact ⟨le_max_right _ _,max_le hmax zero_le_one⟩
      have hChild (k : Q) : (1-4*m^2*(r:ℝ)*η)*value k - ξ ≤ remain k := by
        obtain ⟨i₁,hi₁⟩ := M.classOf_surjective hyp b k
        let includeRoute (i : {i // classOf i = k}) := hyp i.val
        have hSame (i : {i // classOf i = k}) : M.law (hyp i₁) b = M.law (includeRoute i) b :=
          congrArg Subtype.val (hi₁.trans i.property.symm)
        have hb : remain k ≤ B/η := by
          apply (Finset.single_le_sum (f := remain) (fun k' _ => M.bayesianCost_nonneg
            t p stop b L _ ν hL.le) (Finset.mem_univ k)).trans
          exact hsum.trans_le hB'
        have h := ih hρr t p stop b includeRoute (hinj.comp Subtype.val_injective)
          ⟨i₁,hi₁⟩ hSame ν hLaw' (fun i j => g' i.val j) (fun i => hgn i.val)
          (div_nonneg hB hη.le) (Real.sqrt_nonneg ε)
          (add_nonneg hζ (Real.log_nonneg ((le_div_iff₀ hη).mpr (by simpa using hη₁))))
          hReady' (fun i => hCost' i.val) hb (fun i => hErr' i.val) (fun i => hRep' i.val)
        have hh (i : {i // classOf i = k}) (j : H) :
            max (g' i.val j - 2*(r:ℝ)*δ) 0 =
              max (req i.val j - dt*M.divergence a (hyp i.val) j) 0 := by
          unfold g' req
          rw [bellman_residual_threshold hδ.le]
          by_cases hz : 0 ≤ g i.val j - 2*((r:ℝ)+1)*δ
          · rw [max_eq_left hz]
          · have hnon := mul_nonneg hdt (M.divergence_nonneg a (hyp i.val) j)
            have hleft : g i.val j - 2*((r:ℝ)+1)*δ - dt*M.divergence a (hyp i.val) j ≤ 0 :=
              (sub_le_self _ hnon).trans (le_of_not_ge hz)
            rw [max_eq_right (le_of_not_ge hz), max_eq_right (sub_nonpos.mpr hnon),
              max_eq_right hleft]
        have hMat : (fun (i : {i // classOf i = k}) (j : H) => max (g' i.val j - 2*(r:ℝ)*δ) 0) =
            fun i j => max (req i.val j - dt*M.divergence a (hyp i.val) j) 0 :=
          funext fun i => funext (hh i)
        rw [hMat] at h
        exact h
      have hFC : F ≤ oldCharge + ∑ k, value k :=
        cappedRequiredTreeValue_le_switch classOf hdt (M.classOf_separates hyp b)
          (fun k => M.exists_requiredTree _ b _ fun i j => max_le
            ((sub_le_self _ (mul_nonneg hdt (M.divergence_nonneg a _ _))).trans (hreq i.val j)) zero_le_one)
          M.prior (fun i => (M.priorPositive i).le) M.sampling M.transition M.κ
          (fun b => (M.samplingPositive b).le) M.transition_nonneg M.κPositive.le
          (M.transitionZero a) r hFloor (hPrice a b hba)
      have hCC : C ω = oldCharge + ∑ k, remain k := by
        rw [hsum,hEq', ENNReal.toReal_sum (fun i _ =>
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hFin i).ne)]
        simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (M.priorPositive _).le]
        unfold C oldCharge
        rw [M.normalizedPrefix_eq tr policy d a ω hL, ite_eq_left (show n < d.time ω from hGs hω)]
      have hQ : (Fintype.card Q : ℝ) ≤ m := by
        change (Fintype.card (M.lawClasses hyp b) : ℝ) ≤ (Fintype.card H : ℝ)
        exact_mod_cast (Fintype.card_le_of_surjective classOf (M.classOf_surjective hyp b)).trans
          (Fintype.card_le_of_injective hyp hinj)
      rw [hCC]
      have hOld : 0 ≤ oldCharge :=
        mul_nonneg (Finset.sum_nonneg fun _ _ => (M.priorPositive _).le)
          (add_nonneg (mul_nonneg (M.samplingPositive a).le hdt)
            (mul_nonneg M.κPositive.le (M.transition_nonneg a b)))
      exact bellman_switch_history_lower value remain hQ (by positivity) hρr hξ hOld hChild hFC
    have htotal := bellman_integrate_step (μ ref) hGm disjoint_compl_left
      (compl_union_self S) hGs C hC.1 (ae_of_all _ hCpos) hm hη.le hq hρr hF.1 hF.2 hξ
      (by simpa only [q, switchingException, K, add_assoc, add_left_comm, add_comm] using hbad)
      hStop' hSwitch
    rw [hC.2.2] at htotal
    simpa only [Nat.cast_succ, converseLoss, q, cap, ξ, m, K, req, mul_assoc, add_zero] using htotal

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
