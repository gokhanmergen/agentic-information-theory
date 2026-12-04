module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ConverseBudgetEvents
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ConverseConfidenceScales
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ConversePolicyFloor
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.CoreTourOptima

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
    {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

/-- The canonical deficit penalty evaluated on the actual stopped walk.
The two coefficients are the positive outside-action slack and the
terminal-coordinate multiplier in the weighted deficit reduction. -/
def cyclicPenalty {Ω R : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
    (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A) (a₀ : A)
    (L δ c₀ : ℝ) (τ : Ω → ℕ) (E : Set Ω) (ω : Ω) : ℝ :=
  tr.stoppedSwitchCost policy a₀ M.transition τ ω +
    δ * tr.stoppedOutsideCount policy B.support τ ω +
    E.indicator (fun ω => c₀ * ∑ a : B.support,
      |policy.coordinateHistory B.fullReward (fun a => L*B.count a) (τ ω) (tr.atTime (τ ω) ω) a.val|) ω

/-- The expected chronological penalty for the cyclic core, uniformly
over all stopped policies satisfying the error budget. -/
theorem cyclic_penalty_lower (hCore : B.coreActions.Nonempty) (hBE : ShevtsovaBerryEsseen.{u})
    (hThird : ∀ a (j : B.active), Integrable (fun y => |B.ratio a j y|^3) (M.law i a))
    (δ c₀ : ℝ) (hδ : 0 < δ) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ {Ω R : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
        (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A) (a₀ : A)
        {μ : Measure Ω} [IsProbabilityMeasure μ], tr.HasCausalLaw μ policy (M.law i) →
      ∀ (τ : Ω → ℕ), (∀ n, MeasurableSet[tr.historySigma n] {ω | τ ω = n}) →
      ∀ E : Set Ω, MeasurableSet E → μ.real Eᶜ ≤ Real.exp (-L) →
      Integrable (B.cyclicPenalty tr policy a₀ L δ c₀ τ E) μ →
      (minimumCycleMean (fun a b : B.coreActions => M.transition a.val b.val)/Real.log 2) *
        Real.log (Real.log L) - C*Real.log (Real.log (Real.log L)) ≤
        ∫ ω, B.cyclicPenalty tr policy a₀ L δ c₀ τ E ω ∂μ := by
  classical
  let S := B.support
  let Rcore := B.coreActions
  let inc := B.fullReward
  let v := minimumCycleMean (fun a b : Rcore => M.transition a.val b.val)
  have hSub : Rcore ⊆ S := B.coreActions_subset
  let a := hCore.choose
  have ha : a ∈ Rcore := hCore.choose_spec
  have hCard : 2 ≤ Fintype.card Rcore := by
    obtain ⟨d,hd,hne,_⟩ := B.coreActions_every_vertex a ha
    rw [Fintype.card_coe]
    exact Finset.one_lt_card.mpr ⟨d,hd,a,ha,hne⟩
  have hv : 0 ≤ v := (minimumCycleMean_positive (fun a b : Rcore => M.transition a.val b.val)
    hCard (fun a b => M.transition_nonneg a.val b.val)
    (fun a b hab => M.transitionPositive a.val b.val (fun h => hab (Subtype.ext h)))).le
  let c := B.count a/2
  have hc : 0 < c := half_pos (B.count_positive a (hSub ha))
  let F (p : A × Rcore) := ∫⁻ y, ‖inc p.1 p.2.val y‖ₑ ∂M.law i p.1
  let Q := ∑ p, F p
  have hQ : Q ≠ ∞ := (ENNReal.sum_lt_top.mpr fun p _ => by
    apply lt_top_iff_ne_top.mpr
    have hI := (B.fullReward_memLp p.1 p.2.val (hSub p.2.property)).integrable (by norm_num)
    exact hI.hasFiniteIntegral.ne).ne
  have hQF (b d : A) (hd : d ∈ Rcore) : (∫⁻ y, ‖inc b d y‖ₑ ∂M.law i b) ≤ Q :=
    Finset.single_le_sum (f := F) (fun _ _ => bot_le) (Finset.mem_univ (b,⟨d,hd⟩))
  obtain ⟨m₀,C₁,C₂,C₃,hm₀,hC₁,hC₂,hC₃,hDrop⟩ :=
    CausalTrace.core_epoch_drop_uniform (M.law i) hBE S Rcore hSub hCore inc
      B.fullReward_measurable
      (fun a ha d hd => B.fullReward_mean a d (hSub ha) (hSub hd))
      (fun a _ d hd => B.fullReward_memLp a d (hSub hd))
      (fun a _ d hd => B.fullReward_third_moment a d (hSub hd) (hThird a))
      B.coreActions_every_vertex
  let A₀ := max 1 C₁
  have hA₀ : 1 ≤ A₀ := le_max_left _ _
  let C₄ := C₂*Real.exp (Real.log 2/16)+C₃
  have hC₄ : 0 ≤ C₄ := by dsimp only [C₄]; positivity
  obtain ⟨C,D,hC,hD,hK⟩ := eventually_converse_threshold_count A₀ c hA₀ hc
  let R₀ := 1+8*(Rcore.card:ℝ)*Q.toReal+(4/3:ℝ)*(3+1024*C₄)/32^2
  have hR₀ : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  refine ⟨v*C+v*Rcore.card+R₀*v*D,?_⟩
  filter_upwards [hK,eventually_converse_confidence_budgets c v δ c₀ C D Rcore.card m₀
    hc hv hδ hc₀ hC hD] with L hThreshold hBudgets
  dsimp only at hThreshold hBudgets
  let y := Real.log L
  let z := Real.log y
  let x₀ := Real.log (c*L)
  let b := y^32/4
  let N : ℕ := ⌈y^10⌉₊
  let Bfloor := 32*z
  obtain ⟨K,hPrior,_,hKLow,hKHigh⟩ := hThreshold
  obtain ⟨hL,hz,hzLog,hB,hb,hbInit,hmMin,hFloor,_,hAlpha,hN,hLarge,hTerm,hr⟩ := hBudgets
  let m (k : ℕ) := Real.exp (converseLogScale A₀ x₀ (min k K))
  have hB' : 1 ≤ Bfloor := by linarith
  obtain ⟨hm,hbFloor⟩ := converse_clipped_thresholds A₀ x₀ Bfloor hA₀ hB' K hPrior
  have hDom (e : ℕ) (he : e ≤ K) : y^32 ≤ m e := by
    have h := hbFloor e he
    rw [hFloor] at h
    exact h
  intro Ω R _ _ tr policy a₀ μ _ hLaw τ hτ E hE hErr hI
  have hτm : Measurable τ := by
    apply measurable_to_countable'
    intro n
    exact tr.historySigma_le n _ (hτ n)
  obtain ⟨reference,_⟩ := nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ) (by simp)
  let initial : A → ℝ := fun d => L*B.count d
  let PeeledBad : Set Ω := {ω | ¬ ∀ n, tr.sampleAction policy n ω ∈ S →
    tr.sampleAction policy n ω ∉ Rcore → ∀ d ∈ Rcore, tr.coordinateIncrement policy inc d n ω = 0}
  have hPeeled : μ PeeledBad = 0 := by
    exact ae_iff.mp (CausalTrace.HasCausalLaw.ae_peeled_coordinates_zero tr policy hLaw
      S Rcore inc B.fullReward_measurable
      (fun a ha hna d hd => B.fullReward_peeled_zero_ae a d ha hna hd))
  obtain ⟨Znull,hZsub,hZm,hZmass⟩ := exists_measurable_superset_of_null hPeeled
  let pOut := (Rcore.card:ℝ)*(Q.toReal*N/b)
  obtain ⟨Gsmall,Gbudget,hGs,hGb,hGP,hDisp,hCount,hOut⟩ :=
    CausalTrace.HasCausalLaw.outside_budget_events tr policy hLaw S Rcore inc B.fullReward_measurable
      Q hQ hQF τ hτm N b hb Znullᶜ hZm.compl (by simp [Measure.real,hZmass])
  have hp0 : ∀ ω ∈ Gsmall, ∀ n < τ ω, tr.sampleAction policy n ω ∈ S →
      tr.sampleAction policy n ω ∉ Rcore → ∀ d ∈ Rcore, tr.coordinateIncrement policy inc d n ω = 0 := by
    intro ω hω
    have hnot : ω ∉ PeeledBad := fun hm => hGP hω (hZsub hm)
    have hp : ∀ n, tr.sampleAction policy n ω ∈ S →
        tr.sampleAction policy n ω ∉ Rcore → ∀ d ∈ Rcore, tr.coordinateIncrement policy inc d n ω = 0 :=
      Classical.not_not.mp hnot
    exact fun n _ => hp n
  let p (e : ℕ) := 3/(converseLogScale A₀ x₀ e)^2+C₄*Real.exp (-converseLogScale A₀ x₀ e/16)
  have hp (e : ℕ) (he : e < K) : μ.real
      (tr.coreEpochDrop policy Rcore hCore inc initial τ e (m e) (m (e+1)) Gsmall) ≤ p e := by
    have hWidth₀ : b ≤ Real.exp (converseLogScale A₀ x₀ (e+1))/4 := by
      have hd := hDom (e+1) (Nat.succ_le_of_lt he)
      dsimp only [m] at hd
      rw [min_eq_left (Nat.succ_le_of_lt he)] at hd
      exact div_le_div_of_nonneg_right hd (by norm_num)
    have hXe : 3 ≤ converseLogScale A₀ x₀ e := hB.trans (hPrior e he.le)
    have hNext : 0 ≤ converseLogScale A₀ x₀ (e+1) :=
      (zero_le_one.trans hB').trans (hPrior _ (Nat.succ_le_of_lt he))
    obtain ⟨hOne,hWidth,hQuarter,hProb⟩ :=
      converse_tube_probability_arithmetic A₀ x₀ e hA₀ C₁ C₂ C₃ hC₁.le (le_max_right ..)
        hC₂.le hC₃ hXe hNext b hb.le hWidth₀
    have heq : m e = Real.exp (converseLogScale A₀ x₀ e) := by simp [m,min_eq_left he.le]
    have heq' : m (e+1) = Real.exp (converseLogScale A₀ x₀ (e+1)) := by
      simp [m,min_eq_left (Nat.succ_le_of_lt he)]
    exact (hDrop hLaw a₀ reference initial τ hτ e _ _ b
      (hmMin.trans (hDom e he.le)) (by simpa only [heq'] using hOne)
      (by simpa only [heq,heq'] using hWidth) (by simpa only [heq,heq'] using hQuarter)
      Gsmall hp0 hDisp).trans (by simpa only [heq,heq'] using hProb)
  let V ω := δ*tr.stoppedOutsideCount policy S τ ω
  let T ω := E.indicator (fun ω => c₀ * ∑ a : S,
    |policy.coordinateHistory inc initial (τ ω) (tr.atTime (τ ω) ω) a.val|) ω
  have hV (ω : Ω) : 0 ≤ V ω := by
    dsimp only [V]
    rw [tr.stoppedOutsideCount_eq_card policy S τ ω]
    positivity
  have hT (ω : Ω) : 0 ≤ T ω := by
    dsimp only [T]
    exact Set.indicator_nonneg (fun _ _ => mul_nonneg hc₀.le
      (Finset.sum_nonneg (fun _ _ => abs_nonneg _))) _
  have hVK (ω : Ω) (hω : ω ∈ Gbudget) (hNS : ω ∉ Gsmall) : v*K ≤ V ω :=
    (mul_le_mul_of_nonneg_left hKHigh hv).trans
      (hLarge.trans (mul_le_mul_of_nonneg_left (hCount ω hω hNS).le hδ.le))
  have hTK (ω : Ω) (hω : ω ∈ E)
      (hS : m K ≤ tr.corePotential policy Rcore hCore inc initial (τ ω) ω) : v*K ≤ T ω := by
    obtain ⟨d,hd,hD'⟩ := (tr.le_corePotential_iff policy Rcore hCore inc initial (τ ω) ω (m K)).mp hS
    have hSum := Finset.single_le_sum
      (f := fun a : S => |policy.coordinateHistory inc initial (τ ω) (tr.atTime (τ ω) ω) a.val|)
      (fun a _ => abs_nonneg _) (Finset.mem_univ (⟨d,hSub hd⟩ : S))
    have h := hTerm.trans (mul_le_mul_of_nonneg_left
      ((hDom K le_rfl).trans (hD'.trans hSum)) hc₀.le)
    simpa only [T,Set.indicator_of_mem hω] using (mul_le_mul_of_nonneg_left hKHigh hv).trans h
  have hStart : ∃ d ∈ Rcore, m 0 + b ≤ |initial d| := by
    refine ⟨a,ha,?_⟩
    have h0 : m 0 = c*L := by
      simp only [m,Nat.zero_min,converseLogScale,x₀]
      exact Real.exp_log (mul_pos hc (zero_lt_one.trans hL))
    have ha' : 0 < B.count a := B.count_positive a (hSub ha)
    have hLi : 0 ≤ L := by linarith
    rw [h0,show initial a = L*B.count a from rfl,abs_of_nonneg (mul_nonneg hLi ha'.le)]
    change b ≤ c*L at hbInit
    dsimp only [c] at hbInit ⊢
    linarith only [hbInit]
  have hKmin : (Rcore.card:ℝ) ≤ K := hr.trans hKLow
  have hRaw := tr.converse_policy_floor policy S Rcore hCore inc B.fullReward_measurable
    initial τ hτ K m hm b E Gsmall Gbudget hE hGs hGb (Real.exp (-L)) pOut hErr hOut
    p hp a₀ M.transition M.transition_nonneg M.transitionTriangle V T hV hT hI
    hv hStart hp0 hDisp hVK hTK (mul_nonneg hv (sub_nonneg.mpr hKmin))
  have hpSum := converse_epoch_failure_sum A₀ x₀ Bfloor C₄ hA₀ hB' hC₄ K hPrior p
    (fun e _ => le_rfl)
  have hOutSmall : pOut ≤ (8*(Rcore.card:ℝ)*Q.toReal)/z^2 := by
    have h₀ : 0 ≤ (Rcore.card:ℝ)*Q.toReal := by positivity
    calc
      pOut = ((Rcore.card:ℝ)*Q.toReal)*((N:ℝ)/b) := by dsimp only [pOut]; ring
      _ ≤ ((Rcore.card:ℝ)*Q.toReal)*(8/z^2) := mul_le_mul_of_nonneg_left hN h₀
      _ = _ := by ring
  have hq : Real.exp (-L)+pOut+∑ e ∈ Finset.range K, p e ≤ R₀/z^2 := by
    calc
      _ ≤ 1/z^2+(8*(Rcore.card:ℝ)*Q.toReal)/z^2+(4/3:ℝ)*(3+1024*C₄)/Bfloor^2 :=
        add_le_add (add_le_add hAlpha hOutSmall) hpSum
      _ = R₀/z^2 := by dsimp only [R₀,Bfloor]; ring
  exact (switching_converse_coefficient z K Rcore.card v C D R₀ _ hz hzLog
    (Nat.cast_nonneg _) hv hD.le hR₀ hq hKmin hKLow hKHigh).trans hRaw

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis
