module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCyclicAcceptance
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentUpper
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentUpper

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSingletonClass H] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Y]
    {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

namespace CyclicLaunchSchedule

variable {B} (D : B.CyclicLaunchSchedule)

theorem tourCardPos (D : B.CyclicLaunchSchedule) : 0 < Fintype.card B.coreActions :=
  D.core_size ▸ D.core_pos

def tourWeight : ℝ :=
  minimumHamiltonianWeight (fun a b : B.coreActions => M.transition a.val b.val) D.tourCardPos

def stageCoefficient : ℝ :=
  ((Fintype.card B.coreActions:ℝ)-1)/(Fintype.card B.coreActions:ℝ)*D.tourWeight/Real.log 2

theorem tourWeight_nonneg : 0 ≤ D.tourWeight := by
  rw [tourWeight,← D.tour_weight]
  exact Finset.sum_nonneg fun _ _ => M.transition_nonneg _ _

theorem stage_budget_exact (L : ℝ) (hPrice : M.κ=1) :
    (B.fixedPrefixLaunch D.start (D.configs L) D.affinity L).billStageBudget (M.price 1) =
      ((((D.core.length-1:ℕ):ℝ)/D.core.length)*(D.configs L).stages+1)*D.tourWeight := by
  let T := B.fixedPrefixLaunch D.start (D.configs L) D.affinity L
  have hCore : T.core=D.core := (D.config_data L).1
  have hr : 0<T.core.length := by rw [hCore]; exact D.core_pos
  have hW : M.price 1 = M.transition := by
    funext a b
    simp [MacroscopicExperiment.price,hPrice]
  have hGet (n : ℕ) :
      cyclicTourAction hr (fun j : Fin T.core.length => T.core[j.val]) n =
        listedSchedule D.start.val T.core (n%T.core.length) := by
    simp only [cyclicTourAction,listedSchedule,List.getElem?_eq_getElem (Nat.mod_lt _ hr),Option.getD_some]
  unfold FixedPrefixPlan.billStageBudget
  rw [hW,dif_pos hr]
  change ((((T.core.length-1:ℕ):ℝ)/T.core.length)*T.stages+1)*
    (∑ n ∈ Finset.range T.core.length, M.transition
      (cyclicTourAction hr (fun j : Fin T.core.length => T.core[j.val]) n)
      (cyclicTourAction hr (fun j : Fin T.core.length => T.core[j.val]) (n+1))) = _
  simp_rw [hGet]
  change ((((T.core.length-1:ℕ):ℝ)/T.core.length)*T.stages+1)*
    (∑ n ∈ Finset.range T.core.length,
      M.transition (listedSchedule D.start.val T.core (n%T.core.length))
        (listedSchedule D.start.val T.core ((n+1)%T.core.length))) = _
  rw [hCore,D.tour_weight]
  rfl

theorem exists_expected_switch_bill_bound (hPrice : M.κ=1) (a₀ : A)
    (U : ℝ)
    (hU : ∀ᶠ L : ℝ in atTop,
      (∫ ω, (B.launchCleanupDuration D.start (D.configs L) D.affinity L ω:ℝ)
        ∂(B.launchPrefixLaw D.start (D.configs L) D.affinity L i)) ≤ U) :
    ∃ K : ℝ, ∀ᶠ L : ℝ in atTop,
      (∫ ω, B.launchPrefixSwitching D.start (D.configs L) D.affinity L a₀ ω
        ∂(B.launchPrefixLaw D.start (D.configs L) D.affinity L i)) ≤
        D.stageCoefficient*Real.log (Real.log L)+K := by
  classical
  letI : Nonempty A := ⟨D.start.val⟩
  let Z (v : A × A) := M.price 1 v.1 v.2
  let W := Finset.univ.sup' Finset.univ_nonempty Z
  have hW (a b : A) : M.price 1 a b≤W := Finset.le_sup' Z (Finset.mem_univ (a,b))
  have hW₀ : 0≤W := (M.price_nonneg (by norm_num) D.start.val D.start.val).trans (hW _ _)
  let r := D.core.length
  let c := (((r-1:ℕ):ℝ)/r)*D.tourWeight
  have hc : 0≤c := mul_nonneg (by positivity) D.tourWeight_nonneg
  have ht : D.stageCoefficient=c/Real.log 2 := by
    unfold stageCoefficient
    rw [← D.core_size]
    change ((r:ℝ)-1)/(r:ℝ)*D.tourWeight/Real.log 2 = c/Real.log 2
    simp only [c,r,Nat.cast_sub D.core_pos,Nat.cast_one]
  let K := c*D.time_allowance+D.tourWeight+
    ((B.support.card:ℝ)+D.order.length+5)*W+W*U
  refine ⟨K,?_⟩
  filter_upwards [D.scale_data,hU] with L hs hUL
  let st := D.configs L
  have he := B.launchPrefix_expected_switching_bound D.start st D.affinity L a₀
    (D.config_geometry L).2.2.2.2.2 W hW₀ hW
  have hN := mul_le_mul_of_nonneg_left hs.2.2.2.2 hc
  have hC := mul_le_mul_of_nonneg_left hUL hW₀
  have hTour := D.stage_budget_exact L hPrice
  have hLen : st.noncore.length = D.order.length := by rw [(D.config_data L).2.1,List.length_map]
  refine he.trans ?_
  rw [hTour,hLen,ht]
  change ((((r-1:ℕ):ℝ)/r)*(st.stages:ℝ)+1)*D.tourWeight+_+_ ≤ _
  calc
    _ = c*(st.stages:ℝ)+D.tourWeight+
        ((B.support.card:ℝ)+D.order.length+5)*W+
        W*(∫ ω, (B.launchCleanupDuration D.start st D.affinity L ω:ℝ)
          ∂(B.launchPrefixLaw D.start st D.affinity L i)) := by dsimp only [c]; ring
    _ ≤ c*(Real.log (Real.log L)/Real.log 2+D.time_allowance)+D.tourWeight+
          ((B.support.card:ℝ)+D.order.length+5)*W+W*U :=
      add_le_add (add_le_add (add_le_add hN le_rfl) le_rfl) hC
    _ = _ := by dsimp only [K]; ring

end CyclicLaunchSchedule

/-- The actual reliable cyclic family from the capped prefix and fresh
fallback. This is the upper-bound assembly in the unit-price model. -/
theorem exists_cyclic_operational_upper_of_cleanup
    [Nontrivial H] [Nonempty A]
    (D : B.CyclicLaunchSchedule) (a₀ : A) (label : H → ℕ) (hLabel : Function.Injective label)
    (hPrice : M.κ = 1)
    (hExp : ∀ a (k : Rival i), 0 ∈ interior (integrableExpSet (B.deploymentGain a k) (M.law i a)))
    (U K : ℝ) (hK : 0≤K)
    (hCleanup : ∀ᶠ L : ℝ in atTop,
      (∫ ω, (B.launchCleanupDuration D.start (D.configs L) D.affinity L ω:ℝ)
        ∂(B.launchPrefixLaw D.start (D.configs L) D.affinity L i)) ≤ U ∧
      ∀ a : B.support, (∫ ω in D.prefixAccept L,
        |B.launchTerminalCoordinate D.start (D.configs L) D.affinity L a ω|
        ∂(B.launchPrefixLaw D.start (D.configs L) D.affinity L i)) ≤ K) :
    ∃ (X : ℝ → M.OperationalTest) (C : ℝ), 0 ≤ C ∧
      (∀ᶠ L : ℝ in atTop, (X L).reliable label (Real.exp (-L)) ∧ (X L).integrableCost a₀ 1) ∧
      (∀ j : Rival i, Tendsto (fun L : ℝ => (X L).fixedCost a₀ j.val/L) atTop
        (𝓝 (1/M.fixedFallbackRate j.val))) ∧
      (∀ᶠ L : ℝ in atTop, (X L).fixedCost a₀ i ≤
        L/B.rate+D.stageCoefficient*Real.log (Real.log L)+C) := by
  obtain ⟨R,hR,hRare⟩ := D.actual_restart_bound hExp
  obtain ⟨Ksw,hSwitch⟩ := D.exists_expected_switch_bill_bound hPrice a₀ U (hCleanup.mono fun _ h => h.1)
  let budget (L : ℝ) := D.stageCoefficient*Real.log (Real.log L)+Ksw
  have hPrefix := B.exists_fixedPrefix_upper_of_prefix_estimates D.start D.configs D.affinity D.affinity_pos
    D.affinity_lt_one D.affinity_bound a₀ label hLabel hR hK budget
    (by
      filter_upwards [hCleanup,hSwitch,hRare] with L hCleanup hSwitch hRare
      dsimp only
      refine ⟨D.config_core_support L,D.config_noncore_support L,hRare,?_,hSwitch⟩
      rw [D.prefixAccept_eq_compl_restart L]
      exact hCleanup.2)
  obtain ⟨X,C,hC,hRel,hRival,hBound⟩ := hPrefix
  refine ⟨X,max 0 (Ksw+C),le_max_left _ _,hRel,hRival,?_⟩
  filter_upwards [hBound] with L h
  have h0 := le_max_right (0:ℝ) (Ksw+C)
  dsimp only [budget] at h
  change _ ≤ L/B.rate+_+_
  change _ ≤ L*(1/B.rate)+(D.stageCoefficient*Real.log (Real.log L)+Ksw)+C at h
  rw [show L/B.rate=L*(1/B.rate) by rw [div_eq_mul_inv,one_div]]
  linarith only [h,h0]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis
