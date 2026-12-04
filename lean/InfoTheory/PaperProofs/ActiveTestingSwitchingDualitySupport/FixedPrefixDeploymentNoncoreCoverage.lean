module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentNoncoreCounts
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentRestart

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

/-- A coordinate stays positive on the good event if the action has
used no more pulls than the full probe schedule. -/
theorem exists_launchGood_positive_of_probe_count
    (start : B.support) {q : ℝ≥0∞} (hq : 0 < q) (hQ : q < 1) :
    ∃ ε₀ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ (st : FixedPrefixDeploymentStages A),
      (∀ a ∈ st.core, a ∈ B.support) → (∀ a ∈ st.noncore, a ∈ B.support) →
      ∀ ε ∈ Icc (0:ℝ) ε₀, ∀ ω ∈ B.launchGoodEvent start st q L ε, ∀ (a : B.support) (n : ℕ),
        n ≤ B.launchCap L →
        B.launchPullCount start st q L a.val n ω ≤ (B.launchProbeActions q L).length →
        0 < B.launchCoordinate start st q L a n ω := by
  classical
  letI : Nonempty (B.support) := ⟨start⟩
  let x (a : B.support) := B.count a.val
  let m := Finset.univ.inf' Finset.univ_nonempty x
  have hm : 0 < m := by
    obtain ⟨a,_,h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
    change m = x a at h
    exact h ▸ B.count_positive a.val a.property
  refine ⟨m/4,by positivity,?_⟩
  have hR := (B.launchProbeLength_ratio_tendsto_zero hq hQ).eventually
    (eventually_lt_nhds (show 0 < m/4 by positivity))
  filter_upwards [hR,eventually_ge_atTop (1:ℝ)] with L hR hL
  intro st hCore hNoncore ε hε ω hG a n hn hCount
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hN : ((B.launchProbeActions q L).length:ℝ) < (m/4)*L := (div_lt_iff₀ hL₀).mp hR
  have hU := (abs_le.mp (hG (Sum.inl a) n hn)).1
  rw [B.launchCenteredDeviation_inl start st q L hCore hNoncore] at hU
  have hc : (B.launchPullCount start st q L a.val n ω:ℝ) ≤ (B.launchProbeActions q L).length := by
    exact_mod_cast hCount
  have hThr : L ≤ fixedPrefixThreshold H L := by
    letI : Nonempty H := ⟨i⟩
    have hh : (1:ℝ) ≤ Fintype.card H := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card H)
    exact le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hInitial : m*L ≤ fixedPrefixThreshold H L*B.count a.val := calc
    _ ≤ B.count a.val*L := mul_le_mul_of_nonneg_right (Finset.inf'_le x (Finset.mem_univ a)) hL₀.le
    _ ≤ _ := by
      rw [mul_comm (B.count a.val) L]
      exact mul_le_mul_of_nonneg_right hThr (B.count_positive _ a.property).le
  have hError := mul_le_mul_of_nonneg_right hε.2 hL₀.le
  have hmL : 0 < m*L := mul_pos hm hL₀
  nlinarith only [hN,hU,hc,hInitial,hError,hmL]

/-- With a topologically ordered cleanup list, the expected absolute
terminal value of every listed non-core coordinate is bounded on the
entire accepting event, uniformly in the high-confidence parameter. -/
theorem exists_launchNoncore_overshoot_all_accepts
    (start : B.support) {q : ℝ≥0∞} (hq : 0 < q) (hQ : q < 1)
    (hExp : ∀ (a : A) (j : Rival i),
      0 ∈ interior (integrableExpSet (B.deploymentGain a j) (M.law i a)))
    (order : List B.support) (hNoDup : order.Nodup)
    (hOrder : order.Pairwise (fun a b => ¬ B.transverseEdge b a))
    (a : B.support) (ha : a ∈ order) :
    ∃ C ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ st : FixedPrefixDeploymentStages A,
      (∀ b ∈ st.core, b ∈ B.support) →
      st.noncore = order.map Subtype.val → a.val ∉ st.core → (st.core = [] → st.stages = 0) →
      (∫ ω in {ω | ((B.fixedPrefixLaunchController (R := LaunchSeed) start st q L).stopped
        (launchTrace (Y := Y))).report ω = 0},
        |B.launchTerminalCoordinate start st q L a ω| ∂B.launchPrefixLaw start st q L i) ≤ C := by
  classical
  obtain ⟨ε,hε,hPositive⟩ := B.exists_launchGood_positive_of_probe_count start hq hQ
  obtain ⟨c,hc,hGoodTail⟩ := B.exists_launchGoodEvent_exponential hExp hε start
  obtain ⟨K,hK,hRare⟩ := B.exists_launchTerminal_rareSet_bound
  obtain ⟨C₁,hC₁,hVisited⟩ := B.exists_launchNoncore_overshoot_of_order a
    (fun j => hExp a.val j.val)
  let R := 2*(Fintype.card (B.support ⊕ Rival i):ℝ)*(8/c)^4
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  refine ⟨C₁+K*Real.sqrt R,by positivity,?_⟩
  filter_upwards [hPositive,eventually_ge_atTop (1:ℝ)] with L hPositive hL
  intro st hCore hList hOff hZero
  let ν := B.launchPrefixLaw start st q L i
  let time := ((B.fixedPrefixLaunchController (R := LaunchSeed) start st q L).stopped
    (launchTrace (Y := Y))).time
  let report := ((B.fixedPrefixLaunchController (R := LaunchSeed) start st q L).stopped
    (launchTrace (Y := Y))).report
  let Z (ω : LaunchOutcomes Y) := |B.launchTerminalCoordinate start st q L a ω|
  let G := B.launchGoodEvent start st q L ε
  let S := {ω | report ω = 0}
  have hSm : MeasurableSet S := by
    apply MeasurableSet.preimage (measurableSet_singleton _)
    exact StoppedPolicy.measurable_report _
  have hGm : MeasurableSet G := B.measurableSet_launchGoodEvent start st q L ε
  have hNoncore (b : A) (hb : b ∈ st.noncore) : b ∈ B.support := by
    rw [hList] at hb
    obtain ⟨bb,_,rfl⟩ := List.mem_map.mp hb
    exact bb.property
  have hMem : a.val ∈ st.noncore := hList.symm ▸ List.mem_map_of_mem ha
  have hSG : S∩G ⊆ B.launchNoncoreEntered start st q L a ∩ S := by
    intro ω hw
    refine ⟨?_,hw.1⟩
    by_contra hUnvisited
    obtain ⟨n,hn,hNonpositive⟩ :=
      B.launchNoncore_nonpositive_of_accept_unvisited start st q L a ω hMem hw.1 hUnvisited
    have hCap : time ω < B.launchCap L := (B.launchAccept_mode start st q L ω hw.1).1
    have hCount :=
      B.launchNoncore_unvisited_pullCount_bound start st q L a ω hOff hZero hw.1 hUnvisited n hn
    exact not_lt_of_ge hNonpositive
      (hPositive st hCore hNoncore ε ⟨hε.le,le_rfl⟩ ω hw.2 a n (hn.trans hCap.le) hCount)
  have hGoodPart : (∫ ω in S∩G, Z ω ∂ν) ≤ C₁ :=
    hVisited start st q L (B.launchNoncore_order_avoids_earlier order hNoDup hOrder st hList a)
      (S∩G) (hSm.inter hGm) hL hSG
  have hMass : ν.real (S∩Gᶜ) ≤ R/(L+1)^4 := calc
    _ ≤ ν.real Gᶜ := measureReal_mono Set.inter_subset_right
    _ ≤ 2*(Fintype.card (B.support ⊕ Rival i):ℝ)*Real.exp (-c*L) := hGoodTail st q L hL
    _ ≤ _ := by
      rw [show R/(L+1)^4 = (2*(Fintype.card (B.support ⊕ Rival i):ℝ))*((8/c)^4/(L+1)^4)
        by dsimp only [R]; rw [mul_div_assoc]]
      exact mul_le_mul_of_nonneg_left (exp_neg_le_fourthPower_tail hc hL) (by positivity)
  have hSqrt := Real.sqrt_le_sqrt hMass
  rw [Real.sqrt_div hR,show (L+1)^4 = ((L+1)^2)^2 by ring,Real.sqrt_sq (by positivity :
    0 ≤ (L+1)^2)] at hSqrt
  have hLq : L ≤ (L+1)^2 := by nlinarith [sq_nonneg L]
  have hBadPart : (∫ ω in S∩Gᶜ, Z ω ∂ν) ≤ K*Real.sqrt R := calc
    _ ≤ K*L*Real.sqrt (ν.real (S∩Gᶜ)) := hRare start st q L hL a _
    _ ≤ K*L*(Real.sqrt R/(L+1)^2) := mul_le_mul_of_nonneg_left hSqrt (by positivity)
    _ ≤ _ := by
      calc
        _ = (K*Real.sqrt R)*(L/(L+1)^2) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity)
          ((div_le_one (by positivity)).mpr hLq)
  have hInt : Integrable Z ν := by
    obtain ⟨W,_,hMom⟩ := B.exists_launchResidual_second_bound
    exact (integrable_finsetSum _ fun j _ =>
      ((hMom start st q L (j : B.active).val hL).1.integrable (by norm_num)).const_mul _).abs
  have hDisj : Disjoint (S∩G) (S∩Gᶜ) := by
    exact (show Disjoint G Gᶜ from disjoint_compl_right).mono Set.inter_subset_right Set.inter_subset_right
  change (∫ ω in S, Z ω ∂ν) ≤ _
  have he : (S∩G) ∪ (S∩Gᶜ) = S := by
    ext ω
    simp only [mem_union,mem_inter_iff,mem_compl_iff]
    tauto
  rw [← he,setIntegral_union hDisj (hSm.inter hGm.compl) hInt.integrableOn hInt.integrableOn]
  exact add_le_add hGoodPart hBadPart

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_launchGood_positive_of_probe_count,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_launchNoncore_overshoot_all_accepts]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
