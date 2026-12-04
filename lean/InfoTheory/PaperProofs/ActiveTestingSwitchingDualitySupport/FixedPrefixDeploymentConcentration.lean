module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentRival
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PhaseAProbability

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- A finite family of centered rewards with a two-sided MGF at zero has
one quadratic exponential bound valid for every coordinate and action. -/
theorem exists_uniform_centered_reward_exponential_bound
    {J A Y : Type*} [Fintype J] [Nonempty J] [Fintype A] [Nonempty A] [MeasurableSpace Y]
    (P : A → Measure Y) [∀ a, IsProbabilityMeasure (P a)] (Z : J → A → Y → ℝ)
    (hExp : ∀ j a, 0 ∈ interior (integrableExpSet (Z j a) (P a)))
    (hMean : ∀ j a, (∫ y, Z j a y ∂P a) = 0) :
    ∃ b K : ℝ, 0 < b ∧ 0 < K ∧ ∀ t ∈ Icc 0 b, ∀ j a,
      (∫⁻ y, ENNReal.ofReal (Real.exp (t * Z j a y)) ∂P a) ≤
        ENNReal.ofReal (Real.exp (K*t^2)) ∧
      (∫⁻ y, ENNReal.ofReal (Real.exp (-t * Z j a y)) ∂P a) ≤
        ENNReal.ofReal (Real.exp (K*t^2)) := by
  classical
  have hLocal (ja : J × A) := centered_reward_mgf_local
    (Z ja.1 ja.2) (hExp ja.1 ja.2) (hMean ja.1 ja.2)
  choose b hb K hK hBound using hLocal
  let b₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty b
  let K₀ : ℝ := 1 + ∑ ja : J × A, K ja
  have hb₀ : 0 < b₀ := by
    obtain ⟨ja,_,hja⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty b
    change b₀ = b ja at hja
    exact hja ▸ hb ja
  have hK₀ : 0 < K₀ := by
    have h : 0 ≤ ∑ ja : J × A, K ja := Finset.sum_nonneg fun ja _ => (hK ja).le
    dsimp [K₀]
    linarith
  refine ⟨b₀,K₀,hb₀,hK₀,?_⟩
  intro t ht j a
  have ht' : t ∈ Icc 0 (b (j,a)) :=
    ⟨ht.1,ht.2.trans (Finset.inf'_le b (Finset.mem_univ _))⟩
  have hle : K (j,a) ≤ K₀ := by
    have h : K (j,a) ≤ ∑ ja : J × A, K ja :=
      Finset.single_le_sum (fun ja _ => (hK ja).le) (Finset.mem_univ _)
    dsimp [K₀]
    linarith
  have hMono : Real.exp (K (j,a)*t^2) ≤ Real.exp (K₀*t^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (sq_nonneg t))
  obtain ⟨⟨hp,hm⟩,⟨hn,hnm⟩⟩ := hBound (j,a) t ht'
  constructor
  · rw [← ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun _ => Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hm.trans hMono)
  · rw [← ofReal_integral_eq_lintegral_ofReal hn (ae_of_all _ fun _ => Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hnm.trans hMono)

namespace FixedChernoffBasis

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

def launchRawReward (j : B.support ⊕ Rival i) (a : A) : Y → ℝ :=
  match j with
  | Sum.inl b => B.reward a b
  | Sum.inr k => B.deploymentGain a k

def launchCenteredReward (j : B.support ⊕ Rival i) (a : A) (y : Y) : ℝ :=
  B.launchRawReward j a y - ∫ v, B.launchRawReward j a v ∂M.law i a

theorem launchCenteredReward_measurable (j : B.support ⊕ Rival i) :
    Measurable (Function.uncurry (B.launchCenteredReward j)) := by
  apply measurable_from_prod_countable_right
  intro a
  have h : Measurable (B.launchRawReward j a) := by
    cases j with
    | inl b => exact B.reward_measurable b a
    | inr k => exact B.deploymentGain_measurable a k
  change Measurable (fun y => B.launchRawReward j a y -
    (∫ v, B.launchRawReward j a v ∂M.law i a))
  exact h.sub_const _

theorem launchRawReward_interior (j : B.support ⊕ Rival i) (a : A)
    (hExp : ∀ a (k : Rival i), 0 ∈ interior (integrableExpSet (B.deploymentGain a k) (M.law i a))) :
    0 ∈ interior (integrableExpSet (B.launchRawReward j a) (M.law i a)) := by
  cases j with
  | inl b => exact B.reward_interior_exp b a (fun k => hExp a k.val)
  | inr k => exact hExp a k

theorem launchCenteredReward_interior (j : B.support ⊕ Rival i) (a : A)
    (hExp : ∀ a (k : Rival i), 0 ∈ interior (integrableExpSet (B.deploymentGain a k) (M.law i a))) :
    0 ∈ interior (integrableExpSet (B.launchCenteredReward j a) (M.law i a)) := by
  let c := ∫ v, B.launchRawReward j a v ∂M.law i a
  have he : B.launchCenteredReward j a = B.launchRawReward j a + fun _ => -c := by
    funext y
    change B.launchRawReward j a y - c = B.launchRawReward j a y + -c
    exact sub_eq_add_neg _ _
  rw [he]
  exact reward_exp_interior_add _ _ (B.launchRawReward_interior j a hExp)
    (reward_exp_interior_const _)

theorem launchCenteredReward_mean (j : B.support ⊕ Rival i) (a : A) :
    (∫ y, B.launchCenteredReward j a y ∂M.law i a) = 0 := by
  have hInt : Integrable (B.launchRawReward j a) (M.law i a) := by
    cases j with
    | inl b => exact (B.reward_memLp b a).integrable (by norm_num)
    | inr k =>
      have he := CausalPolicy.actionLogRatio_eq_llr (M.law i) (M.law k.val) a
        (M.absolutelyContinuous i k.val a)
      exact ((memLp_congr_ae he).mpr (M.logRatioL2 i k.val a)).integrable (by norm_num)
  unfold launchCenteredReward
  rw [integral_sub hInt (integrable_const _),integral_const]
  simp

section FixedLaunch

variable (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

local notation "p" => B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
local notation "tr" => launchTrace (Y := Y)
local notation "seed" => Measure.dirac (PUnit.unit : LaunchSeed)

def launchCenteredDeviation (j : B.support ⊕ Rival i) (n : ℕ) (ω : LaunchOutcomes Y) : ℝ :=
  (tr).cumulativeReward ((p).policy seed) (B.launchCenteredReward j) n ω

/-- The common event on which every centered coordinate and likelihood
deviation stays within εL through the actual launch cap. -/
def launchGoodEvent (ε : ℝ) : Set (LaunchOutcomes Y) :=
  {ω | ∀ j n, n ≤ B.launchCap L → |B.launchCenteredDeviation start st q L j n ω| ≤ ε*L}

private theorem measurable_launch_cumulative_reward {Ω A : Type*} {R Y : Type u}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    (trace : CausalTrace Ω R Y) (Q : CausalPolicy R Y A) {Z : A → Y → ℝ}
    (hZ : Measurable (Function.uncurry Z)) (n : ℕ) :
    Measurable (trace.cumulativeReward Q Z n) := by
  rw [show trace.cumulativeReward Q Z n = (fun ω => ∑ k ∈ Finset.range n,
    trace.sampledReward Q Z k ω) from funext (trace.cumulativeReward_eq_sum Q Z n)]
  apply Finset.measurable_fun_sum
  intro k _
  have h : Measurable (fun v : CausalHistory R Y k × Y => Z (Q.next k v.1) v.2) :=
    hZ.comp (((Q.next_measurable k).comp measurable_fst).prodMk measurable_snd)
  exact h.comp (trace.measurable_atTime (k+1))

theorem measurableSet_launchGoodEvent (ε : ℝ) :
    MeasurableSet (B.launchGoodEvent start st q L ε) := by
  unfold launchGoodEvent
  have he : {ω | ∀ j n, n ≤ B.launchCap L → |B.launchCenteredDeviation start st q L j n ω| ≤ ε*L}
      = ⋂ (j : B.support ⊕ Rival i), ⋂ n : Fin (B.launchCap L+1),
        {ω | |B.launchCenteredDeviation start st q L j n ω| ≤ ε*L} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iInter]
    exact ⟨fun h j n => h j n (Nat.le_of_lt_succ n.isLt),
      fun h j n hn => h j ⟨n,Nat.lt_succ_of_le hn⟩⟩
  rw [he]
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro n
  have hm := measurable_launch_cumulative_reward (tr) ((p).policy seed)
    (B.launchCenteredReward_measurable j) n.val
  exact measurableSet_le (continuous_abs.measurable.comp hm) measurable_const

end FixedLaunch

/-- Under the actual causal launch law, the joint complement has a uniform
exponential bound, independently of the configured stage thresholds. -/
theorem exists_launchGoodEvent_exponential
    (hExp : ∀ a (k : Rival i), 0 ∈ interior (integrableExpSet (B.deploymentGain a k) (M.law i a)))
    {ε : ℝ} (hε : 0 < ε) (start : B.support) :
    ∃ c > 0, ∀ (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ), 1 ≤ L →
      (B.launchPrefixLaw start st q L i).real (B.launchGoodEvent start st q L ε)ᶜ ≤
        2 * (Fintype.card (B.support ⊕ Rival i):ℝ) * Real.exp (-c * L) := by
  classical
  letI : Nonempty A := ⟨start.val⟩
  letI : Nonempty (B.support ⊕ Rival i) := ⟨Sum.inl start⟩
  let P (a : A) := M.law i a
  letI (a : A) : IsProbabilityMeasure (P a) := inferInstanceAs (IsProbabilityMeasure (M.law i a))
  obtain ⟨b,K,hb,hK,hMGF⟩ := exists_uniform_centered_reward_exponential_bound P
    B.launchCenteredReward (fun j a => B.launchCenteredReward_interior j a hExp)
    B.launchCenteredReward_mean
  let C := 2*(∑ a : B.support, B.count a.val)+2
  have hC : 0 < C := by
    have hs : 0 ≤ ∑ a : B.support, B.count a.val :=
      Finset.sum_nonneg fun a _ => (B.count_positive _ a.property).le
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hs) (by norm_num)
  let s := min b (ε/(2*K*C))
  have hs : 0 < s := lt_min hb (div_pos hε (by positivity))
  have hsb : s ∈ Icc 0 b := ⟨hs.le,min_le_left _ _⟩
  have hsBound : K*s*C ≤ ε/2 := by
    have hh := (le_div_iff₀ (show 0 < 2*K*C by positivity)).mp
      (min_le_right b (ε/(2*K*C)))
    linarith only [show s * (2*K*C) ≤ ε from hh]
  refine ⟨s*ε/2,by positivity,?_⟩
  intro st q L hL
  let E (j : B.support ⊕ Rival i) :=
    {ω | ∃ n ≤ B.launchCap L, ε*L < |B.launchCenteredDeviation start st q L j n ω|}
  have he : (B.launchGoodEvent start st q L ε)ᶜ = ⋃ j, E j := by
    ext ω
    simp only [launchGoodEvent,mem_compl_iff,mem_ofPred_eq,mem_iUnion,E]
    push Not
    rfl
  have hCap : (B.launchCap L:ℝ) ≤ C*L := B.launchCap_le_linear L hL
  have hExponent : -s*(ε*L) + (K*s^2)*(B.launchCap L:ℝ) ≤ -(s*ε/2)*L := by
    have hh := mul_le_mul_of_nonneg_left hCap (show 0 ≤ K*s^2 by positivity)
    have hhs := mul_le_mul_of_nonneg_right hsBound
      (mul_nonneg hs.le (zero_le_one.trans hL))
    nlinarith only [hh,hhs]
  let ν := B.launchPrefixLaw start st q L i
  rw [he]
  calc
    _ ≤ ∑ j, ν.real (E j) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _j : B.support ⊕ Rival i, 2 * Real.exp (-(s*ε/2)*L) := by
      apply Finset.sum_le_sum
      intro j _
      let p := B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
      let seed := Measure.dirac (PUnit.unit : LaunchSeed)
      have h := (launchTrace (Y := Y)).causal_reward_absolute_crossing (p.policy seed) (M.law i)
        (B.launchPrefixLaw_hasCausalLaw start st q L i) (B.launchCenteredReward_measurable j)
        (y := ε*L) hs (by positivity : 0 ≤ K*s^2)
        (fun a => (hMGF s hsb j a).1) (fun a => (hMGF s hsb j a).2) (B.launchCap L)
      have h' : ν.real (E j) ≤ 2*Real.exp (-s*(ε*L)+(K*s^2)*(B.launchCap L:ℝ)) := by
        simpa only [ν,E,launchCenteredDeviation,CausalTrace.cumulativeReward_eq_sum] using h
      exact h'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExponent) (by norm_num))
    _ = _ := by simp; ring

end FixedChernoffBasis

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.exists_uniform_centered_reward_exponential_bound,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.measurableSet_launchGoodEvent,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_launchGoodEvent_exponential]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
