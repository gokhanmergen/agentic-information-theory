module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentTerminal

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- An explicit fourth-power envelope for an exponential error tail. -/
theorem exp_neg_le_fourthPower_tail {c L : ℝ} (hc : 0 < c) (hL : 1 ≤ L) :
    Real.exp (-c*L) ≤ (8/c)^4/(L+1)^4 := by
  have hL' : 0 < L+1 := by linarith
  have h := Real.add_one_le_exp (c*L/4)
  have hz : 0 < c*(L+1)/8 := by positivity
  have hcL : 0 ≤ c*(L-1) := mul_nonneg hc.le (sub_nonneg.mpr hL)
  have hle : c*(L+1)/8 ≤ Real.exp (c*L/4) := by nlinarith only [h,hcL]
  have hexp : Real.exp (-c*L) = ((Real.exp (c*L/4))^4)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  rw [hexp]
  calc
    _ ≤ ((c*(L+1)/8)^4)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hz.le hle 4)
    _ = _ := by field_simp [hc.ne',hL'.ne']

namespace FixedChernoffBasis

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

def launchProbeReject (start : B.support) (st : FixedPrefixDeploymentStages A)
    (q : ℝ≥0∞) (L : ℝ) : Set (LaunchOutcomes Y) :=
  let n := (B.launchProbeActions q L).length
  let T := B.fixedPrefixLaunch start st q L
  let p := B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
  {ω | ¬ T.probePasses (p.replay n ((launchTrace (Y := Y)).atTime n ω)).2.2.1}

theorem launchProbeReject_real_bound (start : B.support) (st : FixedPrefixDeploymentStages A)
    {q : ℝ≥0∞} (hq : 0 < q) (hQ : q < 1)
    (hAff : ∀ a u v, M.law u a ≠ M.law v a →
      CausalPolicy.halfAffinity (M.law u) (M.law v) a ≤ q) {L : ℝ} (hL : 0 ≤ L) :
    (B.launchPrefixLaw start st q L i).real (B.launchProbeReject start st q L) ≤
      (Fintype.card (Rival i):ℝ)/(L+1)^4 := by
  have h := B.launchPrefix_target_probe_reject start st q L hQ.le hAff
  have hFinite : ((Fintype.card (Rival i):ℝ≥0∞)*q^fixedPrefixProbeBudget q L) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (ne_top_of_lt (hQ.trans ENNReal.one_lt_top)))
  have hh := ENNReal.toReal_mono hFinite h
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at hh
  have hx := mul_le_mul_of_nonneg_left (fixedPrefixProbe_error_le hq hQ hL)
    (show (0:ℝ) ≤ (Fintype.card (Rival i):ℝ) by positivity)
  simpa only [div_eq_mul_inv,Measure.real,launchProbeReject] using hh.trans hx

/-- Combine the actual probe bound and the common good-event complement
with the remaining abnormal-route event. A pointwise almost-sure
inclusion allows the path proof to use the peeling preservation law. -/
theorem exists_launchPrefix_restart_bound
    (start : B.support) {q : ℝ≥0∞} (hq : 0 < q) (hQ : q < 1)
    (hAff : ∀ a u v, M.law u a ≠ M.law v a →
      CausalPolicy.halfAffinity (M.law u) (M.law v) a ≤ q)
    (configs : ℝ → FixedPrefixDeploymentStages A) {ε c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (badRoute : ℝ → Set (LaunchOutcomes Y))
    (hGood : ∀ᶠ L : ℝ in atTop,
      (B.launchPrefixLaw start (configs L) q L i).real
        (B.launchGoodEvent start (configs L) q L ε)ᶜ ≤
          2*(Fintype.card (B.support ⊕ Rival i):ℝ)*Real.exp (-c*L))
    (hRoute : ∀ᶠ L : ℝ in atTop,
      (B.launchPrefixLaw start (configs L) q L i).real (badRoute L) ≤ K/(L+1)^4)
    (hPath : ∀ᶠ L : ℝ in atTop,
      ∀ᵐ ω ∂B.launchPrefixLaw start (configs L) q L i,
        ((B.fixedPrefixLaunchController (R := LaunchSeed) start (configs L) q L).stopped
          (launchTrace (Y := Y))).report ω = 1 →
        ω ∈ B.launchProbeReject start (configs L) q L ∪
          (B.launchGoodEvent start (configs L) q L ε)ᶜ ∪ badRoute L) :
    ∃ R ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
      (B.launchPrefixLaw start (configs L) q L i).real
        {ω | ((B.fixedPrefixLaunchController (R := LaunchSeed) start (configs L) q L).stopped
          (launchTrace (Y := Y))).report ω = 1} ≤ R/(L+1)^4 := by
  let F := (Fintype.card (Rival i):ℝ)
  let G := 2*(Fintype.card (B.support ⊕ Rival i):ℝ)
  let R := F+G*(8/c)^4+K
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hR : 0 ≤ R := by dsimp only [R,F]; positivity
  refine ⟨R,hR,?_⟩
  filter_upwards [hGood,hRoute,hPath,eventually_ge_atTop (1:ℝ)] with L hg hr hp hL
  let ν := B.launchPrefixLaw start (configs L) q L i
  let E := B.launchProbeReject start (configs L) q L
  let D := (B.launchGoodEvent start (configs L) q L ε)ᶜ
  have hBoundProbe : ν.real E ≤ F/(L+1)^4 :=
    B.launchProbeReject_real_bound start (configs L) hq hQ hAff (zero_le_one.trans hL)
  have hBoundGood : ν.real D ≤ G*(8/c)^4/(L+1)^4 := by
    refine hg.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (exp_neg_le_fourthPower_tail hc hL) hG
  have hPre : ν.real {ω | ((B.fixedPrefixLaunchController (R := LaunchSeed)
      start (configs L) q L).stopped (launchTrace (Y := Y))).report ω = 1} ≤
      ν.real (E ∪ D ∪ badRoute L) := by
    exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae hp)
  refine hPre.trans ((measureReal_union_le _ _).trans ?_)
  have hs : ν.real (E ∪ D) + ν.real (badRoute L) ≤
      ν.real E + ν.real D + ν.real (badRoute L) :=
    add_le_add (measureReal_union_le E D) le_rfl
  refine hs.trans ?_
  have hh := add_le_add (add_le_add hBoundProbe hBoundGood) hr
  unfold R
  rw [add_div,add_div]
  exact hh

/-- An arbitrary exceptional set costs at most its square-root mass times
a linear bound in the capped absolute terminal coordinate. -/
theorem exists_launchTerminal_rareSet_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (start : B.support) (st : FixedPrefixDeploymentStages A)
      (q : ℝ≥0∞) (L : ℝ), 1 ≤ L → ∀ (a : B.support) (E : Set (LaunchOutcomes Y)),
        let ν := B.launchPrefixLaw start st q L i
        (∫ ω in E, |B.launchTerminalCoordinate start st q L a ω| ∂ν) ≤
          C*L*Real.sqrt (ν.real E) := by
  obtain ⟨K,hK,hMom⟩ := B.exists_launchResidual_second_bound
  let Z := ∑ a : B.support, ∑ j : B.active, |B.inverse a j|
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨K*Z,mul_nonneg hK hZ,?_⟩
  intro start st q L hL a E
  let ν := B.launchPrefixLaw start st q L i
  let r (j : B.active) := B.launchResidual start st q L j.val
  have hInt (j : B.active) : Integrable (fun ω => |r j ω|) ν :=
    ((hMom start st q L j.val hL).1.integrable (by norm_num)).abs
  have ht (j : B.active) : (∫ ω in E, |r j ω| ∂ν) ≤ Real.sqrt (ν.real E)*(K*L) := by
    refine (abs_setIntegral_reward_le (hMom start st q L j.val hL).1 E).trans ?_
    have hh := Real.sqrt_le_sqrt (hMom start st q L j.val hL).2
    rw [← mul_pow,Real.sqrt_sq (mul_nonneg hK (zero_le_one.trans hL))] at hh
    exact mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)
  change (∫ ω in E, |∑ j, B.inverse a j*r j ω| ∂ν) ≤ _
  have hLeft : Integrable (fun ω => |∑ j, B.inverse a j*r j ω|) ν :=
    (integrable_finsetSum _ fun j _ =>
      ((hMom start st q L j.val hL).1.integrable (by norm_num)).const_mul _).abs
  have hRight : Integrable (fun ω => ∑ j, |B.inverse a j| * |r j ω|) ν :=
    integrable_finsetSum _ fun j _ => (hInt j).const_mul _
  calc
    _ ≤ ∫ ω in E, ∑ j, |B.inverse a j| * |r j ω| ∂ν := by
      apply integral_mono hLeft.integrableOn hRight.integrableOn
      intro ω
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
        (f := fun j => B.inverse a j*r j ω) Finset.univ
    _ = ∑ j, |B.inverse a j| * (∫ ω in E, |r j ω| ∂ν) := by
      rw [integral_finsetSum _ (fun j _ => ((hInt j).const_mul _).integrableOn)]
      simp_rw [integral_const_mul]
    _ ≤ ∑ j, |B.inverse a j| * (Real.sqrt (ν.real E)*(K*L)) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ht j) (abs_nonneg _)
    _ = (∑ j, |B.inverse a j|)*(Real.sqrt (ν.real E)*(K*L)) := by rw [Finset.sum_mul]
    _ ≤ Z*(Real.sqrt (ν.real E)*(K*L)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact Finset.single_le_sum (f := fun b : B.support => ∑ j : B.active, |B.inverse b j|)
        (fun b _ => Finset.sum_nonneg fun j _ => abs_nonneg (B.inverse b j)) (Finset.mem_univ a)
    _ = _ := by ring


end FixedChernoffBasis

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.exp_neg_le_fourthPower_tail,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchProbeReject_real_bound,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_launchPrefix_restart_bound,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_launchTerminal_rareSet_bound]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
