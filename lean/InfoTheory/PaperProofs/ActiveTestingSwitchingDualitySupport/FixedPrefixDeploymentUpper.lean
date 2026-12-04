module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentTarget

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Nontrivial H]
  [MeasurableSpace H] [MeasurableSingletonClass H] [Fintype A] [DecidableEq A] [Nonempty A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

private theorem mul_sqrt_poly_le (R L : ℝ) (hR : 0 ≤ R) (hL : 1 ≤ L) {p : ℝ}
    (hp : p ≤ R/((L+1)^4)) :
    L*Real.sqrt p ≤ Real.sqrt R := by
  have hs : 0 < L+1 := by linarith
  have hs₂ : 0 < (L+1)^2 := by positivity
  have hpow : Real.sqrt ((L+1)^4) = (L+1)^2 := by
    rw [show (L+1)^4 = ((L+1)^2)^2 by ring,Real.sqrt_sq hs₂.le]
  calc
    _ ≤ L*Real.sqrt (R/((L+1)^4)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp) (zero_le_one.trans hL)
    _ = (L/(L+1)^2)*Real.sqrt R := by rw [Real.sqrt_div hR,hpow]; ring
    _ ≤ _ := by
      apply mul_le_of_le_one_left (Real.sqrt_nonneg _)
      exact (div_le_iff₀ hs₂).mpr (by nlinarith only [sq_nonneg L,hL])

private theorem mul_poly_le (R L : ℝ) (hR : 0 ≤ R) (hL : 1 ≤ L) {p : ℝ}
    (hp : p ≤ R/((L+1)^4)) :
    fixedFallbackConfidence L*p ≤ (1+Real.log 2)*R := by
  have hLog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hconf : 0 ≤ fixedFallbackConfidence L := add_nonneg hL₀ hLog
  have hpow : 0 < (L+1)^4 := by positivity
  have hLpow : L ≤ (L+1)^4 := calc
    L ≤ L+1 := by linarith
    _ ≤ _ := by
      conv_lhs => rw [← pow_one (L+1)]
      exact pow_le_pow_right₀ (by linarith) (by decide)
  have hF : fixedFallbackConfidence L ≤ (1+Real.log 2)*L := by
    unfold fixedFallbackConfidence
    nlinarith only [mul_nonneg hLog (sub_nonneg.mpr hL)]
  calc
    _ ≤ fixedFallbackConfidence L*(R/((L+1)^4)) := mul_le_mul_of_nonneg_left hp hconf
    _ ≤ ((1+Real.log 2)*L)*(R/((L+1)^4)) :=
      mul_le_mul_of_nonneg_right hF (div_nonneg hR hpow.le)
    _ = (L/((L+1)^4))*((1+Real.log 2)*R) := by ring
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (add_nonneg zero_le_one hLog) hR)
      ((div_le_iff₀ hpow).mpr (by simpa using hLpow))

set_option maxHeartbeats 1200000 in
/-- Reduction of the target's fixed-cost achievability estimate to
three estimates on the actual deployed prefix. The estimates concern
its restart event, its terminal coordinates on successful paths, and
its physical switches. The rival cost and reliability conclusions are
supplied by the same composed controller. -/
theorem exists_fixedPrefix_upper_of_prefix_estimates
    (start : B.support) (configs : ℝ → FixedPrefixDeploymentStages A) (q : ℝ≥0∞)
    (hq : 0 < q) (hQ : q < 1)
    (hAff : ∀ a u v, M.law u a ≠ M.law v a → CausalPolicy.halfAffinity (M.law u) (M.law v) a ≤ q)
    (a₀ : A) (label : H → ℕ) (hLabel : Function.Injective label)
    {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K) (switchBudget : ℝ → ℝ)
    (hPrefix : ∀ᶠ L : ℝ in atTop,
      let st := configs L
      let p := B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
      let ν := B.launchPrefixLaw start st q L i
      let E := {ω | (p.stopped (launchTrace (Y := Y))).report ω = 1}
      (∀ a ∈ st.core, a ∈ B.support) ∧
      (∀ a ∈ st.noncore, a ∈ B.support) ∧
      ν.real E ≤ R/((L+1)^4) ∧
      (∀ a : B.support, (∫ ω in Eᶜ, |B.launchTerminalCoordinate start st q L a ω| ∂ν) ≤ K) ∧
      (∫ ω, B.launchPrefixSwitching start st q L a₀ ω ∂ν) ≤ switchBudget L) :
    ∃ (X : ℝ → M.OperationalTest) (C : ℝ), 0 ≤ C ∧
      (∀ᶠ L : ℝ in atTop, (X L).reliable label (Real.exp (-L)) ∧ (X L).integrableCost a₀ 1) ∧
      (∀ j : Rival i, Tendsto (fun L : ℝ => (X L).fixedCost a₀ j.val/L) atTop
        (𝓝 (1/M.fixedFallbackRate j.val))) ∧
      (∀ᶠ L : ℝ in atTop, (X L).fixedCost a₀ i ≤ L*(1/B.rate)+switchBudget L+C) := by
  obtain ⟨X,F,hF,hReliab,hRivals,hTarget⟩ :=
    B.exists_fixedPrefix_deployment start configs q hq hQ hAff a₀ label hLabel
  obtain ⟨C,hC,hMom⟩ := B.exists_launchPrefix_target_cost_bound
  let d := ∑ j : B.active, B.dual j
  let w := ∑ j : B.active, B.dual j*∑ a : B.support, M.divergence a.val i j.val.val
  let b := Real.log (2*(Fintype.card H:ℝ))
  have hd : 0 ≤ d := Finset.sum_nonneg fun j _ => (B.dual_positive j).le
  have hw : 0 ≤ w := Finset.sum_nonneg fun j _ => mul_nonneg (B.dual_positive j).le
    (Finset.sum_nonneg fun a _ => M.divergence_nonneg a.val i j.val.val)
  have hb : 0 ≤ b := by
    have hCard : 1 ≤ (Fintype.card H:ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos : 1 ≤ Fintype.card H)
    exact Real.log_nonneg (by linarith)
  let allowance := b*d+K*w+C*Real.sqrt R*d+F*(1+Real.log 2)*R
  refine ⟨X,allowance,?_ ,hReliab,hRivals,?_⟩
  · have hLog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp only [allowance]
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℝ),hPrefix,hTarget] with L hL hPrefix hTarget
    let st := configs L
    let p := B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
    let ν := B.launchPrefixLaw start st q L i
    let E := {ω | (p.stopped (launchTrace (Y := Y))).report ω = 1}
    let θ := B.launchTerminalCoordinate start st q L
    obtain ⟨hCore,hNoncore,hRare,hOver,hSwitch⟩ := hPrefix
    have hCst := hMom start st q L a₀ hL hCore hNoncore
    have hEvent : {ω | (p.stopped (launchTrace (Y := Y))).report ω ≠ 1} = Eᶜ := rfl
    change (B.launchPrefixCost start st q L a₀ i).toReal ≤
      fixedPrefixThreshold H L*(1/B.rate) +
        (∑ j : B.active, B.dual j*∑ a : B.support, M.divergence a.val i j.val.val*
          (∫ ω in {ω | (p.stopped (launchTrace (Y := Y))).report ω ≠ 1}, |θ a ω| ∂ν)) +
        Real.sqrt (ν.real {ω | (p.stopped (launchTrace (Y := Y))).report ω ≠ 1}ᶜ)*(C*L)*d +
        ∫ ω, B.launchPrefixSwitching start st q L a₀ ω ∂ν at hCst
    rw [hEvent,compl_compl] at hCst
    have hA : (∑ j : B.active, B.dual j*∑ a : B.support, M.divergence a.val i j.val.val*
        (∫ ω in Eᶜ, |θ a ω| ∂ν)) ≤ K*w := by
      unfold w
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have ha : (∑ a : B.support, M.divergence a.val i j.val.val*
          (∫ ω in Eᶜ, |θ a ω| ∂ν)) ≤ K*∑ a : B.support, M.divergence a.val i j.val.val := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ => by
          rw [mul_comm K]
          exact mul_le_mul_of_nonneg_left (hOver a) (M.divergence_nonneg _ _ _)
      simpa only [mul_left_comm K] using mul_le_mul_of_nonneg_left ha (B.dual_positive j).le
    have hB : Real.sqrt (ν.real E)*(C*L)*d ≤ C*Real.sqrt R*d := by
      rw [show Real.sqrt (ν.real E)*(C*L) = C*(L*Real.sqrt (ν.real E)) by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_sqrt_poly_le R L hR hL hRare) hC) hd
    have hFall : F*fixedFallbackConfidence L*ν.real E ≤ F*(1+Real.log 2)*R := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (mul_poly_le R L hR hL hRare) hF
    have hRate : 1/B.rate = d := by rw [B.rate_eq_dual,one_div_one_div]
    have hThr : fixedPrefixThreshold H L*(1/B.rate) = L*(1/B.rate)+b*d := by
      change (L+b)*(1/B.rate) = _
      rw [add_mul,hRate]
    rw [hThr] at hCst
    change (X L).fixedCost a₀ i ≤ (B.launchPrefixCost start st q L a₀ i).toReal +
      F*fixedFallbackConfidence L*ν.real E at hTarget
    dsimp only [allowance]
    linarith only [hTarget,hCst,hA,hB,hFall,hSwitch]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

open Lean in
run_cmd do
  let result := ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_fixedPrefix_upper_of_prefix_estimates
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
