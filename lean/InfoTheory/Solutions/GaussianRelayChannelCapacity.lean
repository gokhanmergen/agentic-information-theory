import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.FlashAchievability
import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.LinearRelayConverse

namespace InfoTheory.Solutions.GaussianRelayChannelCapacity

open InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

/-- At unit gains, threshold relaying strictly improves the minimum energy
per bit over every strictly causal linear relay. -/
theorem disproof : ¬ InfoTheory.Problems.GaussianRelayChannelCapacity.Statement := by
  obtain ⟨P₁, P₂, R, hP₁, hP₂, hR, hach, hsaving⟩ := flash_achievable_saving
  exact ne_of_lt (InfoTheory.GaussianRelayLinearBridge.strictEnergyGap_of_achievable_rateBound
    hP₁ hP₂ hR hach hsaving unit_linear_rate_bound)

open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``disproof
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "unexpected axioms in disproof: {extra}"

end InfoTheory.Solutions.GaussianRelayChannelCapacity
