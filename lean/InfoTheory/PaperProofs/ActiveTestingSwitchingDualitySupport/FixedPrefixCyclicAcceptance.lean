module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCyclicDesign
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentNoncoreCoverage
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentSwitchBill

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.CyclicLaunchSchedule

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSingletonClass H] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace Y]
    {M : MacroscopicExperiment H A Y} {i : H} {B : FixedChernoffBasis M i}
    (D : B.CyclicLaunchSchedule) (L : ℝ)

local notation "st" => D.configs L
local notation "T" => B.fixedPrefixLaunch D.start (st) D.affinity L
local notation "tr" => launchTrace (Y := Y)
local notation "gain" => B.deploymentGain
local notation "hG" => B.deploymentGain_measurable
local notation "ν" => B.launchPrefixLaw D.start (st) D.affinity L i
local notation "p" => B.fixedPrefixLaunchController (R := LaunchSeed) D.start (st) D.affinity L
local notation "stop" => FiniteController.stopped (p) tr

def prefixAccept : Set (LaunchOutcomes Y) := {ω | (stop).report ω=0}

theorem prefixAccept_eq_compl_restart :
    {ω | (stop).report ω=1}ᶜ = D.prefixAccept L := by
  ext ω
  change (stop).report ω≠1 ↔ (stop).report ω=0
  have h := (T).controller_report_cases gain hG tr ω
  change (stop).report ω=0 ∨ (stop).report ω=1 at h
  omega

theorem exists_cyclic_noncore_overshoot
    (hExp : ∀ a (k : Rival i), 0 ∈ interior (integrableExpSet (B.deploymentGain a k) (M.law i a))) :
    ∃ K ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ a : B.support, a ∉ B.core →
      (∫ ω in D.prefixAccept L, |B.launchTerminalCoordinate D.start (D.configs L) D.affinity L a ω|
        ∂(B.launchPrefixLaw D.start (D.configs L) D.affinity L i)) ≤ K := by
  classical
  have h (a : B.support) :
      ∃ K ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop, a ∉ B.core →
        (∫ ω in D.prefixAccept L, |B.launchTerminalCoordinate D.start (D.configs L) D.affinity L a ω|
          ∂(B.launchPrefixLaw D.start (D.configs L) D.affinity L i)) ≤ K := by
    by_cases ha : a ∈ B.core
    · exact ⟨0,le_rfl,Eventually.of_forall (fun L h => (h ha).elim)⟩
    · obtain ⟨K,hK,hTail⟩ := B.exists_launchNoncore_overshoot_all_accepts D.start
        D.affinity_pos D.affinity_lt_one hExp D.order D.order_nodup D.order_pairwise a
        ((D.order_exact a).mpr ha)
      refine ⟨K,hK,?_⟩
      filter_upwards [hTail] with L hn _
      obtain ⟨_,_,hNon,hCore,hExact,hEmpty⟩ := D.config_geometry L
      exact hn (D.configs L) hCore hNon (fun h => ha ((hExact a).mp h)) hEmpty
  choose K hK hTail using h
  refine ⟨∑ a, K a,Finset.sum_nonneg (fun a _ => hK a),?_⟩
  filter_upwards [Filter.eventually_all.mpr hTail] with L hL a ha
  exact (hL a ha).trans (Finset.single_le_sum (fun a _ => hK a) (Finset.mem_univ _))


end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.CyclicLaunchSchedule
