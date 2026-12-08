import InfoTheory.PaperProofs.CeoSymmetricExactRegionSupport.BlockConverse
import InfoTheory.PaperProofs.CeoSymmetricExactRegionSupport.Achievability
import InfoTheory.PaperProofs.CeoSymmetricExactRegionSupport.BergerTung
import Lean

/-!
# The two-sensor binary CEO sum-rate converse and symmetric region

The proof uses an even-moment inequality for independent centered finite laws
and the binary entropy expansion on the closed bias interval. Conditioning
on every other hidden-source coordinate preserves the two local encoder
channels. The resulting conditional information cost cancels the binary
entropy term in Fano's inequality.
-/

namespace InfoTheory.PaperProofs.CeoSymmetricExactRegion

open InfoTheory.Problems.CeoProblemGeneral

/-- The operational region on the equal-crossover slice, including infeasibility
below the sensor crossover. -/
theorem symmetric_operational_region {p R₁ R₂ D : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
    (hD : D ≤ 1 / 2) :
    IsCEOAchievable ProbDist.uniform (bsc p hp.le (by linarith)) (bsc p hp.le (by linarith))
      ceoBinHamming R₁ R₂ D ↔
      p ≤ D ∧ 0 ≤ R₁ ∧ 0 ≤ R₂ ∧ singleAgentRate p D ≤ R₁ + R₂ := by
  constructor
  · intro h
    exact ⟨operational_distortion_floor hp le_rfl hp' h, h.1, h.2.1,
      operational_sum_rate_converse hp le_rfl hp' hD h⟩
  · rintro ⟨hd,h₁,h₂,hR⟩
    exact symmetric_operational_achievable hp hp' hd hD h₁ h₂ hR

/-- The Berger–Tung closure on the equal-crossover slice is the same closed
sum-rate half-space at every feasible distortion. -/
theorem symmetric_berger_tung_region {p R₁ R₂ D : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
    (hD : D ≤ 1 / 2) :
    InCEOBergerTungClosure ProbDist.uniform (bsc p hp.le (by linarith)) (bsc p hp.le (by linarith))
      ceoBinHamming R₁ R₂ D ↔
      p ≤ D ∧ 0 ≤ R₁ ∧ 0 ≤ R₂ ∧ singleAgentRate p D ≤ R₁ + R₂ := by
  constructor
  · intro h
    have h₁ : 0 ≤ R₁ := by
      by_contra! hn
      have hε := (h (-R₁ / 2) (by linarith only [hn])).1
      linarith only [hε,hn]
    have h₂ : 0 ≤ R₂ := by
      by_contra! hn
      have hε := (h (-R₂ / 2) (by linarith only [hn])).2.1
      linarith only [hε,hn]
    exact ⟨berger_tung_distortion_floor hp le_rfl hp' h, h₁,h₂,
      berger_tung_sum_rate_converse hp le_rfl hp' hD h⟩
  · rintro ⟨hd,h₁,h₂,hR⟩ ε hε
    obtain ⟨_,_,kT,kM,kN,w,K,L,g,J,hJ,hd',hr₁,hr₂,hr⟩ :=
      symmetric_berger_tung_inner hp hp' hd hD h₁ h₂ hR
    exact ⟨by linarith,by linarith,kT,kM,kN,w,K,L,g,J,hJ,by linarith,by linarith,by linarith,by linarith⟩

/-- The frozen operational and Berger–Tung definitions coincide on the
equal-crossover binary CEO slice. -/
theorem symmetric_exact_region {p R₁ R₂ D : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
    (hD : D ≤ 1 / 2) :
    IsCEOAchievable ProbDist.uniform (bsc p hp.le (by linarith)) (bsc p hp.le (by linarith))
      ceoBinHamming R₁ R₂ D ↔
    InCEOBergerTungClosure ProbDist.uniform (bsc p hp.le (by linarith)) (bsc p hp.le (by linarith))
      ceoBinHamming R₁ R₂ D :=
  (symmetric_operational_region hp hp' hD).trans (symmetric_berger_tung_region hp hp' hD).symm

end InfoTheory.PaperProofs.CeoSymmetricExactRegion

open Lean InfoTheory.PaperProofs.CeoSymmetricExactRegion in
run_cmd do
  for result in [``scalar_inequality, ``expected_abs_add_le_one,
      ``two_variable_power_sum, ``separable_bias_inequality, ``biasCost_convexOn,
      ``biasCost_monotoneOn, ``single_letter_converse, ``block_converse,
      ``operational_distortion_floor, ``operational_sum_rate_converse,
      ``berger_tung_distortion_floor, ``berger_tung_sum_rate_converse,
      ``symmetric_operational_achievable, ``symmetric_berger_tung_inner,
      ``symmetric_operational_region, ``symmetric_berger_tung_region, ``symmetric_exact_region] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
