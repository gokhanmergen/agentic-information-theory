module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentDeviations

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

private theorem fixedPrefixThreshold_ge (i : H) (L : ℝ) :
    L ≤ fixedPrefixThreshold H L := by
  have hH : Nonempty H := ⟨i⟩
  have hc' : (1:ℝ) ≤ Fintype.card H := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card H)
  unfold fixedPrefixThreshold
  exact le_add_of_nonneg_right (Real.log_nonneg (by linarith))

private theorem support_slack (j : Rival i) (hj : j ∉ B.active) :
    0 < (∑ a : B.support, M.divergence a.val i j.val * B.count a.val)-1 := by
  rw [Finset.sum_coe_sort B.support (fun a : A => M.divergence a i j.val * B.count a)]
  have he : ∑ a ∈ B.support, M.divergence a i j.val * B.count a =
      ∑ a, M.divergence a i j.val * B.count a := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    rw [B.count_zero a ha,mul_zero]
  rw [he,sub_pos]
  exact B.primal_slack j hj

theorem exists_launchTerminal_slack_allowance :
    ∃ ε₀ > 0, ∀ (ε L : ℝ), 0 ≤ ε → ε ≤ ε₀ → 0 ≤ L →
      ∀ (j : Rival i), j ∉ B.active →
        (ε*L)*(1+∑ a : B.support, M.divergence a.val i j.val) ≤ fixedPrefixThreshold H L *
          ((∑ a : B.support, M.divergence a.val i j.val * B.count a.val)-1) := by
  classical
  letI : Nonempty (Rival i) := B.rival_nonempty
  let d (j : Rival i) := 1+∑ a : B.support, M.divergence a.val i j.val
  have hd (j : Rival i) : 0 < d j := by
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun a _ => M.divergence_nonneg a.val i j.val)
  let x (j : Rival i) :=
    if j ∈ B.active then 1 else ((∑ a : B.support, M.divergence a.val i j.val * B.count a.val)-1)/d j
  let ε₀ := Finset.univ.inf' Finset.univ_nonempty x
  have hε₀ : 0 < ε₀ := by
    obtain ⟨j,_,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
    change ε₀ = x j at he
    rw [he]
    by_cases hj : j ∈ B.active
    · simpa [x,hj] using (zero_lt_one : (0:ℝ)<1)
    · simpa [x,hj] using div_pos (B.support_slack j hj) (hd j)
  refine ⟨ε₀,hε₀,?_⟩
  intro ε L hε hε' hL j hj
  have h_x : ε ≤ x j := hε'.trans (Finset.inf'_le x (Finset.mem_univ j))
  have hBound : ε*d j ≤ ((∑ a : B.support, M.divergence a.val i j.val * B.count a.val)-1) := by
    apply (le_div_iff₀ (hd j)).mp
    simpa only [x,if_neg hj] using h_x
  calc
    _ = (ε*d j)*L := by dsimp only [d]; ring
    _ ≤ _ * L := mul_le_mul_of_nonneg_right hBound hL
    _ ≤ _ := by
      rw [mul_comm _ L]
      exact mul_le_mul_of_nonneg_right (fixedPrefixThreshold_ge i L) (B.support_slack j hj).le

variable (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

local notation "T" => B.fixedPrefixLaunch start st q L
local notation "p" => B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
local notation "tr" => launchTrace (Y := Y)
local notation "seed" => Measure.dirac (PUnit.unit : LaunchSeed)
local notation "policy" => FiniteController.policy (p) seed

/-- At any capped history on the common good event, a cleared canonical
vector guarantees every terminal likelihood check, including inactive rows. -/
theorem launchTerminal_passes_of_good
    (hCore : ∀ a ∈ st.core, a ∈ B.support) (hNoncore : ∀ a ∈ st.noncore, a ∈ B.support)
    {ε : ℝ} (hL : 0 ≤ L)
    (hSlack : ∀ (j : Rival i), j ∉ B.active →
      (ε*L)*(1+∑ a : B.support, M.divergence a.val i j.val) ≤ fixedPrefixThreshold H L *
        ((∑ a : B.support, M.divergence a.val i j.val * B.count a.val)-1))
    {n : ℕ} (hn : n ≤ B.launchCap L) {ω : LaunchOutcomes Y}
    (hGood : ω ∈ B.launchGoodEvent start st q L ε)
    (hClear : ∀ a : B.support, B.launchCoordinate start st q L a n ω ≤ 0) :
    (T).terminalPasses (((p).replay n ((tr).atTime n ω)).2.2.1) := by
  classical
  intro j
  change fixedPrefixThreshold H L ≤ (((p).replay n ((tr).atTime n ω)).2.2.1) j
  have he : (((p).replay n ((tr).atTime n ω)).2.2.1) j =
      (policy).logLikelihood (M.law i) (M.law j.val) n ((tr).atTime n ω) :=
    (T).controller_score_eq_logLikelihood (M.law i) (fun j : Rival i => M.law j.val)
      seed B.deploymentGain B.deploymentGain_measurable (fun _ _ _ => rfl) j n ((tr).atTime n ω)
  rw [he]
  by_cases hj : j ∈ B.active
  · exact fixed_active_likelihood_threshold
      (fun a : B.support => fun k : B.active => M.divergence a.val i k.val.val) B.inverse
      (fun a => B.launchCoordinate start st q L a n ω)
      (fun k => (policy).logLikelihood (M.law i) (M.law k.val.val) n ((tr).atTime n ω))
      (fixedPrefixThreshold H L) (fun a k => M.divergence_nonneg a.val i k.val.val)
      B.inverse_right (fun _ => rfl) hClear ⟨j,hj⟩
  · have hCount (a : B.support) : B.count a.val * fixedPrefixThreshold H L - ε*L ≤
        (B.launchPullCount start st q L a.val n ω:ℝ) := by
      apply fixed_terminal_count_lower (θ := B.launchCoordinate start st q L a n ω)
        (U := B.launchCenteredDeviation start st q L (Sum.inl a) n ω)
      · rw [B.launchCenteredDeviation_inl start st q L hCore hNoncore]
        ring
      · exact hClear a
      · exact (abs_le.mp (hGood (Sum.inl a) n hn)).1
    let V := B.launchCenteredDeviation start st q L (Sum.inr j) n ω
    let slack := (∑ a : B.support, M.divergence a.val i j.val * B.count a.val)-1
    have h :=
      fixed_inactive_likelihood_threshold (fun a : B.support => M.divergence a.val i j.val)
        (fun a => B.count a.val) (fun a => B.launchPullCount start st q L a.val n ω)
        (fixedPrefixThreshold H L) (ε*L) V slack
        (fun a => M.divergence_nonneg a.val i j.val) hCount (by dsimp only [slack]; linarith)
        (hL.trans (fixedPrefixThreshold_ge i L)) (hSlack j hj)
        (abs_le.mp (hGood (Sum.inr j) n hn)).1
    rw [Finset.sum_coe_sort B.support (fun a : A =>
      M.divergence a i j.val*(B.launchPullCount start st q L a n ω:ℝ))] at h
    dsimp only [V] at h
    rw [B.launchCenteredDeviation_inr start st q L hCore hNoncore] at h
    linarith only [h]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.exists_launchTerminal_slack_allowance,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchTerminal_passes_of_good]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
