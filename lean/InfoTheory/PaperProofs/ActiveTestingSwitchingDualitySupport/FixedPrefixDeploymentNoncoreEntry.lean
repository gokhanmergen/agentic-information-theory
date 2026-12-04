module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentNoncorePath
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentPeeling

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)
  (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

local notation "p" => B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
local notation "tr" => launchTrace (Y := Y)

def launchNoncoreEntryAt (a : B.support) (n : ℕ) : Set (LaunchOutcomes Y) :=
  {ω | n < B.launchCap L ∧ ∃ as : List A,
    (((p).replay n ((tr).atTime n ω)).1) = .noncoreCleanup (a.val::as)}

def launchNoncoreEntered (a : B.support) : Set (LaunchOutcomes Y) :=
  {ω | ∃ n, ω ∈ B.launchNoncoreEntryAt start st q L a n}

def launchNoncoreEntryTime (a : B.support) (ω : LaunchOutcomes Y) : ℕ := by
  classical
  exact if h : ω ∈ B.launchNoncoreEntered start st q L a then Nat.find h else 0

theorem launchNoncoreEntryAt_measurable (a : B.support) (n : ℕ) :
    MeasurableSet[(tr).historySigma n] (B.launchNoncoreEntryAt start st q L a n) := by
  classical
  let F : Set (FixedPrefixMode A) :=
    {m | n < B.launchCap L ∧ ∃ as : List A, m = .noncoreCleanup (a.val::as)}
  have hF : MeasurableSet F := F.to_countable.measurableSet
  let state (h : CausalHistory LaunchSeed Y n) := ((p).replay n h).1
  have hState : Measurable state := ((p).measurable_replay n).fst
  exact (hF.preimage hState).preimage (comap_measurable ((tr).atTime n))

/-- The actual first visit to a non-core mode has history-measurable
entry slices and occurs strictly before the global cap. -/
theorem launchNoncoreEntry_slice (a : B.support) (n : ℕ) :
    MeasurableSet[(tr).historySigma n]
      (B.launchNoncoreEntered start st q L a ∩
        {ω | B.launchNoncoreEntryTime start st q L a ω = n}) := by
  classical
  let E := B.launchNoncoreEntered start st q L a
  let Et := B.launchNoncoreEntryAt start st q L a
  let σ := B.launchNoncoreEntryTime start st q L a
  have he : E ∩ {ω | σ ω = n} =
      Et n ∩ ⋂ k : Fin n, (Et k)ᶜ := by
    ext ω
    simp only [mem_inter_iff,mem_ofPred_eq,mem_iInter,mem_compl_iff]
    constructor
    · rintro ⟨hw,hn⟩
      have hTime : σ ω = Nat.find hw := dif_pos (show ω ∈ B.launchNoncoreEntered start st q L a from hw)
      have hx : Nat.find hw = n := hTime.symm.trans hn
      refine ⟨hx ▸ Nat.find_spec hw,?_⟩
      intro k
      have hk : k.val < Nat.find hw := by rw [hx]; exact k.isLt
      exact Nat.find_min hw hk
    · rintro ⟨hw,hPrev⟩
      have hh : ω ∈ E := ⟨n,hw⟩
      refine ⟨hh,?_⟩
      have hTime : σ ω = Nat.find hh := dif_pos (show ω ∈ B.launchNoncoreEntered start st q L a from hh)
      rw [hTime]
      apply Nat.le_antisymm (Nat.find_min' hh hw)
      by_contra! hlt
      exact hPrev ⟨Nat.find hh,hlt⟩ (Nat.find_spec hh)
  change MeasurableSet[(tr).historySigma n] (E ∩ {ω | σ ω = n})
  rw [he]
  refine (B.launchNoncoreEntryAt_measurable start st q L a n).inter ?_
  apply @MeasurableSet.iInter _ (Fin n) ((tr).historySigma n)
  intro k
  exact ((tr).historyFiltration.mono k.isLt.le _
    (B.launchNoncoreEntryAt_measurable start st q L a k)).compl

theorem launchNoncoreEntry_at_time (a : B.support) {ω : LaunchOutcomes Y}
    (hw : ω ∈ B.launchNoncoreEntered start st q L a) :
    ω ∈ B.launchNoncoreEntryAt start st q L a (B.launchNoncoreEntryTime start st q L a ω) := by
  classical
  simp only [launchNoncoreEntryTime,dif_pos hw]
  exact Nat.find_spec hw

/-- A cleared coordinate is unchanged throughout any subsequent block
of support pulls whose transverse edges avoid that coordinate. -/
theorem launchCoordinate_ae_preserved_block :
    ∀ᵐ ω ∂B.launchPrefixLaw start st q L i, ∀ (a : B.support) (n m : ℕ), n ≤ m →
      (∀ k, n ≤ k → k < m → ∃ b : B.support, b ≠ a ∧ ¬ B.transverseEdge b a ∧
        B.launchAction start st q L k ω = b.val) →
      B.launchCoordinate start st q L a m ω = B.launchCoordinate start st q L a n ω := by
  classical
  have hAll (a b : B.support) :
      ∀ᵐ ω ∂B.launchPrefixLaw start st q L i, ∀ n,
        b ≠ a → ¬ B.transverseEdge b a → B.launchAction start st q L n ω = b.val →
          B.launchCoordinate start st q L a (n+1) ω = B.launchCoordinate start st q L a n ω := by
    by_cases hab : b ≠ a ∧ ¬ B.transverseEdge b a
    · filter_upwards [B.launchCoordinate_ae_preserved start st q L a b hab.1 hab.2] with ω hω n _ _
      exact hω n
    · exact ae_of_all _ fun _ _ h₁ h₂ _ => (hab ⟨h₁,h₂⟩).elim
  have h := ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => hAll a b
  filter_upwards [h] with ω hω a n m hnm hAct
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨b,hba,hEdge,hAction⟩ := hAct (n+t) (by omega) (by omega)
    have he := hω a b (n+t) hba hEdge hAction
    rw [← Nat.add_assoc,he]
    exact ih (fun k hkn hk => hAct k hkn (by omega))

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchNoncoreEntryAt_measurable,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchNoncoreEntry_slice,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchNoncoreEntry_at_time,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchCoordinate_ae_preserved_block]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
