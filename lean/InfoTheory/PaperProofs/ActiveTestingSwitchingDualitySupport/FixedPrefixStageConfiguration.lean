module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixActualStageBound
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TwoActionTour

@[expose] public section

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- Choose a single family of actual controller parameters from the
admitted deterministic logarithmic schedule. The fixed lists stay the
same for every confidence parameter. -/
theorem exists_fixedPrefixStageConfiguration {A : Type*}
    (core noncore : List A) (C K b ratio x₀ d : ℝ)
    (hC : 0 < C) (hK : 0 < K) (hb : 0 < b) (hRatio : 0 < ratio)
    (hx₀ : 0 < x₀) (hd : 0 < d) (hr : 0 < core.length) :
    ∃ (configs : ℝ → FixedPrefixDeploymentStages A) (uₛ E : ℝ),
      1 < uₛ ∧
      (∀ u ≥ uₛ, 4 ≤ phaseAMargin C u ∧ phaseAMargin C u ≤ u/16 ∧
        phaseAMargin C u ≤ ratio*u/4 ∧
        0 < phaseAMargin C u/(16*(core.length:ℝ))/(2*K*(⌈2*u⌉₊:ℝ)) ∧
        phaseAMargin C u/(16*(core.length:ℝ))/(2*K*(⌈2*u⌉₊:ℝ)) ≤ b) ∧
      (∀ L, (configs L).core = core ∧ (configs L).noncore = noncore ∧
        (configs L).entryLower = ratio*(x₀*L) ∧ (configs L).entryUpper = x₀*L ∧
        ∀ k, (configs L).target k = phaseAMargin C (phaseAScale C (x₀*L) k) ∧
          (configs L).radius k = (configs L).target k/(16*(core.length:ℝ)) ∧
          (configs L).localCap k = ⌈2*phaseAScale C (x₀*L) k⌉₊ ∧
          ((configs L).largeStage k = true ↔ d*L < phaseAScale C (x₀*L) k)) ∧
      ∀ᶠ L : ℝ in atTop,
        let n := (configs L).stages
        2 ≤ n ∧ (∀ k < n, uₛ ≤ phaseAScale C (x₀*L) k) ∧
        phaseAScale C (x₀*L) n < uₛ ∧
        (∀ k, 1 ≤ k → k ≤ n → phaseAScale C (x₀*L) k ≤ d*L) ∧
        (n:ℝ) ≤ Real.log (Real.log L)/Real.log 2+E := by
  classical
  obtain ⟨uₛ,E,hus,hMargin,hSched⟩ := exists_phaseA_schedule C K b ratio x₀ d core.length
    hC hK hb hRatio hx₀ hd hr
  let S (L : ℝ) (n : ℕ) :=
    (∀ k < n, uₛ ≤ phaseAScale C (x₀*L) k) ∧ phaseAScale C (x₀*L) n < uₛ ∧
      (∀ k, 1 ≤ k → k ≤ n → phaseAScale C (x₀*L) k ≤ d*L) ∧
      (n:ℝ) ≤ Real.log (Real.log L)/Real.log 2+E
  let N (L : ℝ) := if h : ∃ n, S L n then Classical.choose h else 0
  let cfg (L : ℝ) : FixedPrefixDeploymentStages A :=
    { core := core
      noncore := noncore
      stages := N L
      target := fun k => phaseAMargin C (phaseAScale C (x₀*L) k)
      radius := fun k => phaseAMargin C (phaseAScale C (x₀*L) k)/(16*(core.length:ℝ))
      localCap := fun k => ⌈2*phaseAScale C (x₀*L) k⌉₊
      largeStage := fun k => decide (d*L < phaseAScale C (x₀*L) k)
      entryLower := ratio*(x₀*L)
      entryUpper := x₀*L }
  refine ⟨cfg,uₛ,E,hus,hMargin,?_,?_⟩
  · intro L
    simp [cfg]
  · have hLarge : Tendsto (fun L : ℝ => x₀*L) atTop atTop := tendsto_id.const_mul_atTop hx₀
    have hLog := Real.tendsto_log_atTop.comp hLarge
    have hProduct : Tendsto (fun L : ℝ => (x₀*L)*Real.log (x₀*L)) atTop atTop := by
      apply tendsto_atTop.2
      intro x
      filter_upwards [hLarge.eventually (eventually_ge_atTop (max x 0)),
        hLog.eventually (eventually_ge_atTop (1:ℝ))] with L h₁ h₂
      exact ((le_max_left x 0).trans h₁).trans
        (le_mul_of_one_le_right ((le_max_right x 0).trans h₁) h₂)
    have hSecond : Tendsto (fun L : ℝ => phaseAScale C (x₀*L) 1) atTop atTop := by
      simpa only [phaseAScale,phaseAMargin,Function.comp_def] using
        ((Real.tendsto_sqrt_atTop.comp hProduct).const_mul_atTop hC).const_mul_atTop (by norm_num : (0:ℝ)<2)
    filter_upwards [hSched,hLarge.eventually (eventually_ge_atTop uₛ),
      hSecond.eventually (eventually_ge_atTop uₛ)] with L hExists hL hL₁
    have hExists' : ∃ n, S L n := hExists
    have hn : S L (N L) := by
      dsimp only [N]
      rw [dif_pos hExists']
      exact Classical.choose_spec hExists'
    have hp : 2 ≤ N L := by
      by_contra! h
      have hz : N L = 0 ∨ N L = 1 := by omega
      rcases hz with hz | hz
      · exact (not_lt_of_ge hL) (by simpa [hz,phaseAScale] using hn.2.1)
      · exact (not_lt_of_ge hL₁) (by simpa only [hz] using hn.2.1)
    exact ⟨hp,hn⟩

/-- A minimum directed Hamiltonian tour can be supplied to the
controller as a duplicate-free list of actual actions. -/
theorem exists_minimumHamiltonianList {A : Type*} [DecidableEq A]
    (S : Finset A) (h : 0 < Fintype.card S) (w : A → A → ℝ) (fallback : A) :
    ∃ core : List A, ∃ hLen : core.length = Fintype.card S,
      core.Nodup ∧ (∀ a, a ∈ core ↔ a ∈ S) ∧
      (∑ n ∈ Finset.range core.length,
        w (listedSchedule fallback core (n%core.length))
          (listedSchedule fallback core ((n+1)%core.length))) =
        minimumHamiltonianWeight (fun a b : S => w a.val b.val) h := by
  obtain ⟨v,hv⟩ := exists_minimumHamiltonianWeight (fun a b : S => w a.val b.val) h
  let core := List.ofFn (fun j => (v j).val)
  have hLen : core.length = Fintype.card S := List.length_ofFn
  refine ⟨core,hLen,?_,?_,?_⟩
  · exact List.nodup_ofFn_ofInjective (Subtype.val_injective.comp v.injective)
  · intro a
    constructor
    · intro ha
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
      exact (v j).property
    · intro ha
      exact List.mem_ofFn.mpr ⟨v.symm ⟨a,ha⟩,congrArg Subtype.val (v.apply_symm_apply ⟨a,ha⟩)⟩
  · have hGet (n : ℕ) :
        listedSchedule fallback core (n%core.length) = (cyclicTourAction h v n).val := by
      unfold listedSchedule cyclicTourAction
      rw [List.getElem?_eq_getElem (Nat.mod_lt _ (hLen.symm ▸ h)),Option.getD_some]
      simp only [core,List.getElem_ofFn]
      congr 2
      simp only [List.length_ofFn]
    simp_rw [hGet]
    rw [hLen]
    exact hv

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
