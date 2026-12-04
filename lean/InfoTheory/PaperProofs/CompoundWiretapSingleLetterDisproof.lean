import InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproofSupport.SelectorProjection
import InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproofSupport.SelectorRepetition

/-!
# The published compound wiretap rate can fall strictly below capacity

Liang--Kramer--Poor--Shamai's published Theorem 1, equations (6)--(7),
uses a single unconditioned prefix auxiliary. The comparison below embeds
each such law into the conditional benchmark by a constant auxiliary.
-/

open InfoTheory InfoTheory.ProbDist InfoTheory.Bridge InfoTheory.Known.Operational

namespace InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof

open InfoTheory.Problems.WiretapChannelCompoundSecrecy
open InfoTheory.Known.Certificates.WiretapChannelCompoundSecrecy
open InfoTheory.Solutions.WiretapChannelCompoundSecrecy
  (selectorChannel selectorWitnessBounds)

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- A common prefix-and-input joint law, followed by a state's channel. -/
private def publishedJoint {V : Type*} [Fintype V] (P : ProbDist (V × X))
    (W : WiretapChannel X Y Z) : ProbDist ((V × X) × (Y × Z)) :=
  DMC.joint
    { trans := fun vx => W.trans vx.2
      nonneg := fun vx => W.nonneg vx.2
      sum_one := fun vx => W.sum_one vx.2 } P

/-- The operationally achievable one-use expression in the journal version,
Theorem 1, equations (6)--(7), with no conditioning auxiliary. -/
noncomputable def publishedSingleLetterBound {kS : ℕ}
    (W : Fin kS → WiretapChannel X Y Z) : ℝ :=
  sSup {r : ℝ | ∃ (kV : ℕ) (P : ProbDist (Fin kV × X)),
    let J := fun s => publishedJoint P (W s)
    let minY := sInf {a : ℝ | ∃ s : Fin kS,
      a = mutualInfo ((J s).map (fun t => (t.1.1, t.2.1)))}
    let maxZ := sSup {b : ℝ | ∃ s : Fin kS,
      b = mutualInfo ((J s).map (fun t => (t.1.1, t.2.2)))}
    r = minY - maxZ}

/-- Constant conditioning embeds the exact published expression. -/
theorem published_le_conditioned [Nonempty X] [Nonempty Y] {kS : ℕ} (hkS : 0 < kS)
    (W : Fin kS → WiretapChannel X Y Z) :
    publishedSingleLetterBound W ≤ lkpsSingleLetterBound W := by
  classical
  unfold publishedSingleLetterBound
  refine csSup_le ⟨_, 1, ProbDist.uniform, rfl⟩ ?_
  rintro r ⟨kV, P, rfl⟩
  let φ : ((Fin kV × X) × (Y × Z)) → Fin 1 × Fin kV × X × (Y × Z) :=
    fun t => (0, t.1.1, t.1.2, t.2)
  let ψ : Fin kV × X → Fin 1 × Fin kV × X := fun t => (0, t.1, t.2)
  have hφ : Function.Injective φ := by
    intro a b h
    exact Prod.ext (Prod.ext (congrArg (fun t => t.2.1) h)
      (congrArg (fun t => t.2.2.1) h)) (congrArg (fun t => t.2.2.2) h)
  have hψ : Function.Injective ψ := by
    intro a b h
    exact Prod.ext (congrArg (fun t => t.2.1) h) (congrArg (fun t => t.2.2) h)
  let J := fun s : Fin kS => publishedJoint P (W s)
  let F := fun s : Fin kS => (J s).map φ
  let Q := P.map ψ
  have hF (s : Fin kS) (t : Fin 1 × Fin kV × X × (Y × Z)) :
      (F s).pmf t = Q.pmf (t.1, t.2.1, t.2.2.1) * (W s).trans t.2.2.1 t.2.2.2 := by
    obtain ⟨u,v,x,yz⟩ := t
    have hu : u = 0 := Subsingleton.elim _ _
    subst u
    change ((J s).map φ).pmf (φ ((v,x),yz)) =
      (P.map ψ).pmf (ψ (v,x)) * (W s).trans x yz
    rw [map_pmf_of_injective hφ, map_pmf_of_injective hψ]
    rfl
  have hY (s : Fin kS) :
      condMutualInfo ((F s).map (fun t => (t.2.1, t.2.2.2.1, t.1))) =
        mutualInfo ((J s).map (fun t => (t.1.1, t.2.1))) := by
    have h : (F s).map (fun t => (t.2.1, t.2.2.2.1, t.1)) =
        ((J s).map (fun t => (t.1.1, t.2.1))).map
          (fun t => (t.1, t.2, (0 : Fin 1))) := by
      dsimp only [F]
      rw [map_comp_eq, map_comp_eq]
      rfl
    rw [h, condMutualInfo_map_const]
  have hZ (s : Fin kS) :
      condMutualInfo ((F s).map (fun t => (t.2.1, t.2.2.2.2, t.1))) =
        mutualInfo ((J s).map (fun t => (t.1.1, t.2.2))) := by
    have h : (F s).map (fun t => (t.2.1, t.2.2.2.2, t.1)) =
        ((J s).map (fun t => (t.1.1, t.2.2))).map
          (fun t => (t.1, t.2, (0 : Fin 1))) := by
      dsimp only [F]
      rw [map_comp_eq, map_comp_eq]
      rfl
    rw [h, condMutualInfo_map_const]
  unfold lkpsSingleLetterBound
  refine le_csSup (lkps_bddAbove hkS W) ⟨1, kV, Q, F, hF, ?_⟩
  simp only [hY, hZ, J]

private theorem mutualInfo_fin_one_left {A : Type*} [Fintype A]
    (P : ProbDist (Fin 1 × A)) : mutualInfo P = 0 := by
  refine le_antisymm ?_ (mutualInfo_nonneg P)
  calc
    mutualInfo P ≤ shannonEntropy P.fst := Known.mutualInfo_le_entropy_fst P
    _ ≤ log2 (Fintype.card (Fin 1)) := shannonEntropy_le_log2_card P.fst
    _ = 0 := by simp [log2]

/-- A singleton prefix realizes zero in the published expression. -/
private theorem published_nonneg [Nonempty X] [Nonempty Y] {kS : ℕ} (hkS : 0 < kS)
    (W : Fin kS → WiretapChannel X Y Z) : 0 ≤ publishedSingleLetterBound W := by
  classical
  let P : ProbDist (Fin 1 × X) := ProbDist.uniform
  have hstates : {r : ℝ | ∃ _ : Fin kS, r = 0} = ({0} : Set ℝ) := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, hkS⟩, h⟩⟩
  have hzero (s : Fin kS) :
      mutualInfo ((publishedJoint P (W s)).map (fun t => (t.1.1, t.2.1))) = 0 :=
    mutualInfo_fin_one_left _
  have hzero' (s : Fin kS) :
      mutualInfo ((publishedJoint P (W s)).map (fun t => (t.1.1, t.2.2))) = 0 :=
    mutualInfo_fin_one_left _
  have hy : {a : ℝ | ∃ s : Fin kS,
      a = mutualInfo ((publishedJoint P (W s)).map (fun t => (t.1.1, t.2.1)))} =
        ({0} : Set ℝ) := by simpa only [hzero] using hstates
  have hz : {b : ℝ | ∃ s : Fin kS,
      b = mutualInfo ((publishedJoint P (W s)).map (fun t => (t.1.1, t.2.2)))} =
        ({0} : Set ℝ) := by simpa only [hzero'] using hstates
  unfold publishedSingleLetterBound
  apply le_csSup
  · refine ⟨log2 (Fintype.card Y), ?_⟩
    rintro q ⟨kV, Q, rfl⟩
    dsimp only
    have hmax : 0 ≤ sSup {b : ℝ | ∃ s : Fin kS,
        b = mutualInfo ((publishedJoint Q (W s)).map (fun t => (t.1.1, t.2.2)))} :=
      Real.sSup_nonneg fun b ⟨s, hb⟩ => hb ▸ mutualInfo_nonneg _
    have hmin : sInf {a : ℝ | ∃ s : Fin kS,
        a = mutualInfo ((publishedJoint Q (W s)).map (fun t => (t.1.1, t.2.1)))} ≤
        log2 (Fintype.card Y) := by
      refine csInf_le_of_le ⟨0, fun a ⟨s, ha⟩ => ha ▸ mutualInfo_nonneg _⟩
        ⟨⟨0, hkS⟩, rfl⟩ ?_
      exact (Known.mutualInfo_le_entropy_snd _).trans (shannonEntropy_le_log2_card _)
    linarith
  · exact ⟨1, P, by dsimp only; rw [hy, hz, csInf_singleton, csSup_singleton, sub_zero]⟩

/-- The exact journal objective is zero on the selector channel, yet its
regularized compound secrecy capacity is at least one-quarter bit per use. -/
theorem selector_gap :
    publishedSingleLetterBound selectorChannel = 0 ∧
      (1 : ℝ) / 4 ≤ compoundSecrecyCapacity selectorChannel := by
  refine ⟨le_antisymm ?_ (published_nonneg (by decide) selectorChannel),
    selectorWitnessBounds.2⟩
  exact (published_le_conditioned (by decide) selectorChannel).trans selectorWitnessBounds.1

/-- Public conditioning also gives exactly zero on the same selector channel. -/
theorem selector_conditioned_zero : lkpsSingleLetterBound selectorChannel = 0 :=
  le_antisymm selectorWitnessBounds.1
    ((selector_gap.1.ge).trans (published_le_conditioned (by decide) selectorChannel))

/-- On any nonempty input alphabet, observing a fair tagged choice of the
two fixed binary eavesdropper projections forces both one-use bounds to zero. -/
theorem projected_selector_one_use_zero {A : Type*} [Fintype A] [Nonempty A]
    (a b : A → Fin 2) :
    publishedSingleLetterBound (projectedSelector a b) = 0 ∧
      lkpsSingleLetterBound (projectedSelector a b) = 0 := by
  have hlo := published_nonneg (by decide) (projectedSelector a b)
  have hcmp := published_le_conditioned (by decide) (projectedSelector a b)
  have hhi := projected_selector_conditioned_le_zero a b
  exact ⟨le_antisymm (hcmp.trans hhi) hlo,le_antisymm hhi (hlo.trans hcmp)⟩

/-- A jointly surjective pair of binary projections has the exact selector
gap, irrespective of the size of the physical input alphabet. -/
theorem projected_selector_gap {A : Type*} [Fintype A]
    (a b : A → Fin 2) (h : Function.Surjective (fun x => (a x,b x))) :
    publishedSingleLetterBound (projectedSelector a b) = 0 ∧
      lkpsSingleLetterBound (projectedSelector a b) = 0 ∧
      compoundSecrecyCapacity (projectedSelector a b) = (1:ℝ)/2 := by
  obtain ⟨x,-⟩ := h (0,0)
  letI : Nonempty A := ⟨x⟩
  obtain ⟨h1,h2⟩ := projected_selector_one_use_zero a b
  exact ⟨h1,h2,(projected_selector_values a b h).1⟩

end InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.published_le_conditioned,
      ``InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.selector_gap,
      ``InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.selector_conditioned_zero,
      ``InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.selectorTrial_pmf,
      ``InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.selector_trial_score_le,
      ``InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.selector_capacity_upper,
      ``InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.selector_capacity_lower_half,
      ``InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.selector_capacity_exact,
      ``InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.selector_parallel_zeroLeakage,
      ``InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.selector_parallel_error,
      ``InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.selector_parallel_achievable,
      ``InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.selector_repeated_bob_outerLaw,
      ``InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.selector_repeated_zeroLeakage,
      ``InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.selector_repeated_error,
      ``InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.selector_repeated_achievable,
      ``InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.selector_precompose_values,
      ``InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.projected_selector_values,
      ``InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.projected_selector_one_use_zero,
      ``InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof.projected_selector_gap] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
