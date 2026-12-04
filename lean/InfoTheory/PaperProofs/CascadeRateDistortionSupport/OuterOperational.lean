import InfoTheory.PaperProofs.CascadeRateDistortionSupport.OperationalAchievability
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.OuterTensorization
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.OuterClosedness
import Mathlib.Topology.Order.DenselyOrdered

/-!
# The unconditional operational outer inclusion

Every deterministic witness satisfies both outer Markov constraints.
Tensorization and closedness then remove the rate and distortion slack.
-/

open scoped BigOperators Topology
open Filter Set InfoTheory.Bridge InfoTheory.Problems.CascadeRateDistortionSideInfo

namespace InfoTheory.PaperProofs.CascadeRateDistortion

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [Nonempty X] [Nonempty Y] [Nonempty Z]

private theorem cascade_outer_of_approximate_entropy (P : ProbDist (X × Y)) (d : Distortion X Z)
    {R₁ R₂ D ε : ℝ} (hR₁ : 0 ≤ R₁ + ε) (hR₂ : 0 ≤ R₂ + ε)
    {n m : ℕ} (hn : 0 < n)
    (f : (Fin n → X) → Fin m) (g : Fin m → (Fin n → Y) → (Fin n → Z))
    (hD : (∑ w : Fin n → X × Y, (iidDist P n).pmf w *
      ((1 / (n : ℝ)) * ∑ i, d.dist (w i).1 (cascadeBlockReconstruction f g w i))) ≤ D + ε)
    (h₁ : condEntropy ((iidDist P n).map (fun w => (f (fun i => (w i).1),fun i => (w i).2))) / n
      ≤ R₁ + ε)
    (h₂ : shannonEntropy ((iidDist P n).map (cascadeBlockReconstruction f g)) / n ≤ R₂ + ε) :
    (R₁ + ε,R₂ + ε) ∈ cascadeOuterBound P d (D + ε) := by
  letI : Nonempty (Fin m) := ⟨f (fun _ => Classical.choice ‹Nonempty X›)⟩
  let Q := iidDist P n
  let x : (Fin n → X × Y) → Fin n → X := fun w i => (w i).1
  let y : (Fin n → X × Y) → Fin n → Y := fun w i => (w i).2
  let u := f ∘ x
  let z := cascadeBlockReconstruction f g
  have hQ : Q.map (fun w i => (x w i,y w i)) = iidDist P n := by
    have hId : (fun (w : Fin n → X × Y) i => (x w i,y w i)) = id := by
      funext w i
      exact Prod.eta _
    rw [hId]
    apply cascade_probDist_ext
    intro w
    exact cascade_pmf_map_equiv Q (Equiv.refl _) w
  have hM₁ : cascadeConditionalInformation Q u y x = 0 := by
    rw [cascadeConditionalInformation_swap]
    exact cascadeConditionalInformation_determined_right Q y x f
  have hz : z = (fun t : (Fin n → X) × (Fin n → Y) => g (f t.1) t.2) ∘ (fun w => (x w,y w)) := rfl
  have hM₂ : cascadeConditionalInformation Q x z (fun w => (u w,y w)) = 0 :=
    cascadeConditionalInformation_determined_right Q x (fun w => (u w,y w)) (fun t => g t.1 t.2)
  have hDist : (∑ i, cascadeExpectation Q (fun w => d.dist (x w i) (z w i))) / n ≤ D + ε := by
    rw [← cascadeExpectation_sum]
    refine le_trans (le_of_eq ?_) hD
    simp only [cascadeExpectation, Q, x, z, div_eq_mul_inv, Finset.sum_mul, one_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have htr := cascade_outer_tensorization P d (D + ε) hn Q x y u z hQ hM₁ hM₂ hDist
  obtain ⟨_,_,k,Q',hk,hP,hM₁',hM₂',hD',hR₁',hR₂'⟩ := htr
  have hEnt₁ : cascadeConditionalInformation Q x u y =
      condEntropy (Q.map fun w => (u w,y w)) := by
    rw [cascadeConditionalInformation_swap]
    unfold cascadeConditionalInformation
    have h0 : cascadeConditionalEntropy Q u (fun w => (x w,y w)) = 0 :=
      cascadeConditionalEntropy_determined Q (fun w => (x w,y w)) (f ∘ Prod.fst)
    rw [h0, sub_zero, cascadeConditionalEntropy_eq]
  have hEnt₂ : cascadeInformation Q (fun w => (x w,y w)) z = shannonEntropy (Q.map z) := by
    rw [hz]
    let zfun : (Fin n → X) × (Fin n → Y) → Fin n → Z := fun t => g (f t.1) t.2
    have he : cascadeEntropy Q (fun w => ((x w,y w),zfun (x w,y w))) =
        cascadeEntropy Q (fun w => (x w,y w)) :=
      cascadeEntropy_embed Q (fun w => (x w,y w)) (fun t => (t,zfun t))
        (fun _ _ h => congrArg Prod.fst h)
    change cascadeEntropy Q (fun w => (x w,y w)) -
      (cascadeEntropy Q (fun w => ((x w,y w),zfun (x w,y w))) -
        cascadeEntropy Q (fun w => zfun (x w,y w))) =
          cascadeEntropy Q (fun w => zfun (x w,y w))
    rw [he]
    ring
  refine ⟨hR₁,hR₂,k,Q',hk,hP,hM₁',hM₂',hD',?_,?_⟩
  · rw [hEnt₁] at hR₁'
    exact hR₁'.trans h₁
  · rw [hEnt₂] at hR₂'
    exact hR₂'.trans h₂

/-- The operational expected-distortion cascade region is contained
in the single-letter outer region for every finite-alphabet source. -/
theorem cascade_operational_subset_outer (P : ProbDist (X × Y)) (d : Distortion X Z)
    {R₁ R₂ D : ℝ} (h : IsCascadeAchievable P d R₁ R₂ D) :
    (R₁,R₂) ∈ cascadeOuterBound P d D := by
  let L : ℝ → ℝ × ℝ × ℝ := fun ε => (R₁ + ε,R₂ + ε,D + ε)
  have hCont : Continuous L := by fun_prop
  have hLim : Tendsto L (𝓝[>] (0 : ℝ)) (𝓝 (R₁,R₂,D)) := by
    simpa [L] using (hCont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (cascade_outer_closed P d).mem_of_tendsto hLim ?_
  filter_upwards [@self_mem_nhdsWithin _ _ (0 : ℝ) (Ioi 0)] with ε hε
  have hε' : 0 < ε := hε
  obtain ⟨n,hn,m,f,g,hD,h₁,h₂⟩ := cascade_achievable_entropy_witness P d h ε hε'
  exact cascade_outer_of_approximate_entropy P d
    (add_nonneg h.1 hε'.le) (add_nonneg h.2.1 hε'.le) hn f g hD h₁ h₂

/-- The tensorization part of Theorem 1, expressed on the joint block law. -/
def CascadeOuterTensorizes (P : ProbDist (X × Y)) (d : Distortion X Z) : Prop :=
  ∀ (n k : ℕ) (_ : 0 < n) (_ : 0 < k) (D : ℝ)
    (Q : ProbDist ((Fin n → X) × (Fin n → Y) × Fin k × (Fin n → Z))),
    Q.map (fun t i => (t.1 i,t.2.1 i)) = iidDist P n →
    condMutualInfo (Q.map (fun t => (t.2.2.1,t.2.1,t.1))) = 0 →
    condMutualInfo (Q.map (fun t => (t.1,t.2.2.2,(t.2.2.1,t.2.1)))) = 0 →
    (∑ i, cascadeExpectation Q (fun t => d.dist (t.1 i) (t.2.2.2 i))) / n ≤ D →
    (condMutualInfo (Q.map (fun t => (t.1,t.2.2.1,t.2.1))) / n,
      mutualInfo (Q.map (fun t => ((t.1,t.2.1),t.2.2.2))) / n) ∈ cascadeOuterBound P d D

/-- The auxiliary bound of Theorem 1 uses exactly the two Markov constraints
and rate objectives of the original outer definition. -/
def CascadeOuterBoundedAuxiliary (P : ProbDist (X × Y)) (d : Distortion X Z) : Prop :=
  ∀ (D : ℝ) (R : ℝ × ℝ), R ∈ cascadeOuterBound P d D →
    ∃ (k : ℕ), 0 < k ∧ k ≤ Fintype.card X * Fintype.card Y * Fintype.card Z ∧
      ∃ (Q : ProbDist (X × Y × Fin k × Z)),
        Q.map (fun t => (t.1,t.2.1)) = P ∧
        condMutualInfo (Q.map (fun t => (t.2.2.1,t.2.1,t.1))) = 0 ∧
        condMutualInfo (Q.map (fun t => (t.1,t.2.2.2,(t.2.2.1,t.2.1)))) = 0 ∧
        (∑ t, Q.pmf t * d.dist t.1 t.2.2.2) ≤ D ∧
        condMutualInfo (Q.map (fun t => (t.1,t.2.2.1,t.2.1))) ≤ R.1 ∧
        mutualInfo (Q.map (fun t => ((t.1,t.2.1),t.2.2.2))) ≤ R.2

/-- Theorem 1: outer tensorization, exact auxiliary bound, closedness,
the unconditional outer inclusion and the multi-letter operational identity. -/
theorem cascade_manuscript_theorem_one (P : ProbDist (X × Y)) (d : Distortion X Z) :
    CascadeOuterTensorizes P d ∧ CascadeOuterBoundedAuxiliary P d ∧
    IsClosed {t : ℝ × ℝ × ℝ | (t.1,t.2.1) ∈ cascadeOuterBound P d t.2.2} ∧
    (∀ R₁ R₂ D, IsCascadeAchievable P d R₁ R₂ D → (R₁,R₂) ∈ cascadeOuterBound P d D) ∧
    (∀ R₁ R₂ D, 0 ≤ R₁ → 0 ≤ R₂ → 0 ≤ D →
      (IsCascadeAchievable P d R₁ R₂ D ↔ CascadeEntropyWitness P d R₁ R₂ D)) := by
  refine ⟨?_, fun D _ => cascade_outer_cardinality P d D, cascade_outer_closed P d,
    fun _ _ _ => cascade_operational_subset_outer P d, fun _ _ _ =>
      cascade_operational_iff_entropy_witness P d⟩
  intro n k hn hk D Q hS h₁ h₂ hD
  letI : Nonempty (Fin k) := Fin.pos_iff_nonempty.1 hk
  let x : (Fin n → X) × (Fin n → Y) × Fin k × (Fin n → Z) → (Fin n → X) := Prod.fst
  let y : (Fin n → X) × (Fin n → Y) × Fin k × (Fin n → Z) → (Fin n → Y) := fun t => t.2.1
  let u : (Fin n → X) × (Fin n → Y) × Fin k × (Fin n → Z) → Fin k := fun t => t.2.2.1
  let z : (Fin n → X) × (Fin n → Y) × Fin k × (Fin n → Z) → (Fin n → Z) := fun t => t.2.2.2
  have hCM₁ : cascadeConditionalInformation Q u y x = 0 := by
    rwa [cascadeConditionalInformation_eq]
  have hCM₂ : cascadeConditionalInformation Q x z (fun t => (u t,y t)) = 0 := by
    rwa [cascadeConditionalInformation_eq]
  have h := cascade_outer_tensorization P d D hn Q x y u z hS hCM₁ hCM₂ hD
  rw [cascadeConditionalInformation_eq, cascadeInformation_eq] at h
  exact h

end InfoTheory.PaperProofs.CascadeRateDistortion
