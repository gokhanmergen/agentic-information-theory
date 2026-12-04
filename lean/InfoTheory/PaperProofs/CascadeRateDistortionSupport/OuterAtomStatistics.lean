import InfoTheory.PaperProofs.CascadeRateDistortionSupport.OuterFactorization
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.FiniteTimeSharing

/-!
# The statistics of an outer-law mixture

The joint source/reconstruction distribution and the conditional entropy
of X given the side information and auxiliary are linear statistics of
the mixture over auxiliary components.
-/

open scoped BigOperators
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CascadeRateDistortion

variable {X Y U Z : Type*} [Fintype X] [Fintype Y] [Fintype U] [Fintype Z]

private def cascadeAtomEquiv :
    (Σ _ : U, X × Y × Z) ≃ X × Y × U × Z :=
  ⟨fun t => (t.2.1,t.2.2.1,t.1,t.2.2.2), fun t => ⟨t.2.2.1,t.1,t.2.1,t.2.2.2⟩,
    fun ⟨_,_,_,_⟩ => rfl, fun ⟨_,_,_,_⟩ => rfl⟩

private theorem cascadeOuterFactorLaw_eq_tagged (K : DMC X Y) (w : ProbDist U)
    (a : U → ProbDist X) (b : U → Y → ProbDist Z) :
    cascadeOuterFactorLaw K w a b =
      (cascadeTaggedDist w (fun i => cascadeOuterAtom K (a i) (b i))).map cascadeAtomEquiv := by
  apply cascade_probDist_ext
  rintro ⟨x,y,i,z⟩
  rw [cascade_pmf_map_equiv _ cascadeAtomEquiv]
  change w.pmf i * (a i).pmf x * K.trans x y * (b i y).pmf z =
    w.pmf i * ((a i).pmf x * K.trans x y * (b i y).pmf z)
  ring

/-- Dropping the auxiliary gives the averaged source/reconstruction law. -/
theorem cascadeOuterFactorLaw_xyz (K : DMC X Y) (w : ProbDist U)
    (a : U → ProbDist X) (b : U → Y → ProbDist Z) (t : X × Y × Z) :
    ((cascadeOuterFactorLaw K w a b).map (fun t => (t.1,t.2.1,t.2.2.2))).pmf t =
      cascadeExpectation w (fun i => (cascadeOuterAtom K (a i) (b i)).pmf t) := by
  rw [cascadeOuterFactorLaw_eq_tagged, map_comp_eq]
  change ((cascadeTaggedDist w (fun i => cascadeOuterAtom K (a i) (b i))).map
    (fun t => t.2)).pmf t = _
  rw [cascadeTaggedDist_untag_pmf w (fun i => cascadeOuterAtom K (a i) (b i))
    (fun (_ : U) (t : X × Y × Z) => t) t]
  have hid (P : ProbDist (X × Y × Z)) : P.map id = P := by
    apply cascade_probDist_ext
    intro z
    exact cascade_pmf_map_equiv P (Equiv.refl _) z
  change (∑ i, w.pmf i * ((cascadeOuterAtom K (a i) (b i)).map id).pmf t) = _
  simp only [hid, cascadeExpectation]

set_option maxHeartbeats 1000000 in
/-- The conditional-entropy statistic averaged over the auxiliary components. -/
theorem cascadeOuterFactorLaw_condEntropy (K : DMC X Y) (w : ProbDist U)
    (a : U → ProbDist X) (b : U → Y → ProbDist Z) :
    cascadeConditionalEntropy (cascadeOuterFactorLaw K w a b) Prod.fst
      (fun t => (t.2.2.1,t.2.1)) =
      cascadeExpectation w (fun i => condEntropy ((cascadeOuterAtom K (a i) (b i)).map
        (fun t => (t.1,t.2.1)))) := by
  rw [cascadeOuterFactorLaw_eq_tagged, cascadeConditionalEntropy_map_source]
  let Q := fun i => cascadeOuterAtom K (a i) (b i)
  let e : U × Y ≃ (Σ _ : U, Unit) × Y :=
    ⟨fun t => (⟨t.1,()⟩,t.2), fun t => (t.1.1,t.2), fun _ => rfl,
      fun ⟨⟨_,u⟩,_⟩ => by cases u; rfl⟩
  change cascadeConditionalEntropy (cascadeTaggedDist w Q) (fun t => t.2.1)
    (fun t => (t.1,t.2.2.1)) = _
  refine (cascadeConditionalEntropy_condition_reorder (cascadeTaggedDist w Q)
    (fun t => t.2.1) (fun t => (t.1,t.2.2.1)) e).symm.trans ?_
  change cascadeConditionalEntropy (cascadeTaggedDist w Q) (fun t => t.2.1)
    (fun t => ((⟨t.1,()⟩ : Sigma (fun _ : U => Unit)),t.2.2.1)) = _
  rw [cascadeConditionalEntropy_timeShare_right w Q (fun _ => Prod.fst)
    (fun _ _ => ()) (fun _ t => t.2.1)]
  let he : Y ≃ Unit × Y :=
    ⟨fun y => ((),y), Prod.snd, fun _ => rfl, fun ⟨z,_⟩ => by cases z; rfl⟩
  have hf (i : U) :
      cascadeConditionalEntropy (Q i) Prod.fst (fun t => ((),t.2.1)) =
        condEntropy ((Q i).map (fun t => (t.1,t.2.1))) := by
    exact (cascadeConditionalEntropy_condition_reorder (Q i) Prod.fst (fun t => t.2.1) he).trans
      (cascadeConditionalEntropy_eq _ _ _)
  simp_rw [hf]
  rfl

open Classical in
/-- The weighted difference of two side-information fibers at one source letter. -/
noncomputable def cascadeFiberFunctional (K : DMC X Y) (x₀ : X) (y₀ y₁ : Y)
    (t : X × Y × Z) : ℝ :=
  if t.1 = x₀ then if t.2.1 = y₁ then K.trans x₀ y₀ else
    if t.2.1 = y₀ then -K.trans x₀ y₁ else 0 else 0

/-- A linear relation between two side-information fibers in every component. -/
theorem cascadeOuterAtom_fiber_relation (K : DMC X Y) (a : ProbDist X) (b : Y → ProbDist Z)
    (x₀ : X) (y₀ y₁ : Y) (hy : y₀ ≠ y₁) :
    (∑ t, cascadeFiberFunctional K x₀ y₀ y₁ t * (cascadeOuterAtom K a b).pmf t) = 0 := by
  classical
  unfold cascadeFiberFunctional
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x₀]
  · simp only [↓reduceIte, cascadeOuterAtom]
    let scalar : Y → ℝ := fun y =>
      if y = y₁ then K.trans x₀ y₀ else if y = y₀ then -K.trans x₀ y₁ else 0
    have hinner (y : Y) :
        (∑ z, scalar y * (a.pmf x₀ * K.trans x₀ y * (b y).pmf z)) =
          scalar y * a.pmf x₀ * K.trans x₀ y := by
      rw [← mul_one (scalar y * a.pmf x₀ * K.trans x₀ y), ← (b y).sum_one, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    change (∑ y, ∑ z, scalar y * (a.pmf x₀ * K.trans x₀ y * (b y).pmf z)) = 0
    simp_rw [hinner]
    dsimp only [scalar]
    have h (y : Y) :
      (if y = y₁ then K.trans x₀ y₀ else if y = y₀ then -K.trans x₀ y₁ else 0) *
        a.pmf x₀ * K.trans x₀ y =
          (if y = y₁ then K.trans x₀ y₀ * a.pmf x₀ * K.trans x₀ y₁ else 0) +
          (if y = y₀ then -K.trans x₀ y₁ * a.pmf x₀ * K.trans x₀ y₀ else 0) := by
      by_cases h1 : y = y₁
      · subst y; simp [Ne.symm hy]
      · by_cases h0 : y = y₀ <;> simp [h0,h1,hy]
    simp_rw [h, Finset.sum_add_distrib]
    simp
    ring
  · intro x _ hx
    simp [hx]
  · exact fun h => (h (Finset.mem_univ _)).elim

end InfoTheory.PaperProofs.CascadeRateDistortion
