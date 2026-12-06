import InfoTheory.Problems.CascadeRateDistortionSideInfo
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.FiniteInformation
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.OuterFactorization

open scoped BigOperators

namespace InfoTheory.Solutions.CascadeRateDistortionSideInfoSupport

open InfoTheory.Problems.CascadeRateDistortionSideInfo
open InfoTheory.PaperProofs.CascadeRateDistortion
open Bridge (map_comp_eq)

variable {S X Y Z X' Y' Z' : Type*}
  [Fintype S] [Fintype X] [Fintype Y] [Fintype Z] [Fintype X'] [Fintype Y'] [Fintype Z']

private theorem condInfo_relabel (P : ProbDist S)
    (f : S → X) (g : S → Y) (h : S → Z) (a : X ≃ X') (b : Y ≃ Y') (c : Z ≃ Z') :
    condMutualInfo (P.map fun s => (a (f s), b (g s), c (h s))) =
      condMutualInfo (P.map fun s => (f s, g s, h s)) := by
  change condMutualInfo (P.map fun s => ((a ∘ f) s, (b ∘ g) s, (c ∘ h) s)) = _
  rw [← cascadeConditionalInformation_eq P (a ∘ f) (b ∘ g) (c ∘ h)]
  rw [← cascadeConditionalInformation_eq P f g h]
  rw [cascadeConditionalInformation_condition_reorder, cascadeConditionalInformation_right_reorder]
  rw [cascadeConditionalInformation_swap P (a ∘ f) g h,
    cascadeConditionalInformation_right_reorder, cascadeConditionalInformation_swap P g f h]

private theorem info_relabel (P : ProbDist S)
    (f : S → X) (g : S → Y) (a : X ≃ X') (b : Y ≃ Y') :
    mutualInfo (P.map fun s => (a (f s), b (g s))) =
      mutualInfo (P.map fun s => (f s, g s)) := by
  change mutualInfo (P.map fun s => ((a ∘ f) s, (b ∘ g) s)) = _
  rw [← cascadeInformation_eq P (a ∘ f) (b ∘ g), ← cascadeInformation_eq P f g]
  rw [cascadeInformation_variable_reorder]
  unfold cascadeInformation
  rw [cascadeConditionalEntropy_condition_reorder]

def relabelDistortion (d : Distortion X Z) (a : X ≃ X') (b : Z ≃ Z') :
    Distortion X' Z' where
  dist x z := d.dist (a.symm x) (b.symm z)
  nonneg x z := d.nonneg (a.symm x) (b.symm z)

open Classical in
theorem outer_relabel (P : ProbDist (X × Y)) (d : Distortion X Z) (D : ℝ)
    (a : X ≃ X') (b : Y ≃ Y') (c : Z ≃ Z') {r : ℝ × ℝ}
    (hr : r ∈ cascadeOuterBound P d D) :
    r ∈ cascadeOuterBound (P.map (a.prodCongr b)) (relabelDistortion d a c) D := by
  rcases hr with ⟨h₁, h₂, k, Q, hk, hP, hm₁, hm₂, hd, hi₁, hi₂⟩
  let E := a.prodCongr (b.prodCongr ((Equiv.refl (Fin k)).prodCongr c))
  refine ⟨h₁, h₂, k, Q.map E, hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hP, map_comp_eq, map_comp_eq]
    rfl
  · rw [map_comp_eq]
    exact (condInfo_relabel Q (fun q => q.2.2.1) (fun q => q.2.1) Prod.fst
      (Equiv.refl _) b a).trans hm₁
  · rw [map_comp_eq]
    exact (condInfo_relabel Q Prod.fst (fun q => q.2.2.2) (fun q => (q.2.2.1,q.2.1))
      a c ((Equiv.refl _).prodCongr b)).trans hm₂
  · rw [← Bridge.sum_pmf_mul_comp]
    simpa [Function.comp_def, E, relabelDistortion] using hd
  · rw [map_comp_eq]
    exact (condInfo_relabel Q Prod.fst (fun q => q.2.2.1) (fun q => q.2.1)
      a (Equiv.refl _) b).trans_le hi₁
  · rw [map_comp_eq]
    exact (info_relabel Q (fun q => (q.1,q.2.1)) (fun q => q.2.2.2)
      (a.prodCongr b) c).trans_le hi₂

open Classical in
theorem achievable_pullback (P : ProbDist (X × Y)) (d : Distortion X Z)
    (a : X ≃ X') (b : Y ≃ Y') (c : Z ≃ Z') {r₁ r₂ D : ℝ}
    (hr : IsCascadeAchievable (P.map (a.prodCongr b)) (relabelDistortion d a c) r₁ r₂ D) :
    IsCascadeAchievable P d r₁ r₂ D := by
  refine ⟨hr.1, hr.2.1, fun ε hε => ?_⟩
  obtain ⟨N, hn, hcodes⟩ := hr.2.2 ε hε
  refine ⟨N, hn, fun n hn' => ?_⟩
  obtain ⟨f, g, dec, hd⟩ := hcodes n hn'
  refine ⟨fun x => f (a ∘ x), fun u y => g u (b ∘ y), fun j => c.symm ∘ dec j, ?_⟩
  let E := Equiv.arrowCongr (Equiv.refl (Fin n)) (a.prodCongr b)
  have hw := Fintype.sum_equiv E
    (fun xy : Fin n → X × Y => (∏ i, P.pmf (xy i)) *
      ((1 / (n : ℝ)) * ∑ i, d.dist (xy i).1
        (c.symm (dec (g (f (fun j => a (xy j).1)) (fun j => b (xy j).2)) i))))
    (fun xy : Fin n → X' × Y' => (∏ i, (P.map (a.prodCongr b)).pmf (xy i)) *
      ((1 / (n : ℝ)) * ∑ i, (relabelDistortion d a c).dist (xy i).1
        (dec (g (f (fun j => (xy j).1)) (fun j => (xy j).2)) i))) (by
      intro xy
      have hp (w : X × Y) : (P.map (Prod.map a b)).pmf (Prod.map a b w) = P.pmf w := by
        change (P.map (a.prodCongr b)).pmf ((a.prodCongr b) w) = _
        rw [cascade_pmf_map_equiv, Equiv.symm_apply_apply]
      simp [E, relabelDistortion, hp])
  exact hw.trans_le hd

theorem achievable_of_statement [Nonempty X] [Nonempty Y] [Nonempty Z]
    (h : Statement) (P : ProbDist (X × Y)) (d : Distortion X Z) {r₁ r₂ D : ℝ}
    (hr : (r₁,r₂) ∈ cascadeOuterBound P d D) : IsCascadeAchievable P d r₁ r₂ D := by
  classical
  let a := Fintype.equivFin X
  let b := Fintype.equivFin Y
  let c := Fintype.equivFin Z
  exact achievable_pullback P d a b c
    (h _ _ _ Fintype.card_pos Fintype.card_pos Fintype.card_pos _ _ _ _ _
      (outer_relabel P d D a b c hr))

end InfoTheory.Solutions.CascadeRateDistortionSideInfoSupport
