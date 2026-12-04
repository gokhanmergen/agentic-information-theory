import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianGridTransferBounds

/-!
# The two-parameter auxiliary refinement

An eventual conclusion in vanishing spacing and diverging extent
means there are fixed upper and lower thresholds on those two parameters.
-/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- A grid refinement filter with independently shrinking spacing and
diverging extent, retaining the integer grid size. -/
def cascadeAuxiliaryGridFilter : Filter (ℝ × ℕ) :=
  Filter.comap (fun z : ℝ × ℕ => (z.1,(z.2 : ℝ)*z.1))
    ((𝓝[>] (0 : ℝ)) ×ˢ (atTop : Filter ℝ))

instance : cascadeAuxiliaryGridFilter.IsCountablyGenerated := by
  unfold cascadeAuxiliaryGridFilter
  infer_instance

private theorem auxiliary_grid_tendsto_pair :
    Tendsto (fun z : ℝ × ℕ => (z.1,(z.2 : ℝ)*z.1)) cascadeAuxiliaryGridFilter
      ((𝓝[>] (0 : ℝ)) ×ˢ (atTop : Filter ℝ)) := tendsto_comap

theorem cascade_auxiliary_grid_spacing_right :
    Tendsto Prod.fst cascadeAuxiliaryGridFilter (𝓝[>] (0 : ℝ)) := by
  change Tendsto (Prod.fst ∘ (fun z : ℝ × ℕ => (z.1,(z.2 : ℝ)*z.1)))
    cascadeAuxiliaryGridFilter (𝓝[>] (0 : ℝ))
  exact tendsto_fst.comp auxiliary_grid_tendsto_pair

theorem cascade_auxiliary_grid_radius :
    Tendsto (fun z : ℝ × ℕ => (z.2 : ℝ)*z.1) cascadeAuxiliaryGridFilter atTop :=
  tendsto_snd.comp auxiliary_grid_tendsto_pair

/-- An eventual statement for auxiliary-grid refinement holds uniformly
for all sufficiently small positive spacings and sufficiently large
clipping radii. -/
theorem cascade_auxiliary_grid_thresholds (p : ℝ × ℕ → Prop)
    (hp : ∀ᶠ z in cascadeAuxiliaryGridFilter, p z) :
    ∃ ε R : ℝ, 0 < ε ∧ ∀ (δ : ℝ) (K : ℕ),
     0 < δ → δ < ε → R ≤ (K : ℝ)*δ → p (δ,K) := by
  obtain ⟨s,hs,hsub⟩ := Filter.mem_comap.1 hp
  obtain ⟨u,hu,v,hv,hs⟩ := Filter.mem_prod_iff.1 hs
  obtain ⟨ε,hε,hu⟩ := Metric.mem_nhdsWithin_iff.1 hu
  obtain ⟨R,hR⟩ := Filter.mem_atTop_sets.1 hv
  refine ⟨ε,R,hε,?_⟩
  intro δ K hδ hδ' hK
  apply hsub
  apply hs
  refine ⟨hu ⟨?_,hδ⟩,hR _ hK⟩
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hδ] using hδ'

/-- Both thresholds can be met with a positive integer grid size. -/
theorem cascade_auxiliary_grid_has_points {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ δ : ℝ, ∃ K : ℕ, 0 < δ ∧ δ < ε ∧ 0 < K ∧ R ≤ (K : ℝ)*δ := by
  let δ := ε/2
  let K := ⌈R/δ⌉₊+1
  refine ⟨δ,K,by unfold δ; positivity,by dsimp [δ]; linarith,by unfold K; omega,?_⟩
  have hδ : 0 < δ := by unfold δ; positivity
  apply (div_le_iff₀ hδ).1
  refine (Nat.le_ceil _).trans ?_
  unfold K
  push_cast
  linarith

end InfoTheory.PaperProofs.CascadeRateDistortion
