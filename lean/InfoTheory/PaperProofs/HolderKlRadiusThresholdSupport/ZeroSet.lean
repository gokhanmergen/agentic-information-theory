import InfoTheory.PaperProofs.HolderKlRadiusThresholdSupport.Integration
import Mathlib.Topology.Perfect
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Zero sets of positive measure contain fully degenerate points

If a `C^ℓ` function on `[0,1]` vanishes on a set of positive Lebesgue measure,
then by the Cantor–Bendixson decomposition of its (closed) zero set it vanishes
on a nonempty perfect set meeting `(0,1)`. At accumulation points of a zero set
the derivative vanishes, so all derivatives of order at most `ℓ` vanish at an
interior point.
-/

open Set Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.HolderKlRadiusThreshold

/-- A derivative vanishes at an accumulation point of the zero set. -/
theorem hasDerivAt_eq_zero_of_accPt {g : ℝ → ℝ} {g' x : ℝ} {S : Set ℝ}
    (hg : HasDerivAt g g' x) (hS : ∀ y ∈ S, g y = 0) (hx : g x = 0)
    (hacc : AccPt x (𝓟 S)) : g' = 0 := by
  have h1 := (hasDerivAt_iff_tendsto_slope.mp hg).mono_left
    (inf_le_left : 𝓝[≠] x ⊓ 𝓟 S ≤ 𝓝[≠] x)
  have h2 : Tendsto (slope g x) (𝓝[≠] x ⊓ 𝓟 S) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self S)] with y hy
    simp [slope, hS y hy, hx]
  have : (𝓝[≠] x ⊓ 𝓟 S).NeBot := hacc
  exact tendsto_nhds_unique h1 h2

/-- On a preperfect zero set inside `[0,1]`, all derivatives of order at most
`ℓ` vanish at interior points. -/
theorem iteratedDerivWithin_eq_zero_of_preperfect {φ : ℝ → ℝ} {ℓ : ℕ}
    (hφ : ContDiffOn ℝ ℓ φ (Icc 0 1)) {D : Set ℝ} (hD : Preperfect D)
    (hz : ∀ y ∈ D, φ y = 0) :
    ∀ j ≤ ℓ, ∀ x ∈ Ioo (0 : ℝ) 1 ∩ D, iteratedDerivWithin j φ (Icc 0 1) x = 0 := by
  have hS : Preperfect (Ioo (0 : ℝ) 1 ∩ D) := hD.open_inter isOpen_Ioo
  intro j
  induction j with
  | zero =>
    intro _ x hx
    rw [iteratedDerivWithin_zero]
    exact hz x hx.2
  | succ j ih =>
    intro hj x hx
    exact hasDerivAt_eq_zero_of_accPt
      (hasDerivAt_iteratedDerivWithin hφ (by omega) hx.1)
      (fun y hy => ih (by omega) y hy) (ih (by omega) x hx) (hS x hx)

/-- A `C^ℓ` function on `[0,1]` whose zero set in `[0,1]` has positive measure
has an interior point at which all derivatives of order at most `ℓ` vanish. -/
theorem exists_flat_of_volume_ne_zero {φ : ℝ → ℝ} {ℓ : ℕ}
    (hφ : ContDiffOn ℝ ℓ φ (Icc 0 1))
    (hpos : volume (Icc (0 : ℝ) 1 ∩ φ ⁻¹' {0}) ≠ 0) :
    ∃ x ∈ Ioo (0 : ℝ) 1, ∀ j ≤ ℓ, iteratedDerivWithin j φ (Icc 0 1) x = 0 := by
  have hclosed : IsClosed (Icc (0 : ℝ) 1 ∩ φ ⁻¹' {0}) :=
    hφ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨V, D, hV, hDp, hZ⟩ := exists_countable_union_perfect_of_isClosed hclosed
  have hDZ : D ⊆ Icc (0 : ℝ) 1 ∩ φ ⁻¹' {0} := hZ ▸ subset_union_right
  obtain ⟨x, hx⟩ : (Ioo (0 : ℝ) 1 ∩ D).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hsub : D ⊆ ({0, 1} : Set ℝ) := by
      intro y hy
      have hyI := (hDZ hy).1
      rcases hyI.1.eq_or_lt with h0 | h0
      · exact Or.inl h0.symm
      rcases hyI.2.eq_or_lt with h1 | h1
      · exact Or.inr h1
      exact absurd (show y ∈ Ioo (0 : ℝ) 1 ∩ D from ⟨⟨h0, h1⟩, hy⟩)
        (by rw [hne]; exact Set.notMem_empty y)
    apply hpos
    rw [hZ]
    refine measure_union_null (hV.measure_zero volume) (measure_mono_null hsub ?_)
    exact (Set.toFinite _).measure_zero _
  refine ⟨x, hx.1, fun j hj => iteratedDerivWithin_eq_zero_of_preperfect hφ hDp.acc
    (fun y hy => (hDZ hy).2) j hj x hx⟩

run_cmd do
  for result in #[``hasDerivAt_eq_zero_of_accPt, ``iteratedDerivWithin_eq_zero_of_preperfect,
      ``exists_flat_of_volume_ne_zero] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlRadiusThreshold
