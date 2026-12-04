import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianTransport
import Mathlib.MeasureTheory.Measure.Support

/-!
# Monotone quadratic transport in the paper's one-dimensional model
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

private abbrev Line := Fin 1 → ℝ
private abbrev LinePair := Line × Line

/-- The support ordering used in the scalar monotone coupling theorem. -/
def HasMonotoneLineSupport (π : Measure LinePair) : Prop :=
  ∀ p ∈ π.support, ∀ q ∈ π.support, p.1 0 < q.1 0 → p.2 0 ≤ q.2 0

/-- F. Santambrogio, *Optimal Transport for Applied Mathematicians*,
Birkhäuser, 2015, Lemma 2.8 and Theorem 2.9, condition (2.2).
<https://math.univ-lyon1.fr/~santambrogio/OTAM-cvgmt.pdf>

The support criterion for the optimal coupling at squared cost,
conditional on the same finite optimal value as Theorem 2.9.
The finite coordinate type simply writes the real line as a product
with one coordinate. -/
def SantambrogioQuadraticMonotoneSupport : Prop :=
  ∀ (ξ ν : Measure Line) (π : Measure LinePair), IsProbabilityMeasure π →
    π.map Prod.fst = ξ → π.map Prod.snd = ν → squaredWassersteinCost ξ ν ≠ ⊤ →
    (IsQuadraticOptimalPlan ξ ν π ↔ HasMonotoneLineSupport π)

private theorem line_eq_of_at_zero {x y : Line} (h : x 0 = y 0) : x = y := by
  funext i
  simpa only [Subsingleton.elim i (0 : Fin 1)] using h

/-- A measurable optimal map in one dimension is nondecreasing on a
set of full initial measure. -/
theorem quadraticMap_monotoneOn_ae
    (hOT : SantambrogioQuadraticMonotoneSupport)
    (ξ ν : Measure Line) {T : Line → Line} (hT : Measurable T)
    (hfin : squaredWassersteinCost ξ ν ≠ ⊤)
    (hopt : IsQuadraticOptimalPlan ξ ν (ξ.map (fun y => (y,T y)))) :
    ∃ A : Set Line, (∀ᵐ y ∂ξ, y ∈ A) ∧ MonotoneOn T A := by
  let q := ξ.map (fun y => (y,T y))
  have hqM : Measurable (fun y => (y,T y)) := measurable_id.prodMk hT
  have hmono := (hOT ξ ν q hopt.1 hopt.2.1 hopt.2.2.1 hfin).mp hopt
  let A : Set Line := {y | (y,T y) ∈ q.support}
  have hA : ∀ᵐ y ∂ξ, y ∈ A := by
    apply (ae_map_iff hqM.aemeasurable
      q.isClosed_support.measurableSet).mp
    exact q.support_mem_ae
  refine ⟨A,hA,?_⟩
  intro x hx y hy hxy i
  rw [Subsingleton.elim i (0 : Fin 1)]
  rcases (hxy 0).lt_or_eq with h | h
  · exact hmono (x,T x) hx (y,T y) hy h
  · rw [line_eq_of_at_zero h]

set_option maxHeartbeats 650000 in
/-- Two functions on the same ordered full-measure input, each
nondecreasing, give a plan with monotone support. -/
theorem comonotone_map_hasMonotoneLineSupport (μ : Measure Line)
    (f g : Line → Line) (hf : Measurable f) (hg : Measurable g)
    (A : Set Line) (hA : ∀ᵐ x ∂μ, x ∈ A) (hfA : MonotoneOn f A) (hgA : MonotoneOn g A) :
    HasMonotoneLineSupport (μ.map (fun x => (f x,g x))) := by
  let F (x : Line) := (f x,g x)
  let B := F '' A
  let q := μ.map F
  have hFM : Measurable F := hf.prodMk hg
  have hclosed : IsClosed (closure B) := isClosed_closure
  have hmem : closure B ∈ ae q := by
    change ∀ᵐ y ∂(μ.map F), y ∈ closure B
    apply (ae_map_iff hFM.aemeasurable hclosed.measurableSet).mpr
    exact hA.mono fun x hx => subset_closure ⟨x,hx,rfl⟩
  have hsub := q.support_subset_of_isClosed hclosed hmem
  let E : Set (LinePair × LinePair) := {z | z.2.1 0 ≤ z.1.1 0 ∨ z.1.2 0 ≤ z.2.2 0}
  have hE : IsClosed E := by
    have h₁ : IsClosed {z : LinePair × LinePair | z.2.1 0 ≤ z.1.1 0} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have h₂ : IsClosed {z : LinePair × LinePair | z.1.2 0 ≤ z.2.2 0} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact h₁.union h₂
  have hB : B ×ˢ B ⊆ E := by
    intro z hz
    rcases hz with ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩
    rcases le_total (x 0) (y 0) with hxy | hyx
    · right
      rw [← hx', ← hy']
      exact hgA hx hy (fun i => by simpa only [Subsingleton.elim i (0 : Fin 1)] using hxy) 0
    · left
      rw [← hx', ← hy']
      exact hfA hy hx (fun i => by simpa only [Subsingleton.elim i (0 : Fin 1)] using hyx) 0
  have hbound : closure B ×ˢ closure B ⊆ E := by
    rw [← closure_prod_eq]
    exact closure_minimal hB hE
  intro p hp q' hq hpq
  have hPair : (p,q') ∈ closure B ×ˢ closure B := ⟨hsub hp,hsub hq⟩
  have hRel : q'.1 0 ≤ p.1 0 ∨ p.2 0 ≤ q'.2 0 := hbound hPair
  exact hRel.resolve_left (not_le.mpr hpq)

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
