import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.GraphProducts
import InfoTheory.Known.MarkovSource

open InfoTheory
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {V : Type*} [Fintype V]

private abbrev IndependentSets (G : SimpleGraph V) := {s : Finset V // IsIndepSet G s}

/-- The coordinates of a point in the vertex-packing polytope, as the
containment probabilities for a random independent set. -/
noncomputable def packingWeight [DecidableEq V] {G : SimpleGraph V} (Q : ProbDist (IndependentSets G)) (v : V) : ℝ :=
  ∑ s with v ∈ s.val, Q.pmf s

/-- The graph-entropy objective on the vertex-packing polytope, in bits. -/
noncomputable def packingCost [DecidableEq V] {G : SimpleGraph V} (P : ProbDist V)
    (Q : ProbDist (IndependentSets G)) : ℝ :=
  ∑ v, P.pmf v * (-log2 (packingWeight Q v))

/-- Csiszár–Körner–Lovász–Marton–Simonyi, Combinatorica 10(1), 1990,
Lemma 8 and eq. (4), pp. 33–34. Graph entropy is the minimum of
`−∑ᵢ pᵢ log₂ aᵢ` over the convex hull of independent-set indicators.
A law on the finite family of independent sets gives exactly that convex
hull. Finite objective values require positive coordinates only where the
source law is positive. The paper permits every source distribution. -/
def CKLMSPacking (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (G : SimpleGraph V) (P : ProbDist V),
    IsLeast {r : ℝ | ∃ Q : ProbDist (IndependentSets G),
      (∀ v, 0 < P.pmf v → 0 < packingWeight Q v) ∧ r = packingCost P Q}
      (kornerGraphEntropy G P)

private theorem pmf_le_map_at {W : Type*} [Fintype W] (P : ProbDist V)
    (f : V → W) (v : V) : P.pmf v ≤ (P.map f).pmf (f v) := by
  simp only [ProbDist.map]
  have h := Finset.single_le_sum
    (s := Finset.univ)
    (f := fun y : V => if f y = f v then P.pmf y else 0)
    (fun y _ => by split_ifs <;> simp [P.nonneg y]) (Finset.mem_univ v)
  simpa using h

variable {B : Type*} [Fintype B] {X : B → Type*} [∀ b, Fintype (X b)]

/-- Product random independent sets give an upper bound on the graph
entropy when every source edge maps to an edge in at least one block.
The block source variables may be dependent. -/
theorem kornerGraphEntropy_le_sum_of_block_maps [DecidableEq V] [∀ b, DecidableEq (X b)]
    (packing : CKLMSPacking V) (blockPacking : ∀ b, CKLMSPacking (X b))
    (G : SimpleGraph V) (P : ProbDist V) (H : ∀ b, SimpleGraph (X b))
    (P' : ∀ b, ProbDist (X b)) (f : ∀ b, V → X b)
    (hP : ∀ b, P.map (f b) = P' b)
    (hedge : ∀ x y, G.Adj x y → ∃ b, (H b).Adj (f b x) (f b y)) :
    kornerGraphEntropy G P ≤ ∑ b, kornerGraphEntropy (H b) (P' b) := by
  classical
  choose Q hQpos hQcost using fun b => (blockPacking b (H b) (P' b)).1
  let L (b : B) := IndependentSets (H b)
  let assemble (I : ∀ b, L b) : IndependentSets G :=
    ⟨Finset.univ.filter (fun v => ∀ b, f b v ∈ (I b).val), by
      intro x hx y hy hadj
      obtain ⟨b, hb⟩ := hedge x y hadj
      exact (I b).prop (f b x) ((Finset.mem_filter.mp hx).2 b)
        (f b y) ((Finset.mem_filter.mp hy).2 b) hb⟩
  let prodLaw : ProbDist (∀ b, L b) :=
    { pmf := fun I => ∏ b, (Q b).pmf (I b)
      nonneg := fun I => Finset.prod_nonneg fun b _ => (Q b).nonneg _
      sum_one := by
        rw [← Fintype.prod_sum]
        simp only [ProbDist.sum_one, Finset.prod_const_one] }
  let globalLaw := prodLaw.map assemble
  have hweight (v : V) : packingWeight globalLaw v = ∏ b, packingWeight (Q b) (f b v) := by
    have h := InfoTheory.Known.MarkovSource.sum_map_mul assemble prodLaw
      (fun s => if v ∈ s.val then 1 else 0)
    have hs : packingWeight globalLaw v = ∑ I with v ∈ (assemble I).val, prodLaw.pmf I := by
      simpa only [globalLaw, packingWeight, Finset.sum_filter, mul_ite, mul_one, mul_zero] using h
    let choices (b : B) := Finset.univ.filter (fun s : L b => f b v ∈ s.val)
    have hT : (Finset.univ.filter fun I => v ∈ (assemble I).val) = Fintype.piFinset choices := by
      ext I
      simp [assemble, choices]
    rw [hs, hT]
    change (∑ I ∈ Fintype.piFinset choices, ∏ b, (Q b).pmf (I b)) = _
    rw [← Finset.prod_univ_sum]
    rfl
  have hlocal (v : V) (hv : 0 < P.pmf v) (b : B) : 0 < packingWeight (Q b) (f b v) := by
    apply hQpos b
    rw [← hP b]
    exact hv.trans_le (pmf_le_map_at P (f b) v)
  have hglobal (v : V) (hv : 0 < P.pmf v) : 0 < packingWeight globalLaw v := by
    rw [hweight]
    exact Finset.prod_pos fun b _ => hlocal v hv b
  have hcalc : packingCost P globalLaw = ∑ b, packingCost (P' b) (Q b) := calc
    _ = ∑ v : V, ∑ b, P.pmf v * (-log2 (packingWeight (Q b) (f b v))) := by
      unfold packingCost
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : P.pmf v = 0
      · simp [hv]
      have hp := lt_of_le_of_ne (P.nonneg v) (Ne.symm hv)
      have hlog : log2 (∏ b, packingWeight (Q b) (f b v)) =
          ∑ b, log2 (packingWeight (Q b) (f b v)) := by
        unfold log2
        rw [Real.log_prod (fun b _ => (hlocal v hp b).ne'), Finset.sum_div]
      rw [hweight, hlog, ← Finset.sum_neg_distrib, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold packingCost
      rw [← hP b]
      exact (InfoTheory.Known.MarkovSource.sum_map_mul (f b) P
        (fun x => -log2 (packingWeight (Q b) x))).symm
  have hresult := (packing G P).2 (show packingCost P globalLaw ∈ _ from ⟨globalLaw, hglobal, rfl⟩)
  rw [hcalc] at hresult
  simpa only [← hQcost] using hresult

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
