import InfoTheory.PaperProofs.CubicFeiSharpSupport.Components
import InfoTheory.PaperProofs.CubicFeiSharpSupport.Entropy

open InfoTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma derivative_apply_ordered (F : Cube ι → Bit) (i : ι) (x : Cube ι) :
    derivative F i x = F x + F (flip x i) := by
  unfold derivative
  exact add_comm _ _

lemma derivative_zero_iff_invariant (F : Cube ι → Bit) (i : ι) :
    derivative F i = 0 ↔ ∀ x, F (flip x i) = F x := by
  constructor
  · intro h x
    have he := congrFun h x
    rw [derivative_apply_ordered,Pi.zero_apply] at he
    exact add_left_cancel (he.trans (bit_add_self (F x)).symm)
  · intro h
    funext x
    rw [derivative_apply_ordered,h,bit_add_self,Pi.zero_apply]

lemma merge_flip_left (p : ι → Prop) [DecidablePred p]
    (x : Cube (Left p)) (y : Cube (Right p)) (i : Left p) :
    merge p (flip x i) y = flip (merge p x y) i := by
  funext j
  by_cases hj : p j
  · rw [merge_at_left _ _ _ hj]
    by_cases h : j = i.val
    · subst j
      rw [flip_apply_self,flip_apply_self,merge_at_left]
    · have he : (⟨j,hj⟩ : Left p) ≠ i := fun he => h (congrArg Subtype.val he)
      rw [flip_apply_of_ne _ he,flip_apply_of_ne _ h,merge_at_left]
  · have h : j ≠ i.val := fun h => hj (h.symm ▸ i.property)
    rw [merge_at_right _ _ _ hj,flip_apply_of_ne _ h,merge_at_right]

lemma derivative_restrict (p : ι → Prop) [DecidablePred p]
    (F : Cube ι → Bit) (y : Cube (Right p)) (i : Left p) (x : Cube (Left p)) :
    derivative (restrict p F y) i x = derivative F i (merge p x y) := by
  rw [derivative_apply_ordered,derivative_apply_ordered]
  change F (merge p x y) + F (merge p (flip x i) y) = _
  rw [merge_flip_left]

/-- Vanishing mixed derivatives across a partition give an exact sum of phases
on the two coordinate sets. -/
lemma factor_of_mixed_zero (p : ι → Prop) [DecidablePred p] (F : Cube ι → Bit)
    (h : ∀ i : Left p, ∀ j : Right p, mixed F i j = 0) :
    ∀ x y, F (merge p x y) =
      F (merge p x 0) + (F (merge p 0 y) + F (merge p 0 0)) := by
  intro x y
  let G : Cube (Left p) → Bit := fun x' => F (merge p x' y) + F (merge p x' 0)
  have hG (i : Left p) : derivative G i = 0 := by
    unfold G
    rw [derivative_add]
    funext z
    change derivative (restrict p F y) i z + derivative (restrict p F 0) i z = 0
    rw [derivative_restrict,derivative_restrict]
    have he : derivative F i (merge p z y) = derivative F i (merge p z 0) := by
      apply eq_of_eqOn_of_flip_invariant (derivative F i) p
      · exact fun j hj => (derivative_zero_iff_invariant _ _).mp (h i ⟨j,hj⟩)
      · intro j hj
        rw [merge_at_left _ _ _ hj,merge_at_left _ _ _ hj]
    rw [he,bit_add_self]
  have he : G x = G 0 :=
    eq_of_eqOn_of_flip_invariant G (fun _ => False)
      (fun i _ => (derivative_zero_iff_invariant _ _).mp (hG i)) x 0
      (fun _ h => h.elim)
  change F (merge p x y) + F (merge p x 0) =
    F (merge p 0 y) + F (merge p 0 0) at he
  rw [← he, ← add_assoc, add_comm (F (merge p x 0)) (F (merge p x y)),add_assoc,
    bit_add_self,add_zero]

section Map

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

lemma map_reindex (e : X ≃ Y) (P : ProbDist X) (f : Y → Z) :
    (reindex e P).map f = P.map (f ∘ e) := by
  classical
  apply probDist_eq_of_pmf
  intro z
  unfold ProbDist.map
  exact e.sum_comp (fun y => if f y = z then P.pmf (e.symm y) else 0) |>.symm.trans (by simp)

lemma map_fst (P : ProbDist (X × Y)) : P.map Prod.fst = P.fst := by
  classical
  apply probDist_eq_of_pmf
  intro x
  change (∑ a : X × Y, if a.1 = x then P.pmf a else 0) = ∑ b : Y, P.pmf (x,b)
  rw [Fintype.sum_prod_type]
  have h (a : X) : (∑ b : Y, if a=x then P.pmf (a,b) else 0) =
      if a=x then ∑ b : Y, P.pmf (a,b) else 0 := by
    by_cases ha : a=x <;> simp [ha]
  simp_rw [h]
  rw [Finset.sum_ite_eq' Finset.univ x]
  simp

lemma map_averageDist [Nonempty Y] (P : Y → ProbDist X) (f : X → Z) :
    (averageDist P).map f = averageDist (fun y => (P y).map f) := by
  classical
  apply probDist_eq_of_pmf
  intro z
  simp only [ProbDist.map,averageDist_pmf]
  rw [avg_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : f x = z <;> simp [h,avg_const]

end Map

lemma spectrum_coordinate_mass (F : Cube ι → Bit) (i : ι) :
    ((spectrum F).map fun x => x i).pmf 1 = influence F i := by
  classical
  unfold ProbDist.map influence spectrum
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x i = 1 <;> simp [hx]

lemma binaryEntropy_bit_dist (P : ProbDist Bit) :
    shannonEntropy P = binaryEntropy (P.pmf 1) := by
  have hSet : (Finset.univ : Finset Bit) = {0,1} := by decide
  have h : P.pmf 0 + P.pmf 1 = 1 := by
    simpa [hSet, show (0:Bit) ≠ 1 by decide] using P.sum_one
  have he : P.pmf 0 = 1 - P.pmf 1 := by linarith only [h]
  unfold shannonEntropy binaryEntropy
  rw [hSet,Finset.sum_insert (by decide),Finset.sum_singleton,he,add_comm]

lemma entropy_subadd_pair {X Y : Type*} [Fintype X] [Fintype Y]
    (P : ProbDist (X × Y)) : shannonEntropy P ≤ shannonEntropy P.fst + shannonEntropy P.snd := by
  have h := InfoTheory.Bridge.mutualInfo_nonneg P
  unfold mutualInfo at h
  linarith only [h]

private def blockEquiv {κ : Type*} (f : ι → κ) :
    Cube ι ≃ (∀ k : κ, Cube {i : ι // f i = k}) :=
  ((Equiv.sigmaFiberEquiv f).symm.arrowCongr (Equiv.refl Bit)).trans
    (Equiv.piCurry (fun (k : κ) (_ : {i : ι // f i = k}) => Bit))

lemma entropy_subadd_blocks {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (P : ProbDist (Cube ι)) :
    shannonEntropy P ≤ ∑ k : κ, shannonEntropy (P.map fun x (i : {i : ι // f i=k}) => x i) := by
  classical
  have h := entropy_subadd_pi (reindex (blockEquiv f) P)
  rw [entropy_reindex] at h
  simp_rw [map_reindex] at h
  exact h

noncomputable instance componentDecidableEq (F : Cube ι → Bit) : DecidableEq (Component F) :=
  Classical.decEq _

lemma component_phase_marginal {F : Cube ι → Bit} (C : Component F)
    (y : Cube (Right fun i => influence F i = 1/4)) :
    let P := restrict (fun i => influence F i = 1/4) F y
    (spectrum P).map (fun x (i : Members F C) => x i) =
      spectrum (fun x : Cube (Members F C) => P (merge (fun i => label F i = C) x 0)) := by
  classical
  intro P
  let p : Low F → Prop := fun i => label F i = C
  have h (i : Left p) (j : Right p) : mixed P i j = 0 := by
    have hz : mixed F i.val.val j.val.val = 0 := by
      by_contra hne
      exact j.property ((label_eq_of_mixed_ne_zero (i := i.val) (j := j.val) hne).symm.trans i.property)
    funext x
    change derivative (derivative P i) j x = 0
    rw [derivative_apply_ordered]
    dsimp only [P]
    rw [derivative_restrict,derivative_restrict,merge_flip_left]
    simpa only [derivative_apply_ordered,Pi.zero_apply] using
      congrFun hz (merge (fun i => influence F i = 1/4) x y)
  have hEq : P = fun x => P (merge p (splitCube p x).1 0) +
      (P (merge p 0 (splitCube p x).2) + P (merge p 0 0)) := by
    funext x
    have he := factor_of_mixed_zero p P h (splitCube p x).1 (splitCube p x).2
    exact (congrArg P ((splitCube p).symm_apply_apply x).symm).trans he
  let G : Cube (Left p) → Bit := fun x => P (merge p x 0)
  let H : Cube (Right p) → Bit := fun y => P (merge p 0 y) + P (merge p 0 0)
  have he : P = fun x => G (splitCube p x).1 + H (splitCube p x).2 := hEq
  calc
    (spectrum P).map (fun x (i : Members F C) => x i) =
        (reindex (splitCube p) (spectrum P)).fst := by
      rw [← map_fst,map_reindex]
      rfl
    _ = ((spectrum G).prod (spectrum H)).fst := by
      conv_lhs => rw [he]
      rw [spectrum_separated]
    _ = spectrum G := by
      apply probDist_eq_of_pmf
      intro x
      change (∑ y, (spectrum G).pmf x * (spectrum H).pmf y) = _
      rw [← Finset.mul_sum,ProbDist.sum_one,mul_one]

end InfoTheory.PaperProofs.CubicFeiSharp
