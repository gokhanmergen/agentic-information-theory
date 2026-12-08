import InfoTheory.Known.EntropyRegion
import InfoTheory.Bridge.FeketeAndCopyLemma
import InfoTheory.Problems.LinearInformationInequalityDecidability
import Mathlib.Data.ZMod.Basic

/-! Uniform finite-field laws for the Fano and non-Fano rank vectors. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.LinearInformationInequalityDecidability

private theorem uniform_map_add_entropy {G A : Type*} [Fintype G] [AddGroup G]
    [Fintype A] [AddGroup A] [DecidableEq A] (f : G →+ A) :
    shannonEntropy ((ProbDist.uniform : ProbDist G).map f) =
      -log2 (((Finset.univ.filter fun x => f x = 0).card : ℝ) / Fintype.card G) := by
  classical
  let P := (ProbDist.uniform : ProbDist G).map f
  let q : ℝ := ((Finset.univ.filter fun x => f x = 0).card : ℝ) / Fintype.card G
  have hq : 0 < q := by
    have hc : 0 < (Finset.univ.filter fun x => f x = 0).card :=
      Finset.card_pos.mpr ⟨0, by simp⟩
    exact div_pos (Nat.cast_pos.mpr hc) (Nat.cast_pos.mpr Fintype.card_pos)
  have hP (a : A) : P.pmf a = 0 ∨ P.pmf a = q := by
    have hf (b : A) : P.pmf b = ∑ x ∈ Finset.univ.filter (fun x => f x = b),
        (1 : ℝ) / Fintype.card G := by
      simp only [P, ProbDist.map, ProbDist.uniform]
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
    rw [hf]
    by_cases ha : ∃ y : G, f y = a
    · obtain ⟨y, hy⟩ := ha
      have hc : (Finset.univ.filter fun x => f x = a).card =
          (Finset.univ.filter fun x => f x = 0).card := by
        refine Finset.card_bij' (fun x _ => -y + x) (fun x _ => y + x)
          (fun x hx => ?_) (fun x hx => ?_) (fun x _ => by simp) (fun x _ => by simp)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          simp [hx, hy]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          simp [hx, hy]
      right
      simp [q, hc, div_eq_mul_inv]
    · left
      have hf : (Finset.univ.filter fun x : G => f x = a) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        exact fun x hx => ha ⟨x, (Finset.mem_filter.mp hx).2⟩
      simp [hf]
  have hterm (a : A) : negPLogP (P.pmf a) = P.pmf a * (-log2 q) := by
    rcases hP a with h | h
    · simp [h, negPLogP]
    · rw [h, negPLogP, if_neg (not_le.mpr hq), neg_mul, mul_neg]
  change (∑ a, negPLogP (P.pmf a)) = -log2 q
  simp_rw [hterm]
  rw [← Finset.sum_mul, P.sum_one, one_mul]

/-- The seven nonzero binary columns, in lexicographic order, over the given field. -/
def fanoColumn (p : ℕ) (i : Fin 7) (j : Fin 3) : ZMod p :=
  if (i.val + 1).testBit (2 - j.val) then 1 else 0

/-- Pad unselected coordinates by zero, so all restrictions have the same target. -/
def fanoProjection (p : ℕ) (S : Finset (Fin 7)) : (Fin 3 → ZMod p) →+ (Fin 7 → ZMod p) where
  toFun x i := if i ∈ S then ∑ j, fanoColumn p i j * x j else 0
  map_zero' := by ext i; simp
  map_add' x y := by
    ext i
    by_cases hi : i ∈ S <;> simp [hi, mul_add, Finset.sum_add_distrib]

/-- Ranks of the Fano (`relaxed = false`) and non-Fano (`relaxed = true`) matroids.
The relaxed line has mask 52, the three columns of determinant `±2`. -/
def fanoRankNat (relaxed : Bool) (S : Finset (Fin 7)) : ℕ :=
  if S ∈ ([7, 25, 42, 76, 82, 97] ++ if relaxed then [] else [52]).map (maskSubset 7)
  then 2 else min S.card 3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fano_kernel_two (S : Finset (Fin 7)) :
    (Finset.univ.filter fun x => fanoProjection 2 S x = 0).card =
      2 ^ (3 - fanoRankNat false S) := by
  revert S
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fano_kernel_three (S : Finset (Fin 7)) :
    (Finset.univ.filter fun x => fanoProjection 3 S x = 0).card =
      3 ^ (3 - fanoRankNat true S) := by
  revert S
  decide

private theorem fanoRankNat_le (relaxed : Bool) (S : Finset (Fin 7)) :
    fanoRankNat relaxed S ≤ 3 := by
  unfold fanoRankNat
  split_ifs <;> omega

private theorem entropy_of_radix_fiber (p r : ℕ) (hp : 0 < p) (hr : r ≤ 3) :
    -log2 (((p ^ (3 - r) : ℕ) : ℝ) / ((p ^ 3 : ℕ) : ℝ)) = log2 p * r := by
  simp only [Nat.cast_pow]
  rw [log2, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, log2]
  push_cast [Nat.cast_sub hr]
  ring

private theorem fano_uniform_law {p : ℕ} [NeZero p] (relaxed : Bool)
    (hkernel : ∀ S, (Finset.univ.filter fun x => fanoProjection p S x = 0).card =
      p ^ (3 - fanoRankNat relaxed S)) :
    IsEntropicVector 7 (fun S => log2 p * fanoRankNat relaxed S) := by
  classical
  let P : ProbDist (Fin 3 → ZMod p) := ProbDist.uniform
  let f : (Fin 3 → ZMod p) → (Fin 7 → Fin p) :=
    fun x i => (ZMod.finEquiv p).symm (fanoProjection p Finset.univ x i)
  refine ⟨p, P.map f, fun S => ?_⟩
  unfold subsetEntropyVec
  rw [map_comp_eq]
  have heq : shannonEntropy (P.map ((fun (u : Fin 7 → Fin p) (i : S) => u i) ∘ f)) =
      shannonEntropy (P.map (fanoProjection p S)) := by
    apply MapEntropy.entropy_map_eq_of_ker
    intro x y
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      change (ZMod.finEquiv p).symm
          (fanoProjection p Finset.univ x i) =
        (ZMod.finEquiv p).symm (fanoProjection p Finset.univ y i)
      apply congrArg (ZMod.finEquiv p).symm
      simpa [fanoProjection, i.property] using hi
    · intro h
      funext i
      by_cases hi : i ∈ S
      · simpa [fanoProjection, hi] using (ZMod.finEquiv p).symm.injective (congrFun h ⟨i, hi⟩)
      · simp [fanoProjection, hi]
  rw [heq]
  unfold P
  rw [uniform_map_add_entropy, hkernel, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  exact (entropy_of_radix_fiber p (fanoRankNat relaxed S)
    (Nat.pos_of_ne_zero (NeZero.ne p)) (fanoRankNat_le relaxed S)).symm

/-- The uniform law on `𝔽₂³` realizes the Fano rank vector in base-two entropy. -/
theorem fano_entropic : IsEntropicVector 7 (fun S => (fanoRankNat false S : ℝ)) := by
  have h : log2 2 = 1 := div_self (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))
  simpa [h] using fano_uniform_law false fano_kernel_two

/-- The uniform law on `𝔽₃³` realizes the non-Fano rank vector scaled by `log₂ 3`. -/
theorem nonFano_entropic : IsEntropicVector 7 (fun S => log2 3 * fanoRankNat true S) :=
  fano_uniform_law true fano_kernel_three

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.StrictLinearIipUndecidability.fano_entropic,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.nonFano_entropic] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on nonstandard axiom {dependency}"
