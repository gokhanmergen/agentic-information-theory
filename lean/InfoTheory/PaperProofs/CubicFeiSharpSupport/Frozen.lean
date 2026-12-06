import InfoTheory.PaperProofs.CubicFeiSharpSupport.Polynomial

open InfoTheory Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.CubicFeiSharp

open InfoTheory.Problems.LogSobolevHypercubeSharp

def boolBit : Bool ≃ Bit where
  toFun b := if b then 1 else 0
  invFun b := b != 0
  left_inv b := by cases b <;> simp
  right_inv b := by rcases bit_cases b with rfl | rfl <;> simp

def frequencies (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset ι ≃ Cube ι where
  toFun := subsetInput
  invFun t := Finset.univ.filter fun i => t i = 1
  left_inv s := by
    ext i
    simp [subsetInput]
  right_inv t := by
    funext i
    rcases bit_cases (t i) with h | h <;> simp [subsetInput,h]

lemma dot_subsetInput {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (x : Cube ι) : dot (subsetInput s) x = ∑ i ∈ s, x i := by
  unfold dot subsetInput
  simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter]
  congr 1
  ext i
  simp

lemma sign_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → Bit) :
    sign (∑ i ∈ s, x i) = ∏ i ∈ s, sign (x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi,sign_add,Finset.prod_insert hi,ih]

lemma card_cube (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Fintype.card (Cube ι) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, ZMod.card]

/-- Encode `(-1)^F` in the frozen convention where true gives the sign +1. -/
def boolPhase {n : ℕ} (F : Cube (Fin n) → Bit) (x : Fin n → Bool) : Bool :=
  decide (F (fun i => boolBit (x i)) = 0)

lemma fourierCoeff_boolPhase {n : ℕ} (F : Cube (Fin n) → Bit) (s : Finset (Fin n)) :
    fourierCoeff n (boolPhase F) s = walsh F (subsetInput s) := by
  unfold fourierCoeff walsh
  rw [avg, card_cube, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, one_div_mul_eq_div]
  let e : (Fin n → Bool) ≃ Cube (Fin n) := Equiv.arrowCongr (Equiv.refl _) boolBit
  rw [← e.sum_comp (fun x => sign (F x+dot (subsetInput s) x))]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [sign_add, dot_subsetInput, sign_sum]
  congr 1
  · simp [boolPhase, sign, e, Equiv.arrowCongr, Function.comp_def]
  · apply Finset.prod_congr rfl
    intro i _
    cases h : x i <;> simp [parityChar, e, boolBit, Equiv.arrowCongr,h]

lemma fourierEntropy_boolPhase {n : ℕ} (F : Cube (Fin n) → Bit) :
    fourierEntropy n (boolPhase F) = ∑ t, negPLogP (weight F t) := by
  unfold fourierEntropy
  simp_rw [fourierCoeff_boolPhase]
  exact (frequencies (Fin n)).sum_comp (fun t => negPLogP (weight F t))

lemma totalInfluence_boolPhase {n : ℕ} (F : Cube (Fin n) → Bit) :
    totalInfluence n (boolPhase F) = ∑ i, influence F i := by
  unfold totalInfluence influence
  simp_rw [fourierCoeff_boolPhase]
  rw [Finset.sum_comm, ← (frequencies (Fin n)).sum_comp]
  apply Finset.sum_congr rfl
  intro s _
  have hs : (∑ i, if i ∈ s then weight F (subsetInput s) else 0) =
      (s.card : ℝ) * weight F (subsetInput s) := by
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul]
  change (s.card : ℝ) * weight F (subsetInput s) =
    ∑ i, if subsetInput s i = 1 then weight F (subsetInput s) else 0
  rw [← hs]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [subsetInput, hi]

/-- The cubic algebraic phase class in the exact Bool convention of the frozen problem. -/
def IsCubic {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ F : Cube (Fin n) → Bit, DegreeLE 3 F ∧ f = boolPhase F

end InfoTheory.PaperProofs.CubicFeiSharp
