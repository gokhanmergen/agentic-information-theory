import InfoTheory.PaperProofs.BscUndetectedZeroRateSqrtSupport.Noise

/-! The binary noise model expressed in the frozen channel and decoder definitions. -/

namespace InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt

open scoped BigOperators Classical
open InfoTheory InfoTheory.Problems.UndetectedErrorExponentDmc

def translate {n : ℕ} (x z : Word n) : Word n := fun i => xor (x i) (z i)

@[simp] theorem translate_translate {n : ℕ} (x z : Word n) :
    translate x (translate x z) = z := by
  funext i
  cases hx : x i <;> cases hz : z i <;> simp [translate, hx, hz]

def translateEquiv {n : ℕ} (x : Word n) : Word n ≃ Word n :=
  ⟨translate x, translate x, translate_translate x, translate_translate x⟩

def diffMask {n : ℕ} (x y : Word n) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i ≠ y i

@[simp] theorem card_diffMask {n : ℕ} (x y : Word n) :
    (diffMask x y).card = hammingDistVec x y := rfl

theorem diffMask_comm {n : ℕ} (x y : Word n) : diffMask x y = diffMask y x := by
  ext i
  simp [diffMask, ne_comm]

theorem mask_distance {n : ℕ} (x y v : Word n) :
    hammingDistVec (fun k => decide (k ∈ diffMask x y))
      (fun k => decide (k ∈ diffMask x v)) = hammingDistVec y v := by
  unfold hammingDistVec
  congr 1
  ext i
  cases hx : x i <;> cases hy : y i <;> cases hv : v i <;> simp [diffMask, hx, hy, hv]

noncomputable def logOdds (p : ℝ) : ℝ := Real.log ((1 - p) / p)

noncomputable def divergenceJ (p : ℝ) : ℝ := (1 - 2 * p) * logOdds p / Real.log 2

theorem logOdds_pos {p : ℝ} (hp : 0 < p) (hh : p < 1 / 2) : 0 < logOdds p := by
  apply Real.log_pos
  apply (lt_div_iff₀ hp).mpr
  linarith

theorem bsc_trans_pos {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) {n : ℕ}
    (x y : Word n) : 0 < ((bsc p hp.le hp₁.le).power n).trans x y := by
  change 0 < ∏ i : Fin n, (bsc p hp.le hp₁.le).trans (x i) (y i)
  apply Finset.prod_pos
  intro i _
  change 0 < if x i = y i then 1 - p else p
  split_ifs <;> linarith

theorem bsc_trans_translate {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) {n : ℕ}
    (x z : Word n) :
    ((bsc p hp hp₁).power n).trans x (translate x z) = noiseMass p z := by
  change (∏ i : Fin n, (bsc p hp hp₁).trans (x i) (translate x z i)) = _
  apply Finset.prod_congr rfl
  intro i _
  cases hx : x i <;> cases hz : z i <;> simp [bsc, translate, bitMass, hx, hz]

theorem bsc_log_likelihood {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) {n : ℕ}
    (x v z : Word n) :
    Real.log (((bsc p hp.le hp₁.le).power n).trans x (translate x z)) -
      Real.log (((bsc p hp.le hp₁.le).power n).trans v (translate x z)) =
      logOdds p * ((1 - 2 * p) * (hammingDistVec x v : ℝ) -
        2 * noiseScore p (diffMask x v) z) := by
  let P := (bsc p hp.le hp₁.le).trans
  have hP (a b : Bool) : P a b ≠ 0 := by
    change (if a = b then 1 - p else p) ≠ 0
    split_ifs <;> linarith
  change Real.log (∏ i, P (x i) (translate x z i)) -
    Real.log (∏ i, P (v i) (translate x z i)) = _
  rw [Real.log_prod (fun i _ => hP _ _), Real.log_prod (fun i _ => hP _ _),
    ← Finset.sum_sub_distrib]
  have hL : logOdds p = Real.log (1 - p) - Real.log p :=
    Real.log_div (by linarith) hp.ne'
  have hterm (i : Fin n) :
      Real.log (P (x i) (translate x z i)) - Real.log (P (v i) (translate x z i)) =
        if x i ≠ v i then logOdds p * ((1 - 2 * p) - 2 * (bit (z i) - p)) else 0 := by
    cases hx : x i <;> cases hv : v i <;> cases hz : z i <;>
      simp [translate, bit, hL, P, bsc, *] <;> ring
  simp_rw [hterm]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  change logOdds p * (∑ i ∈ diffMask x v, ((1 - 2 * p) - 2 * (bit (z i) - p))) = _
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    card_diffMask, mul_comm (hammingDistVec x v : ℝ)]
  rfl

theorem bsc_likelihood_lower {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) {n : ℕ}
    (x v z : Word n) {t : ℝ}
    (h : logOdds p * ((1 - 2 * p) * (hammingDistVec x v : ℝ) -
      2 * noiseScore p (diffMask x v) z) ≤ t) :
    Real.exp (-t) * noiseMass p z ≤
      ((bsc p hp.le hp₁.le).power n).trans v (translate x z) := by
  rw [← bsc_log_likelihood hp hp₁] at h
  rw [← bsc_trans_translate hp.le hp₁.le, ← Real.exp_log (bsc_trans_pos hp hp₁ x _),
    ← Real.exp_add, ← Real.exp_log (bsc_trans_pos hp hp₁ v _)]
  exact Real.exp_le_exp.mpr (by linarith)

noncomputable def outputProb {n : ℕ} (W : DMC Bool Bool) (x : Word n)
    (A : Word n → Prop) : ℝ :=
  ∑ y, if A y then (W.power n).trans x y else 0

theorem outputProb_bsc {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) {n : ℕ}
    (x : Word n) (A : Word n → Prop) :
    outputProb (bsc p hp hp₁) x A = noiseProb p (fun z => A (translate x z)) := by
  unfold outputProb noiseProb noiseMean
  rw [← (translateEquiv x).sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  change (if A (translate x z) then ((bsc p hp hp₁).power n).trans x (translate x z) else 0) = _
  rw [bsc_trans_translate]
  by_cases h : A (translate x z) <;> simp [h]

theorem outputProb_nonneg {n : ℕ} (W : DMC Bool Bool) (x : Word n) (A : Word n → Prop) :
    0 ≤ outputProb W x A := by
  exact Finset.sum_nonneg fun y _ => by by_cases h : A y <;> simp [outputProb, h, DMC.nonneg]

theorem outputProb_congr {n : ℕ} (W : DMC Bool Bool) (x : Word n)
    {A B : Word n → Prop} (h : ∀ y, A y ↔ B y) :
    outputProb W x A = outputProb W x B := by
  congr 1
  exact funext fun y => propext (h y)

theorem outputProb_mono {n : ℕ} (W : DMC Bool Bool) (x : Word n)
    {A B : Word n → Prop} (h : ∀ y, A y → B y) :
    outputProb W x A ≤ outputProb W x B := by
  exact Finset.sum_le_sum fun y _ => by
    by_cases hA : A y
    · simp [hA, h y hA]
    · by_cases hB : B y <;> simp [hA, hB, DMC.nonneg]

theorem outputProb_eq_sum {n : ℕ} (W : DMC Bool Bool) (x : Word n)
    (A : Word n → Prop) [DecidablePred A] :
    outputProb W x A = ∑ y, if A y then (W.power n).trans x y else 0 := by
  unfold outputProb
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : A y <;> simp [h]

theorem totalMsg_le {n M : ℕ} (W : DMC Bool Bool) (enc : Fin M → Word n)
    (dec : Word n → Option (Fin M)) (j : Fin M) :
    outputProb W (enc j) (fun y => dec y ≠ some j) ≤ totalMaxError W n M enc dec := by
  unfold totalMaxError
  simp only [Fin.pos j, ↓reduceDIte]
  rw [outputProb_eq_sum]
  exact Finset.le_sup' (fun i : Fin M =>
    ∑ y : Word n, if dec y ≠ some i then (W.power n).trans (enc i) y else 0) (Finset.mem_univ j)

theorem undetectedMsg_le {n M : ℕ} (W : DMC Bool Bool) (enc : Fin M → Word n)
    (dec : Word n → Option (Fin M)) (i : Fin M) :
    outputProb W (enc i) (fun y => ∃ j, dec y = some j ∧ j ≠ i) ≤
      undetectedMaxError W n M enc dec := by
  unfold undetectedMaxError
  simp only [Fin.pos i, ↓reduceDIte]
  rw [outputProb_eq_sum]
  exact Finset.le_sup' (fun k : Fin M =>
    ∑ y : Word n, if ∃ j, dec y = some j ∧ j ≠ k then (W.power n).trans (enc k) y else 0)
    (Finset.mem_univ i)

theorem totalMax_le {n M : ℕ} (W : DMC Bool Bool) (enc : Fin M → Word n)
    (dec : Word n → Option (Fin M)) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ j, outputProb W (enc j) (fun y => dec y ≠ some j) ≤ t) :
    totalMaxError W n M enc dec ≤ t := by
  unfold totalMaxError
  split_ifs
  · apply Finset.sup'_le
    intro j _
    rw [← outputProb_eq_sum]
    exact h j
  · exact ht

theorem undetectedMax_le {n M : ℕ} (W : DMC Bool Bool) (enc : Fin M → Word n)
    (dec : Word n → Option (Fin M)) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i, outputProb W (enc i) (fun y => ∃ j, dec y = some j ∧ j ≠ i) ≤ t) :
    undetectedMaxError W n M enc dec ≤ t := by
  unfold undetectedMaxError
  split_ifs
  · apply Finset.sup'_le
    intro i _
    rw [← outputProb_eq_sum]
    exact h i
  · exact ht

end InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt
