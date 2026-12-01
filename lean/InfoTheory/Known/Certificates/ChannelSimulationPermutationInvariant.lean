import InfoTheory.Problems.ChannelSimulationPermutationInvariant
import InfoTheory.Known
import InfoTheory.Bridge

/-!
# Certificate for `InfoTheory.Problems.ChannelSimulationPermutationInvariant`

The frozen statement (Polyanskiy & Wu 2024, Ch. 25, Section 25.2*, p. 502) asks whether
every rate `R > I(A; B)` suffices to simulate `P_{AB}^{⊗ n}` without common randomness up
to vanishing error uniformly over all permutation-invariant test events `F`.

## Certified
* `permInvDiff_nonneg`, `permInvDiff_le_one`: the event probability difference between
  `simJoint` and `prodJoint` always lies in `[0, 1]`.
* `product_dist_exact_simulation`, `statement_for_product_dist`: whenever `P` is a product
  distribution (`P(a, b) = P_A(a) P_B(b)`, so `I(A; B) = 0`), a constant encoder and i.i.d.
  `P_B^{⊗ n}` decoder yield exact `0` error for every event `F` and every `n`, certifying
  the conjecture at `I(A; B) = 0`.
* `high_rate_exact_simulation`, `statement_for_high_rate`: for any `P` and any rate
  `R ≥ log₂ |A|`, lossless bijection encoding of `A^n` and conditional product decoding
  yield exact `0` error for every event `F` and every `n`, certifying non-vacuity and
  the trivial high-rate regime.

## Not certified
* Wyner (1975) and Cuff (2013) full total-variation achievability at `R > C_W(A; B)` and
  converse `R ≥ I(A; B)` (Cuff–Permuter–Cover 2010), which require asymptotic typicality
  and soft-covering arguments.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.ChannelSimulationPermutationInvariant

open InfoTheory InfoTheory.Problems.ChannelSimulationPermutationInvariant

/-- Any event probability under a `ProbDist` lies in `[0, 1]`. -/
private lemma probDist_event_mem_Icc {α : Type*} [Fintype α] (Q : ProbDist α) (F : Finset α) :
    0 ≤ ∑ x ∈ F, Q.pmf x ∧ ∑ x ∈ F, Q.pmf x ≤ 1 := by
  refine ⟨Finset.sum_nonneg (fun x _ => Q.nonneg x), ?_⟩
  calc ∑ x ∈ F, Q.pmf x ≤ ∑ x : α, Q.pmf x :=
        Finset.sum_le_univ_sum_of_nonneg (fun x => Q.nonneg x)
    _ = 1 := Q.sum_one

/-- Point mass distribution on a finite type. -/
private def pointMass {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) : ProbDist α where
  pmf := fun a => if a = a₀ then 1 else 0
  nonneg := fun a => by split_ifs <;> norm_num
  sum_one := by simp

/-- The event probability difference is nonnegative. -/
theorem permInvDiff_nonneg {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist (A × B)) (n M : ℕ)
    (enc : (Fin n → A) → ProbDist (Fin M))
    (dec : Fin M → ProbDist (Fin n → B))
    (F : Finset ((Fin n → A) × (Fin n → B))) :
    0 ≤ |∑ ab ∈ F, (simJoint P n M enc dec).pmf ab -
         ∑ ab ∈ F, (prodJoint P n).pmf ab| :=
  abs_nonneg _

/-- The event probability difference is at most `1`. -/
theorem permInvDiff_le_one {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist (A × B)) (n M : ℕ)
    (enc : (Fin n → A) → ProbDist (Fin M))
    (dec : Fin M → ProbDist (Fin n → B))
    (F : Finset ((Fin n → A) × (Fin n → B))) :
    |∑ ab ∈ F, (simJoint P n M enc dec).pmf ab -
     ∑ ab ∈ F, (prodJoint P n).pmf ab| ≤ 1 := by
  have h1 := probDist_event_mem_Icc (simJoint P n M enc dec) F
  have h2 := probDist_event_mem_Icc (prodJoint P n) F
  rw [abs_le]
  constructor <;> linarith

/-- **Exact simulation for product distributions (`I(A; B) = 0`)**: if `P = P_A ⊗ P_B`, then
    for every `n` and every `M ≥ 1`, outputting `P_B^{⊗ n}` independently of the message
    achieves exact `0` error on every test event `F`. -/
theorem product_dist_exact_simulation {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist (A × B)) (hprod : ∀ a b, P.pmf (a, b) = P.fst.pmf a * P.snd.pmf b)
    (n M : ℕ) (hM : 1 ≤ M) :
    ∃ (enc : (Fin n → A) → ProbDist (Fin M))
      (dec : Fin M → ProbDist (Fin n → B)),
      ∀ F : Finset ((Fin n → A) × (Fin n → B)),
        |∑ ab ∈ F, (simJoint P n M enc dec).pmf ab -
         ∑ ab ∈ F, (prodJoint P n).pmf ab| = 0 := by
  let m0 : Fin M := ⟨0, by omega⟩
  let enc : (Fin n → A) → ProbDist (Fin M) := fun _ => pointMass m0
  let decB : ProbDist (Fin n → B) :=
    { pmf := fun b => ∏ i : Fin n, P.snd.pmf (b i)
      nonneg := fun b => Finset.prod_nonneg (fun i _ => P.snd.nonneg _)
      sum_one := by
        rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one (fun _ _ => P.snd.sum_one) }
  let dec : Fin M → ProbDist (Fin n → B) := fun _ => decB
  refine ⟨enc, dec, fun F => ?_⟩
  have hpmf : ∀ ab : (Fin n → A) × (Fin n → B),
      (simJoint P n M enc dec).pmf ab = (prodJoint P n).pmf ab := by
    intro ⟨a, b⟩
    simp only [simJoint, prodJoint, enc, dec, decB, pointMass]
    have hsum : (∑ m : Fin M, (if m = m0 then (1 : ℝ) else 0) * ∏ i : Fin n, P.snd.pmf (b i)) =
        ∏ i : Fin n, P.snd.pmf (b i) := by
      simp
    rw [hsum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => (hprod (a i) (b i)).symm)
  simp_rw [hpmf, sub_self, abs_zero]

/-- Corollary matching `Statement` for any product distribution `P = P_A ⊗ P_B` and any `R : ℝ`. -/
theorem statement_for_product_dist (kA kB : ℕ) (_hkA : 1 ≤ kA) (_hkB : 1 ≤ kB)
    (P : ProbDist (Fin kA × Fin kB)) (hprod : ∀ a b, P.pmf (a, b) = P.fst.pmf a * P.snd.pmf b)
    (R : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      let M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
      ∃ (enc : (Fin n → Fin kA) → ProbDist (Fin M))
        (dec : Fin M → ProbDist (Fin n → Fin kB)),
        ∀ F : Finset ((Fin n → Fin kA) × (Fin n → Fin kB)),
          IsPermInvariant F →
          |∑ ab ∈ F, (simJoint P n M enc dec).pmf ab -
           ∑ ab ∈ F, (prodJoint P n).pmf ab| ≤ ε := by
  refine ⟨0, fun n _ => ?_⟩
  dsimp only
  obtain ⟨enc, dec, hzero⟩ :=
    product_dist_exact_simulation P hprod n _ (le_max_left 1 _)
  exact ⟨enc, dec, fun F _ => by rw [hzero F]; exact le_of_lt hε⟩

/-- Single-letter conditional distribution `P_{B | A = a}`, defaulting to a point mass on `0`
    when `P_A(a) = 0`. -/
private noncomputable def condDist {kA kB : ℕ} (hkB : 1 ≤ kB)
    (P : ProbDist (Fin kA × Fin kB)) (a : Fin kA) : ProbDist (Fin kB) := by
  classical
  exact
    { pmf := fun b =>
        if P.fst.pmf a = 0 then (if b = ⟨0, by omega⟩ then 1 else 0)
        else P.pmf (a, b) / P.fst.pmf a
      nonneg := fun b => by
        split_ifs
        · norm_num
        · norm_num
        · exact div_nonneg (P.nonneg (a, b)) (P.fst.nonneg a)
      sum_one := by
        by_cases h0 : P.fst.pmf a = 0
        · simp [h0]
        · simp only [h0, ite_false, ← Finset.sum_div]
          exact div_self h0 }

/-- Product conditional distribution `P_{B | A}^{⊗ n}(\cdot | a^n)`. -/
private noncomputable def condProd {kA kB : ℕ} (hkB : 1 ≤ kB)
    (P : ProbDist (Fin kA × Fin kB)) {n : ℕ} (a : Fin n → Fin kA) :
    ProbDist (Fin n → Fin kB) where
  pmf := fun b => ∏ i : Fin n, (condDist hkB P (a i)).pmf (b i)
  nonneg := fun b => Finset.prod_nonneg (fun i _ => (condDist hkB P (a i)).nonneg _)
  sum_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one (fun i _ => (condDist hkB P (a i)).sum_one)

/-- At rate `R ≥ log₂ kA`, the codebook size `max(1, ⌊2^{n R}⌋)` is at least `kA^n`. -/
private lemma card_le_codebook {kA : ℕ} (hkA : 1 ≤ kA) {R : ℝ}
    (hR : Real.logb 2 (kA : ℝ) ≤ R) (n : ℕ) :
    kA ^ n ≤ Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) := by
  have hkA_pos : (0 : ℝ) < (kA : ℝ) := by positivity
  have hpow : ((kA ^ n : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
    calc ((kA ^ n : ℕ) : ℝ)
        = (kA : ℝ) ^ (n : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
      _ = ((2 : ℝ) ^ Real.logb 2 (kA : ℝ)) ^ (n : ℝ) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hkA_pos]
      _ = (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (kA : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num), mul_comm]
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg n))
  exact le_trans (Nat.le_floor hpow) (le_max_right 1 _)

/-- **Exact simulation at high rates `R ≥ log₂ |A|`**: encoding `A^n` bijectively into `Fin M`
    and sampling `B^n ~ P_{B|A}^{⊗ n}(\cdot | A^n)` achieves exact `0` error for every test
    event `F` and every blocklength `n`. -/
theorem high_rate_exact_simulation (kA kB : ℕ) (hkA : 1 ≤ kA) (hkB : 1 ≤ kB)
    (P : ProbDist (Fin kA × Fin kB)) (R : ℝ) (hR : Real.logb 2 (kA : ℝ) ≤ R) (n : ℕ) :
    let M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
    ∃ (enc : (Fin n → Fin kA) → ProbDist (Fin M))
      (dec : Fin M → ProbDist (Fin n → Fin kB)),
      ∀ F : Finset ((Fin n → Fin kA) × (Fin n → Fin kB)),
        |∑ ab ∈ F, (simJoint P n M enc dec).pmf ab -
         ∑ ab ∈ F, (prodJoint P n).pmf ab| = 0 := by
  classical
  dsimp only
  set M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
  have hle : kA ^ n ≤ M := card_le_codebook hkA hR n
  have hcard : Fintype.card (Fin n → Fin kA) = kA ^ n := by simp
  let e : (Fin n → Fin kA) ≃ Fin (kA ^ n) := Fintype.equivFinOfCardEq hcard
  let enc : (Fin n → Fin kA) → ProbDist (Fin M) := fun a => pointMass (Fin.castLE hle (e a))
  let dec : Fin M → ProbDist (Fin n → Fin kB) := fun m =>
    if hm : m.1 < kA ^ n then condProd hkB P (e.symm ⟨m.1, hm⟩)
    else pointMass (fun _ => ⟨0, by omega⟩)
  refine ⟨enc, dec, fun F => ?_⟩
  have hpmf : ∀ ab : (Fin n → Fin kA) × (Fin n → Fin kB),
      (simJoint P n M enc dec).pmf ab = (prodJoint P n).pmf ab := by
    intro ⟨a, b⟩
    simp only [simJoint, prodJoint, enc, pointMass]
    have hsum :
        (∑ m : Fin M, (if m = Fin.castLE hle (e a) then (1 : ℝ) else 0) * (dec m).pmf b) =
        (dec (Fin.castLE hle (e a))).pmf b := by
      simp
    rw [hsum]
    have hdec : (dec (Fin.castLE hle (e a))).pmf b = (condProd hkB P a).pmf b := by
      have hm : (Fin.castLE hle (e a)).1 < kA ^ n := (e a).2
      simp only [dec, hm, dite_true]
      have he : e.symm ⟨(Fin.castLE hle (e a)).1, hm⟩ = a := by
        have hfin : (⟨(Fin.castLE hle (e a)).1, hm⟩ : Fin (kA ^ n)) = e a := by
          ext; rfl
        rw [hfin, Equiv.symm_apply_apply]
      rw [he]
    rw [hdec]
    simp only [condProd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [condDist]
    by_cases h0 : P.fst.pmf (a i) = 0
    · simp only [h0, ite_true, zero_mul]
      have hle_fst : P.pmf (a i, b i) ≤ P.fst.pmf (a i) :=
        Finset.single_le_sum (f := fun b' => P.pmf (a i, b'))
          (fun b' _ => P.nonneg _) (Finset.mem_univ (b i))
      exact (le_antisymm (h0 ▸ hle_fst) (P.nonneg _)).symm
    · simp only [h0, ite_false]
      exact mul_div_cancel₀ _ h0
  simp_rw [hpmf, sub_self, abs_zero]

/-- Corollary matching `Statement` whenever `R ≥ log₂ |A|`. -/
theorem statement_for_high_rate (kA kB : ℕ) (hkA : 1 ≤ kA) (hkB : 1 ≤ kB)
    (P : ProbDist (Fin kA × Fin kB)) (R : ℝ) (hR : Real.logb 2 (kA : ℝ) ≤ R)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      let M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
      ∃ (enc : (Fin n → Fin kA) → ProbDist (Fin M))
        (dec : Fin M → ProbDist (Fin n → Fin kB)),
        ∀ F : Finset ((Fin n → Fin kA) × (Fin n → Fin kB)),
          IsPermInvariant F →
          |∑ ab ∈ F, (simJoint P n M enc dec).pmf ab -
           ∑ ab ∈ F, (prodJoint P n).pmf ab| ≤ ε := by
  refine ⟨0, fun n _ => ?_⟩
  dsimp only
  obtain ⟨enc, dec, hzero⟩ := high_rate_exact_simulation kA kB hkA hkB P R hR n
  exact ⟨enc, dec, fun F _ => by rw [hzero F]; exact le_of_lt hε⟩

end InfoTheory.Known.Certificates.ChannelSimulationPermutationInvariant
