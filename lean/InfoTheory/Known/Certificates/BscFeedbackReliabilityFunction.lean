import InfoTheory.Problems.BscFeedbackReliabilityFunction
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.BscFeedbackReliabilityFunction`

The frozen statement asks whether the fixed-length feedback reliability function
`bscFeedbackReliability p R` of `BSC(p)` is algorithmically computable for rational
`p ∈ (0, 1/2)` and rational `R ∈ (0, 1 - h(p))`.

## Certified (about exactly these objects)
* `bscFeedbackProb_sum_one` — for every causal feedback encoder and message `m`, the induced
  output distribution `bscFeedbackProb p n M enc m` sums to `1` over all `y : Fin n → Bool`
  (proved by induction on `n`).
* `bscFeedbackMinError_ge_half_pow` — for `0 ≤ p ≤ 1/2` and `2 ≤ M`, every feedback code has
  average error probability at least `((M - 1) / M) * p ^ n ≥ (1 / 2) * p ^ n`.
* `bscFeedbackReliability_le_neg_logb` — for `0 < p ≤ 1/2` and `0 < R`,
  `bscFeedbackReliability p R ≤ -Real.logb 2 p`.
* `bscFeedbackReliability_nonneg` — `0 ≤ bscFeedbackReliability p R` for `0 < p ≤ 1/2` and `0 < R`.
* `reliabilityFunction_bsc_le_bscFeedbackReliability` — ignoring feedback proves
  `reliabilityFunction (bsc p h0 h1) R ≤ bscFeedbackReliability p R`.
* `instance_bounds` — `0 ≤ reliabilityFunction (bsc p _ _) R ≤ bscFeedbackReliability p R ≤ -Real.logb 2 p`
  for every rational instance quantified in `Statement`.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.BscFeedbackReliabilityFunction

open InfoTheory InfoTheory.Problems.BscFeedbackReliabilityFunction

/-- Every causal-feedback output probability is nonnegative when `0 ≤ p ≤ 1`. -/
theorem bscFeedbackProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n M : ℕ)
    (enc : (i : Fin n) → Fin M → (Fin i.1 → Bool) → Bool)
    (m : Fin M) (y : Fin n → Bool) :
    0 ≤ bscFeedbackProb p n M enc m y := by
  unfold bscFeedbackProb
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs <;> linarith

/-- Equivalence splitting `Fin (n + 1) → Bool` into a prefix `Fin n → Bool` and last bit `Bool`. -/
private def splitLastEquiv (n : ℕ) : ((Fin n → Bool) × Bool) ≃ (Fin (n + 1) → Bool) where
  toFun := fun yb i => if h : i.1 < n then yb.1 ⟨i.1, h⟩ else yb.2
  invFun := fun y => (fun i => y ⟨i.1, Nat.lt_succ_of_lt i.2⟩, y ⟨n, Nat.lt_succ_self n⟩)
  left_inv := fun ⟨y', b⟩ => by
    ext i
    · simp [i.2]
    · simp
  right_inv := fun y => by
    ext i
    dsimp only
    split_ifs with h
    · rfl
    · congr 1
      ext
      dsimp only
      have hi : i.1 < n + 1 := i.2
      omega

/-- **Normalization of the causal-feedback output distribution.** For any `p`, blocklength `n`,
    encoder `enc`, and message `m`, `∑ y, bscFeedbackProb p n M enc m y = 1`. -/
theorem bscFeedbackProb_sum_one (p : ℝ) : ∀ (n M : ℕ)
    (enc : (i : Fin n) → Fin M → (Fin i.1 → Bool) → Bool) (m : Fin M),
    ∑ y : Fin n → Bool, bscFeedbackProb p n M enc m y = 1
  | 0, M, enc, m => by
    simp [bscFeedbackProb]
  | n + 1, M, enc, m => by
    rw [← (splitLastEquiv n).sum_comp]
    rw [Fintype.sum_prod_type]
    let encPrefix : (i : Fin n) → Fin M → (Fin i.1 → Bool) → Bool :=
      fun i m' hist => enc i.castSucc m' hist
    have hsplit : ∀ (y' : Fin n → Bool) (b : Bool),
        bscFeedbackProb p (n + 1) M enc m (splitLastEquiv n (y', b)) =
          bscFeedbackProb p n M encPrefix m y' *
            (if b = enc (Fin.last n) m y' then (1 - p) else p) := by
      intro y' b
      unfold bscFeedbackProb
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        have h1 : splitLastEquiv n (y', b) i.castSucc = y' i := by
          simp [splitLastEquiv, i.2]
        have h2 : (fun j : Fin i.castSucc.1 =>
            splitLastEquiv n (y', b) ⟨j.1, lt_trans j.2 i.castSucc.2⟩) =
            (fun j : Fin i.1 => y' ⟨j.1, lt_trans j.2 i.2⟩) := by
          funext j
          have hj : j.1 < n := lt_trans j.2 i.2
          simp [splitLastEquiv, hj]
        rw [h1, h2]
      · have hlast : splitLastEquiv n (y', b) (Fin.last n) = b := by
          simp [splitLastEquiv]
        have hhist : (fun j : Fin (Fin.last n).1 =>
            splitLastEquiv n (y', b) ⟨j.1, lt_trans j.2 (Fin.last n).2⟩) = y' := by
          funext j
          have hj : j.1 < n := j.2
          simp [splitLastEquiv, hj]
        rw [hlast, hhist]
    simp_rw [hsplit, ← Finset.mul_sum]
    have hbool : ∀ c : Bool,
        ∑ b : Bool, (if b = c then (1 - p) else p) = 1 := fun c => by
      cases c <;> simp
    simp_rw [hbool, mul_one]
    exact bscFeedbackProb_sum_one p n M encPrefix m

/-- Every causal-feedback code has average error probability in `[0, 1]`. -/
theorem bscFeedbackAvgError_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n M : ℕ)
    (enc : (i : Fin n) → Fin M → (Fin i.1 → Bool) → Bool)
    (dec : (Fin n → Bool) → Fin M) :
    bscFeedbackAvgError p n M enc dec ≤ 1 := by
  unfold bscFeedbackAvgError
  split_ifs with hM
  · linarith
  · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    have hsum : ∑ m : Fin M, ∑ y : Fin n → Bool,
        (if dec y ≠ m then bscFeedbackProb p n M enc m y else 0) ≤ (M : ℝ) := by
      calc ∑ m : Fin M, ∑ y : Fin n → Bool,
            (if dec y ≠ m then bscFeedbackProb p n M enc m y else 0)
          ≤ ∑ m : Fin M, ∑ y : Fin n → Bool, bscFeedbackProb p n M enc m y := by
            refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun y _ => ?_
            split_ifs
            · exact le_rfl
            · exact bscFeedbackProb_nonneg hp0 hp1 n M enc m y
        _ = ∑ _m : Fin M, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun m _ => bscFeedbackProb_sum_one p n M enc m
        _ = (M : ℝ) := by simp
    calc ((1 : ℝ) / (M : ℝ)) * ∑ m : Fin M, ∑ y : Fin n → Bool,
          (if dec y ≠ m then bscFeedbackProb p n M enc m y else 0)
        ≤ ((1 : ℝ) / (M : ℝ)) * (M : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by field_simp [hMpos.ne']

/-- Average error probability is always nonnegative for `0 ≤ p ≤ 1`. -/
theorem bscFeedbackAvgError_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n M : ℕ)
    (enc : (i : Fin n) → Fin M → (Fin i.1 → Bool) → Bool)
    (dec : (Fin n → Bool) → Fin M) :
    0 ≤ bscFeedbackAvgError p n M enc dec := by
  unfold bscFeedbackAvgError
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ =>
      Finset.sum_nonneg fun y _ => ?_)
    split_ifs
    · exact bscFeedbackProb_nonneg hp0 hp1 n M enc m y
    · exact le_rfl

/-- For `0 ≤ p ≤ 1/2`, every output sequence has probability at least `p ^ n`. -/
theorem bscFeedbackProb_ge_pow {p : ℝ} (hp0 : 0 ≤ p) (hp12 : p ≤ 1 / 2) (n M : ℕ)
    (enc : (i : Fin n) → Fin M → (Fin i.1 → Bool) → Bool)
    (m : Fin M) (y : Fin n → Bool) :
    p ^ n ≤ bscFeedbackProb p n M enc m y := by
  unfold bscFeedbackProb
  calc p ^ n
      = ∏ _i : Fin n, p := by simp
    _ ≤ ∏ i : Fin n,
          (if y i = enc i m (fun j : Fin i.1 => y ⟨j.1, lt_trans j.2 i.2⟩)
           then (1 - p) else p) := by
        refine Finset.prod_le_prod₀ (fun _ _ => hp0) fun i _ => ?_
        split_ifs <;> linarith

/-- **Universal error lower bound for feedback codes.** For `0 ≤ p ≤ 1/2` and `2 ≤ M`,
    every feedback code has average error probability at least `((M - 1) / M) * p ^ n ≥ (1 / 2) * p ^ n`. -/
theorem bscFeedbackAvgError_ge_half_pow {p : ℝ} (hp0 : 0 ≤ p) (hp12 : p ≤ 1 / 2)
    (n M : ℕ) (hM2 : 2 ≤ M)
    (enc : (i : Fin n) → Fin M → (Fin i.1 → Bool) → Bool)
    (dec : (Fin n → Bool) → Fin M) :
    (1 / 2 : ℝ) * p ^ n ≤ bscFeedbackAvgError p n M enc dec := by
  have hp1 : p ≤ 1 := by linarith
  have hM0 : M ≠ 0 := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold bscFeedbackAvgError
  simp only [hM0, ↓reduceIte]
  let y₀ : Fin n → Bool := fun _ => false
  let m₀ : Fin M := dec y₀
  have hsum : ((M : ℝ) - 1) * p ^ n ≤
      ∑ m : Fin M, ∑ y : Fin n → Bool,
        if dec y ≠ m then bscFeedbackProb p n M enc m y else 0 := by
    calc ((M : ℝ) - 1) * p ^ n
        = ∑ _m ∈ Finset.univ.erase m₀, p ^ n := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m₀),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
          rw [hsub]
      _ ≤ ∑ m ∈ Finset.univ.erase m₀, ∑ y : Fin n → Bool,
            if dec y ≠ m then bscFeedbackProb p n M enc m y else 0 := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hne : dec y₀ ≠ m := (Finset.ne_of_mem_erase hm).symm
          calc p ^ n
              ≤ bscFeedbackProb p n M enc m y₀ := bscFeedbackProb_ge_pow hp0 hp12 n M enc m y₀
            _ = (if dec y₀ ≠ m then bscFeedbackProb p n M enc m y₀ else 0) := by simp [hne]
            _ ≤ ∑ y : Fin n → Bool,
                  if dec y ≠ m then bscFeedbackProb p n M enc m y else 0 :=
                Finset.single_le_sum
                  (f := fun y : Fin n → Bool =>
                    if dec y ≠ m then bscFeedbackProb p n M enc m y else 0)
                  (fun y _ => by
                    split_ifs
                    · exact bscFeedbackProb_nonneg hp0 hp1 n M enc m y
                    · exact le_rfl) (Finset.mem_univ y₀)
      _ ≤ ∑ m : Fin M, ∑ y : Fin n → Bool,
            if dec y ≠ m then bscFeedbackProb p n M enc m y else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset m₀ Finset.univ)
            fun m _ _ => Finset.sum_nonneg fun y _ => by
              split_ifs
              · exact bscFeedbackProb_nonneg hp0 hp1 n M enc m y
              · exact le_rfl
  have hMreal : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
  have hfrac : (1 / 2 : ℝ) ≤ ((M : ℝ) - 1) / (M : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hMpos]
    linarith
  have hpow_nonneg : 0 ≤ p ^ n := pow_nonneg hp0 n
  calc (1 / 2 : ℝ) * p ^ n
      ≤ (((M : ℝ) - 1) / (M : ℝ)) * p ^ n :=
        mul_le_mul_of_nonneg_right hfrac hpow_nonneg
    _ = ((1 : ℝ) / (M : ℝ)) * (((M : ℝ) - 1) * p ^ n) := by ring
    _ ≤ ((1 : ℝ) / (M : ℝ)) * ∑ m : Fin M, ∑ y : Fin n → Bool,
          (if dec y ≠ m then bscFeedbackProb p n M enc m y else 0) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Minimum average error probability of `(n, M)` feedback codes is at least `(1 / 2) * p ^ n`
    whenever `0 ≤ p ≤ 1/2` and `2 ≤ M`. -/
theorem bscFeedbackMinError_ge_half_pow {p : ℝ} (hp0 : 0 ≤ p) (hp12 : p ≤ 1 / 2)
    (n M : ℕ) (hM2 : 2 ≤ M) :
    (1 / 2 : ℝ) * p ^ n ≤ bscFeedbackMinError p n M := by
  unfold bscFeedbackMinError
  have hne : ({ e : ℝ | ∃ (enc : (i : Fin n) → Fin M → (Fin i.1 → Bool) → Bool)
      (dec : (Fin n → Bool) → Fin M), e = bscFeedbackAvgError p n M enc dec }).Nonempty :=
    ⟨bscFeedbackAvgError p n M (fun _ _ _ => false) (fun _ => ⟨0, by omega⟩),
      ⟨fun _ _ _ => false, fun _ => ⟨0, by omega⟩, rfl⟩⟩
  refine le_csInf hne ?_
  rintro e ⟨enc, dec, rfl⟩
  exact bscFeedbackAvgError_ge_half_pow hp0 hp12 n M hM2 enc dec

/-- Helper: every exponent `E` achievable with feedback satisfies `E ≤ -Real.logb 2 p`. -/
private lemma exponent_le_neg_logb {p R E : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hR : 0 < R)
    (hE : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      bscFeedbackMinError p n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (E - ε))) :
    E ≤ -Real.logb 2 p := by
  by_contra hgt
  push Not at hgt
  set δ := (E - (-Real.logb 2 p)) / 2 with hδ_def
  have hδpos : 0 < δ := by linarith
  rcases hE δ hδpos with ⟨N, hN⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  set n := max (max N 1) m
  have hnN : N ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnm : m ≤ n := le_max_right _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM2 : 2 ≤ Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) := by
    have hgt1 : (1 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) :=
      Real.one_lt_rpow one_lt_two (mul_pos hn_pos hR)
    by_contra hle
    have hle1 : Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) ≤ 1 := by omega
    have h1 : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤ 1 := by exact_mod_cast hle1
    linarith
  have hlow := bscFeedbackMinError_ge_half_pow hp0.le hp12 n _ hM2
  have hup := hN n hnN
  have hineq : (1 / 2 : ℝ) * p ^ n ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - δ)) := le_trans hlow hup
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hineq
  have hlhs : Real.logb 2 ((1 / 2 : ℝ) * p ^ n) = -1 + (n : ℝ) * Real.logb 2 p := by
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow]
    have hhalf : Real.logb 2 (1 / 2 : ℝ) = -1 := by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    rw [hhalf]
  have hrhs : Real.logb 2 ((2 : ℝ) ^ (-(n : ℝ) * (E - δ))) = -(n : ℝ) * (E - δ) := by
    rw [Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hlhs, hrhs] at hlog
  have h1lt : 1 < (n : ℝ) * δ := by
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnm
    have : 1 / δ < (n : ℝ) := lt_of_lt_of_le hm hm_le
    exact (div_lt_iff₀ hδpos).mp this
  have hEd : E - δ = -Real.logb 2 p + δ := by linarith
  rw [hEd] at hlog
  nlinarith

/-- Helper: `0` belongs to the achievable feedback-exponent set whenever `0 ≤ p ≤ 1`. -/
private lemma zero_mem_bscFeedbackExpSet {p R : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (0 : ℝ) ∈ { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      bscFeedbackMinError p n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  set M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))
  have hMpos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hmin_le : bscFeedbackMinError p n M ≤ 1 := by
    unfold bscFeedbackMinError
    have hbdd : BddBelow { e : ℝ | ∃ (enc : (i : Fin n) → Fin M → (Fin i.1 → Bool) → Bool)
        (dec : (Fin n → Bool) → Fin M), e = bscFeedbackAvgError p n M enc dec } := by
      refine ⟨0, ?_⟩
      rintro e ⟨enc, dec, rfl⟩
      exact bscFeedbackAvgError_nonneg hp0 hp1 n M enc dec
    have hmem : bscFeedbackAvgError p n M (fun _ _ _ => false) (fun _ => ⟨0, hMpos⟩) ∈
        { e : ℝ | ∃ (enc : (i : Fin n) → Fin M → (Fin i.1 → Bool) → Bool)
          (dec : (Fin n → Bool) → Fin M), e = bscFeedbackAvgError p n M enc dec } :=
      ⟨fun _ _ _ => false, fun _ => ⟨0, hMpos⟩, rfl⟩
    exact le_trans (csInf_le hbdd hmem)
      (bscFeedbackAvgError_le_one hp0 hp1 n M _ _)
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * (0 - ε)) := by
    have hexp : 0 ≤ -(n : ℝ) * (0 - ε) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact Real.one_le_rpow (by norm_num) hexp
  exact le_trans hmin_le hpow

/-- **Finiteness upper bound:** for `0 < p ≤ 1/2` and `0 < R`,
    `bscFeedbackReliability p R ≤ -Real.logb 2 p`. -/
theorem bscFeedbackReliability_le_neg_logb {p R : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (hR : 0 < R) :
    bscFeedbackReliability p R ≤ -Real.logb 2 p := by
  unfold bscFeedbackReliability
  have hp1 : p ≤ 1 := by linarith
  have hne : ({ E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      bscFeedbackMinError p n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }).Nonempty :=
    ⟨0, zero_mem_bscFeedbackExpSet hp0.le hp1⟩
  exact csSup_le hne fun E hE => exponent_le_neg_logb hp0 hp12 hR hE

/-- **Nonnegativity:** for `0 < p ≤ 1/2` and `0 < R`, `0 ≤ bscFeedbackReliability p R`. -/
theorem bscFeedbackReliability_nonneg {p R : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (hR : 0 < R) :
    0 ≤ bscFeedbackReliability p R := by
  unfold bscFeedbackReliability
  have hp1 : p ≤ 1 := by linarith
  have hbdd : BddAbove { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      bscFeedbackMinError p n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } :=
    ⟨-Real.logb 2 p, fun E hE => exponent_le_neg_logb hp0 hp12 hR hE⟩
  exact le_csSup hbdd (zero_mem_bscFeedbackExpSet hp0.le hp1)

/-- Ignoring feedback embeds every non-feedback `(n, M)` block code over `BSC(p)` into the
    causal-feedback code space with identical average error probability. -/
theorem bscFeedbackMinError_le_dmcMinError {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n M : ℕ) :
    bscFeedbackMinError p n M ≤ dmcMinError (bsc p hp0 hp1) n M := by
  unfold bscFeedbackMinError dmcMinError
  have hbdd : BddBelow { e : ℝ | ∃ (enc : (i : Fin n) → Fin M → (Fin i.1 → Bool) → Bool)
      (dec : (Fin n → Bool) → Fin M), e = bscFeedbackAvgError p n M enc dec } := by
    refine ⟨0, ?_⟩
    rintro e ⟨enc, dec, rfl⟩
    exact bscFeedbackAvgError_nonneg hp0 hp1 n M enc dec
  by_cases hM : M = 0
  · subst hM
    have h1 : { e : ℝ | ∃ (enc : (i : Fin n) → Fin 0 → (Fin i.1 → Bool) → Bool)
        (dec : (Fin n → Bool) → Fin 0), e = bscFeedbackAvgError p n 0 enc dec } = ∅ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro _ dec
      exact Fin.elim0 (dec (fun _ => false))
    have h2 : { e : ℝ | ∃ (enc : Fin 0 → Fin n → Bool) (dec : (Fin n → Bool) → Fin 0),
        e = dmcAvgError (bsc p hp0 hp1) n 0 enc dec } = ∅ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro _ dec
      exact Fin.elim0 (dec (fun _ => false))
    rw [h1, h2]
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    have hne : ({ e : ℝ | ∃ (enc : Fin M → Fin n → Bool) (dec : (Fin n → Bool) → Fin M),
        e = dmcAvgError (bsc p hp0 hp1) n M enc dec }).Nonempty :=
      ⟨dmcAvgError (bsc p hp0 hp1) n M (fun _ _ => false) (fun _ => ⟨0, hMpos⟩),
        ⟨fun _ _ => false, fun _ => ⟨0, hMpos⟩, rfl⟩⟩
    refine csInf_le_csInf hbdd hne ?_
    rintro e ⟨enc0, dec, rfl⟩
    refine ⟨fun i m _ => enc0 m i, dec, ?_⟩
    unfold dmcAvgError bscFeedbackAvgError bscFeedbackProb
    simp only [hM, ↓reduceIte, DMC.power, bsc]
    congr 1
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [eq_comm]
    · rfl

/-- **Feedback cannot hurt:** `reliabilityFunction (bsc p h0 h1) R ≤ bscFeedbackReliability p R`. -/
theorem reliabilityFunction_bsc_le_bscFeedbackReliability {p R : ℝ}
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hR : 0 < R) :
    reliabilityFunction (bsc p hp0.le (by linarith)) R ≤ bscFeedbackReliability p R := by
  have hp1 : p ≤ 1 := by linarith
  unfold reliabilityFunction bscFeedbackReliability
  have hne : ({ E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      dmcMinError (bsc p hp0.le hp1) n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }).Nonempty := by
    refine ⟨0, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
    set M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))
    have hMpos : 0 < M := Nat.ceil_pos.mpr (by positivity)
    have hbdd : BddBelow { e : ℝ | ∃ (enc : Fin M → Fin n → Bool) (dec : (Fin n → Bool) → Fin M),
        e = dmcAvgError (bsc p hp0.le hp1) n M enc dec } := by
      refine ⟨0, ?_⟩
      rintro e ⟨enc, dec, rfl⟩
      unfold dmcAvgError
      split_ifs
      · exact le_rfl
      · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ =>
          Finset.sum_nonneg fun y _ => ?_)
        split_ifs
        · exact ((bsc p hp0.le hp1).power n).nonneg _ _
        · exact le_rfl
    have hmem : dmcAvgError (bsc p hp0.le hp1) n M (fun _ _ => false) (fun _ => ⟨0, hMpos⟩) ∈
        { e : ℝ | ∃ (enc : Fin M → Fin n → Bool) (dec : (Fin n → Bool) → Fin M),
          e = dmcAvgError (bsc p hp0.le hp1) n M enc dec } :=
      ⟨fun _ _ => false, fun _ => ⟨0, hMpos⟩, rfl⟩
    have herr_le : dmcAvgError (bsc p hp0.le hp1) n M (fun _ _ => false) (fun _ => ⟨0, hMpos⟩) ≤ 1 := by
      unfold dmcAvgError
      have hMne : M ≠ 0 := by omega
      simp only [hMne, ↓reduceIte]
      have hMreal : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
      have hsum : ∑ m : Fin M, ∑ y : Fin n → Bool,
          (if (⟨0, hMpos⟩ : Fin M) ≠ m then ((bsc p hp0.le hp1).power n).trans (fun _ => false) y
           else 0) ≤ (M : ℝ) := by
        calc _ ≤ ∑ m : Fin M, ∑ y : Fin n → Bool,
                ((bsc p hp0.le hp1).power n).trans (fun _ => false) y := by
              refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun y _ => ?_
              split_ifs
              · exact le_rfl
              · exact ((bsc p hp0.le hp1).power n).nonneg _ _
          _ = ∑ _m : Fin M, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun m _ => ((bsc p hp0.le hp1).power n).sum_one _
          _ = (M : ℝ) := by simp
      calc ((1 : ℝ) / (M : ℝ)) * _ ≤ ((1 : ℝ) / (M : ℝ)) * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 := by field_simp [hMreal.ne']
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * (0 - ε)) := by
      have hexp : 0 ≤ -(n : ℝ) * (0 - ε) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact Real.one_le_rpow (by norm_num) hexp
    exact le_trans (le_trans (csInf_le hbdd hmem) herr_le) hpow
  have hbdd : BddAbove { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      bscFeedbackMinError p n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } :=
    ⟨-Real.logb 2 p, fun E hE => exponent_le_neg_logb hp0 hp12 hR hE⟩
  refine csSup_le_csSup hbdd hne ?_
  intro E hE ε hε
  rcases hE ε hε with ⟨N, hN⟩
  exact ⟨N, fun n hn => le_trans (bscFeedbackMinError_le_dmcMinError hp0.le hp1 n _) (hN n hn)⟩

/-- Bounds for every rational instance quantified in `Statement`. -/
theorem instance_bounds {pNum pDen rNum rDen : ℕ}
    (hpNum : 0 < pNum) (hpHalf : 2 * pNum < pDen) (hrNum : 0 < rNum) (hrDen : 0 < rDen) :
    let p := (pNum : ℝ) / (pDen : ℝ)
    let R := (rNum : ℝ) / (rDen : ℝ)
    have hp0 : 0 < p := div_pos (Nat.cast_pos.mpr hpNum) (Nat.cast_pos.mpr (by omega))
    have hp12 : p ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by norm_num)]
      have : (2 * pNum : ℝ) ≤ (pDen : ℝ) := by exact_mod_cast (le_of_lt hpHalf)
      linarith
    0 ≤ bscFeedbackReliability p R ∧
      reliabilityFunction (bsc p hp0.le (by linarith)) R ≤ bscFeedbackReliability p R ∧
      bscFeedbackReliability p R ≤ -Real.logb 2 p := by
  intro p R hp0 hp12
  have hR : 0 < R := div_pos (Nat.cast_pos.mpr hrNum) (Nat.cast_pos.mpr hrDen)
  exact ⟨bscFeedbackReliability_nonneg hp0 hp12 hR,
    reliabilityFunction_bsc_le_bscFeedbackReliability hp0 hp12 hR,
    bscFeedbackReliability_le_neg_logb hp0 hp12 hR⟩

end InfoTheory.Known.Certificates.BscFeedbackReliabilityFunction
