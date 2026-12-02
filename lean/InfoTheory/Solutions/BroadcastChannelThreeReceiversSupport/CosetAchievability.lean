import InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport.Channel
import InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport.BinaryEntropyCert
import InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport.NumericCertificate
import InfoTheory.Bridge.ChannelAchievability
import InfoTheory.Known.Coding
import Mathlib.Data.ZMod.Basic

/-!
# Operational Achievability of the Nested Linear Coset Rate Triple

Proves `coset_point_mem_bc3CapacityRegion`:
`(R₁star, R₂star, R₃star) ∈ bc3CapacityRegion W3`.

For any `(R₁, R₂, R₃)` strictly inside the coset achievable region
(`0 < R₁ < R₁star`, `0 < R₃ < R₃star`, `R₃ ≤ R₂ < R₂star`, `h(τ ★ δ₁) < 1 - R₂`),
we average over a product ensemble of:
- a uniformly random `k₂ × n` binary generator matrix `G` over `ZMod 2` (with nested `k₃`-row submatrix),
- an i.i.d. `Bern(τ)^n` perturbation codebook `E : Fin M₁ → Fin n → ZMod 2`.

Receivers 2 and 3 use bounded-distance decoding; Receiver 1 uses a two-step decoder
(Step 1: bounded-distance coset/syndrome recovery of `E m₁ + N₁`;
Step 2: `InfoTheory.Bridge.jointTypicalDec` over `BSC(δ₁)`).
Chebyshev's inequality, exact pairwise uniformity of linear codes, the Hamming-ball
entropy bound (`Known.Coding`), and `Bridge.dmc_random_coding_expected_error_le`
drive all four averaged error terms to `0`, yielding a deterministic `(G, E)` code.
-/

open scoped BigOperators Classical
open Set InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.BroadcastChannelThreeReceivers

namespace InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport

/-! ### 1. Binary Field `Bit = ZMod 2`, Linear Codes, and Exact Pairwise Uniformity -/

abbrev Bit := ZMod 2

def bitToBool : Bit ≃ Bool := boolEquivFin2.symm

lemma bitToBool_add (a b : Bit) : bitToBool (a + b) = xor (bitToBool a) (bitToBool b) := by
  fin_cases a <;> fin_cases b <;> decide

lemma bit_add_self (a : Bit) : a + a = 0 := by
  fin_cases a <;> decide

lemma bit_sub_eq_add (a b : Bit) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> decide

lemma bit_eq_one_of_ne_zero {a : Bit} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

@[simp] lemma bit_sub_00 : (0 : Bit) - 0 = 0 := by decide
@[simp] lemma bit_sub_01 : (0 : Bit) - 1 = 1 := by decide
@[simp] lemma bit_sub_10 : (1 : Bit) - 0 = 1 := by decide
@[simp] lemma bit_sub_11 : (1 : Bit) - 1 = 0 := by decide
@[simp] lemma bit_one_ne_zero : (1 : Bit) ≠ 0 := by decide

lemma bit_cases (b : Bit) : b = 0 ∨ b = 1 := by
  fin_cases b
  · left; rfl
  · right; rfl

/-- Explicit cast from `Fin 2` to `Bit = ZMod 2` so algebraic typeclasses (`HSub`, `HAdd`) resolve cleanly. -/
def toBit (i : Fin 2) : Bit := i

private lemma sum_comm_2_3 {A B C D E : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (f : A → B → C → D → E → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e) = ∑ c, ∑ d, ∑ e, ∑ a, ∑ b, f a b c d e := by
  calc (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e)
      = ∑ p : A × B, ∑ q : C × D × E, f p.1 p.2 q.1 q.2.1 q.2.2 := by
        simp_rw [Fintype.sum_prod_type]
    _ = ∑ q : C × D × E, ∑ p : A × B, f p.1 p.2 q.1 q.2.1 q.2.2 := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ e, ∑ a, ∑ b, f a b c d e := by simp_rw [Fintype.sum_prod_type]

private lemma sum_comm_2_2 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
      = ∑ p : A × B, ∑ q : C × D, f p.1 p.2 q.1 q.2 := by
        simp_rw [Fintype.sum_prod_type]
    _ = ∑ q : C × D, ∑ p : A × B, f p.1 p.2 q.1 q.2 := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by simp_rw [Fintype.sum_prod_type]

/-- Linear encoding `u ↦ u · G` over `ZMod 2`. -/
def linCode {k n : ℕ} (G : Fin k → Fin n → Bit) (u : Fin k → Bit) : Fin n → Bit :=
  fun t => ∑ i : Fin k, u i * G i t

lemma linCode_add {k n : ℕ} (G : Fin k → Fin n → Bit) (u v : Fin k → Bit) :
    linCode G (u + v) = linCode G u + linCode G v := by
  funext t
  unfold linCode
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma linCode_sub {k n : ℕ} (G : Fin k → Fin n → Bit) (u v : Fin k → Bit) :
    linCode G (u - v) = linCode G u - linCode G v := by
  funext t
  unfold linCode
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Exact uniformity of `G ↦ linCode G u` for any nonzero `u : Fin k → Bit`. -/
lemma linCode_uniform_card {k n : ℕ} {u : Fin k → Bit} (hu : u ≠ 0) (v : Fin n → Bit) :
    ((Finset.univ : Finset (Fin k → Fin n → Bit)).filter fun G => linCode G u = v).card * 2 ^ n =
      Fintype.card (Fin k → Fin n → Bit) := by
  have hex : ∃ i₀ : Fin k, u i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hui₀ : u i₀ = 1 := bit_eq_one_of_ne_zero hi₀
  have hsplit : ∀ (G : Fin k → Fin n → Bit) (t : Fin n),
      linCode G u t = G i₀ t + ∑ i ∈ Finset.univ.erase i₀, u i * G i t := fun G t => by
    unfold linCode
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hui₀, one_mul]
  let E : {G : Fin k → Fin n → Bit // linCode G u = v} × (Fin n → Bit) ≃
      (Fin k → Fin n → Bit) :=
    { toFun := fun p => Function.update p.1.1 i₀ (p.1.1 i₀ + p.2)
      invFun := fun G' =>
        (⟨Function.update G' i₀ (fun t => v t - ∑ i ∈ Finset.univ.erase i₀, u i * G' i t), by
          funext t
          rw [hsplit]
          simp only [Function.update_self]
          have hsum : ∑ i ∈ Finset.univ.erase i₀,
                u i * Function.update G' i₀ (fun t => v t - ∑ j ∈ Finset.univ.erase i₀, u j * G' j t) i t =
              ∑ i ∈ Finset.univ.erase i₀, u i * G' i t := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [hsum, sub_add_cancel]⟩,
         linCode G' u - v)
      left_inv := fun ⟨⟨G, hG⟩, w⟩ => by
        refine Prod.ext ?_ ?_
        · apply Subtype.ext
          funext i t
          by_cases hi : i = i₀
          · subst hi
            simp only [Function.update_self]
            have hsum : ∑ j ∈ Finset.univ.erase i,
                  u j * Function.update G i (G i + w) j t =
                ∑ j ∈ Finset.univ.erase i, u j * G j t := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [hsum]
            have hv : v t = G i t + ∑ j ∈ Finset.univ.erase i, u j * G j t := by
              rw [← hG, hsplit]
            rw [hv, add_sub_cancel_right]
          · simp only [Function.update_of_ne hi]
        · funext t
          simp only [Pi.sub_apply]
          rw [hsplit]
          simp only [Function.update_self, Pi.add_apply]
          have hsum : ∑ j ∈ Finset.univ.erase i₀,
                u j * Function.update G i₀ (G i₀ + w) j t =
              ∑ j ∈ Finset.univ.erase i₀, u j * G j t := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hsum]
          have hv : v t = G i₀ t + ∑ j ∈ Finset.univ.erase i₀, u j * G j t := by
            rw [← hG, hsplit]
          rw [hv]; ring
      right_inv := fun G' => by
        funext i t
        by_cases hi : i = i₀
        · subst hi
          simp only [Function.update_self, Pi.add_apply, Pi.sub_apply]
          rw [hsplit G' t]
          ring
        · simp only [Function.update_of_ne hi] }
  have hcard := Fintype.card_congr E
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
  exact hcard

lemma card_genMat (k n : ℕ) : Fintype.card (Fin k → Fin n → Bit) = 2 ^ (k * n) := by
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm]

/-- Average indicator over a uniformly random `G : Fin k → Fin n → Bit` that `linCode G u ∈ S`. -/
lemma avg_linCode_mem {k n : ℕ} {u : Fin k → Bit} (hu : u ≠ 0) (S : Finset (Fin n → Bit)) :
    ((1 : ℝ) / ((2 : ℝ) ^ (k * n))) *
      ∑ G : Fin k → Fin n → Bit, (if linCode G u ∈ S then (1 : ℝ) else 0) =
    (S.card : ℝ) / ((2 : ℝ) ^ n) := by
  have hsum : (∑ G : Fin k → Fin n → Bit, if linCode G u ∈ S then (1 : ℝ) else 0) =
      ∑ v ∈ S, ((Finset.univ.filter fun G : Fin k → Fin n → Bit => linCode G u = v).card : ℝ) := by
    have hind : ∀ G : Fin k → Fin n → Bit,
        (if linCode G u ∈ S then (1 : ℝ) else 0) =
        ∑ v ∈ S, if linCode G u = v then (1 : ℝ) else 0 := fun G => by
      by_cases h : linCode G u ∈ S
      · rw [if_pos h, Finset.sum_eq_single (linCode G u)]
        · simp
        · intro v _ hv; simp [hv.symm]
        · intro hnot; exact absurd h hnot
      · rw [if_neg h]
        symm
        refine Finset.sum_eq_zero fun v hv => ?_
        have hne : linCode G u ≠ v := fun heq => h (heq ▸ hv)
        simp [hne]
    simp_rw [hind]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_boole]
  rw [hsum]
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2kn_pos : (0 : ℝ) < (2 : ℝ) ^ (k * n) := by positivity
  have hcard_v : ∀ v : Fin n → Bit,
      ((Finset.univ.filter fun G : Fin k → Fin n → Bit => linCode G u = v).card : ℝ) =
      (2 : ℝ) ^ (k * n) / (2 : ℝ) ^ n := fun v => by
    have hc := linCode_uniform_card hu v
    rw [card_genMat] at hc
    have hcR : ((Finset.univ.filter fun G : Fin k → Fin n → Bit => linCode G u = v).card : ℝ) *
        (2 : ℝ) ^ n = (2 : ℝ) ^ (k * n) := by exact_mod_cast hc
    exact eq_div_of_mul_eq h2n_pos.ne' hcR
  simp_rw [hcard_v, Finset.sum_const, nsmul_eq_mul]
  field_simp [h2n_pos.ne', h2kn_pos.ne']

/-! ### 2. Hamming Weight and Hamming-Ball Volume Bound -/

def hammingWeight {n : ℕ} (v : Fin n → Bit) : ℕ :=
  (Finset.univ.filter fun t => v t ≠ 0).card

def bitBall (n r : ℕ) : Finset (Fin n → Bit) :=
  Finset.univ.filter fun v => hammingWeight v ≤ r

lemma bitBall_card_eq_hammingBall (n r : ℕ) :
    (bitBall n r).card = (hammingBall (q := 2) (0 : Fin n → Fin 2) r).card := by
  have hwt : ∀ v : Fin n → Bit, hammingWeight v = hammingDistVec (0 : Fin n → Fin 2) v := fun v => by
    unfold hammingWeight hammingDistVec
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply]
    exact ne_comm
  refine Finset.card_bij (fun (v : Fin n → Bit) _ => (v : Fin n → Fin 2)) ?_ ?_ ?_
  · intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hwt v]; exact (Finset.mem_filter.mp hv).2⟩
  · intro _ _ _ _ h; exact h
  · intro v hv
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hwt v]; exact (Finset.mem_filter.mp hv).2⟩, rfl⟩

/-- Binary Hamming ball volume bound: for `0 < δ ≤ 1/2` and `r ≤ δ n`,
    `|bitBall n r| ≤ 2 ^ (n * h(δ))`. -/
lemma bitBall_card_le_rpow {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) {n r : ℕ}
    (hr : (r : ℝ) ≤ δ * (n : ℝ)) :
    ((bitBall n r).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEntropy δ) := by
  rw [bitBall_card_eq_hammingBall, card_hammingBall]
  simp only [Nat.reduceSub, one_pow, mul_one, Nat.cast_sum]
  have hsum := sum_choose_mul_exp_le_one h0 h1 n r hr
  have hlog := binaryEntropy_mul_log_two h0 (by linarith)
  have hexp_eq : Real.exp ((n : ℝ) * (δ * Real.log δ + (1 - δ) * Real.log (1 - δ))) =
      Real.exp (-((n : ℝ) * binaryEntropy δ * Real.log 2)) := by
    congr 1
    have : -((n : ℝ) * binaryEntropy δ * Real.log 2) = -((n : ℝ) * (binaryEntropy δ * Real.log 2)) := by ring
    rw [this, hlog]; ring
  rw [hexp_eq] at hsum
  have hpos : 0 < Real.exp ((n : ℝ) * binaryEntropy δ * Real.log 2) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hsum hpos.le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  have hrpow : (2 : ℝ) ^ ((n : ℝ) * binaryEntropy δ) =
      Real.exp ((n : ℝ) * binaryEntropy δ * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  rw [hrpow]
  exact hmul

/-- Shifted Hamming-ball collision probability under a random linear code. -/
lemma avg_linCode_weight_le {k n r : ℕ} {u : Fin k → Bit} (hu : u ≠ 0) (z : Fin n → Bit) :
    ((1 : ℝ) / ((2 : ℝ) ^ (k * n))) *
      ∑ G : Fin k → Fin n → Bit, (if hammingWeight (z + linCode G u) ≤ r then (1 : ℝ) else 0) =
    ((bitBall n r).card : ℝ) / ((2 : ℝ) ^ n) := by
  let S : Finset (Fin n → Bit) := (bitBall n r).image (fun w => w - z)
  have hmem : ∀ G : Fin k → Fin n → Bit,
      hammingWeight (z + linCode G u) ≤ r ↔ linCode G u ∈ S := fun G => by
    constructor
    · intro h
      refine Finset.mem_image.mpr ⟨z + linCode G u, ?_, ?_⟩
      · simp [bitBall, h]
      · funext t; simp [bit_sub_eq_add, add_comm (z t), add_assoc, bit_add_self]
    · intro h
      obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp h
      have hzw : z + linCode G u = w := by
        rw [← hweq]; funext t; simp [bit_sub_eq_add, add_comm (w t), ← add_assoc, bit_add_self]
      rw [hzw]
      exact (Finset.mem_filter.mp hw).2
  have hScard : S.card = (bitBall n r).card := by
    refine Finset.card_image_of_injective _ fun w₁ w₂ h => ?_
    funext t
    have ht := congrFun h t
    simp only [Pi.sub_apply] at ht
    exact sub_left_injective ht
  have heq : (∑ G : Fin k → Fin n → Bit, if hammingWeight (z + linCode G u) ≤ r then (1 : ℝ) else 0) =
      ∑ G : Fin k → Fin n → Bit, if linCode G u ∈ S then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun G _ => by simp [hmem G]
  rw [heq, avg_linCode_mem hu S, hScard]

/-! ### 3. Bernoulli `n`-Fold Distribution, Convolution, and Chebyshev Tail Bound -/

def bernProb (p : ℝ) (b : Bit) : ℝ := if b = 0 then 1 - p else p

def bernPowProb (p : ℝ) {n : ℕ} (v : Fin n → Bit) : ℝ :=
  ∏ t : Fin n, bernProb p (v t)

lemma bernProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bit) : 0 ≤ bernProb p b := by
  unfold bernProb; split_ifs <;> linarith

lemma sum_bit (g : Bit → ℝ) : ∑ b : Bit, g b = g 0 + g 1 := Fin.sum_univ_two g

lemma sum_bernProb (p : ℝ) : ∑ b : Bit, bernProb p b = 1 := by
  rw [sum_bit]
  simp [bernProb]

lemma bernPowProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (v : Fin n → Bit) :
    0 ≤ bernPowProb p v :=
  Finset.prod_nonneg fun t _ => bernProb_nonneg hp0 hp1 (v t)

lemma sum_bernPowProb (p : ℝ) (n : ℕ) : ∑ v : Fin n → Bit, bernPowProb p v = 1 := by
  unfold bernPowProb
  rw [← Fintype.prod_sum]
  simp [sum_bernProb]

/-- Bernoulli distribution on `Bit = ZMod 2`. -/
def bernDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ProbDist Bit where
  pmf := bernProb p
  nonneg := bernProb_nonneg hp0 hp1
  sum_one := sum_bernProb p

lemma iidDist_bernDist_pmf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (v : Fin n → Bit) :
    (iidDist (bernDist p hp0 hp1) n).pmf v = bernPowProb p v := rfl

/-- Convolution of two independent `Bern(p₁)^n` and `Bern(p₂)^n` vectors is `Bern(p₁ ★ p₂)^n`. -/
lemma sum_bernPowProb_conv (p₁ p₂ : ℝ) {n : ℕ} (v : Fin n → Bit) :
    ∑ e : Fin n → Bit, bernPowProb p₁ e * bernPowProb p₂ (v - e) =
      bernPowProb (binaryConv p₁ p₂) v := by
  unfold bernPowProb
  have hprod : ∀ e : Fin n → Bit,
      (∏ t : Fin n, bernProb p₁ (e t)) * (∏ t : Fin n, bernProb p₂ ((v - e) t)) =
      ∏ t : Fin n, (bernProb p₁ (e t) * bernProb p₂ (v t - e t)) := fun e => by
    rw [← Finset.prod_mul_distrib]; rfl
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun t b => bernProb p₁ b * bernProb p₂ (v t - b))]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [sum_bit]
  generalize hb : v t = b
  rcases bit_cases b with rfl | rfl <;> simp [bernProb, binaryConv] <;> ring

/-- **Chebyshev tail bound for `hammingWeight` under `Bern(p)^n`:**
    `P(w_H(V) > n (p + γ)) ≤ 1 / (4 n γ²)`. -/
lemma bernPow_weight_tail_le {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 < γ)
    {n : ℕ} (hn : 0 < n) :
    ∑ v : Fin n → Bit, (if (n : ℝ) * (p + γ) < (hammingWeight v : ℝ) then bernPowProb p v else 0) ≤
      1 / (4 * (n : ℝ) * γ ^ 2) := by
  let P := bernDist p hp0 hp1
  let f : Bit → ℝ := fun b => if b ≠ 0 then 1 else 0
  have hmean_f : ∑ b : Bit, P.pmf b * f b = p := by
    rw [sum_bit]
    simp [P, bernDist, bernProb, f]
  have hsq_f : ∑ b : Bit, P.pmf b * (f b) ^ 2 = p := by
    rw [sum_bit]
    simp [P, bernDist, bernProb, f]
  have hwt : ∀ v : Fin n → Bit, (hammingWeight v : ℝ) = ∑ t : Fin n, f (v t) := fun v => by
    unfold hammingWeight f
    rw [Finset.sum_boole]
  -- Exact variance E[(w_H(V) - n p)^2] = n * p * (1 - p)
  have hvar : ∑ v : Fin n → Bit, bernPowProb p v * ((hammingWeight v : ℝ) - (n : ℝ) * p) ^ 2 =
      (n : ℝ) * p * (1 - p) := by
    have hexpand : ∀ v : Fin n → Bit,
        bernPowProb p v * ((hammingWeight v : ℝ) - (n : ℝ) * p) ^ 2 =
        bernPowProb p v * (∑ t : Fin n, (f (v t) - p)) ^ 2 := fun v => by
      rw [hwt v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    simp_rw [hexpand]
    have hsq_sum : ∀ v : Fin n → Bit,
        bernPowProb p v * (∑ t : Fin n, (f (v t) - p)) ^ 2 =
        ∑ t : Fin n, ∑ s : Fin n, bernPowProb p v * ((f (v t) - p) * (f (v s) - p)) := fun v => by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    simp_rw [hsq_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ t : Fin n,
        ∑ v : Fin n → Bit, ∑ s : Fin n, bernPowProb p v * ((f (v t) - p) * (f (v s) - p)) =
        p * (1 - p) := fun t => by
      rw [Finset.sum_comm, Finset.sum_eq_single t]
      · have h1 := iidDist_sum_coord P (fun b => (f b - p) ^ 2) t
        have hrew : ∀ v : Fin n → Bit,
            bernPowProb p v * ((f (v t) - p) * (f (v t) - p)) =
            (iidDist P n).pmf v * (f (v t) - p) ^ 2 := fun v => by
          rw [iidDist_bernDist_pmf, sq]
        simp_rw [hrew, h1]
        rw [sum_bit]
        simp [P, bernDist, bernProb, f]
        ring
      · intro s _ hst
        have h2 := iidDist_sum_two_coords P (fun b => f b - p) (fun b => f b - p) (Ne.symm hst)
        have hrew : ∀ v : Fin n → Bit,
            bernPowProb p v * ((f (v t) - p) * (f (v s) - p)) =
            (iidDist P n).pmf v * ((f (v t) - p) * (f (v s) - p)) := fun v => by
          rw [iidDist_bernDist_pmf]
        simp_rw [hrew, h2]
        have hzero : ∑ b : Bit, P.pmf b * (f b - p) = 0 := by
          rw [sum_bit]; simp [P, bernDist, bernProb, f]; ring
        rw [hzero, mul_zero]
      · simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- Chebyshev bound
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hng_pos : 0 < ((n : ℝ) * γ) ^ 2 := by positivity
  have hmarkov : ((n : ℝ) * γ) ^ 2 *
      (∑ v : Fin n → Bit, if (n : ℝ) * (p + γ) < (hammingWeight v : ℝ) then bernPowProb p v else 0) ≤
      ∑ v : Fin n → Bit, bernPowProb p v * ((hammingWeight v : ℝ) - (n : ℝ) * p) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : (n : ℝ) * (p + γ) < (hammingWeight v : ℝ)
    · rw [if_pos hv]
      have hdiff : (n : ℝ) * γ ≤ (hammingWeight v : ℝ) - (n : ℝ) * p := by linarith
      have hsq : ((n : ℝ) * γ) ^ 2 ≤ ((hammingWeight v : ℝ) - (n : ℝ) * p) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiff 2
      have hmul := mul_le_mul_of_nonneg_left hsq (bernPowProb_nonneg hp0 hp1 v)
      linarith
    · rw [if_neg hv, mul_zero]
      exact mul_nonneg (bernPowProb_nonneg hp0 hp1 v) (sq_nonneg _)
  rw [hvar] at hmarkov
  have hp1p : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hvar_le : (n : ℝ) * p * (1 - p) ≤ (n : ℝ) / 4 := by nlinarith
  have hle : ((n : ℝ) * γ) ^ 2 *
      (∑ v : Fin n → Bit, if (n : ℝ) * (p + γ) < (hammingWeight v : ℝ) then bernPowProb p v else 0) ≤
      (n : ℝ) / 4 := le_trans hmarkov hvar_le
  have hdiv := div_le_div_of_nonneg_right hle hng_pos.le
  rw [mul_div_cancel_left₀ _ hng_pos.ne'] at hdiv
  have hrhs : (n : ℝ) / 4 / ((n : ℝ) * γ) ^ 2 = 1 / (4 * (n : ℝ) * γ ^ 2) := by
    field_simp [hn_pos.ne', hγ.ne']
  rwa [hrhs] at hdiv

/-! ### 4. Point-to-Point BSC(`δ₁`) DMC and Mutual Information `R₁star` -/

noncomputable def bscDMC (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : DMC Bit Bit where
  trans x y := bernProb δ (y - x)
  nonneg x y := bernProb_nonneg h0 h1 (y - x)
  sum_one x := by
    rw [sum_bit]
    rcases bit_cases x with rfl | rfl <;> simp [bernProb]

lemma bscDMC_power_trans {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (n : ℕ) (x y : Fin n → Bit) :
    ((bscDMC δ h0 h1).power n).trans x y = bernPowProb δ (y - x) := rfl

lemma bscDMC_mutualInfo_bernDist :
    (bscDMC δ₁ δ₁_pos.le (by linarith [δ₁_lt_half])).mutualInfo
      (bernDist τ τ_pos.le (by linarith [τ_lt_half])) = R₁star := by
  let W := bscDMC δ₁ δ₁_pos.le (by linarith [δ₁_lt_half])
  let Px := bernDist τ τ_pos.le (by linarith [τ_lt_half])
  have hy_pmf : ∀ y : Bit, (W.joint Px).snd.pmf y = bernProb (binaryConv τ δ₁) y := fun y => by
    unfold ProbDist.snd DMC.joint
    dsimp only [W, Px, bscDMC, bernDist]
    rw [sum_bit]
    rcases bit_cases y with rfl | rfl <;> simp [bernProb, binaryConv] <;> ring
  have hHy : shannonEntropy (W.joint Px).snd = binaryEntropy (binaryConv τ δ₁) := by
    unfold shannonEntropy
    rw [sum_bit, hy_pmf 0, hy_pmf 1]
    simp only [bernProb, ↓reduceIte, one_ne_zero]
    unfold binaryEntropy; ring
  have hHy_x : condEntropy ((W.joint Px).map Prod.swap) = binaryEntropy δ₁ := by
    have hcomp : condEntropy ((W.joint Px).map Prod.swap) =
        shannonEntropy (W.joint Px) - shannonEntropy Px := by
      unfold condEntropy
      rw [shannonEntropy_swap, snd_map_swap, dmc_joint_fst]
    rw [hcomp]
    unfold shannonEntropy DMC.joint
    rw [Fintype.sum_prod_type]
    have hrow : ∀ x : Bit,
        (∑ y : Bit, negPLogP (Px.pmf x * W.trans x y)) - negPLogP (Px.pmf x) =
        Px.pmf x * binaryEntropy δ₁ := fun x => by
      have h1 : ∀ y : Bit, negPLogP (Px.pmf x * W.trans x y) =
          Px.pmf x * negPLogP (W.trans x y) + W.trans x y * negPLogP (Px.pmf x) := fun y =>
        negPLogP_mul_of_nonneg (Px.nonneg x) (W.nonneg x y)
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, W.sum_one, one_mul]
      have hbin : ∑ y : Bit, negPLogP (W.trans x y) = binaryEntropy δ₁ := by
        rw [sum_bit]
        dsimp only [W, bscDMC]
        rcases bit_cases x with rfl | rfl <;> simp [bernProb, binaryEntropy, add_comm]
      rw [hbin]; ring
    rw [← Finset.sum_sub_distrib]
    simp_rw [hrow, ← Finset.sum_mul, Px.sum_one, one_mul]
  have hmi : W.mutualInfo Px =
      shannonEntropy (W.joint Px).snd - condEntropy ((W.joint Px).map Prod.swap) := by
    unfold DMC.mutualInfo mutualInfo condEntropy
    rw [shannonEntropy_swap, snd_map_swap, dmc_joint_fst]
    ring
  rw [hmi, hHy, hHy_x]
  rfl

/-! ### 5. Helper: Exponential Decay `2 ^ (-n * c) ≤ δ` for Large `n` -/

lemma two_rpow_neg_le {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, (2 : ℝ) ^ (-((n : ℝ) * c)) ≤ δ := by
  obtain ⟨N, hN⟩ := exists_nat_ge (log2 (1 / δ) / c)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : log2 (1 / δ) / c ≤ (n : ℝ) := le_trans hN (by exact_mod_cast hn)
  have hlog_le : Real.log (1 / δ) ≤ (n : ℝ) * c * Real.log 2 := by
    have h1 : log2 (1 / δ) ≤ (n : ℝ) * c := (div_le_iff₀ hc).mp hn'
    unfold log2 at h1
    exact (div_le_iff₀ (Real.log_pos one_lt_two)).mp h1
  have hexp : 1 / δ ≤ (2 : ℝ) ^ ((n : ℝ) * c) := by
    calc 1 / δ = Real.exp (Real.log (1 / δ)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((n : ℝ) * c * Real.log 2) := Real.exp_le_exp.mpr hlog_le
      _ = Real.exp (Real.log 2 * ((n : ℝ) * c)) := by ring_nf
      _ = (2 : ℝ) ^ ((n : ℝ) * c) := (Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) _).symm
  have hpos : 0 < (2 : ℝ) ^ (-((n : ℝ) * c)) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul : (1 / δ) * (2 : ℝ) ^ (-((n : ℝ) * c)) ≤ 1 := by
    calc (1 / δ) * (2 : ℝ) ^ (-((n : ℝ) * c))
        ≤ (2 : ℝ) ^ ((n : ℝ) * c) * (2 : ℝ) ^ (-((n : ℝ) * c)) :=
          mul_le_mul_of_nonneg_right hexp hpos.le
      _ = (2 : ℝ) ^ ((n : ℝ) * c + -((n : ℝ) * c)) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ = 1 := by rw [add_neg_cancel, Real.rpow_zero]
  have hmul2 := mul_le_mul_of_nonneg_left hmul hδ.le
  have hsimp : δ * ((1 / δ) * (2 : ℝ) ^ (-((n : ℝ) * c))) = (2 : ℝ) ^ (-((n : ℝ) * c)) := by
    field_simp [hδ.ne']
  linarith

/-! ### 6. Channel Transition Probability Factorization for `W3.power n` -/

lemma W3_trans_bit (x₂ x₃ y₁ y₂ y₃ : Bit) :
    W3.trans (packBits (bitToBool x₂) (bitToBool x₃)) (y₁, y₂, y₃) =
      bernProb δ₁ (y₁ - (x₂ + x₃)) * bernProb δ₂ (y₂ - x₂) * bernProb δ₂ (y₃ - x₃) := by
  unfold W3
  dsimp only
  rw [bit2_packBits, bit3_packBits, ← bitToBool_add]
  have hbit : ∀ (δ : ℝ) (a b : Bit), bscProb δ (bitToBool a) (boolEquivFin2.symm b) = bernProb δ (b - a) := by
    intro δ a b
    have h0 : boolEquivFin2.symm (0 : Bit) = false := by decide
    have h1 : boolEquivFin2.symm (1 : Bit) = true := by decide
    have hb0 : bitToBool (0 : Bit) = false := by decide
    have hb1 : bitToBool (1 : Bit) = true := by decide
    unfold bscProb bernProb
    rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
      simp [h0, h1, hb0, hb1]
  rw [hbit, hbit, hbit]

/-- Equivalence between `Fin n → Fin 2 × Fin 2 × Fin 2` and `(Fin n → Bit) × (Fin n → Bit) × (Fin n → Bit)`. -/
def tripleVecEquiv (n : ℕ) :
    (Fin n → Fin 2 × Fin 2 × Fin 2) ≃ (Fin n → Bit) × (Fin n → Bit) × (Fin n → Bit) where
  toFun y := (fun t => toBit (y t).1, fun t => toBit (y t).2.1, fun t => toBit (y t).2.2)
  invFun p := fun t => (p.1 t, p.2.1 t, p.2.2 t)
  left_inv _ := rfl
  right_inv _ := rfl

lemma W3_power_trans_bit {n : ℕ} (x₂ x₃ : Fin n → Bit) (y : Fin n → Fin 2 × Fin 2 × Fin 2) :
    (W3.power n).trans (fun t => packBits (bitToBool (x₂ t)) (bitToBool (x₃ t))) y =
      bernPowProb δ₁ ((fun t => toBit (y t).1) - (x₂ + x₃)) *
      bernPowProb δ₂ ((fun t => toBit (y t).2.1) - x₂) *
      bernPowProb δ₂ ((fun t => toBit (y t).2.2) - x₃) := by
  unfold DMC.power bernPowProb
  dsimp only
  have hpt : ∀ t : Fin n,
      W3.trans (packBits (bitToBool (x₂ t)) (bitToBool (x₃ t))) (y t) =
        bernProb δ₁ (toBit (y t).1 - (x₂ t + x₃ t)) *
        bernProb δ₂ (toBit (y t).2.1 - x₂ t) *
        bernProb δ₂ (toBit (y t).2.2 - x₃ t) := fun t =>
    W3_trans_bit (x₂ t) (x₃ t) (toBit (y t).1) (toBit (y t).2.1) (toBit (y t).2.2)
  simp_rw [hpt, Finset.prod_mul_distrib]
  rfl

/-! ### 7. Deterministic Bounded-Distance Decoders and Their Error Indicators -/

/-- Bounded-distance decoder returning the unique `m : Fin M` with `w_H(y - c m) ≤ r`
    (or `⟨0, hM⟩` if none or non-unique). -/
noncomputable def bddDec {M n : ℕ} (hM : 0 < M) (c : Fin M → Fin n → Bit) (r : ℕ)
    (y : Fin n → Bit) : Fin M :=
  if h : ∃ m : Fin M, hammingWeight (y - c m) ≤ r ∧
      ∀ m' : Fin M, hammingWeight (y - c m') ≤ r → m' = m
  then Classical.choose h
  else ⟨0, hM⟩

lemma bddDec_err_le {M n : ℕ} (hM : 0 < M) (c : Fin M → Fin n → Bit) (r : ℕ)
    (y : Fin n → Bit) (m : Fin M) :
    (if bddDec hM c r y ≠ m then (1 : ℝ) else 0) ≤
      (if r < hammingWeight (y - c m) then (1 : ℝ) else 0) +
      ∑ m' ∈ Finset.univ.erase m,
        (if hammingWeight (y - c m') ≤ r then (1 : ℝ) else 0) := by
  by_cases herr : bddDec hM c r y ≠ m
  · rw [if_pos herr]
    by_cases hmiss : r < hammingWeight (y - c m)
    · rw [if_pos hmiss]
      have hnn : 0 ≤ ∑ m' ∈ Finset.univ.erase m,
          (if hammingWeight (y - c m') ≤ r then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      linarith
    · rw [if_neg hmiss, zero_add]
      push Not at hmiss
      have hcoll : ∃ m' : Fin M, m' ≠ m ∧ hammingWeight (y - c m') ≤ r := by
        by_contra hno
        push Not at hno
        have hex : ∃ m₀ : Fin M, hammingWeight (y - c m₀) ≤ r ∧
            ∀ m' : Fin M, hammingWeight (y - c m') ≤ r → m' = m₀ :=
          ⟨m, hmiss, fun m' hm' => by
            by_contra hne; exact absurd hm' (not_le.mpr (hno m' hne))⟩
        have hdec : bddDec hM c r y = m := by
          unfold bddDec
          rw [dif_pos hex]
          exact (Classical.choose_spec hex).2 m hmiss |>.symm
        exact herr hdec
      obtain ⟨m', hm'ne, hm'le⟩ := hcoll
      have hmem : m' ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hm'ne, Finset.mem_univ m'⟩
      have hle := Finset.single_le_sum
        (f := fun m'' : Fin M => if hammingWeight (y - c m'') ≤ r then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hmem
      rwa [if_pos hm'le] at hle
  · rw [if_neg herr]
    have h1 : 0 ≤ (if r < hammingWeight (y - c m) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have h2 : 0 ≤ ∑ m' ∈ Finset.univ.erase m,
        (if hammingWeight (y - c m') ≤ r then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    linarith

/-- Step-1 syndrome/coset decoder: finds the unique `u : Fin k → Bit` with `w_H(y - u G) ≤ r`,
    and returns `ẑ = y - u G` (or `0` on failure). -/
noncomputable def cosetStep1 {k n : ℕ} (G : Fin k → Fin n → Bit) (r : ℕ) (y : Fin n → Bit) :
    Fin n → Bit :=
  if h : ∃ u : Fin k → Bit, hammingWeight (y - linCode G u) ≤ r ∧
      ∀ u' : Fin k → Bit, hammingWeight (y - linCode G u') ≤ r → u' = u
  then y - linCode G (Classical.choose h)
  else 0

lemma cosetStep1_err_le {k n : ℕ} (G : Fin k → Fin n → Bit) (r : ℕ)
    (y : Fin n → Bit) (u₀ : Fin k → Bit) :
    (if cosetStep1 G r y ≠ y - linCode G u₀ then (1 : ℝ) else 0) ≤
      (if r < hammingWeight (y - linCode G u₀) then (1 : ℝ) else 0) +
      ∑ u' ∈ Finset.univ.erase u₀,
        (if hammingWeight (y - linCode G u') ≤ r then (1 : ℝ) else 0) := by
  by_cases herr : cosetStep1 G r y ≠ y - linCode G u₀
  · rw [if_pos herr]
    by_cases hmiss : r < hammingWeight (y - linCode G u₀)
    · rw [if_pos hmiss]
      have hnn : 0 ≤ ∑ u' ∈ Finset.univ.erase u₀,
          (if hammingWeight (y - linCode G u') ≤ r then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      linarith
    · rw [if_neg hmiss, zero_add]
      push Not at hmiss
      have hcoll : ∃ u' : Fin k → Bit, u' ≠ u₀ ∧ hammingWeight (y - linCode G u') ≤ r := by
        by_contra hno
        push Not at hno
        have hex : ∃ u : Fin k → Bit, hammingWeight (y - linCode G u) ≤ r ∧
            ∀ u' : Fin k → Bit, hammingWeight (y - linCode G u') ≤ r → u' = u :=
          ⟨u₀, hmiss, fun u' hu' => by
            by_contra hne; exact absurd hu' (not_le.mpr (hno u' hne))⟩
        have hstep : cosetStep1 G r y = y - linCode G u₀ := by
          unfold cosetStep1
          rw [dif_pos hex]
          have hch : Classical.choose hex = u₀ := ((Classical.choose_spec hex).2 u₀ hmiss).symm
          rw [hch]
        exact herr hstep
      obtain ⟨u', hu'ne, hu'le⟩ := hcoll
      have hmem : u' ∈ Finset.univ.erase u₀ := Finset.mem_erase.mpr ⟨hu'ne, Finset.mem_univ u'⟩
      have hle := Finset.single_le_sum
        (f := fun u'' : Fin k → Bit => if hammingWeight (y - linCode G u'') ≤ r then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hmem
      rwa [if_pos hu'le] at hle
  · rw [if_neg herr]
    have h1 : 0 ≤ (if r < hammingWeight (y - linCode G u₀) then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have h2 : 0 ≤ ∑ u' ∈ Finset.univ.erase u₀,
        (if hammingWeight (y - linCode G u') ≤ r then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    linarith

/-! ### 8. Modular Ensemble Lemmas and Main Achievability Theorem -/

private noncomputable def cosetW1 : DMC Bit Bit :=
  bscDMC δ₁ δ₁_pos.le (by linarith [δ₁_lt_half])

private noncomputable def cosetPtau : ProbDist Bit :=
  bernDist τ τ_pos.le (by linarith [τ_lt_half])

private noncomputable def cosetEncOf {n k₂ M₁ M₂ M₃ : ℕ}
    (embed₂ : Fin M₂ ↪ Fin k₂ → Bit) (pad₃ : Fin M₃ → Fin k₂ → Bit)
    (G : Fin k₂ → Fin n → Bit) (E : Fin M₁ → Fin n → Bit) :
    Fin M₁ → Fin M₂ → Fin M₃ → Fin n → Fin 4 :=
  fun m₁ m₂ m₃ t =>
    packBits (bitToBool (linCode G (embed₂ m₂) t))
             (bitToBool ((linCode G (pad₃ m₃) + E m₁) t))

private noncomputable def cosetDec1Of {n k₂ M₁ : ℕ} (hM1_pos : 0 < M₁) (ε_jt : ℝ) (r₁ : ℕ)
    (G : Fin k₂ → Fin n → Bit) (E : Fin M₁ → Fin n → Bit) : (Fin n → Fin 2) → Fin M₁ :=
  fun y₁ => jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E
    (cosetStep1 G r₁ (fun t => toBit (y₁ t)))

private noncomputable def cosetDec2Of {n k₂ M₂ : ℕ} (hM2_pos : 0 < M₂)
    (embed₂ : Fin M₂ ↪ Fin k₂ → Bit) (r₂ : ℕ) (G : Fin k₂ → Fin n → Bit) :
    (Fin n → Fin 2) → Fin M₂ :=
  fun y₂ => bddDec hM2_pos (fun m₂ => linCode G (embed₂ m₂)) r₂ (fun t => toBit (y₂ t))

private noncomputable def cosetDec3Of {n k₂ M₃ : ℕ} (hM3_pos : 0 < M₃)
    (pad₃ : Fin M₃ → Fin k₂ → Bit) (r₃ : ℕ) (G : Fin k₂ → Fin n → Bit) :
    (Fin n → Fin 2) → Fin M₃ :=
  fun y₃ => bddDec hM3_pos (fun m₃ => linCode G (pad₃ m₃)) r₃ (fun t => toBit (y₃ t))

private noncomputable def cosetEnsW (n k₂ M₁ : ℕ)
    (p : (Fin k₂ → Fin n → Bit) × (Fin M₁ → Fin n → Bit)) : ℝ :=
  ((1 : ℝ) / ((2 : ℝ) ^ (k₂ * n))) * codebookProb cosetPtau n M₁ p.2

private lemma cosetEnsW_nonneg (n k₂ M₁ : ℕ) (p : (Fin k₂ → Fin n → Bit) × (Fin M₁ → Fin n → Bit)) :
    0 ≤ cosetEnsW n k₂ M₁ p :=
  mul_nonneg (by positivity) (codebookProb_nonneg cosetPtau n M₁ p.2)

private lemma cosetEnsW_sum_one (n k₂ M₁ : ℕ) :
    ∑ p : (Fin k₂ → Fin n → Bit) × (Fin M₁ → Fin n → Bit), cosetEnsW n k₂ M₁ p = 1 := by
  rw [Fintype.sum_prod_type]
  dsimp only [cosetEnsW]
  simp_rw [← Finset.mul_sum, codebookProb_sum_one]
  rw [Finset.sum_const, Finset.card_univ, card_genMat, nsmul_eq_mul, mul_one]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k₂ * n) := by positivity
  push_cast
  field_simp [hpos.ne']

private lemma coset_cb_marg (n M₁ : ℕ) (m₁ : Fin M₁) (F : (Fin n → Bit) → ℝ) :
    ∑ E : Fin M₁ → Fin n → Bit, codebookProb cosetPtau n M₁ E * F (E m₁) =
      ∑ e : Fin n → Bit, bernPowProb τ e * F e := by
  let eqv : (Fin M₁ → Fin n → Bit) ≃ (Fin n → Bit) × ({m' : Fin M₁ // m' ≠ m₁} → Fin n → Bit) :=
    { toFun := fun E => (E m₁, fun m' => E m'.1)
      invFun := fun p m => if h : m = m₁ then p.1 else p.2 ⟨m, h⟩
      left_inv := fun E => by funext m; by_cases h : m = m₁ <;> simp [h]
      right_inv := fun ⟨e, rest⟩ => by
        refine Prod.ext (by simp) ?_
        funext ⟨m', hm'⟩; simp [hm'] }
  rw [Fintype.sum_equiv eqv _
    (fun p => (bernPowProb τ p.1 * ∏ m' : {m' : Fin M₁ // m' ≠ m₁}, bernPowProb τ (p.2 m')) * F p.1)
    (fun E => by
      dsimp only [eqv, Equiv.coe_fn_mk, codebookProb]
      congr 1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m₁)]
      congr 1
      refine Finset.prod_bij (fun m' hm' => ⟨m', (Finset.mem_erase.mp hm').1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨m', hm'⟩ _ => ⟨m', Finset.mem_erase.mpr ⟨hm', Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl))]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hrew : ∀ rest : {m' : Fin M₁ // m' ≠ m₁} → Fin n → Bit,
      (bernPowProb τ e * ∏ m' : {m' : Fin M₁ // m' ≠ m₁}, bernPowProb τ (rest m')) * F e =
      (bernPowProb τ e * F e) * ∏ m' : {m' : Fin M₁ // m' ≠ m₁}, bernPowProb τ (rest m') :=
    fun _ => by ring
  simp_rw [hrew, ← Finset.mul_sum]
  have hprod1 : ∑ rest : {m' : Fin M₁ // m' ≠ m₁} → Fin n → Bit,
      ∏ m' : {m' : Fin M₁ // m' ≠ m₁}, bernPowProb τ (rest m') = 1 := by
    rw [← Fintype.prod_sum]
    simp [sum_bernPowProb]
  rw [hprod1, mul_one]

private lemma coset_floor_tail {n : ℕ} (hn_pos : 0 < n) {ε p γ : ℝ}
    (hε : 0 < ε) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 < γ) (hN : 2 / (ε * γ ^ 2) ≤ (n : ℝ)) :
    ∑ v : Fin n → Bit,
      (if Nat.floor ((n : ℝ) * (p + γ)) < hammingWeight v then bernPowProb p v else 0) ≤ ε / 8 := by
  have hsub : ∑ v : Fin n → Bit,
        (if Nat.floor ((n : ℝ) * (p + γ)) < hammingWeight v then bernPowProb p v else 0) ≤
      ∑ v : Fin n → Bit,
        (if (n : ℝ) * (p + γ) < (hammingWeight v : ℝ) then bernPowProb p v else 0) := by
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases h1 : Nat.floor ((n : ℝ) * (p + γ)) < hammingWeight v
    · have h2 : (n : ℝ) * (p + γ) < (hammingWeight v : ℝ) :=
        (Nat.floor_lt (by positivity)).mp h1
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h1]
      split_ifs <;> [exact bernPowProb_nonneg hp0 hp1 v; exact le_rfl]
  have hcheb := bernPow_weight_tail_le hp0 hp1 hγ hn_pos
  have hbd : 1 / (4 * (n : ℝ) * γ ^ 2) ≤ ε / 8 := by
    have hpos1 : 0 < 4 * (n : ℝ) * γ ^ 2 := by positivity
    have hpos2 : 0 < ε * γ ^ 2 := by positivity
    have h1 : 2 ≤ (n : ℝ) * (ε * γ ^ 2) := (div_le_iff₀ hpos2).mp hN
    rw [div_le_div_iff₀ hpos1 (by norm_num : (0 : ℝ) < 8)]
    linarith
  linarith

private lemma coset_err_decomp {n k₂ M₁ M₂ M₃ : ℕ}
    (hM1_pos : 0 < M₁) (hM2_pos : 0 < M₂) (hM3_pos : 0 < M₃)
    (ε_jt : ℝ) (r₁ r₂ r₃ : ℕ)
    (embed₂ : Fin M₂ ↪ Fin k₂ → Bit) (pad₃ : Fin M₃ → Fin k₂ → Bit)
    (G : Fin k₂ → Fin n → Bit) (E : Fin M₁ → Fin n → Bit) :
    ((1 : ℝ) / ((M₁ * M₂ * M₃ : ℕ) : ℝ)) *
      ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃, ∑ y : Fin n → Fin 2 × Fin 2 × Fin 2,
        (if cosetDec1Of hM1_pos ε_jt r₁ G E (fun t => (y t).1) ≠ m₁ ∨
            cosetDec2Of hM2_pos embed₂ r₂ G (fun t => (y t).2.1) ≠ m₂ ∨
            cosetDec3Of hM3_pos pad₃ r₃ G (fun t => (y t).2.2) ≠ m₃
         then (W3.power n).trans (cosetEncOf embed₂ pad₃ G E m₁ m₂ m₃) y else 0) ≤
    (((1 : ℝ) / ((M₁ * M₂ * M₃ : ℕ) : ℝ)) *
      ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃, ∑ y₁ : Fin n → Bit,
        bernPowProb δ₁ (y₁ - (linCode G (embed₂ m₂ + pad₃ m₃) + E m₁)) *
          (if cosetStep1 G r₁ y₁ ≠ y₁ - linCode G (embed₂ m₂ + pad₃ m₃) then (1 : ℝ) else 0)) +
    dmcAvgError cosetW1 n M₁ E (jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E) +
    (((1 : ℝ) / (M₂ : ℝ)) *
      ∑ m₂ : Fin M₂, ∑ y₂ : Fin n → Bit,
        bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) *
          (if cosetDec2Of hM2_pos embed₂ r₂ G y₂ ≠ m₂ then (1 : ℝ) else 0)) +
    (((1 : ℝ) / ((M₁ * M₃ : ℕ) : ℝ)) *
      ∑ m₁ : Fin M₁, ∑ m₃ : Fin M₃, ∑ y₃ : Fin n → Bit,
        bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) *
          (if cosetDec3Of hM3_pos pad₃ r₃ G y₃ ≠ m₃ then (1 : ℝ) else 0)) := by
  let dec₁ := cosetDec1Of hM1_pos ε_jt r₁ G E
  let dec₂ := cosetDec2Of hM2_pos embed₂ r₂ G
  let dec₃ := cosetDec3Of hM3_pos pad₃ r₃ G
  have hinner : ∀ m₁ m₂ m₃,
      (∑ y : Fin n → Fin 2 × Fin 2 × Fin 2,
        if dec₁ (fun t => (y t).1) ≠ m₁ ∨ dec₂ (fun t => (y t).2.1) ≠ m₂ ∨ dec₃ (fun t => (y t).2.2) ≠ m₃
        then (W3.power n).trans (cosetEncOf embed₂ pad₃ G E m₁ m₂ m₃) y else 0) ≤
      (∑ y₁ : Fin n → Bit,
        bernPowProb δ₁ (y₁ - (linCode G (embed₂ m₂ + pad₃ m₃) + E m₁)) *
          (if cosetStep1 G r₁ y₁ ≠ y₁ - linCode G (embed₂ m₂ + pad₃ m₃) then (1 : ℝ) else 0)) +
      (∑ z₁ : Fin n → Bit,
        bernPowProb δ₁ (z₁ - E m₁) *
          (if jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E z₁ ≠ m₁ then (1 : ℝ) else 0)) +
      (∑ y₂ : Fin n → Bit,
        bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) * (if dec₂ y₂ ≠ m₂ then (1 : ℝ) else 0)) +
      (∑ y₃ : Fin n → Bit,
        bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) * (if dec₃ y₃ ≠ m₃ then (1 : ℝ) else 0)) :=
    fun m₁ m₂ m₃ => by
      rw [Fintype.sum_equiv (tripleVecEquiv n) _
        (fun p : (Fin n → Bit) × (Fin n → Bit) × (Fin n → Bit) =>
          if dec₁ p.1 ≠ m₁ ∨ dec₂ p.2.1 ≠ m₂ ∨ dec₃ p.2.2 ≠ m₃ then
            bernPowProb δ₁ (p.1 - (linCode G (embed₂ m₂ + pad₃ m₃) + E m₁)) *
            bernPowProb δ₂ (p.2.1 - linCode G (embed₂ m₂)) *
            bernPowProb δ₂ (p.2.2 - (linCode G (pad₃ m₃) + E m₁))
          else 0)
        (fun y => by
          have htr := W3_power_trans_bit (linCode G (embed₂ m₂)) (linCode G (pad₃ m₃) + E m₁) y
          have hadd : linCode G (embed₂ m₂) + (linCode G (pad₃ m₃) + E m₁) =
              linCode G (embed₂ m₂ + pad₃ m₃) + E m₁ := by
            rw [linCode_add, add_assoc]
          rw [hadd] at htr
          change (if dec₁ (fun t => (y t).1) ≠ m₁ ∨ dec₂ (fun t => (y t).2.1) ≠ m₂ ∨
              dec₃ (fun t => (y t).2.2) ≠ m₃ then
              (W3.power n).trans (cosetEncOf embed₂ pad₃ G E m₁ m₂ m₃) y else 0) = _
          unfold cosetEncOf
          rw [htr]; rfl)]
      let u₀ := embed₂ m₂ + pad₃ m₃
      have hpt : ∀ p : (Fin n → Bit) × (Fin n → Bit) × (Fin n → Bit),
          (if dec₁ p.1 ≠ m₁ ∨ dec₂ p.2.1 ≠ m₂ ∨ dec₃ p.2.2 ≠ m₃ then
            bernPowProb δ₁ (p.1 - (linCode G u₀ + E m₁)) *
            bernPowProb δ₂ (p.2.1 - linCode G (embed₂ m₂)) *
            bernPowProb δ₂ (p.2.2 - (linCode G (pad₃ m₃) + E m₁))
          else 0) ≤
          bernPowProb δ₁ (p.1 - (linCode G u₀ + E m₁)) *
            bernPowProb δ₂ (p.2.1 - linCode G (embed₂ m₂)) *
            bernPowProb δ₂ (p.2.2 - (linCode G (pad₃ m₃) + E m₁)) *
            ((if cosetStep1 G r₁ p.1 ≠ p.1 - linCode G u₀ then (1 : ℝ) else 0) +
             (if jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E (p.1 - linCode G u₀) ≠ m₁ then (1 : ℝ) else 0) +
             (if dec₂ p.2.1 ≠ m₂ then (1 : ℝ) else 0) +
             (if dec₃ p.2.2 ≠ m₃ then (1 : ℝ) else 0)) := fun ⟨y₁, y₂, y₃⟩ => by
        have hp_nn : 0 ≤ bernPowProb δ₁ (y₁ - (linCode G u₀ + E m₁)) *
            bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) *
            bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) :=
          mul_nonneg (mul_nonneg (bernPowProb_nonneg δ₁_pos.le (by linarith [δ₁_lt_half]) _)
            (bernPowProb_nonneg δ₂_pos.le (by linarith [δ₂_lt_half]) _))
            (bernPowProb_nonneg δ₂_pos.le (by linarith [δ₂_lt_half]) _)
        have hind : (if dec₁ y₁ ≠ m₁ ∨ dec₂ y₂ ≠ m₂ ∨ dec₃ y₃ ≠ m₃ then (1 : ℝ) else 0) ≤
            (if cosetStep1 G r₁ y₁ ≠ y₁ - linCode G u₀ then (1 : ℝ) else 0) +
            (if jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E (y₁ - linCode G u₀) ≠ m₁ then (1 : ℝ) else 0) +
            (if dec₂ y₂ ≠ m₂ then (1 : ℝ) else 0) +
            (if dec₃ y₃ ≠ m₃ then (1 : ℝ) else 0) := by
          by_cases h1a : cosetStep1 G r₁ y₁ = y₁ - linCode G u₀
          · have hdec1_eq : dec₁ y₁ =
                jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E (y₁ - linCode G u₀) := by
              change jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E (cosetStep1 G r₁ y₁) = _
              rw [h1a]
            rw [hdec1_eq]
            by_cases ha : jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E (y₁ - linCode G u₀) = m₁ <;>
            by_cases hb : dec₂ y₂ = m₂ <;>
            by_cases hc : dec₃ y₃ = m₃ <;>
            simp [h1a, ha, hb, hc]
          · simp only [h1a, ne_eq, not_false_eq_true, ↓reduceIte]
            split_ifs <;> norm_num
        have hmul := mul_le_mul_of_nonneg_left hind hp_nn
        by_cases h : dec₁ y₁ ≠ m₁ ∨ dec₂ y₂ ≠ m₂ ∨ dec₃ y₃ ≠ m₃
        · simpa [h] using hmul
        · simpa [h] using hmul
      refine le_trans (Finset.sum_le_sum fun p _ => hpt p) ?_
      have hshift_sum : ∀ (p : ℝ) (c : Fin n → Bit),
          ∑ y : Fin n → Bit, bernPowProb p (y - c) = 1 := fun p c => by
        rw [Fintype.sum_equiv (Equiv.subRight c) (fun y => bernPowProb p (y - c))
          (fun z => bernPowProb p z) (fun _ => rfl)]
        exact sum_bernPowProb p n
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hS1a : ∑ p : (Fin n → Bit) × (Fin n → Bit) × (Fin n → Bit),
            bernPowProb δ₁ (p.1 - (linCode G u₀ + E m₁)) *
            bernPowProb δ₂ (p.2.1 - linCode G (embed₂ m₂)) *
            bernPowProb δ₂ (p.2.2 - (linCode G (pad₃ m₃) + E m₁)) *
            (if cosetStep1 G r₁ p.1 ≠ p.1 - linCode G u₀ then (1 : ℝ) else 0) =
          ∑ y₁ : Fin n → Bit, bernPowProb δ₁ (y₁ - (linCode G u₀ + E m₁)) *
            (if cosetStep1 G r₁ y₁ ≠ y₁ - linCode G u₀ then (1 : ℝ) else 0) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Fintype.sum_prod_type]
        have h1 : ∀ y₂ : Fin n → Bit,
            (∑ y₃ : Fin n → Bit,
              bernPowProb δ₁ (y₁ - (linCode G u₀ + E m₁)) *
              bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) *
              bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) *
              (if cosetStep1 G r₁ y₁ ≠ y₁ - linCode G u₀ then (1 : ℝ) else 0)) =
            bernPowProb δ₁ (y₁ - (linCode G u₀ + E m₁)) *
              (if cosetStep1 G r₁ y₁ ≠ y₁ - linCode G u₀ then (1 : ℝ) else 0) *
              bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) := fun y₂ => by
          have hrew : ∀ y₃ : Fin n → Bit,
              bernPowProb δ₁ (y₁ - (linCode G u₀ + E m₁)) *
              bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) *
              bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) *
              (if cosetStep1 G r₁ y₁ ≠ y₁ - linCode G u₀ then (1 : ℝ) else 0) =
              (bernPowProb δ₁ (y₁ - (linCode G u₀ + E m₁)) *
                (if cosetStep1 G r₁ y₁ ≠ y₁ - linCode G u₀ then (1 : ℝ) else 0) *
                bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂))) *
              bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) := fun _ => by ring
          simp_rw [hrew, ← Finset.mul_sum, hshift_sum, mul_one]
        simp_rw [h1, ← Finset.mul_sum, hshift_sum, mul_one]
      have hS1b : ∑ p : (Fin n → Bit) × (Fin n → Bit) × (Fin n → Bit),
            bernPowProb δ₁ (p.1 - (linCode G u₀ + E m₁)) *
            bernPowProb δ₂ (p.2.1 - linCode G (embed₂ m₂)) *
            bernPowProb δ₂ (p.2.2 - (linCode G (pad₃ m₃) + E m₁)) *
            (if jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E (p.1 - linCode G u₀) ≠ m₁ then (1 : ℝ) else 0) =
          ∑ z₁ : Fin n → Bit, bernPowProb δ₁ (z₁ - E m₁) *
            (if jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E z₁ ≠ m₁ then (1 : ℝ) else 0) := by
        rw [Fintype.sum_prod_type]
        have hstep : ∀ y₁ : Fin n → Bit,
            (∑ p23 : (Fin n → Bit) × (Fin n → Bit),
              bernPowProb δ₁ (y₁ - (linCode G u₀ + E m₁)) *
              bernPowProb δ₂ (p23.1 - linCode G (embed₂ m₂)) *
              bernPowProb δ₂ (p23.2 - (linCode G (pad₃ m₃) + E m₁)) *
              (if jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E (y₁ - linCode G u₀) ≠ m₁ then (1 : ℝ) else 0)) =
            bernPowProb δ₁ ((y₁ - linCode G u₀) - E m₁) *
              (if jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E (y₁ - linCode G u₀) ≠ m₁ then (1 : ℝ) else 0) := fun y₁ => by
          rw [Fintype.sum_prod_type]
          have hsub : y₁ - (linCode G u₀ + E m₁) = (y₁ - linCode G u₀) - E m₁ := sub_add_eq_sub_sub _ _ _
          rw [hsub]
          have h1 : ∀ y₂ : Fin n → Bit,
              (∑ y₃ : Fin n → Bit,
                bernPowProb δ₁ ((y₁ - linCode G u₀) - E m₁) *
                bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) *
                bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) *
                (if jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E (y₁ - linCode G u₀) ≠ m₁ then (1 : ℝ) else 0)) =
              bernPowProb δ₁ ((y₁ - linCode G u₀) - E m₁) *
                (if jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E (y₁ - linCode G u₀) ≠ m₁ then (1 : ℝ) else 0) *
                bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) := fun y₂ => by
            have hrew : ∀ y₃ : Fin n → Bit,
                bernPowProb δ₁ ((y₁ - linCode G u₀) - E m₁) *
                bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) *
                bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) *
                (if jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E (y₁ - linCode G u₀) ≠ m₁ then (1 : ℝ) else 0) =
                (bernPowProb δ₁ ((y₁ - linCode G u₀) - E m₁) *
                  (if jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E (y₁ - linCode G u₀) ≠ m₁ then (1 : ℝ) else 0) *
                  bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂))) *
                bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) := fun _ => by ring
            simp_rw [hrew, ← Finset.mul_sum, hshift_sum, mul_one]
          simp_rw [h1, ← Finset.mul_sum, hshift_sum, mul_one]
        simp_rw [hstep]
        exact Fintype.sum_equiv (Equiv.subRight (linCode G u₀)) _ _ (fun _ => rfl)
      have hS2 : ∑ p : (Fin n → Bit) × (Fin n → Bit) × (Fin n → Bit),
            bernPowProb δ₁ (p.1 - (linCode G u₀ + E m₁)) *
            bernPowProb δ₂ (p.2.1 - linCode G (embed₂ m₂)) *
            bernPowProb δ₂ (p.2.2 - (linCode G (pad₃ m₃) + E m₁)) *
            (if dec₂ p.2.1 ≠ m₂ then (1 : ℝ) else 0) =
          ∑ y₂ : Fin n → Bit, bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) *
            (if dec₂ y₂ ≠ m₂ then (1 : ℝ) else 0) := by
        rw [Fintype.sum_prod_type]
        have hstep : ∀ y₁ : Fin n → Bit,
            (∑ p23 : (Fin n → Bit) × (Fin n → Bit),
              bernPowProb δ₁ (y₁ - (linCode G u₀ + E m₁)) *
              bernPowProb δ₂ (p23.1 - linCode G (embed₂ m₂)) *
              bernPowProb δ₂ (p23.2 - (linCode G (pad₃ m₃) + E m₁)) *
              (if dec₂ p23.1 ≠ m₂ then (1 : ℝ) else 0)) =
            bernPowProb δ₁ (y₁ - (linCode G u₀ + E m₁)) *
              (∑ y₂ : Fin n → Bit, bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) *
                (if dec₂ y₂ ≠ m₂ then (1 : ℝ) else 0)) := fun y₁ => by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₂ _ => ?_
          have hrew : ∀ y₃ : Fin n → Bit,
              bernPowProb δ₁ (y₁ - (linCode G u₀ + E m₁)) *
              bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) *
              bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) *
              (if dec₂ y₂ ≠ m₂ then (1 : ℝ) else 0) =
              (bernPowProb δ₁ (y₁ - (linCode G u₀ + E m₁)) *
                (bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) *
                  (if dec₂ y₂ ≠ m₂ then (1 : ℝ) else 0))) *
              bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) := fun _ => by ring
          simp_rw [hrew, ← Finset.mul_sum, hshift_sum, mul_one]
        simp_rw [hstep, ← Finset.sum_mul, hshift_sum, one_mul]
      have hS3 : ∑ p : (Fin n → Bit) × (Fin n → Bit) × (Fin n → Bit),
            bernPowProb δ₁ (p.1 - (linCode G u₀ + E m₁)) *
            bernPowProb δ₂ (p.2.1 - linCode G (embed₂ m₂)) *
            bernPowProb δ₂ (p.2.2 - (linCode G (pad₃ m₃) + E m₁)) *
            (if dec₃ p.2.2 ≠ m₃ then (1 : ℝ) else 0) =
          ∑ y₃ : Fin n → Bit, bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) *
            (if dec₃ y₃ ≠ m₃ then (1 : ℝ) else 0) := by
        rw [Fintype.sum_prod_type]
        have hstep : ∀ y₁ : Fin n → Bit,
            (∑ p23 : (Fin n → Bit) × (Fin n → Bit),
              bernPowProb δ₁ (y₁ - (linCode G u₀ + E m₁)) *
              bernPowProb δ₂ (p23.1 - linCode G (embed₂ m₂)) *
              bernPowProb δ₂ (p23.2 - (linCode G (pad₃ m₃) + E m₁)) *
              (if dec₃ p23.2 ≠ m₃ then (1 : ℝ) else 0)) =
            bernPowProb δ₁ (y₁ - (linCode G u₀ + E m₁)) *
              (∑ y₃ : Fin n → Bit, bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) *
                (if dec₃ y₃ ≠ m₃ then (1 : ℝ) else 0)) := fun y₁ => by
          rw [Fintype.sum_prod_type]
          have h1 : ∀ y₂ : Fin n → Bit,
              (∑ y₃ : Fin n → Bit,
                bernPowProb δ₁ (y₁ - (linCode G u₀ + E m₁)) *
                bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) *
                bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) *
                (if dec₃ y₃ ≠ m₃ then (1 : ℝ) else 0)) =
              (bernPowProb δ₁ (y₁ - (linCode G u₀ + E m₁)) *
                (∑ y₃ : Fin n → Bit, bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) *
                  (if dec₃ y₃ ≠ m₃ then (1 : ℝ) else 0))) *
              bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) := fun y₂ => by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y₃ _ => by ring
          simp_rw [h1, ← Finset.mul_sum, hshift_sum, mul_one]
        simp_rw [hstep, ← Finset.sum_mul, hshift_sum, one_mul]
      rw [hS1a, hS1b, hS2, hS3]
  have hsum_le :
      (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃,
        ∑ y : Fin n → Fin 2 × Fin 2 × Fin 2,
          if dec₁ (fun t => (y t).1) ≠ m₁ ∨ dec₂ (fun t => (y t).2.1) ≠ m₂ ∨ dec₃ (fun t => (y t).2.2) ≠ m₃
          then (W3.power n).trans (cosetEncOf embed₂ pad₃ G E m₁ m₂ m₃) y else 0) ≤
      (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃, ∑ y₁ : Fin n → Bit,
        bernPowProb δ₁ (y₁ - (linCode G (embed₂ m₂ + pad₃ m₃) + E m₁)) *
          (if cosetStep1 G r₁ y₁ ≠ y₁ - linCode G (embed₂ m₂ + pad₃ m₃) then (1 : ℝ) else 0)) +
      ((M₂ * M₃ : ℕ) : ℝ) * (∑ m₁ : Fin M₁, ∑ z₁ : Fin n → Bit,
        bernPowProb δ₁ (z₁ - E m₁) *
          (if jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E z₁ ≠ m₁ then (1 : ℝ) else 0)) +
      ((M₁ * M₃ : ℕ) : ℝ) * (∑ m₂ : Fin M₂, ∑ y₂ : Fin n → Bit,
        bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) * (if dec₂ y₂ ≠ m₂ then (1 : ℝ) else 0)) +
      (M₂ : ℝ) * (∑ m₁ : Fin M₁, ∑ m₃ : Fin M₃, ∑ y₃ : Fin n → Bit,
        bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) * (if dec₃ y₃ ≠ m₃ then (1 : ℝ) else 0)) := by
    have h0 := Finset.sum_le_sum (s := Finset.univ) fun m₁ _ =>
      Finset.sum_le_sum (s := Finset.univ) fun m₂ _ =>
        Finset.sum_le_sum (s := Finset.univ) fun m₃ _ => hinner m₁ m₂ m₃
    simp_rw [Finset.sum_add_distrib] at h0
    have h1b : (∑ m₁ : Fin M₁, ∑ _m₂ : Fin M₂, ∑ _m₃ : Fin M₃, ∑ z₁ : Fin n → Bit,
          bernPowProb δ₁ (z₁ - E m₁) *
            (if jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E z₁ ≠ m₁ then (1 : ℝ) else 0)) =
        ((M₂ * M₃ : ℕ) : ℝ) * (∑ m₁ : Fin M₁, ∑ z₁ : Fin n → Bit,
          bernPowProb δ₁ (z₁ - E m₁) *
            (if jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E z₁ ≠ m₁ then (1 : ℝ) else 0)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, Nat.cast_mul, mul_assoc]
    have h2 : (∑ _m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ _m₃ : Fin M₃, ∑ y₂ : Fin n → Bit,
          bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) * (if dec₂ y₂ ≠ m₂ then (1 : ℝ) else 0)) =
        ((M₁ * M₃ : ℕ) : ℝ) * (∑ m₂ : Fin M₂, ∑ y₂ : Fin n → Bit,
          bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) * (if dec₂ y₂ ≠ m₂ then (1 : ℝ) else 0)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, Nat.cast_mul, mul_assoc]
    have h3 : (∑ m₁ : Fin M₁, ∑ _m₂ : Fin M₂, ∑ m₃ : Fin M₃, ∑ y₃ : Fin n → Bit,
          bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) * (if dec₃ y₃ ≠ m₃ then (1 : ℝ) else 0)) =
        (M₂ : ℝ) * (∑ m₁ : Fin M₁, ∑ m₃ : Fin M₃, ∑ y₃ : Fin n → Bit,
          bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) * (if dec₃ y₃ ≠ m₃ then (1 : ℝ) else 0)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [h1b, h2, h3] at h0
    exact h0
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / ((M₁ * M₂ * M₃ : ℕ) : ℝ))
  have hM1ne : (M₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM1_pos).ne'
  have hM2ne : (M₂ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM2_pos).ne'
  have hM3ne : (M₃ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM3_pos).ne'
  have h1b_eq : ((1 : ℝ) / ((M₁ * M₂ * M₃ : ℕ) : ℝ)) *
      (((M₂ * M₃ : ℕ) : ℝ) * (∑ m₁ : Fin M₁, ∑ z₁ : Fin n → Bit,
        bernPowProb δ₁ (z₁ - E m₁) *
          (if jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E z₁ ≠ m₁ then (1 : ℝ) else 0))) =
      dmcAvgError cosetW1 n M₁ E (jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E) := by
    unfold dmcAvgError
    simp only [hM1_pos.ne', ↓reduceIte]
    have hsum_eq : (∑ m₁ : Fin M₁, ∑ z₁ : Fin n → Bit,
          bernPowProb δ₁ (z₁ - E m₁) *
            (if jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E z₁ ≠ m₁ then (1 : ℝ) else 0)) =
        ∑ m₁ : Fin M₁, ∑ z₁ : Fin n → Bit,
          if jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E z₁ ≠ m₁ then
            (cosetW1.power n).trans (E m₁) z₁ else 0 := by
      refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun z₁ _ => ?_
      rw [cosetW1, bscDMC_power_trans]
      split_ifs <;> ring
    rw [hsum_eq]
    push_cast
    field_simp [hM1ne, hM2ne, hM3ne]
  have h2_eq : ((1 : ℝ) / ((M₁ * M₂ * M₃ : ℕ) : ℝ)) *
      (((M₁ * M₃ : ℕ) : ℝ) * (∑ m₂ : Fin M₂, ∑ y₂ : Fin n → Bit,
        bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) * (if dec₂ y₂ ≠ m₂ then (1 : ℝ) else 0))) =
      ((1 : ℝ) / (M₂ : ℝ)) * (∑ m₂ : Fin M₂, ∑ y₂ : Fin n → Bit,
        bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) * (if dec₂ y₂ ≠ m₂ then (1 : ℝ) else 0)) := by
    push_cast; field_simp [hM1ne, hM2ne, hM3ne]
  have h3_eq : ((1 : ℝ) / ((M₁ * M₂ * M₃ : ℕ) : ℝ)) *
      ((M₂ : ℝ) * (∑ m₁ : Fin M₁, ∑ m₃ : Fin M₃, ∑ y₃ : Fin n → Bit,
        bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) * (if dec₃ y₃ ≠ m₃ then (1 : ℝ) else 0))) =
      ((1 : ℝ) / ((M₁ * M₃ : ℕ) : ℝ)) * (∑ m₁ : Fin M₁, ∑ m₃ : Fin M₃, ∑ y₃ : Fin n → Bit,
        bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) * (if dec₃ y₃ ≠ m₃ then (1 : ℝ) else 0)) := by
    push_cast; field_simp [hM1ne, hM2ne, hM3ne]
  linarith [hmul, h1b_eq, h2_eq, h3_eq]

private lemma coset_avg1a_le {n k₂ M₁ M₂ M₃ : ℕ}
    (hn_pos : 0 < n) (hM1_pos : 0 < M₁) (hM2_pos : 0 < M₂) (hM3_pos : 0 < M₃)
    {ε R₂ γ₁ : ℝ} (hε : 0 < ε) (hγ1_pos : 0 < γ₁)
    (hγ1_half : binaryConv τ δ₁ + γ₁ < 1 / 2)
    (hch1 : 2 / (ε * γ₁ ^ 2) ≤ (n : ℝ))
    (h2k2_le : ((2 : ℝ) ^ k₂) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R₂))
    (hcol1 : (2 : ℝ) ^ (-((n : ℝ) * (1 - R₂ - binaryEntropy (binaryConv τ δ₁ + γ₁)))) ≤ ε / 16)
    (embed₂ : Fin M₂ ↪ Fin k₂ → Bit) (pad₃ : Fin M₃ → Fin k₂ → Bit) :
    ∑ p : (Fin k₂ → Fin n → Bit) × (Fin M₁ → Fin n → Bit),
      cosetEnsW n k₂ M₁ p *
        (((1 : ℝ) / ((M₁ * M₂ * M₃ : ℕ) : ℝ)) *
          ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃, ∑ y₁ : Fin n → Bit,
            bernPowProb δ₁ (y₁ - (linCode p.1 (embed₂ m₂ + pad₃ m₃) + p.2 m₁)) *
              (if cosetStep1 p.1 (Nat.floor ((n : ℝ) * (binaryConv τ δ₁ + γ₁))) y₁ ≠
                  y₁ - linCode p.1 (embed₂ m₂ + pad₃ m₃) then (1 : ℝ) else 0)) ≤
      ε / 4 := by
  set r₁ := Nat.floor ((n : ℝ) * (binaryConv τ δ₁ + γ₁))
  have htd1_pos : 0 < binaryConv τ δ₁ := by unfold binaryConv τ δ₁; norm_num
  rw [Fintype.sum_prod_type]
  have hstep_m : ∀ (m₁ : Fin M₁) (m₂ : Fin M₂) (m₃ : Fin M₃),
      ∑ G : Fin k₂ → Fin n → Bit, ∑ E : Fin M₁ → Fin n → Bit,
        cosetEnsW n k₂ M₁ (G, E) * (∑ y₁ : Fin n → Bit,
          bernPowProb δ₁ (y₁ - (linCode G (embed₂ m₂ + pad₃ m₃) + E m₁)) *
            (if cosetStep1 G r₁ y₁ ≠ y₁ - linCode G (embed₂ m₂ + pad₃ m₃) then (1 : ℝ) else 0)) ≤
      ε / 4 := fun m₁ m₂ m₃ => by
    let u₀ := embed₂ m₂ + pad₃ m₃
    have hreind : ∀ (G : Fin k₂ → Fin n → Bit) (E : Fin M₁ → Fin n → Bit),
        (∑ y₁ : Fin n → Bit, bernPowProb δ₁ (y₁ - (linCode G u₀ + E m₁)) *
          (if cosetStep1 G r₁ y₁ ≠ y₁ - linCode G u₀ then (1 : ℝ) else 0)) ≤
        (∑ z : Fin n → Bit, bernPowProb δ₁ (z - E m₁) *
          (if r₁ < hammingWeight z then (1 : ℝ) else 0)) +
        ∑ u' ∈ Finset.univ.erase u₀, ∑ z : Fin n → Bit, bernPowProb δ₁ (z - E m₁) *
          (if hammingWeight (z + linCode G (u₀ - u')) ≤ r₁ then (1 : ℝ) else 0) := fun G E => by
      rw [Fintype.sum_equiv (Equiv.subRight (linCode G u₀))
        (fun y₁ => bernPowProb δ₁ (y₁ - (linCode G u₀ + E m₁)) *
          (if cosetStep1 G r₁ y₁ ≠ y₁ - linCode G u₀ then (1 : ℝ) else 0))
        (fun z => bernPowProb δ₁ (z - E m₁) *
          (if cosetStep1 G r₁ (z + linCode G u₀) ≠ z then (1 : ℝ) else 0))
        (fun y₁ => by simp only [Equiv.subRight_apply, sub_add_eq_sub_sub, sub_add_cancel])]
      have hle1 : ∀ z : Fin n → Bit,
          bernPowProb δ₁ (z - E m₁) *
            (if cosetStep1 G r₁ (z + linCode G u₀) ≠ z then (1 : ℝ) else 0) ≤
          bernPowProb δ₁ (z - E m₁) * (if r₁ < hammingWeight z then (1 : ℝ) else 0) +
          ∑ u' ∈ Finset.univ.erase u₀, bernPowProb δ₁ (z - E m₁) *
            (if hammingWeight (z + linCode G (u₀ - u')) ≤ r₁ then (1 : ℝ) else 0) := fun z => by
        have hc := cosetStep1_err_le G r₁ (z + linCode G u₀) u₀
        rw [add_sub_cancel_right] at hc
        have hrew : ∀ u' : Fin k₂ → Bit,
            (z + linCode G u₀) - linCode G u' = z + linCode G (u₀ - u') := fun u' => by
          rw [linCode_sub]; funext t; simp only [Pi.add_apply, Pi.sub_apply]; ring
        simp_rw [hrew] at hc
        have hmul := mul_le_mul_of_nonneg_left hc (bernPowProb_nonneg δ₁_pos.le (by linarith [δ₁_lt_half]) (z - E m₁))
        rwa [mul_add, Finset.mul_sum] at hmul
      refine le_trans (Finset.sum_le_sum fun z _ => hle1 z) ?_
      rw [Finset.sum_add_distrib, Finset.sum_comm]
    have hle_GE := Finset.sum_le_sum (s := Finset.univ) fun G _ =>
      Finset.sum_le_sum (s := Finset.univ) fun E _ =>
        mul_le_mul_of_nonneg_left (hreind G E) (cosetEnsW_nonneg n k₂ M₁ (G, E))
    simp_rw [mul_add, Finset.sum_add_distrib] at hle_GE
    have hmiss : (∑ G : Fin k₂ → Fin n → Bit, ∑ E : Fin M₁ → Fin n → Bit,
          cosetEnsW n k₂ M₁ (G, E) * (∑ z : Fin n → Bit, bernPowProb δ₁ (z - E m₁) *
            (if r₁ < hammingWeight z then (1 : ℝ) else 0))) ≤ ε / 8 := by
      have hG_out : (∑ G : Fin k₂ → Fin n → Bit, ∑ E : Fin M₁ → Fin n → Bit,
            cosetEnsW n k₂ M₁ (G, E) * (∑ z : Fin n → Bit, bernPowProb δ₁ (z - E m₁) *
              (if r₁ < hammingWeight z then (1 : ℝ) else 0))) =
          ∑ E : Fin M₁ → Fin n → Bit, codebookProb cosetPtau n M₁ E *
            (∑ z : Fin n → Bit, bernPowProb δ₁ (z - E m₁) *
              (if r₁ < hammingWeight z then (1 : ℝ) else 0)) := by
        dsimp only [cosetEnsW]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [Finset.sum_const, Finset.card_univ, card_genMat, nsmul_eq_mul]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (k₂ * n) := by positivity
        push_cast; field_simp [hpos.ne']
      rw [hG_out, coset_cb_marg n M₁ m₁ (fun e => ∑ z, bernPowProb δ₁ (z - e) * (if r₁ < hammingWeight z then 1 else 0))]
      have hconv : (∑ e : Fin n → Bit, bernPowProb τ e *
            (∑ z : Fin n → Bit, bernPowProb δ₁ (z - e) * (if r₁ < hammingWeight z then (1 : ℝ) else 0))) =
          ∑ z : Fin n → Bit, if r₁ < hammingWeight z then bernPowProb (binaryConv τ δ₁) z else 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hrew : ∀ e : Fin n → Bit,
            bernPowProb τ e * (bernPowProb δ₁ (z - e) * (if r₁ < hammingWeight z then (1 : ℝ) else 0)) =
            (bernPowProb τ e * bernPowProb δ₁ (z - e)) * (if r₁ < hammingWeight z then (1 : ℝ) else 0) :=
          fun _ => by ring
        simp_rw [hrew, ← Finset.sum_mul, sum_bernPowProb_conv]
        split_ifs <;> ring
      rw [hconv]
      exact coset_floor_tail hn_pos hε htd1_pos.le (by linarith) hγ1_pos hch1
    have hcoll : (∑ G : Fin k₂ → Fin n → Bit, ∑ E : Fin M₁ → Fin n → Bit,
          cosetEnsW n k₂ M₁ (G, E) * (∑ u' ∈ Finset.univ.erase u₀, ∑ z : Fin n → Bit,
            bernPowProb δ₁ (z - E m₁) * (if hammingWeight (z + linCode G (u₀ - u')) ≤ r₁ then (1 : ℝ) else 0))) ≤
        ε / 8 := by
      rw [Finset.sum_comm]
      have hE_fixed : ∀ E : Fin M₁ → Fin n → Bit,
          (∑ G : Fin k₂ → Fin n → Bit, cosetEnsW n k₂ M₁ (G, E) *
            (∑ u' ∈ Finset.univ.erase u₀, ∑ z : Fin n → Bit,
              bernPowProb δ₁ (z - E m₁) * (if hammingWeight (z + linCode G (u₀ - u')) ≤ r₁ then (1 : ℝ) else 0))) =
          codebookProb cosetPtau n M₁ E *
            (((Finset.univ.erase u₀).card : ℝ) * (((bitBall n r₁).card : ℝ) / (2 : ℝ) ^ n)) := fun E => by
        have hpull : ∀ G, cosetEnsW n k₂ M₁ (G, E) *
            (∑ u' ∈ Finset.univ.erase u₀, ∑ z : Fin n → Bit,
              bernPowProb δ₁ (z - E m₁) * (if hammingWeight (z + linCode G (u₀ - u')) ≤ r₁ then (1 : ℝ) else 0)) =
            codebookProb cosetPtau n M₁ E *
              (∑ u' ∈ Finset.univ.erase u₀, ∑ z : Fin n → Bit, bernPowProb δ₁ (z - E m₁) *
                (((1 : ℝ) / (2 : ℝ) ^ (k₂ * n)) *
                  (if hammingWeight (z + linCode G (u₀ - u')) ≤ r₁ then (1 : ℝ) else 0))) := fun G => by
          dsimp only [cosetEnsW]; rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u' _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by ring
        simp_rw [hpull, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        have hu_term : ∀ u' ∈ Finset.univ.erase u₀,
            (∑ G : Fin k₂ → Fin n → Bit, ∑ z : Fin n → Bit, bernPowProb δ₁ (z - E m₁) *
              (((1 : ℝ) / (2 : ℝ) ^ (k₂ * n)) *
                (if hammingWeight (z + linCode G (u₀ - u')) ≤ r₁ then (1 : ℝ) else 0))) =
            ((bitBall n r₁).card : ℝ) / (2 : ℝ) ^ n := fun u' hu' => by
          rw [Finset.sum_comm]
          have hne : u₀ - u' ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hu').symm
          have hz_term : ∀ z : Fin n → Bit,
              (∑ G : Fin k₂ → Fin n → Bit, bernPowProb δ₁ (z - E m₁) *
                (((1 : ℝ) / (2 : ℝ) ^ (k₂ * n)) *
                  (if hammingWeight (z + linCode G (u₀ - u')) ≤ r₁ then (1 : ℝ) else 0))) =
              bernPowProb δ₁ (z - E m₁) * (((bitBall n r₁).card : ℝ) / (2 : ℝ) ^ n) := fun z => by
            rw [← Finset.mul_sum, ← Finset.mul_sum, avg_linCode_weight_le hne z]
          simp_rw [hz_term, ← Finset.sum_mul]
          rw [Fintype.sum_equiv (Equiv.subRight (E m₁)) (fun z => bernPowProb δ₁ (z - E m₁))
            (fun w => bernPowProb δ₁ w) (fun _ => rfl),
            sum_bernPowProb, one_mul]
        rw [Finset.sum_congr rfl hu_term, Finset.sum_const, nsmul_eq_mul]
      simp_rw [hE_fixed, ← Finset.sum_mul, codebookProb_sum_one, one_mul]
      have hcard_u : ((Finset.univ.erase u₀).card : ℝ) ≤ (2 : ℝ) ^ k₂ := by
        have hle : (Finset.univ.erase u₀).card ≤ Fintype.card (Fin k₂ → Bit) :=
          Finset.card_le_univ _
        have hcf : Fintype.card (Fin k₂ → Bit) = 2 ^ k₂ := by
          simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
        rw [hcf] at hle
        exact_mod_cast hle
      have hball : ((bitBall n r₁).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEntropy (binaryConv τ δ₁ + γ₁)) :=
        bitBall_card_le_rpow (by linarith) hγ1_half.le
          (le_trans (Nat.floor_le (by positivity)) (by ring_nf; rfl))
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hrat : ((Finset.univ.erase u₀).card : ℝ) * (((bitBall n r₁).card : ℝ) / (2 : ℝ) ^ n) ≤
          2 * (2 : ℝ) ^ (-((n : ℝ) * (1 - R₂ - binaryEntropy (binaryConv τ δ₁ + γ₁)))) := by
        have h1 : ((Finset.univ.erase u₀).card : ℝ) * (((bitBall n r₁).card : ℝ) / (2 : ℝ) ^ n) ≤
            (2 * (2 : ℝ) ^ ((n : ℝ) * R₂)) *
              ((2 : ℝ) ^ ((n : ℝ) * binaryEntropy (binaryConv τ δ₁ + γ₁)) / (2 : ℝ) ^ n) :=
          mul_le_mul (le_trans hcard_u h2k2_le) (div_le_div_of_nonneg_right hball h2n_pos.le)
            (by positivity) (by positivity)
        have h2 : (2 * (2 : ℝ) ^ ((n : ℝ) * R₂)) *
              ((2 : ℝ) ^ ((n : ℝ) * binaryEntropy (binaryConv τ δ₁ + γ₁)) / (2 : ℝ) ^ n) =
            2 * (2 : ℝ) ^ (-((n : ℝ) * (1 - R₂ - binaryEntropy (binaryConv τ δ₁ + γ₁)))) := by
          rw [← Real.rpow_natCast 2 n, div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 2; ring
        linarith
      linarith
    linarith
  have hpull : (∑ G : Fin k₂ → Fin n → Bit, ∑ E : Fin M₁ → Fin n → Bit,
        cosetEnsW n k₂ M₁ (G, E) *
          (((1 : ℝ) / ((M₁ * M₂ * M₃ : ℕ) : ℝ)) *
            ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃, ∑ y₁ : Fin n → Bit,
              bernPowProb δ₁ (y₁ - (linCode G (embed₂ m₂ + pad₃ m₃) + E m₁)) *
                (if cosetStep1 G r₁ y₁ ≠ y₁ - linCode G (embed₂ m₂ + pad₃ m₃) then (1 : ℝ) else 0))) =
      ((1 : ℝ) / ((M₁ * M₂ * M₃ : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃,
          ∑ G : Fin k₂ → Fin n → Bit, ∑ E : Fin M₁ → Fin n → Bit,
            cosetEnsW n k₂ M₁ (G, E) * (∑ y₁ : Fin n → Bit,
              bernPowProb δ₁ (y₁ - (linCode G (embed₂ m₂ + pad₃ m₃) + E m₁)) *
                (if cosetStep1 G r₁ y₁ ≠ y₁ - linCode G (embed₂ m₂ + pad₃ m₃) then (1 : ℝ) else 0)) := by
    simp_rw [← mul_assoc, mul_comm (cosetEnsW n k₂ M₁ _) ((1 : ℝ) / _), mul_assoc, ← Finset.mul_sum]
    congr 1
    have hpush : ∀ G E,
        cosetEnsW n k₂ M₁ (G, E) *
          (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃, ∑ y₁ : Fin n → Bit,
            bernPowProb δ₁ (y₁ - (linCode G (embed₂ m₂ + pad₃ m₃) + E m₁)) *
              (if cosetStep1 G r₁ y₁ ≠ y₁ - linCode G (embed₂ m₂ + pad₃ m₃) then (1 : ℝ) else 0)) =
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃,
          cosetEnsW n k₂ M₁ (G, E) * (∑ y₁ : Fin n → Bit,
            bernPowProb δ₁ (y₁ - (linCode G (embed₂ m₂ + pad₃ m₃) + E m₁)) *
              (if cosetStep1 G r₁ y₁ ≠ y₁ - linCode G (embed₂ m₂ + pad₃ m₃) then (1 : ℝ) else 0)) := fun G E => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hpush]
    exact sum_comm_2_3 fun G E m₁ m₂ m₃ =>
      cosetEnsW n k₂ M₁ (G, E) * (∑ y₁ : Fin n → Bit,
        bernPowProb δ₁ (y₁ - (linCode G (embed₂ m₂ + pad₃ m₃) + E m₁)) *
          (if cosetStep1 G r₁ y₁ ≠ y₁ - linCode G (embed₂ m₂ + pad₃ m₃) then (1 : ℝ) else 0))
  rw [hpull]
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun m₁ _ =>
    Finset.sum_le_sum (s := Finset.univ) fun m₂ _ =>
      Finset.sum_le_sum (s := Finset.univ) fun m₃ _ => hstep_m m₁ m₂ m₃
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / ((M₁ * M₂ * M₃ : ℕ) : ℝ))
  have hM1ne : (M₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM1_pos).ne'
  have hM2ne : (M₂ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM2_pos).ne'
  have hM3ne : (M₃ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM3_pos).ne'
  have hsimp : ((1 : ℝ) / ((M₁ * M₂ * M₃ : ℕ) : ℝ)) * ((M₁ : ℝ) * ((M₂ : ℝ) * ((M₃ : ℝ) * (ε / 4)))) = ε / 4 := by
    push_cast; field_simp [hM1ne, hM2ne, hM3ne]
  linarith

private lemma coset_avg2_le {n k₂ M₁ M₂ : ℕ}
    (hn_pos : 0 < n) (hM2_pos : 0 < M₂)
    {ε R₂ γ₂ : ℝ} (hε : 0 < ε) (hγ2_pos : 0 < γ₂)
    (hγ2_half : δ₂ + γ₂ < 1 / 2)
    (hch2 : 2 / (ε * γ₂ ^ 2) ≤ (n : ℝ))
    (hM2_sub : ((M₂ - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂))
    (hcol2 : (2 : ℝ) ^ (-((n : ℝ) * (1 - R₂ - binaryEntropy (δ₂ + γ₂)))) ≤ ε / 8)
    (embed₂ : Fin M₂ ↪ Fin k₂ → Bit) :
    ∑ p : (Fin k₂ → Fin n → Bit) × (Fin M₁ → Fin n → Bit),
      cosetEnsW n k₂ M₁ p *
        (((1 : ℝ) / (M₂ : ℝ)) *
          ∑ m₂ : Fin M₂, ∑ y₂ : Fin n → Bit,
            bernPowProb δ₂ (y₂ - linCode p.1 (embed₂ m₂)) *
              (if cosetDec2Of hM2_pos embed₂ (Nat.floor ((n : ℝ) * (δ₂ + γ₂))) p.1 y₂ ≠ m₂ then (1 : ℝ) else 0)) ≤
      ε / 4 := by
  set r₂ := Nat.floor ((n : ℝ) * (δ₂ + γ₂))
  let err2 : (Fin k₂ → Fin n → Bit) → ℝ := fun G =>
    ((1 : ℝ) / (M₂ : ℝ)) *
      ∑ m₂ : Fin M₂, ∑ y₂ : Fin n → Bit,
        bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) *
          (if cosetDec2Of hM2_pos embed₂ r₂ G y₂ ≠ m₂ then (1 : ℝ) else 0)
  rw [Fintype.sum_prod_type]
  have hE_out : (∑ G : Fin k₂ → Fin n → Bit, ∑ E : Fin M₁ → Fin n → Bit,
        cosetEnsW n k₂ M₁ (G, E) * err2 G) =
      ((1 : ℝ) / ((2 : ℝ) ^ (k₂ * n))) * ∑ G : Fin k₂ → Fin n → Bit, err2 G := by
    dsimp only [cosetEnsW]
    have hG_inner : ∀ G : Fin k₂ → Fin n → Bit,
        (∑ E : Fin M₁ → Fin n → Bit, ((1 : ℝ) / ((2 : ℝ) ^ (k₂ * n))) * codebookProb cosetPtau n M₁ E * err2 G) =
        ((1 : ℝ) / ((2 : ℝ) ^ (k₂ * n))) * err2 G := fun G => by
      have hrew : ∀ E : Fin M₁ → Fin n → Bit,
          ((1 : ℝ) / ((2 : ℝ) ^ (k₂ * n))) * codebookProb cosetPtau n M₁ E * err2 G =
          (((1 : ℝ) / ((2 : ℝ) ^ (k₂ * n))) * err2 G) * codebookProb cosetPtau n M₁ E := fun _ => by ring
      simp_rw [hrew, ← Finset.mul_sum, codebookProb_sum_one, mul_one]
    simp_rw [hG_inner, ← Finset.mul_sum]
  change ∑ G, ∑ E, cosetEnsW n k₂ M₁ (G, E) * err2 G ≤ ε / 4
  rw [hE_out]
  dsimp only [err2]
  rw [← Finset.mul_sum, mul_left_comm]
  have hstep_m2 : ∀ m₂ : Fin M₂,
      ((1 : ℝ) / ((2 : ℝ) ^ (k₂ * n))) *
        ∑ G : Fin k₂ → Fin n → Bit, ∑ y₂ : Fin n → Bit,
          bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) *
            (if cosetDec2Of hM2_pos embed₂ r₂ G y₂ ≠ m₂ then (1 : ℝ) else 0) ≤
      ε / 4 := fun m₂ => by
    have hreind : ∀ (G : Fin k₂ → Fin n → Bit),
        (∑ y₂ : Fin n → Bit, bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) *
          (if cosetDec2Of hM2_pos embed₂ r₂ G y₂ ≠ m₂ then (1 : ℝ) else 0)) ≤
        (∑ z : Fin n → Bit, if r₂ < hammingWeight z then bernPowProb δ₂ z else 0) +
        ∑ m₂' ∈ Finset.univ.erase m₂, ∑ z : Fin n → Bit, bernPowProb δ₂ z *
          (if hammingWeight (z + linCode G (embed₂ m₂ - embed₂ m₂')) ≤ r₂ then (1 : ℝ) else 0) := fun G => by
      rw [Fintype.sum_equiv (Equiv.subRight (linCode G (embed₂ m₂)))
        (fun y₂ => bernPowProb δ₂ (y₂ - linCode G (embed₂ m₂)) *
          (if cosetDec2Of hM2_pos embed₂ r₂ G y₂ ≠ m₂ then (1 : ℝ) else 0))
        (fun z => bernPowProb δ₂ z *
          (if cosetDec2Of hM2_pos embed₂ r₂ G (z + linCode G (embed₂ m₂)) ≠ m₂ then (1 : ℝ) else 0))
        (fun y₂ => by simp only [Equiv.subRight_apply, sub_add_cancel])]
      have hle1 : ∀ z : Fin n → Bit,
          bernPowProb δ₂ z * (if cosetDec2Of hM2_pos embed₂ r₂ G (z + linCode G (embed₂ m₂)) ≠ m₂ then (1 : ℝ) else 0) ≤
          (if r₂ < hammingWeight z then bernPowProb δ₂ z else 0) +
          ∑ m₂' ∈ Finset.univ.erase m₂, bernPowProb δ₂ z *
            (if hammingWeight (z + linCode G (embed₂ m₂ - embed₂ m₂')) ≤ r₂ then (1 : ℝ) else 0) := fun z => by
        have hc := bddDec_err_le hM2_pos (fun m => linCode G (embed₂ m)) r₂ (z + linCode G (embed₂ m₂)) m₂
        rw [add_sub_cancel_right] at hc
        have hrew : ∀ m₂' : Fin M₂,
            (z + linCode G (embed₂ m₂)) - linCode G (embed₂ m₂') =
            z + linCode G (embed₂ m₂ - embed₂ m₂') := fun m₂' => by
          rw [linCode_sub]; funext t; simp only [Pi.add_apply, Pi.sub_apply]; ring
        simp_rw [hrew] at hc
        have hmul := mul_le_mul_of_nonneg_left hc (bernPowProb_nonneg δ₂_pos.le (by linarith [δ₂_lt_half]) z)
        rw [mul_add, Finset.mul_sum] at hmul
        have hif : bernPowProb δ₂ z * (if r₂ < hammingWeight z then (1 : ℝ) else 0) =
            if r₂ < hammingWeight z then bernPowProb δ₂ z else 0 := by split_ifs <;> ring
        rwa [hif] at hmul
      refine le_trans (Finset.sum_le_sum fun z _ => hle1 z) ?_
      rw [Finset.sum_add_distrib, Finset.sum_comm]
    have hle_G := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun G _ => hreind G)
      (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (k₂ * n))
    rw [Finset.sum_add_distrib, mul_add] at hle_G
    have hmiss : ((1 : ℝ) / ((2 : ℝ) ^ (k₂ * n))) *
        ∑ _G : Fin k₂ → Fin n → Bit, ∑ z : Fin n → Bit,
          (if r₂ < hammingWeight z then bernPowProb δ₂ z else 0) ≤ ε / 8 := by
      simp only [Finset.sum_const, Finset.card_univ, card_genMat, nsmul_eq_mul]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (k₂ * n) := by positivity
      push_cast
      rw [← mul_assoc, one_div_mul_cancel hpos.ne', one_mul]
      exact coset_floor_tail hn_pos hε δ₂_pos.le (by linarith [δ₂_lt_half]) hγ2_pos hch2
    have hcoll : ((1 : ℝ) / ((2 : ℝ) ^ (k₂ * n))) *
        ∑ G : Fin k₂ → Fin n → Bit, ∑ m₂' ∈ Finset.univ.erase m₂, ∑ z : Fin n → Bit,
          bernPowProb δ₂ z *
            (if hammingWeight (z + linCode G (embed₂ m₂ - embed₂ m₂')) ≤ r₂ then (1 : ℝ) else 0) ≤ ε / 8 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      have hm2'_term : ∀ m₂' ∈ Finset.univ.erase m₂,
          ((1 : ℝ) / ((2 : ℝ) ^ (k₂ * n))) *
            ∑ G : Fin k₂ → Fin n → Bit, ∑ z : Fin n → Bit,
              bernPowProb δ₂ z *
                (if hammingWeight (z + linCode G (embed₂ m₂ - embed₂ m₂')) ≤ r₂ then (1 : ℝ) else 0) =
          ((bitBall n r₂).card : ℝ) / (2 : ℝ) ^ n := fun m₂' hm₂' => by
        rw [Finset.sum_comm, Finset.mul_sum]
        have hne : embed₂ m₂ - embed₂ m₂' ≠ 0 :=
          sub_ne_zero.mpr (fun heq => (Finset.ne_of_mem_erase hm₂').symm (embed₂.injective heq))
        have hz_term : ∀ z : Fin n → Bit,
            ((1 : ℝ) / ((2 : ℝ) ^ (k₂ * n))) *
              ∑ G : Fin k₂ → Fin n → Bit, bernPowProb δ₂ z *
                (if hammingWeight (z + linCode G (embed₂ m₂ - embed₂ m₂')) ≤ r₂ then (1 : ℝ) else 0) =
            bernPowProb δ₂ z * (((bitBall n r₂).card : ℝ) / (2 : ℝ) ^ n) := fun z => by
          rw [← Finset.mul_sum, mul_left_comm, avg_linCode_weight_le hne z]
        simp_rw [hz_term, ← Finset.sum_mul, sum_bernPowProb, one_mul]
      rw [Finset.sum_congr rfl hm2'_term, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ m₂), Finset.card_univ, Fintype.card_fin]
      have hball : ((bitBall n r₂).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEntropy (δ₂ + γ₂)) :=
        bitBall_card_le_rpow (by linarith [δ₂_pos]) hγ2_half.le
          (le_trans (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (by linarith [δ₂_pos]))) (by ring_nf; rfl))
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hrat : ((M₂ - 1 : ℕ) : ℝ) * (((bitBall n r₂).card : ℝ) / (2 : ℝ) ^ n) ≤
          (2 : ℝ) ^ (-((n : ℝ) * (1 - R₂ - binaryEntropy (δ₂ + γ₂)))) := by
        have h1 := mul_le_mul hM2_sub (div_le_div_of_nonneg_right hball h2n_pos.le)
          (by positivity) (by positivity)
        have h2 : (2 : ℝ) ^ ((n : ℝ) * R₂) * ((2 : ℝ) ^ ((n : ℝ) * binaryEntropy (δ₂ + γ₂)) / (2 : ℝ) ^ n) =
            (2 : ℝ) ^ (-((n : ℝ) * (1 - R₂ - binaryEntropy (δ₂ + γ₂)))) := by
          rw [← Real.rpow_natCast 2 n, div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        linarith
      exact le_trans hrat hcol2
    linarith
  rw [Finset.sum_comm, Finset.mul_sum]
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun m₂ _ => hstep_m2 m₂
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (M₂ : ℝ))
  have hM2ne : (M₂ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM2_pos).ne'
  have hsimp : (1 / (M₂ : ℝ)) * ((M₂ : ℝ) * (ε / 4)) = ε / 4 := by field_simp [hM2ne]
  linarith

private lemma coset_avg3_le {n k₂ M₁ M₃ : ℕ}
    (hn_pos : 0 < n) (hM1_pos : 0 < M₁) (hM3_pos : 0 < M₃)
    {ε R₃ γ₃ : ℝ} (hε : 0 < ε) (hγ3_pos : 0 < γ₃)
    (hγ3_half : binaryConv τ δ₂ + γ₃ < 1 / 2)
    (hch3 : 2 / (ε * γ₃ ^ 2) ≤ (n : ℝ))
    (hM3_sub : ((M₃ - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₃))
    (hcol3 : (2 : ℝ) ^ (-((n : ℝ) * (1 - R₃ - binaryEntropy (binaryConv τ δ₂ + γ₃)))) ≤ ε / 8)
    (pad₃ : Fin M₃ → Fin k₂ → Bit) (hpad3_inj : Function.Injective pad₃) :
    ∑ p : (Fin k₂ → Fin n → Bit) × (Fin M₁ → Fin n → Bit),
      cosetEnsW n k₂ M₁ p *
        (((1 : ℝ) / ((M₁ * M₃ : ℕ) : ℝ)) *
          ∑ m₁ : Fin M₁, ∑ m₃ : Fin M₃, ∑ y₃ : Fin n → Bit,
            bernPowProb δ₂ (y₃ - (linCode p.1 (pad₃ m₃) + p.2 m₁)) *
              (if cosetDec3Of hM3_pos pad₃ (Nat.floor ((n : ℝ) * (binaryConv τ δ₂ + γ₃))) p.1 y₃ ≠ m₃ then (1 : ℝ) else 0)) ≤
      ε / 4 := by
  set r₃ := Nat.floor ((n : ℝ) * (binaryConv τ δ₂ + γ₃))
  have htd2_pos : 0 < binaryConv τ δ₂ := by unfold binaryConv τ δ₂; norm_num
  rw [Fintype.sum_prod_type]
  have hstep_m : ∀ (m₁ : Fin M₁) (m₃ : Fin M₃),
      ∑ G : Fin k₂ → Fin n → Bit, ∑ E : Fin M₁ → Fin n → Bit,
        cosetEnsW n k₂ M₁ (G, E) * (∑ y₃ : Fin n → Bit,
          bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) *
            (if cosetDec3Of hM3_pos pad₃ r₃ G y₃ ≠ m₃ then (1 : ℝ) else 0)) ≤ ε / 4 := fun m₁ m₃ => by
    have hreind : ∀ (G : Fin k₂ → Fin n → Bit) (E : Fin M₁ → Fin n → Bit),
        (∑ y₃ : Fin n → Bit, bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) *
          (if cosetDec3Of hM3_pos pad₃ r₃ G y₃ ≠ m₃ then (1 : ℝ) else 0)) ≤
        (∑ z : Fin n → Bit, bernPowProb δ₂ (z - E m₁) * (if r₃ < hammingWeight z then (1 : ℝ) else 0)) +
        ∑ m₃' ∈ Finset.univ.erase m₃, ∑ z : Fin n → Bit, bernPowProb δ₂ (z - E m₁) *
          (if hammingWeight (z + linCode G (pad₃ m₃ - pad₃ m₃')) ≤ r₃ then (1 : ℝ) else 0) := fun G E => by
      rw [Fintype.sum_equiv (Equiv.subRight (linCode G (pad₃ m₃)))
        (fun y₃ => bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) *
          (if cosetDec3Of hM3_pos pad₃ r₃ G y₃ ≠ m₃ then (1 : ℝ) else 0))
        (fun z => bernPowProb δ₂ (z - E m₁) *
          (if cosetDec3Of hM3_pos pad₃ r₃ G (z + linCode G (pad₃ m₃)) ≠ m₃ then (1 : ℝ) else 0))
        (fun y₃ => by simp only [Equiv.subRight_apply, sub_add_eq_sub_sub, sub_add_cancel])]
      have hle1 : ∀ z : Fin n → Bit,
          bernPowProb δ₂ (z - E m₁) * (if cosetDec3Of hM3_pos pad₃ r₃ G (z + linCode G (pad₃ m₃)) ≠ m₃ then (1 : ℝ) else 0) ≤
          bernPowProb δ₂ (z - E m₁) * (if r₃ < hammingWeight z then (1 : ℝ) else 0) +
          ∑ m₃' ∈ Finset.univ.erase m₃, bernPowProb δ₂ (z - E m₁) *
            (if hammingWeight (z + linCode G (pad₃ m₃ - pad₃ m₃')) ≤ r₃ then (1 : ℝ) else 0) := fun z => by
        have hc := bddDec_err_le hM3_pos (fun m => linCode G (pad₃ m)) r₃ (z + linCode G (pad₃ m₃)) m₃
        rw [add_sub_cancel_right] at hc
        have hrew : ∀ m₃' : Fin M₃,
            (z + linCode G (pad₃ m₃)) - linCode G (pad₃ m₃') =
            z + linCode G (pad₃ m₃ - pad₃ m₃') := fun m₃' => by
          rw [linCode_sub]; funext t; simp only [Pi.add_apply, Pi.sub_apply]; ring
        simp_rw [hrew] at hc
        have hmul := mul_le_mul_of_nonneg_left hc (bernPowProb_nonneg δ₂_pos.le (by linarith [δ₂_lt_half]) (z - E m₁))
        rwa [mul_add, Finset.mul_sum] at hmul
      refine le_trans (Finset.sum_le_sum fun z _ => hle1 z) ?_
      rw [Finset.sum_add_distrib, Finset.sum_comm]
    have hle_GE := Finset.sum_le_sum (s := Finset.univ) fun G _ =>
      Finset.sum_le_sum (s := Finset.univ) fun E _ =>
        mul_le_mul_of_nonneg_left (hreind G E) (cosetEnsW_nonneg n k₂ M₁ (G, E))
    simp_rw [mul_add, Finset.sum_add_distrib] at hle_GE
    have hmiss : (∑ G : Fin k₂ → Fin n → Bit, ∑ E : Fin M₁ → Fin n → Bit,
          cosetEnsW n k₂ M₁ (G, E) * (∑ z : Fin n → Bit, bernPowProb δ₂ (z - E m₁) *
            (if r₃ < hammingWeight z then (1 : ℝ) else 0))) ≤ ε / 8 := by
      have hG_out : (∑ G : Fin k₂ → Fin n → Bit, ∑ E : Fin M₁ → Fin n → Bit,
            cosetEnsW n k₂ M₁ (G, E) * (∑ z : Fin n → Bit, bernPowProb δ₂ (z - E m₁) *
              (if r₃ < hammingWeight z then (1 : ℝ) else 0))) =
          ∑ E : Fin M₁ → Fin n → Bit, codebookProb cosetPtau n M₁ E *
            (∑ z : Fin n → Bit, bernPowProb δ₂ (z - E m₁) *
              (if r₃ < hammingWeight z then (1 : ℝ) else 0)) := by
        dsimp only [cosetEnsW]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [Finset.sum_const, Finset.card_univ, card_genMat, nsmul_eq_mul]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (k₂ * n) := by positivity
        push_cast; field_simp [hpos.ne']
      rw [hG_out, coset_cb_marg n M₁ m₁ (fun e => ∑ z, bernPowProb δ₂ (z - e) * (if r₃ < hammingWeight z then 1 else 0))]
      have hconv : (∑ e : Fin n → Bit, bernPowProb τ e *
            (∑ z : Fin n → Bit, bernPowProb δ₂ (z - e) * (if r₃ < hammingWeight z then (1 : ℝ) else 0))) =
          ∑ z : Fin n → Bit, if r₃ < hammingWeight z then bernPowProb (binaryConv τ δ₂) z else 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hrew : ∀ e : Fin n → Bit,
            bernPowProb τ e * (bernPowProb δ₂ (z - e) * (if r₃ < hammingWeight z then (1 : ℝ) else 0)) =
            (bernPowProb τ e * bernPowProb δ₂ (z - e)) * (if r₃ < hammingWeight z then (1 : ℝ) else 0) :=
          fun _ => by ring
        simp_rw [hrew, ← Finset.sum_mul, sum_bernPowProb_conv]
        split_ifs <;> ring
      rw [hconv]
      exact coset_floor_tail hn_pos hε htd2_pos.le (by linarith) hγ3_pos hch3
    have hcoll : (∑ G : Fin k₂ → Fin n → Bit, ∑ E : Fin M₁ → Fin n → Bit,
          cosetEnsW n k₂ M₁ (G, E) * (∑ m₃' ∈ Finset.univ.erase m₃, ∑ z : Fin n → Bit,
            bernPowProb δ₂ (z - E m₁) *
              (if hammingWeight (z + linCode G (pad₃ m₃ - pad₃ m₃')) ≤ r₃ then (1 : ℝ) else 0))) ≤ ε / 8 := by
      rw [Finset.sum_comm]
      have hE_fixed : ∀ E : Fin M₁ → Fin n → Bit,
          (∑ G : Fin k₂ → Fin n → Bit, cosetEnsW n k₂ M₁ (G, E) *
            (∑ m₃' ∈ Finset.univ.erase m₃, ∑ z : Fin n → Bit,
              bernPowProb δ₂ (z - E m₁) *
                (if hammingWeight (z + linCode G (pad₃ m₃ - pad₃ m₃')) ≤ r₃ then (1 : ℝ) else 0))) =
          codebookProb cosetPtau n M₁ E *
            (((M₃ - 1 : ℕ) : ℝ) * (((bitBall n r₃).card : ℝ) / (2 : ℝ) ^ n)) := fun E => by
        have hpull : ∀ G, cosetEnsW n k₂ M₁ (G, E) *
            (∑ m₃' ∈ Finset.univ.erase m₃, ∑ z : Fin n → Bit,
              bernPowProb δ₂ (z - E m₁) *
                (if hammingWeight (z + linCode G (pad₃ m₃ - pad₃ m₃')) ≤ r₃ then (1 : ℝ) else 0)) =
            codebookProb cosetPtau n M₁ E *
              (∑ m₃' ∈ Finset.univ.erase m₃, ∑ z : Fin n → Bit, bernPowProb δ₂ (z - E m₁) *
                (((1 : ℝ) / (2 : ℝ) ^ (k₂ * n)) *
                  (if hammingWeight (z + linCode G (pad₃ m₃ - pad₃ m₃')) ≤ r₃ then (1 : ℝ) else 0))) := fun G => by
          dsimp only [cosetEnsW]; rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m₃' _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by ring
        simp_rw [hpull, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        have hm3'_term : ∀ m₃' ∈ Finset.univ.erase m₃,
            (∑ G : Fin k₂ → Fin n → Bit, ∑ z : Fin n → Bit, bernPowProb δ₂ (z - E m₁) *
              (((1 : ℝ) / (2 : ℝ) ^ (k₂ * n)) *
                (if hammingWeight (z + linCode G (pad₃ m₃ - pad₃ m₃')) ≤ r₃ then (1 : ℝ) else 0))) =
            ((bitBall n r₃).card : ℝ) / (2 : ℝ) ^ n := fun m₃' hm₃' => by
          rw [Finset.sum_comm]
          have hne : pad₃ m₃ - pad₃ m₃' ≠ 0 :=
            sub_ne_zero.mpr (fun heq => (Finset.ne_of_mem_erase hm₃').symm (hpad3_inj heq))
          have hz_term : ∀ z : Fin n → Bit,
              (∑ G : Fin k₂ → Fin n → Bit, bernPowProb δ₂ (z - E m₁) *
                (((1 : ℝ) / (2 : ℝ) ^ (k₂ * n)) *
                  (if hammingWeight (z + linCode G (pad₃ m₃ - pad₃ m₃')) ≤ r₃ then (1 : ℝ) else 0))) =
              bernPowProb δ₂ (z - E m₁) * (((bitBall n r₃).card : ℝ) / (2 : ℝ) ^ n) := fun z => by
            rw [← Finset.mul_sum, ← Finset.mul_sum, avg_linCode_weight_le hne z]
          simp_rw [hz_term, ← Finset.sum_mul]
          rw [Fintype.sum_equiv (Equiv.subRight (E m₁)) (fun z => bernPowProb δ₂ (z - E m₁))
            (fun w => bernPowProb δ₂ w) (fun _ => rfl),
            sum_bernPowProb, one_mul]
        rw [Finset.sum_congr rfl hm3'_term, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_univ m₃), Finset.card_univ, Fintype.card_fin]
      simp_rw [hE_fixed, ← Finset.sum_mul, codebookProb_sum_one, one_mul]
      have hball : ((bitBall n r₃).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binaryEntropy (binaryConv τ δ₂ + γ₃)) :=
        bitBall_card_le_rpow (by linarith) hγ3_half.le
          (le_trans (Nat.floor_le (by positivity)) (by ring_nf; rfl))
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hrat : ((M₃ - 1 : ℕ) : ℝ) * (((bitBall n r₃).card : ℝ) / (2 : ℝ) ^ n) ≤
          (2 : ℝ) ^ (-((n : ℝ) * (1 - R₃ - binaryEntropy (binaryConv τ δ₂ + γ₃)))) := by
        have h1 := mul_le_mul hM3_sub (div_le_div_of_nonneg_right hball h2n_pos.le)
          (by positivity) (by positivity)
        have h2 : (2 : ℝ) ^ ((n : ℝ) * R₃) *
              ((2 : ℝ) ^ ((n : ℝ) * binaryEntropy (binaryConv τ δ₂ + γ₃)) / (2 : ℝ) ^ n) =
            (2 : ℝ) ^ (-((n : ℝ) * (1 - R₃ - binaryEntropy (binaryConv τ δ₂ + γ₃)))) := by
          rw [← Real.rpow_natCast 2 n, div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        linarith
      exact le_trans hrat hcol3
    linarith
  have hpull : (∑ G : Fin k₂ → Fin n → Bit, ∑ E : Fin M₁ → Fin n → Bit,
        cosetEnsW n k₂ M₁ (G, E) *
          (((1 : ℝ) / ((M₁ * M₃ : ℕ) : ℝ)) *
            ∑ m₁ : Fin M₁, ∑ m₃ : Fin M₃, ∑ y₃ : Fin n → Bit,
              bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) *
                (if cosetDec3Of hM3_pos pad₃ r₃ G y₃ ≠ m₃ then (1 : ℝ) else 0))) =
      ((1 : ℝ) / ((M₁ * M₃ : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁, ∑ m₃ : Fin M₃,
          ∑ G : Fin k₂ → Fin n → Bit, ∑ E : Fin M₁ → Fin n → Bit,
            cosetEnsW n k₂ M₁ (G, E) * (∑ y₃ : Fin n → Bit,
              bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) *
                (if cosetDec3Of hM3_pos pad₃ r₃ G y₃ ≠ m₃ then (1 : ℝ) else 0)) := by
    simp_rw [← mul_assoc, mul_comm (cosetEnsW n k₂ M₁ _) ((1 : ℝ) / _), mul_assoc, ← Finset.mul_sum]
    congr 1
    have hpush : ∀ G E,
        cosetEnsW n k₂ M₁ (G, E) *
          (∑ m₁ : Fin M₁, ∑ m₃ : Fin M₃, ∑ y₃ : Fin n → Bit,
            bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) *
              (if cosetDec3Of hM3_pos pad₃ r₃ G y₃ ≠ m₃ then (1 : ℝ) else 0)) =
        ∑ m₁ : Fin M₁, ∑ m₃ : Fin M₃,
          cosetEnsW n k₂ M₁ (G, E) * (∑ y₃ : Fin n → Bit,
            bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) *
              (if cosetDec3Of hM3_pos pad₃ r₃ G y₃ ≠ m₃ then (1 : ℝ) else 0)) := fun G E => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hpush]
    exact sum_comm_2_2 fun G E m₁ m₃ =>
      cosetEnsW n k₂ M₁ (G, E) * (∑ y₃ : Fin n → Bit,
        bernPowProb δ₂ (y₃ - (linCode G (pad₃ m₃) + E m₁)) *
          (if cosetDec3Of hM3_pos pad₃ r₃ G y₃ ≠ m₃ then (1 : ℝ) else 0))
  rw [hpull]
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun m₁ _ =>
    Finset.sum_le_sum (s := Finset.univ) fun m₃ _ => hstep_m m₁ m₃
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / ((M₁ * M₃ : ℕ) : ℝ))
  have hM1ne : (M₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM1_pos).ne'
  have hM3ne : (M₃ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM3_pos).ne'
  have hsimp : ((1 : ℝ) / ((M₁ * M₃ : ℕ) : ℝ)) * ((M₁ : ℝ) * ((M₃ : ℝ) * (ε / 4))) = ε / 4 := by
    push_cast; field_simp [hM1ne, hM3ne]
  linarith

/-- Any `(R₁, R₂, R₃)` strictly inside the nested linear coset rate region is operationally
    achievable over `W3`. -/
theorem isBC3Achievable_coset {R₁ R₂ R₃ : ℝ}
    (hR1_pos : 0 < R₁) (hR1_lt : R₁ < R₁star)
    (hR3_pos : 0 < R₃) (hR3_lt : R₃ < R₃star)
    (hR3_le_R2 : R₃ ≤ R₂) (hR2_lt : R₂ < R₂star)
    (hcoset : binaryEntropy (binaryConv τ δ₁) < 1 - R₂) :
    IsBC3Achievable W3 R₁ R₂ R₃ := by
  have hR2_pos : 0 < R₂ := lt_of_lt_of_le hR3_pos hR3_le_R2
  refine ⟨hR1_pos.le, hR2_pos.le, hR3_pos.le, fun ε hε => ?_⟩
  -- Pick continuity margins γ₁, γ₂, γ₃ > 0 for the three bounded-distance decoders
  have hcont_at : ∀ p : ℝ, 0 < p → p < 1 / 2 → ContinuousAt binaryEntropy p := fun p hp0 hp1 =>
    (hasDerivAt_binaryEntropy' hp0 (by linarith)).continuousAt
  have htd1_pos : 0 < binaryConv τ δ₁ := by unfold binaryConv τ δ₁; norm_num
  have htd1_half : binaryConv τ δ₁ < 1 / 2 := by unfold binaryConv τ δ₁; norm_num
  have htd2_pos : 0 < binaryConv τ δ₂ := by unfold binaryConv τ δ₂; norm_num
  have htd2_half : binaryConv τ δ₂ < 1 / 2 := by unfold binaryConv τ δ₂; norm_num
  have hex_gamma : ∀ (p U : ℝ), 0 < p → p < 1 / 2 → binaryEntropy p < U →
      ∃ γ > 0, p + γ < 1 / 2 ∧ binaryEntropy (p + γ) < U := fun p U hp0 hp1 hlt => by
    have hcont := hcont_at p hp0 hp1
    obtain ⟨d, hd, hball⟩ := Metric.continuousAt_iff.mp hcont (U - binaryEntropy p) (by linarith)
    let γ := min (d / 2) ((1 / 2 - p) / 2)
    have hγ : 0 < γ := lt_min (by linarith) (by linarith)
    refine ⟨γ, hγ, ?_, ?_⟩
    · have : γ ≤ (1 / 2 - p) / 2 := min_le_right _ _
      linarith
    · have hdist : dist (p + γ) p < d := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hγ]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hb := hball hdist
      rw [Real.dist_eq] at hb
      linarith [(abs_lt.mp hb).2]
  obtain ⟨γ₁, hγ1_pos, hγ1_half, hγ1_ent⟩ := hex_gamma (binaryConv τ δ₁) (1 - R₂) htd1_pos htd1_half hcoset
  obtain ⟨γ₂, hγ2_pos, hγ2_half, hγ2_ent⟩ := hex_gamma δ₂ (1 - R₂) δ₂_pos δ₂_lt_half
    (by unfold R₂star C₂ at hR2_lt; linarith)
  obtain ⟨γ₃, hγ3_pos, hγ3_half, hγ3_ent⟩ := hex_gamma (binaryConv τ δ₂) (1 - R₃) htd2_pos htd2_half
    (by unfold R₃star at hR3_lt; linarith)
  -- Setup point-to-point BSC(δ₁) random coding parameters for Receiver 1 Step 2
  have hI1 : cosetW1.mutualInfo cosetPtau = R₁star := bscDMC_mutualInfo_bernDist
  let ε_jt : ℝ := (R₁star - R₁) / 4
  have hε_jt : 0 < ε_jt := by dsimp [ε_jt]; linarith
  -- Choose blocklength thresholds for all 4 error components (each ≤ ε / 4)
  -- Component A (Rx1 Step 2: joint typicality)
  obtain ⟨N_jt1, hN_jt1⟩ := joint_aep_prob_tendsto_one (cosetW1.joint cosetPtau) hε_jt (by linarith : 0 < ε / 8)
  obtain ⟨N_jt2, hN_jt2⟩ := two_rpow_neg_le hε_jt (by linarith : 0 < ε / 8)
  -- Component B (Chebyshev miss tails for Rx1, Rx2, Rx3: each ≤ ε / 8)
  obtain ⟨N_ch1, hN_ch1⟩ := exists_nat_ge (2 / (ε * γ₁ ^ 2))
  obtain ⟨N_ch2, hN_ch2⟩ := exists_nat_ge (2 / (ε * γ₂ ^ 2))
  obtain ⟨N_ch3, hN_ch3⟩ := exists_nat_ge (2 / (ε * γ₃ ^ 2))
  -- Component C (Linear collision exponential tails for Rx1, Rx2, Rx3: each ≤ ε / 8)
  -- Note 2 ^ k₂ ≤ 2 * 2 ^ (n * R₂), so collision bound is ≤ 2 * 2 ^ (-n * gap) ≤ ε / 8
  obtain ⟨N_col1, hN_col1⟩ := two_rpow_neg_le (c := 1 - R₂ - binaryEntropy (binaryConv τ δ₁ + γ₁))
    (by linarith) (by linarith : 0 < ε / 16)
  obtain ⟨N_col2, hN_col2⟩ := two_rpow_neg_le (c := 1 - R₂ - binaryEntropy (δ₂ + γ₂))
    (by linarith) (by linarith : 0 < ε / 8)
  obtain ⟨N_col3, hN_col3⟩ := two_rpow_neg_le (c := 1 - R₃ - binaryEntropy (binaryConv τ δ₂ + γ₃))
    (by linarith) (by linarith : 0 < ε / 8)
  let N := max 1 (max (max N_jt1 N_jt2) (max (max N_ch1 (max N_ch2 N_ch3)) (max N_col1 (max N_col2 N_col3))))
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hn_jt1 : N_jt1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hn_jt2 : N_jt2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hn_ch1 : N_ch1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have hn_ch2 : N_ch2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hn
  have hn_ch3 : N_ch3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hn
  have hn_col1 : N_col1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have hn_col2 : N_col2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hn
  have hn_col3 : N_col3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hn
  dsimp only
  let M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
  let M₂ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
  let M₃ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₃)))
  have hM1_pos : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hM2_pos : 0 < M₂ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hM3_pos : 0 < M₃ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  -- Helper: M_j - 1 ≤ 2 ^ (n * R_j)
  have hM_sub_le : ∀ (R : ℝ), ((max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) - 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * R) := fun R => by
    set M := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
    by_cases h1 : M ≤ 1
    · rw [Nat.sub_eq_zero_of_le h1, Nat.cast_zero]
      exact (Real.rpow_pos_of_pos (by norm_num) _).le
    · push Not at h1
      have hMeq : M = Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) := by
        dsimp [M]
        rw [max_eq_right]
        by_contra hlt; push Not at hlt
        have : M = 1 := max_eq_left (Nat.le_of_lt_succ (Nat.lt_succ_of_lt hlt))
        omega
      have hle1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.sub_le M 1)
      have hle2 : (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
        rw [hMeq]; exact Nat.floor_le (Real.rpow_pos_of_pos (by norm_num) _).le
      linarith
  -- Choose linear dimensions k₂ = ⌈n R₂⌉, k₃ = ⌈n R₃⌉ with k₃ ≤ k₂ and M_j ≤ 2 ^ k_j
  let k₂ : ℕ := Nat.ceil ((n : ℝ) * R₂)
  let k₃ : ℕ := Nat.ceil ((n : ℝ) * R₃)
  have hk3_le_k2 : k₃ ≤ k₂ := Nat.ceil_mono (by nlinarith)
  have hM2_le : M₂ ≤ 2 ^ k₂ := by
    refine max_le (Nat.one_le_pow k₂ 2 (by norm_num)) ?_
    have h1 : (2 : ℝ) ^ ((n : ℝ) * R₂) ≤ (2 : ℝ) ^ (k₂ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    rw [Real.rpow_natCast] at h1
    have hlt : (2 : ℝ) ^ ((n : ℝ) * R₂) < ((2 ^ k₂ + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    exact Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).mpr hlt)
  have hM3_le : M₃ ≤ 2 ^ k₃ := by
    refine max_le (Nat.one_le_pow k₃ 2 (by norm_num)) ?_
    have h1 : (2 : ℝ) ^ ((n : ℝ) * R₃) ≤ (2 : ℝ) ^ (k₃ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    rw [Real.rpow_natCast] at h1
    have hlt : (2 : ℝ) ^ ((n : ℝ) * R₃) < ((2 ^ k₃ + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    exact Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).mpr hlt)
  have h2k2_le : ((2 : ℝ) ^ k₂) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R₂) := by
    have hk_lt : (k₂ : ℝ) ≤ (n : ℝ) * R₂ + 1 := by
      have h := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) * R₂)
      linarith
    calc (2 : ℝ) ^ k₂ = (2 : ℝ) ^ (k₂ : ℝ) := (Real.rpow_natCast 2 k₂).symm
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * R₂ + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_lt
      _ = (2 : ℝ) ^ ((n : ℝ) * R₂) * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add (by norm_num) _ _
      _ = 2 * (2 : ℝ) ^ ((n : ℝ) * R₂) := by rw [Real.rpow_one]; ring
  -- Construct injective embeddings embed₂ : Fin M₂ ↪ (Fin k₂ → Bit) and pad₃ : Fin M₃ ↪ (Fin k₂ → Bit)
  have hcard2 : Fintype.card (Fin M₂) ≤ Fintype.card (Fin k₂ → Bit) := by
    simp only [Fintype.card_fin, Fintype.card_fun, ZMod.card]; exact hM2_le
  have hcard3 : Fintype.card (Fin M₃) ≤ Fintype.card (Fin k₃ → Bit) := by
    simp only [Fintype.card_fin, Fintype.card_fun, ZMod.card]; exact hM3_le
  let embed₂ : Fin M₂ ↪ (Fin k₂ → Bit) := Classical.choice (Function.Embedding.nonempty_of_card_le hcard2)
  let embed₃ : Fin M₃ ↪ (Fin k₃ → Bit) := Classical.choice (Function.Embedding.nonempty_of_card_le hcard3)
  let pad₃ : Fin M₃ → (Fin k₂ → Bit) := fun m₃ i =>
    if h : i.val < k₃ then embed₃ m₃ ⟨i.val, h⟩ else 0
  have hpad3_inj : Function.Injective pad₃ := fun m₃ m₃' heq => by
    apply embed₃.injective
    funext ⟨j, hj⟩
    have hj2 : j < k₂ := lt_of_lt_of_le hj hk3_le_k2
    have h1 := congrFun heq ⟨j, hj2⟩
    simpa [pad₃, hj] using h1
  -- Decoding radii r₁, r₂, r₃
  let r₁ : ℕ := Nat.floor ((n : ℝ) * (binaryConv τ δ₁ + γ₁))
  let r₂ : ℕ := Nat.floor ((n : ℝ) * (δ₂ + γ₂))
  let r₃ : ℕ := Nat.floor ((n : ℝ) * (binaryConv τ δ₂ + γ₃))
  let errOf : (Fin k₂ → Fin n → Bit) × (Fin M₁ → Fin n → Bit) → ℝ := fun p =>
    ((1 : ℝ) / ((M₁ * M₂ * M₃ : ℕ) : ℝ)) *
      ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃, ∑ y : Fin n → Fin 2 × Fin 2 × Fin 2,
        if cosetDec1Of hM1_pos ε_jt r₁ p.1 p.2 (fun t => (y t).1) ≠ m₁ ∨
           cosetDec2Of hM2_pos embed₂ r₂ p.1 (fun t => (y t).2.1) ≠ m₂ ∨
           cosetDec3Of hM3_pos pad₃ r₃ p.1 (fun t => (y t).2.2) ≠ m₃
        then (W3.power n).trans (cosetEncOf embed₂ pad₃ p.1 p.2 m₁ m₂ m₃) y else 0
  have hAvg1a := coset_avg1a_le hn_pos hM1_pos hM2_pos hM3_pos hε hγ1_pos hγ1_half
    (le_trans hN_ch1 (by exact_mod_cast hn_ch1)) h2k2_le (hN_col1 n hn_col1) embed₂ pad₃
  have hAvg1b : ∑ p : (Fin k₂ → Fin n → Bit) × (Fin M₁ → Fin n → Bit),
      cosetEnsW n k₂ M₁ p *
        dmcAvgError cosetW1 n M₁ p.2 (jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt p.2) ≤
      ε / 4 := by
    rw [Fintype.sum_prod_type]
    have hG_out : (∑ G : Fin k₂ → Fin n → Bit, ∑ E : Fin M₁ → Fin n → Bit,
          cosetEnsW n k₂ M₁ (G, E) *
            dmcAvgError cosetW1 n M₁ E (jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E)) =
        ∑ E : Fin M₁ → Fin n → Bit, codebookProb cosetPtau n M₁ E *
          dmcAvgError cosetW1 n M₁ E (jointTypicalDec (cosetW1.joint cosetPtau) n M₁ hM1_pos ε_jt E) := by
      dsimp only [cosetEnsW]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [Finset.sum_const, Finset.card_univ, card_genMat, nsmul_eq_mul]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (k₂ * n) := by positivity
      push_cast; field_simp [hpos.ne']
    rw [hG_out]
    have hrc := dmc_random_coding_expected_error_le cosetW1 cosetPtau n M₁ hM1_pos ε_jt
    have hindep := jointTypicalSet_indep_prob_le (cosetW1.joint cosetPtau) n ε_jt
    have hjt1 : 1 - ∑ xy ∈ jointTypicalSet (cosetW1.joint cosetPtau) n ε_jt,
        (jointIidDist (cosetW1.joint cosetPtau) n).pmf xy ≤ ε / 8 := by
      have := hN_jt1 n hn_jt1; linarith
    have hjt2 : ((M₁ - 1 : ℕ) : ℝ) *
        (∑ xy ∈ jointTypicalSet (cosetW1.joint cosetPtau) n ε_jt,
          ((iidDist (cosetW1.joint cosetPtau).fst n).prod (iidDist (cosetW1.joint cosetPtau).snd n)).pmf xy) ≤ ε / 8 := by
      have hM1_sub : ((M₁ - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := hM_sub_le R₁
      have h1 := mul_le_mul_of_nonneg_left hindep (Nat.cast_nonneg (M₁ - 1))
      have hmi_eq : mutualInfo (cosetW1.joint cosetPtau) = R₁star := hI1
      rw [hmi_eq] at h1
      have hpow_nn : 0 ≤ (2 : ℝ) ^ (-((n : ℝ) * (R₁star - 3 * ε_jt))) :=
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
      have h2 := mul_le_mul_of_nonneg_right hM1_sub hpow_nn
      have hprod : (2 : ℝ) ^ ((n : ℝ) * R₁) * (2 : ℝ) ^ (-((n : ℝ) * (R₁star - 3 * ε_jt))) =
          (2 : ℝ) ^ (-((n : ℝ) * ε_jt)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; dsimp [ε_jt]; ring
      have h3 := hN_jt2 n hn_jt2
      linarith
    linarith only [hrc, hjt1, hjt2]
  have hAvg2 := coset_avg2_le (M₁ := M₁) hn_pos hM2_pos hε hγ2_pos hγ2_half
    (le_trans hN_ch2 (by exact_mod_cast hn_ch2)) (hM_sub_le R₂) (hN_col2 n hn_col2) embed₂
  have hAvg3 := coset_avg3_le hn_pos hM1_pos hM3_pos hε hγ3_pos hγ3_half
    (le_trans hN_ch3 (by exact_mod_cast hn_ch3)) (hM_sub_le R₃) (hN_col3 n hn_col3) pad₃ hpad3_inj
  -- Combine all 4 bounds: ensemble average of errOf is ≤ ε
  have hAvg_total : ∑ p : (Fin k₂ → Fin n → Bit) × (Fin M₁ → Fin n → Bit),
      cosetEnsW n k₂ M₁ p * errOf p ≤ ε := by
    have hle := Finset.sum_le_sum (s := Finset.univ) fun p _ =>
      mul_le_mul_of_nonneg_left (coset_err_decomp hM1_pos hM2_pos hM3_pos ε_jt r₁ r₂ r₃ embed₂ pad₃ p.1 p.2)
        (cosetEnsW_nonneg n k₂ M₁ p)
    simp_rw [mul_add, Finset.sum_add_distrib] at hle
    dsimp only [errOf]
    dsimp only [r₁, r₂, r₃] at hle ⊢
    linarith only [hle, hAvg1a, hAvg1b, hAvg2, hAvg3]
  -- Extract a deterministic (G, E) with errOf (G, E) ≤ ε
  have hex : ∃ p : (Fin k₂ → Fin n → Bit) × (Fin M₁ → Fin n → Bit), errOf p ≤ ε := by
    by_contra hall
    push Not at hall
    have hlt : ∑ p : (Fin k₂ → Fin n → Bit) × (Fin M₁ → Fin n → Bit), cosetEnsW n k₂ M₁ p * ε <
        ∑ p : (Fin k₂ → Fin n → Bit) × (Fin M₁ → Fin n → Bit), cosetEnsW n k₂ M₁ p * errOf p := by
      refine Finset.sum_lt_sum (fun p _ => mul_le_mul_of_nonneg_left (hall p).le (cosetEnsW_nonneg n k₂ M₁ p)) ?_
      have hpos_ex : ∃ p : (Fin k₂ → Fin n → Bit) × (Fin M₁ → Fin n → Bit), 0 < cosetEnsW n k₂ M₁ p := by
        by_contra hzero
        push Not at hzero
        have h0 : ∑ p : (Fin k₂ → Fin n → Bit) × (Fin M₁ → Fin n → Bit), cosetEnsW n k₂ M₁ p ≤ 0 :=
          Finset.sum_nonpos fun p _ => hzero p
        linarith [cosetEnsW_sum_one n k₂ M₁]
      obtain ⟨p₀, hp₀⟩ := hpos_ex
      exact ⟨p₀, Finset.mem_univ p₀, mul_lt_mul_of_pos_left (hall p₀) hp₀⟩
    rw [← Finset.sum_mul, cosetEnsW_sum_one, one_mul] at hlt
    linarith
  obtain ⟨⟨G, E⟩, hGE⟩ := hex
  exact ⟨cosetEncOf embed₂ pad₃ G E, cosetDec1Of hM1_pos ε_jt r₁ G E,
    cosetDec2Of hM2_pos embed₂ r₂ G, cosetDec3Of hM3_pos pad₃ r₃ G, hGE⟩

/-! ### 9. Strict Monotonicity of `binaryEntropy` and Closure Step -/

lemma binaryEntropy_strictMonoOn : StrictMonoOn binaryEntropy (Icc 0 (1 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
    (binaryEntropy_continuousOn.mono (Icc_subset_Icc_right (by norm_num)))
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_binaryEntropy' hx.1 (by linarith [hx.2])).deriv]
  unfold log2
  exact div_pos (Real.log_pos ((one_lt_div hx.1).mpr (by linarith [hx.2]))) (Real.log_pos one_lt_two)

/-- **Main Achievability Theorem:** `(R₁star, R₂star, R₃star) ∈ bc3CapacityRegion W3`. -/
theorem coset_point_mem_bc3CapacityRegion :
    (R₁star, R₂star, R₃star) ∈ bc3CapacityRegion W3 := by
  unfold bc3CapacityRegion
  rw [Metric.mem_closure_iff]
  intro ρ hρ
  have htd1_lt_half : binaryConv τ δ₁ < 1 / 2 := by unfold binaryConv τ δ₁; norm_num
  have htd2_lt_half : binaryConv τ δ₂ < 1 / 2 := by unfold binaryConv τ δ₂; norm_num
  have hR1_pos : 0 < R₁star := by
    unfold R₁star
    have hlt : δ₁ < binaryConv τ δ₁ := by unfold binaryConv τ δ₁; norm_num
    linarith [binaryEntropy_strictMonoOn ⟨δ₁_pos.le, δ₁_lt_half.le⟩
      ⟨by unfold binaryConv τ δ₁; norm_num, htd1_lt_half.le⟩ hlt]
  have hR3_pos : 0 < R₃star := by
    unfold R₃star
    have hlt := binaryEntropy_strictMonoOn ⟨by unfold binaryConv τ δ₂; norm_num, htd2_lt_half.le⟩
      ⟨by norm_num, le_rfl⟩ htd2_lt_half
    rw [binaryEntropy_half] at hlt
    linarith
  have hR3_lt_R2 : R₃star < R₂star := by
    unfold R₃star R₂star C₂
    have hlt := binaryEntropy_strictMonoOn ⟨δ₂_pos.le, δ₂_lt_half.le⟩
      ⟨by unfold binaryConv τ δ₂; norm_num, htd2_lt_half.le⟩ d2_lt_tau_star_d2
    linarith
  have hcoset_star : binaryEntropy (binaryConv τ δ₁) < 1 - R₂star := by
    unfold R₂star C₂
    have hlt := binaryEntropy_strictMonoOn ⟨by unfold binaryConv τ δ₁; norm_num, htd1_lt_half.le⟩
      ⟨δ₂_pos.le, δ₂_lt_half.le⟩ tau_star_d1_lt_d2
    linarith
  let η : ℝ := min (min (R₁star / 2) (R₃star / 2)) (ρ / 2)
  have hη_pos : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hη_R1 : η < R₁star := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have hη_R3 : η < R₃star := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  have hη_ρ : η < ρ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨(R₁star - η, R₂star - η, R₃star - η), ?_, ?_⟩
  · exact isBC3Achievable_coset (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  · simp only [Prod.dist_eq, Real.dist_eq]
    have h1 : |R₁star - (R₁star - η)| = η := by rw [sub_sub_cancel, abs_of_pos hη_pos]
    have h2 : |R₂star - (R₂star - η)| = η := by rw [sub_sub_cancel, abs_of_pos hη_pos]
    have h3 : |R₃star - (R₃star - η)| = η := by rw [sub_sub_cancel, abs_of_pos hη_pos]
    rw [h1, h2, h3, max_self, max_self]
    exact hη_ρ

end InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport
