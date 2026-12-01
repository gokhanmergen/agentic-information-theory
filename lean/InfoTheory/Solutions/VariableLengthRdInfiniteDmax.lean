import InfoTheory.Problems.VariableLengthRdInfiniteDmax
import InfoTheory.Known.Certificates.VariableLengthRdInfiniteDmax
import InfoTheory.Bridge.RateDistortion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Formal Proof of `InfoTheory.Problems.VariableLengthRdInfiniteDmax.Statement`

Resolving Polyanskiy & Wu (2024), Chapter 25, Section 25.1, Remark 25.1 (p. 491) in the affirmative:
for an i.i.d. standard Cauchy source under quadratic distortion (`D_max = ∞`), variable-length
lossy codes asymptotically attain the single-letter information rate-distortion function
`R^{(I)}(D)` (in nats) for every `D > 0`.

## Proof Architecture
1. **Nat-entropy & countable entropy toolkit (`hNat`)**:
   elementary properties of `h(p) = -p ln p`, monotonicity on `[0, e⁻¹]`, uniform tail-conditional
   entropy bound (`exists_tail_hNat_bound`), countable subadditivity on `Fin n → ℕ`
   (`tsum_hNat_pi_le_sum`), i.i.d. product entropy (`tsum_hNat_pi_prod`), and invariance of
   `vlCodeEntropy` under injective reindexing (`vlCodeEntropy_comp_injective`).
2. **Cauchy tail bounds**: explicit `O(1/A)` tail probability upper bound `cauchy_tail_le` and
   positivity of tail/body probabilities.
3. **Fine grid discretization on `[-A, A]` and body coupling lemma (`discretize_body`)**:
   pushes any continuous coupling `(S, Ŝ)` to `Option (Fin K) × Fin K`, applies Mathlib's
   `InformationTheory.klDiv_map_le`, and conditions on `|S| ≤ A` to produce a finite-alphabet
   coupling on `Fin K × Fin K` with controlled distortion and `(1 - p_A) I_nats ≤ I(S; Ŝ)`.
4. **Finite-alphabet distortion covering (`exists_covering_codebook`)**:
   extracts a deterministic codebook with vanishing uncovered probability from
   `InfoTheory.Bridge.covering_lemma_subset` and `jointIidDist_prob_not_distTypical_le`.
5. **Binomial mask statistics (`binomial_lower_tail_le`)**:
   exact mean, variance, entropy, and Chebyshev lower tail bound `P(m(B) < n/4) ≤ 4/n`.
6. **Outlier-mask + body-codebook + uniform-scalar-fallback variable-length code**:
   pointwise distortion `≤ D` everywhere on `ℝⁿ`, exact box-measure factorization via
   `Measure.pi_pi`, and total discrete Shannon entropy `≤ n (R^{(I)}(D) + ε)`.
-/

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.Solutions.VariableLengthRdInfiniteDmax

open InfoTheory InfoTheory.Bridge
open InfoTheory.Problems.VariableLengthRdInfiniteDmax
open InfoTheory.Known.Certificates.VariableLengthRdInfiniteDmax

local instance : IsProbabilityMeasure cauchyMeasure := cauchyMeasure_isProbabilityMeasure
local instance (n : ℕ) : IsProbabilityMeasure (cauchyMeasureN n) :=
  cauchyMeasureN_isProbabilityMeasure n

/-! ### Section 1: Elementary Nat-Entropy Function `hNat` & Countable Entropy Toolkit -/

private lemma probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α} (h : P.pmf = Q.pmf) :
    P = Q := by
  cases P; cases Q; simp only at h; subst h; rfl

/-- Natural-logarithm entropy summand `h(p) = -p ln p` (0 for `p ≤ 0`). -/
noncomputable def hNat (p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else -p * Real.log p

lemma hNat_zero : hNat 0 = 0 := by simp [hNat]

lemma hNat_one : hNat 1 = 0 := by simp [hNat]

lemma hNat_of_pos {p : ℝ} (hp : 0 < p) : hNat p = -p * Real.log p := by
  simp [hNat, not_le.mpr hp]

lemma hNat_nonneg {p : ℝ} (hp : p ≤ 1) : 0 ≤ hNat p := by
  unfold hNat
  split_ifs with h0
  · exact le_rfl
  · have hp_pos : 0 < p := lt_of_not_ge h0
    have hlog : Real.log p ≤ 0 := Real.log_nonpos hp_pos.le hp
    nlinarith

lemma hNat_le_one_sub {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : hNat p ≤ 1 - p := by
  unfold hNat
  split_ifs with h0
  · linarith
  · have hp_pos : 0 < p := lt_of_not_ge h0
    have hlog : Real.log p⁻¹ ≤ p⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp_pos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
    rw [mul_sub, mul_inv_cancel₀ hp_pos.ne', mul_one] at hmul
    linarith

lemma hNat_le_one {p : ℝ} (hp1 : p ≤ 1) : hNat p ≤ 1 := by
  by_cases h0 : p ≤ 0
  · simp [hNat, h0]
  · linarith [hNat_le_one_sub (lt_of_not_ge h0).le hp1]

lemma hNat_one_sub_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : hNat (1 - p) ≤ p := by
  have := hNat_le_one_sub (p := 1 - p) (by linarith) (by linarith)
  linarith

lemma hNat_le_four_rpow {p : ℝ} (hp : 0 ≤ p) : hNat p ≤ 4 * p ^ ((3 : ℝ) / 4) :=
  negPLogP_le_four_rpow hp

lemma hNat_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    hNat (a * b) = b * hNat a + a * hNat b := by
  by_cases ha0 : a = 0
  · subst ha0; simp [hNat]
  · by_cases hb0 : b = 0
    · subst hb0; simp [hNat]
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have habp : 0 < a * b := mul_pos hap hbp
      rw [hNat_of_pos habp, hNat_of_pos hap, hNat_of_pos hbp, Real.log_mul hap.ne' hbp.ne']
      ring

/-- `hNat` is monotone increasing on `[0, e⁻¹]`. -/
lemma hNat_mono_on_Icc_exp_neg_one {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ Real.exp (-1)) : hNat x ≤ hNat y := by
  have hexp_le_one : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  by_cases hx_zero : x = 0
  · subst hx_zero
    rw [hNat_zero]
    exact hNat_nonneg (hy.trans hexp_le_one)
  · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
    have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    let f : ℝ → ℝ := fun t => -t * Real.log t
    have hderiv : ∀ t ∈ Set.Icc x y, HasDerivAt f (-Real.log t - 1) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hx_pos ht.1
      have h1 : HasDerivAt (fun s => -s) (-1) t := (hasDerivAt_id t).neg
      have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
      have h3 := h1.mul h2
      convert h3 using 1
      field_simp [ht_pos.ne']
      ring
    have hcont : ContinuousOn f (Set.Icc x y) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    have hmono : MonotoneOn f (Set.Icc x y) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x y) hcont ?_ ?_
      · intro t ht
        exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht_mem : t ∈ Set.Icc x y := interior_subset ht
        have ht_pos : 0 < t := lt_of_lt_of_le hx_pos ht_mem.1
        have ht_le : t ≤ Real.exp (-1) := ht_mem.2.trans hy
        have hlog : Real.log t ≤ -1 := by
          calc Real.log t ≤ Real.log (Real.exp (-1)) :=
                Real.log_le_log ht_pos ht_le
            _ = -1 := Real.log_exp (-1)
        rw [(hderiv t ht_mem).deriv]
        linarith
    rw [hNat_of_pos hx_pos, hNat_of_pos hy_pos]
    exact hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

/-- Finite-alphabet entropy bound for nonnegative weights summing to `s ≤ 1`:
    `∑ i, hNat (a i) ≤ hNat (∑ i, a i) + (∑ i, a i) * log |ι|`. -/
lemma sum_hNat_le_add_log_card {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    ∑ i : ι, hNat (a i) ≤
      hNat (∑ i : ι, a i) + (∑ i : ι, a i) * Real.log (Fintype.card ι : ℝ) := by
  set s : ℝ := ∑ i : ι, a i with hsdef
  have hs0 : 0 ≤ s := Finset.sum_nonneg (fun i _ => ha i)
  by_cases hs_zero : s = 0
  · have ha0 : ∀ i, a i = 0 := fun i =>
      le_antisymm (by
        have h := Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
        linarith) (ha i)
    simp [hs_zero, ha0, hNat_zero]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
    let P : ProbDist ι :=
      { pmf := fun i => a i / s
        nonneg := fun i => div_nonneg (ha i) hs_pos.le
        sum_one := by
          rw [← Finset.sum_div, ← hsdef, div_self hs_pos.ne'] }
    have hsplit : ∑ i : ι, hNat (a i) =
        hNat s + s * (Real.log 2 * shannonEntropy P) := by
      have hterm : ∀ i : ι, hNat (a i) = P.pmf i * hNat s + s * hNat (P.pmf i) := by
        intro i
        have hai : a i = s * P.pmf i := by
          dsimp [P]; field_simp [hs_pos.ne']
        rw [hai, hNat_mul hs_pos.le (P.nonneg i)]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_one, one_mul,
        ← Finset.mul_sum]
      congr 2
      unfold shannonEntropy
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold hNat negPLogP log2
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      split_ifs
      · ring
      · field_simp [hlog2]
    have hcard : Real.log 2 * shannonEntropy P ≤ Real.log (Fintype.card ι : ℝ) := by
      have h := shannonEntropy_le_log2_card P
      unfold log2 at h
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left h hlog2.le
      rwa [mul_div_cancel₀ _ hlog2.ne'] at hmul
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left hcard hs_pos.le
    linarith

/-- **Uniform Tail-Conditional Entropy Bound**:
    If `p : ℕ → ℝ` has `0 ≤ p k`, `∑' k, p k ≤ 1`, and finite entropy `∑' k, hNat (p k) < ∞`,
    then for every `θ > 0` there exists `γ₀ > 0` such that EVERY dominated sub-distribution
    `0 ≤ q k ≤ p k` with total mass `∑' k, q k ≤ γ₀` has `∑' k, hNat (q k) ≤ θ`. -/
lemma exists_tail_hNat_bound {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp_sum : Summable p) (hp_le1 : ∑' k, p k ≤ 1)
    (hp_ent : Summable (fun k => hNat (p k)))
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ q : ℕ → ℝ,
      (∀ k, 0 ≤ q k) → (∀ k, q k ≤ p k) → (∑' k, q k ≤ γ₀) →
      Summable (fun k => hNat (q k)) ∧ ∑' k, hNat (q k) ≤ θ := by
  have hp_le_one : ∀ k, p k ≤ 1 := fun k =>
    (Summable.le_tsum hp_sum k (fun j _ => hp0 j)).trans hp_le1
  have hh_nonneg : ∀ k, 0 ≤ hNat (p k) := fun k => hNat_nonneg (hp_le_one k)
  -- Tail of `p` goes to 0, so eventually `p k ≤ exp (-1)`.
  have hp_tend : Filter.Tendsto p Filter.atTop (nhds 0) := hp_sum.tendsto_atTop_zero
  have hexp_pos : (0 : ℝ) < Real.exp (-1) := Real.exp_pos (-1)
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hp_tend) (Real.exp (-1)) hexp_pos
  -- Tail sum of `hNat (p k)` goes to 0.
  have hsum_tend : Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, hNat (p k))
      Filter.atTop (nhds (∑' k, hNat (p k))) := hp_ent.hasSum.tendsto_sum_nat
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hsum_tend) (θ / 2) (half_pos hθ)
  let K : ℕ := max K₁ K₂ + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have htail_p : ∀ k ≥ K, p k ≤ Real.exp (-1) := by
    intro k hk
    have hk1 : K₁ ≤ k := le_trans (le_trans (le_max_left K₁ K₂) (Nat.le_succ _)) hk
    have hdist := hK₁ k hk1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hp0 k)] at hdist
    exact hdist.le
  have htail_ent : ∑' k : ℕ, hNat (p (k + K)) ≤ θ / 2 := by
    have hK2_le : K₂ ≤ K := le_trans (le_max_right K₁ K₂) (Nat.le_succ _)
    have hdist := hK₂ K hK2_le
    rw [Real.dist_eq] at hdist
    have hsplit := hp_ent.sum_add_tsum_nat_add K
    have hdiff : ∑' k : ℕ, hNat (p (k + K)) =
        (∑' k, hNat (p k)) - ∑ k ∈ Finset.range K, hNat (p k) := by linarith
    have hnn : 0 ≤ ∑' k : ℕ, hNat (p (k + K)) := tsum_nonneg (fun k => hh_nonneg (k + K))
    rw [abs_lt] at hdist
    linarith
  -- Choose `γ₀ ∈ (0, 1]` so that `K * (4 * γ₀ ^ (3/4)) ≤ θ / 2`.
  let c : ℝ := min 1 (θ / (8 * (K : ℝ)))
  have hc_pos : 0 < c := lt_min one_pos (by positivity)
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have hc_le : c ≤ θ / (8 * (K : ℝ)) := min_le_right _ _
  let γ₀ : ℝ := c ^ (2 : ℕ)
  have hγ₀_pos : 0 < γ₀ := pow_pos hc_pos 2
  have hγ₀_le1 : γ₀ ≤ 1 := by
    dsimp [γ₀]; nlinarith
  have hγ₀_rpow : γ₀ ^ ((3 : ℝ) / 4) ≤ c := by
    have hrpow : γ₀ ^ ((3 : ℝ) / 4) = c ^ ((3 : ℝ) / 2) := by
      dsimp [γ₀]
      rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc_pos.le]
      norm_num
    rw [hrpow]
    calc c ^ ((3 : ℝ) / 2) ≤ c ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hc_pos hc_le1 (by norm_num)
      _ = c := Real.rpow_one c
  have hhead_bd : (K : ℝ) * (4 * γ₀ ^ ((3 : ℝ) / 4)) ≤ θ / 2 := by
    calc (K : ℝ) * (4 * γ₀ ^ ((3 : ℝ) / 4))
        ≤ (K : ℝ) * (4 * c) := by gcongr
      _ ≤ (K : ℝ) * (4 * (θ / (8 * (K : ℝ)))) := by gcongr
      _ = θ / 2 := by field_simp [hK_pos.ne']; ring
  refine ⟨γ₀, hγ₀_pos, fun q hq0 hq_le hq_tsum => ?_⟩
  have hq_sum : Summable q := Summable.of_nonneg_of_le hq0 hq_le hp_sum
  have hq_le_one : ∀ k, q k ≤ 1 := fun k => (hq_le k).trans (hp_le_one k)
  have hq_hnn : ∀ k, 0 ≤ hNat (q k) := fun k => hNat_nonneg (hq_le_one k)
  -- Tail `k ≥ K`: dominated by `hNat (p k)` via monotonicity on `[0, e⁻¹]`.
  have htail_dom : ∀ k : ℕ, hNat (q (k + K)) ≤ hNat (p (k + K)) := fun k =>
    hNat_mono_on_Icc_exp_neg_one (hq0 (k + K)) (hq_le (k + K)) (htail_p (k + K) (Nat.le_add_left K k))
  have hq_tail_sum : Summable (fun k => hNat (q (k + K))) :=
    Summable.of_nonneg_of_le (fun k => hq_hnn (k + K)) htail_dom
      ((summable_nat_add_iff K).mpr hp_ent)
  have hq_ent_sum : Summable (fun k => hNat (q k)) := (summable_nat_add_iff K).mp hq_tail_sum
  have htail_le : ∑' k : ℕ, hNat (q (k + K)) ≤ θ / 2 := by
    calc ∑' k : ℕ, hNat (q (k + K))
        ≤ ∑' k : ℕ, hNat (p (k + K)) :=
          hq_tail_sum.tsum_le_tsum htail_dom ((summable_nat_add_iff K).mpr hp_ent)
      _ ≤ θ / 2 := htail_ent
  -- Head `k < K`: `q k ≤ γ₀`, so `hNat (q k) ≤ 4 * γ₀ ^ (3/4)`.
  have hhead_le : ∑ k ∈ Finset.range K, hNat (q k) ≤ θ / 2 := by
    calc ∑ k ∈ Finset.range K, hNat (q k)
        ≤ ∑ _k ∈ Finset.range K, (4 * γ₀ ^ ((3 : ℝ) / 4)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hqk_le : q k ≤ γ₀ :=
            (Summable.le_tsum hq_sum k (fun j _ => hq0 j)).trans hq_tsum
          calc hNat (q k) ≤ 4 * (q k) ^ ((3 : ℝ) / 4) := hNat_le_four_rpow (hq0 k)
            _ ≤ 4 * γ₀ ^ ((3 : ℝ) / 4) := by
              have hq0k := hq0 k
              gcongr
      _ = (K : ℝ) * (4 * γ₀ ^ ((3 : ℝ) / 4)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ θ / 2 := hhead_bd
  refine ⟨hq_ent_sum, ?_⟩
  rw [← hq_ent_sum.sum_add_tsum_nat_add K]
  linarith

/-- **Countable Subadditivity of Discrete Shannon Entropy on `Fin n → ℕ`**:
    If `P : (Fin n → ℕ) → ℝ` is a probability distribution (`P u ≥ 0`, `HasSum P 1`) with
    coordinate marginals `P_i(k) = ∑' u, if u i = k then P u else 0` of finite entropy,
    then `H(P) ≤ ∑ i, H(P_i)`. -/
lemma tsum_hNat_pi_le_sum {n : ℕ} {P : (Fin n → ℕ) → ℝ}
    (hP0 : ∀ u, 0 ≤ P u) (hP1 : HasSum P 1)
    {marg : Fin n → ℕ → ℝ}
    (hmarg : ∀ i k, HasSum (fun u : Fin n → ℕ => if u i = k then P u else 0) (marg i k))
    (hmarg_ent : ∀ i, Summable (fun k => hNat (marg i k))) :
    Summable (fun u => hNat (P u)) ∧
      ∑' u : Fin n → ℕ, hNat (P u) ≤ ∑ i : Fin n, ∑' k : ℕ, hNat (marg i k) := by
  classical
  have hP_sum : Summable P := hP1.summable
  have hP_le1 : ∀ u, P u ≤ 1 := fun u => by
    rw [← hP1.tsum_eq]
    exact Summable.le_tsum hP_sum u (fun v _ => hP0 v)
  have hmarg0 : ∀ i k, 0 ≤ marg i k := fun i k =>
    ge_of_tendsto' (hmarg i k) (fun s => Finset.sum_nonneg fun u _ => by split_ifs; exact hP0 u; exact le_rfl)
  -- For each `i`, `∑' k, marg i k = 1` (in particular `∑ k ∈ s, marg i k ≤ 1` for every finite `s`).
  have hmarg_fin_le1 : ∀ (i : Fin n) (s : Finset ℕ), ∑ k ∈ s, marg i k ≤ 1 := by
    intro i s
    have hhas : HasSum (fun u : Fin n → ℕ => ∑ k ∈ s, if u i = k then P u else 0)
        (∑ k ∈ s, marg i k) := hasSum_sum (fun k _ => hmarg i k)
    rw [← hhas.tsum_eq, ← hP1.tsum_eq]
    refine hhas.summable.tsum_le_tsum (fun u => ?_) hP_sum
    by_cases hu : u i ∈ s
    · rw [Finset.sum_ite_eq s (u i), ite_eq_left_iff.mpr (fun h => absurd hu h)]
    · rw [Finset.sum_ite_eq s (u i), ite_eq_right_iff.mpr (fun h => absurd h hu)]; exact hP0 u
  have hmarg_le1 : ∀ i k, marg i k ≤ 1 := fun i k => by
    have := hmarg_fin_le1 i {k}
    simpa using this
  have hP_le_marg : ∀ u i, P u ≤ marg i (u i) := by
    intro u i
    rw [← (hmarg i (u i)).tsum_eq]
    have hle := Summable.le_tsum (hmarg i (u i)).summable u (fun v _ => by
      split_ifs; exact hP0 v; exact le_rfl)
    simpa using hle
  -- Bound partial sums `∑ u ∈ F, (hNat (P u) + P u) ≤ (∑ i, ∑' k, hNat (marg i k)) + 1`.
  have hfin_bound : ∀ F : Finset (Fin n → ℕ),
      ∑ u ∈ F, (hNat (P u) + P u) ≤ (∑ i : Fin n, ∑' k : ℕ, hNat (marg i k)) + 1 := by
    intro F
    -- Pointwise Gibbs inequality for each `u ∈ F`.
    have hpt : ∀ u : Fin n → ℕ,
        hNat (P u) + P u ≤
          (∑ i : Fin n, if marg i (u i) ≤ 0 then 0 else -P u * Real.log (marg i (u i))) +
          ∏ i : Fin n, marg i (u i) := by
      intro u
      by_cases hPu : P u = 0
      · rw [hPu, hNat_zero, add_zero]
        have h1 : ∀ i : Fin n,
            (if marg i (u i) ≤ 0 then (0 : ℝ) else -(0 : ℝ) * Real.log (marg i (u i))) = 0 := by
          intro i; split_ifs <;> ring
        simp_rw [h1, Finset.sum_const_zero, zero_add]
        exact Finset.prod_nonneg (fun i _ => hmarg0 i (u i))
      · have hPu_pos : 0 < P u := lt_of_le_of_ne (hP0 u) (Ne.symm hPu)
        have hmi_pos : ∀ i : Fin n, 0 < marg i (u i) := fun i =>
          lt_of_lt_of_le hPu_pos (hP_le_marg u i)
        have hprod_pos : 0 < ∏ i : Fin n, marg i (u i) :=
          Finset.prod_pos (fun i _ => hmi_pos i)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hprod_pos hPu_pos)
        rw [Real.log_div hprod_pos.ne' hPu_pos.ne',
          Real.log_prod (fun i _ => (hmi_pos i).ne')] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hPu_pos.le
        rw [mul_sub, mul_sub, mul_div_cancel₀ _ hPu_pos.ne', mul_one] at hmul
        have hsum_eq :
            (∑ i : Fin n, if marg i (u i) ≤ 0 then 0 else -P u * Real.log (marg i (u i))) =
            -(P u * ∑ i : Fin n, Real.log (marg i (u i))) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (hmi_pos i)))]
          ring
        rw [hsum_eq, hNat_of_pos hPu_pos]
        linarith
    -- Sum `hpt` over `u ∈ F`.
    have hsum1 : ∑ u ∈ F, (hNat (P u) + P u) ≤
        (∑ i : Fin n, ∑ u ∈ F, if marg i (u i) ≤ 0 then 0 else -P u * Real.log (marg i (u i))) +
        ∑ u ∈ F, ∏ i : Fin n, marg i (u i) := by
      calc ∑ u ∈ F, (hNat (P u) + P u)
          ≤ ∑ u ∈ F, ((∑ i : Fin n,
              if marg i (u i) ≤ 0 then 0 else -P u * Real.log (marg i (u i))) +
              ∏ i : Fin n, marg i (u i)) := Finset.sum_le_sum fun u _ => hpt u
        _ = (∑ u ∈ F, ∑ i : Fin n,
              if marg i (u i) ≤ 0 then 0 else -P u * Real.log (marg i (u i))) +
              ∑ u ∈ F, ∏ i : Fin n, marg i (u i) := Finset.sum_add_distrib
        _ = _ := by rw [Finset.sum_comm]
    -- Bound each coordinate sum by `∑' k, hNat (marg i k)`.
    have hcoord : ∀ i : Fin n,
        (∑ u ∈ F, if marg i (u i) ≤ 0 then 0 else -P u * Real.log (marg i (u i))) ≤
        ∑' k : ℕ, hNat (marg i k) := by
      intro i
      let s : Finset ℕ := F.image (fun u => u i)
      have hgroup :
          (∑ u ∈ F, if marg i (u i) ≤ 0 then 0 else -P u * Real.log (marg i (u i))) =
          ∑ k ∈ s, ∑ u ∈ F with u i = k,
            if marg i (u i) ≤ 0 then 0 else -P u * Real.log (marg i (u i)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => u i) (t := s)
          (fun u hu => Finset.mem_image_of_mem _ hu)]
      rw [hgroup]
      calc ∑ k ∈ s, ∑ u ∈ F with u i = k,
            (if marg i (u i) ≤ 0 then 0 else -P u * Real.log (marg i (u i)))
          ≤ ∑ k ∈ s, hNat (marg i k) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hcongr : (∑ u ∈ F with u i = k,
                if marg i (u i) ≤ 0 then 0 else -P u * Real.log (marg i (u i))) =
                (∑ u ∈ F with u i = k, P u) *
                  (if marg i k ≤ 0 then 0 else -Real.log (marg i k)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun u hu => ?_
              have hui : u i = k := (Finset.mem_filter.mp hu).2
              rw [hui]
              split_ifs <;> ring
            rw [hcongr]
            have hmass : ∑ u ∈ F with u i = k, P u ≤ marg i k := by
              rw [← (hmarg i k).tsum_eq]
              have hle := Summable.sum_le_tsum (F.filter (fun u => u i = k))
                (fun u _ => by split_ifs; exact hP0 u; exact le_rfl) (hmarg i k).summable
              refine le_trans (le_of_eq ?_) hle
              refine Finset.sum_congr rfl fun u hu => ?_
              rw [ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_filter.mp hu).2 h)]
            unfold hNat
            split_ifs with h0
            · simp
            · have hk_pos : 0 < marg i k := lt_of_not_ge h0
              have hlog_nn : 0 ≤ -Real.log (marg i k) := by
                linarith [Real.log_nonpos hk_pos.le (hmarg_le1 i k)]
              have := mul_le_mul_of_nonneg_right hmass hlog_nn
              linarith
        _ ≤ ∑' k : ℕ, hNat (marg i k) :=
            Summable.sum_le_tsum s (fun k _ => hNat_nonneg (hmarg_le1 i k)) (hmarg_ent i)
    -- Bound `∑ u ∈ F, ∏ i, marg i (u i) ≤ 1` via a finite product box.
    have hprod_le : ∑ u ∈ F, ∏ i : Fin n, marg i (u i) ≤ 1 := by
      let t : Fin n → Finset ℕ := fun i => F.image (fun u => u i)
      have hF_sub : F ⊆ Fintype.piFinset t := fun u hu =>
        Fintype.mem_piFinset.mpr (fun i => Finset.mem_image_of_mem _ hu)
      have hbox_eq : ∑ u ∈ Fintype.piFinset t, ∏ i : Fin n, marg i (u i) =
          ∏ i : Fin n, ∑ k ∈ t i, marg i k :=
        (Finset.prod_univ_sum t (fun i k => marg i k)).symm
      have hprod_le1 : ∏ i : Fin n, ∑ k ∈ t i, marg i k ≤ 1 := by
        have haux : ∀ (s : Finset (Fin n)), ∏ i ∈ s, ∑ k ∈ t i, marg i k ≤ 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            have ha0 : 0 ≤ ∑ k ∈ t a, marg a k := Finset.sum_nonneg fun k _ => hmarg0 a k
            have ha1 : ∑ k ∈ t a, marg a k ≤ 1 := hmarg_fin_le1 a (t a)
            have hs0 : 0 ≤ ∏ i ∈ s, ∑ k ∈ t i, marg i k :=
              Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun k _ => hmarg0 i k
            nlinarith
        exact haux Finset.univ
      have hsub_le : ∑ u ∈ F, ∏ i : Fin n, marg i (u i) ≤
          ∑ u ∈ Fintype.piFinset t, ∏ i : Fin n, marg i (u i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hF_sub
          (fun u _ _ => Finset.prod_nonneg fun i _ => hmarg0 i (u i))
      linarith
    have hsum_coords : (∑ i : Fin n, ∑ u ∈ F,
        if marg i (u i) ≤ 0 then 0 else -P u * Real.log (marg i (u i))) ≤
        ∑ i : Fin n, ∑' k : ℕ, hNat (marg i k) :=
      Finset.sum_le_sum fun i _ => hcoord i
    linarith
  have hadd_nn : ∀ u : Fin n → ℕ, 0 ≤ hNat (P u) + P u := fun u =>
    add_nonneg (hNat_nonneg (hP_le1 u)) (hP0 u)
  have hadd_sum : Summable (fun u : Fin n → ℕ => hNat (P u) + P u) :=
    summable_of_sum_le hadd_nn hfin_bound
  have hh_sum : Summable (fun u : Fin n → ℕ => hNat (P u)) := by
    have h := hadd_sum.sub hP_sum
    simpa only [add_sub_cancel_right] using h
  have hadd_tsum : ∑' u : Fin n → ℕ, (hNat (P u) + P u) ≤
      (∑ i : Fin n, ∑' k : ℕ, hNat (marg i k)) + 1 :=
    Real.tsum_le_of_sum_le hadd_nn hfin_bound
  rw [hh_sum.tsum_add hP_sum, hP1.tsum_eq] at hadd_tsum
  exact ⟨hh_sum, by linarith⟩

/-- Product of two nonnegative `HasSum` series over `α × β`. -/
lemma hasSum_prod_mul_of_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ} {a b : ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y) (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : α × β => f p.1 * g p.2) (a * b) := by
  classical
  have ha0 : 0 ≤ a := ge_of_tendsto' hf (fun s => Finset.sum_nonneg fun x _ => hf0 x)
  have hb0 : 0 ≤ b := ge_of_tendsto' hg (fun s => Finset.sum_nonneg fun y _ => hg0 y)
  have hprod_sum : Summable (fun p : α × β => f p.1 * g p.2) := by
    refine summable_of_sum_le (c := a * b) (fun p => mul_nonneg (hf0 p.1) (hg0 p.2)) (fun s => ?_)
    have hsub : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd := fun p hp =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    have hf_le : ∑ x ∈ s.image Prod.fst, f x ≤ a := by
      rw [← hf.tsum_eq]
      exact Summable.sum_le_tsum _ (fun x _ => hf0 x) hf.summable
    have hg_le : ∑ y ∈ s.image Prod.snd, g y ≤ b := by
      rw [← hg.tsum_eq]
      exact Summable.sum_le_tsum _ (fun y _ => hg0 y) hg.summable
    calc ∑ p ∈ s, f p.1 * g p.2
        ≤ ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd, f p.1 * g p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun p _ _ => mul_nonneg (hf0 p.1) (hg0 p.2))
      _ = (∑ x ∈ s.image Prod.fst, f x) * (∑ y ∈ s.image Prod.snd, g y) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only
          rw [← Finset.mul_sum]
      _ ≤ a * b := mul_le_mul hf_le hg_le
          (Finset.sum_nonneg fun y _ => hg0 y) ha0
  exact hf.mul hg hprod_sum

/-- Product of `m` i.i.d. countable probability distributions sums to 1. -/
lemma hasSum_prod_pi {m : ℕ} {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1) :
    HasSum (fun q : Fin m → ℕ => ∏ j : Fin m, ρ (q j)) 1 := by
  induction m with
  | zero =>
    have : (fun q : Fin 0 → ℕ => ∏ j : Fin 0, ρ (q j)) = fun _ => 1 := by
      funext q; simp
    rw [this]
    simp
  | succ m ih =>
    let e : (ℕ × (Fin m → ℕ)) ≃ (Fin (m + 1) → ℕ) := Fin.consEquiv (fun _ => ℕ)
    have hmul := hasSum_prod_mul_of_nonneg (f := ρ)
      (g := fun q : Fin m → ℕ => ∏ j : Fin m, ρ (q j))
      hρ0 (fun q => Finset.prod_nonneg fun j _ => hρ0 (q j)) hρ1 ih
    rw [mul_one] at hmul
    refine (e.hasSum_iff (f := fun q : Fin (m + 1) → ℕ => ∏ j : Fin (m + 1), ρ (q j))).mp ?_
    refine hmul.congr_fun fun ⟨k, q⟩ => ?_
    change ∏ j : Fin (m + 1), ρ (Fin.cons (α := fun _ => ℕ) k q j) = ρ k * ∏ j : Fin m, ρ (q j)
    exact Fin.prod_univ_succ (fun j : Fin (m + 1) => ρ (Fin.cons (α := fun _ => ℕ) k q j))

/-- Coordinate marginal of an i.i.d. product distribution on `Fin m → ℕ` equals `ρ`. -/
lemma hasSum_prod_pi_marginal {m : ℕ} {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (i : Fin m) (k : ℕ) :
    HasSum (fun q : Fin m → ℕ => if q i = k then ∏ j : Fin m, ρ (q j) else 0) (ρ k) := by
  classical
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e : (ℕ × (Fin m → ℕ)) ≃ (Fin (m + 1) → ℕ) := Fin.insertNthEquiv (fun _ => ℕ) i
    have h1 : HasSum (fun a : ℕ => if a = k then ρ a else 0) (ρ k) := by
      have : (fun a : ℕ => if a = k then ρ a else 0) = fun a => if a = k then ρ k else 0 := by
        funext a; split_ifs with h; rw [h]; rfl
      rw [this]
      exact hasSum_ite_eq k (ρ k)
    have h2 : HasSum (fun r : Fin m → ℕ => ∏ j : Fin m, ρ (r j)) 1 := hasSum_prod_pi hρ0 hρ1
    have hmul := hasSum_prod_mul_of_nonneg
      (f := fun a : ℕ => if a = k then ρ a else 0)
      (g := fun r : Fin m → ℕ => ∏ j : Fin m, ρ (r j))
      (fun a => by split_ifs; exact hρ0 a; exact le_rfl)
      (fun r => Finset.prod_nonneg fun j _ => hρ0 (r j)) h1 h2
    rw [mul_one] at hmul
    refine (e.hasSum_iff (f := fun q : Fin (m + 1) → ℕ =>
      if q i = k then ∏ j : Fin (m + 1), ρ (q j) else 0)).mp ?_
    refine hmul.congr_fun fun ⟨a, r⟩ => ?_
    change (if e (a, r) i = k then ∏ j : Fin (m + 1), ρ (e (a, r) j) else 0) =
      (if a = k then ρ a else 0) * ∏ j : Fin m, ρ (r j)
    have he_i : e (a, r) i = a := by simp [e]
    have hprod : ∏ j : Fin (m + 1), ρ (e (a, r) j) = ρ a * ∏ j : Fin m, ρ (r j) := by
      have := Fin.prod_univ_succAbove (fun j : Fin (m + 1) => ρ (e (a, r) j)) i
      rw [this, he_i]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [e]
    rw [he_i, hprod]
    split_ifs <;> ring

/-- Entropy of `m` i.i.d. countable random variables is at most `m` times single-letter entropy. -/
lemma tsum_hNat_pi_prod_le {m : ℕ} {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (hρ_ent : Summable (fun k => hNat (ρ k))) :
    Summable (fun q : Fin m → ℕ => hNat (∏ j : Fin m, ρ (q j))) ∧
      ∑' q : Fin m → ℕ, hNat (∏ j : Fin m, ρ (q j)) ≤ (m : ℝ) * ∑' k : ℕ, hNat (ρ k) := by
  have h := tsum_hNat_pi_le_sum (n := m)
    (P := fun q : Fin m → ℕ => ∏ j : Fin m, ρ (q j))
    (fun q => Finset.prod_nonneg fun j _ => hρ0 (q j))
    (hasSum_prod_pi hρ0 hρ1)
    (marg := fun _ k => ρ k)
    (fun i k => hasSum_prod_pi_marginal hρ0 hρ1 i k)
    (fun _ => hρ_ent)
  refine ⟨h.1, ?_⟩
  have hsum_eq : (∑ _i : Fin m, ∑' k : ℕ, hNat (ρ k)) = (m : ℝ) * ∑' k : ℕ, hNat (ρ k) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [h.2]

/-- Invariance of `vlCodeEntropy` under injective reindexing `ι : W → ℕ`. -/
lemma vlCodeEntropy_comp_injective {n : ℕ} {W : Type*}
    (encW : (Fin n → ℝ) → W) {ι : W → ℕ} (hι : Function.Injective ι) :
    vlCodeEntropy n (ι ∘ encW) =
      ∑' w : W, ENNReal.ofReal (hNat ((cauchyMeasureN n (encW ⁻¹' {w})).toReal)) := by
  unfold vlCodeEntropy
  have hzero : ∀ k : ℕ, k ∉ Set.range ι →
      (let p := (cauchyMeasureN n ((ι ∘ encW) ⁻¹' {k})).toReal
       ENNReal.ofReal (if p ≤ 0 then 0 else -p * Real.log p)) = 0 := by
    intro k hk
    have hemp : (ι ∘ encW) ⁻¹' {k} = ∅ := by
      ext s
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]
      intro h
      exact hk ⟨encW s, h⟩
    simp [hemp]
  have hsupp : Function.support (fun k : ℕ =>
      let p := (cauchyMeasureN n ((ι ∘ encW) ⁻¹' {k})).toReal
      ENNReal.ofReal (if p ≤ 0 then 0 else -p * Real.log p)) ⊆ Set.range ι := by
    intro k hk
    by_contra hnot
    exact hk (hzero k hnot)
  rw [← hι.tsum_eq hsupp]
  refine tsum_congr fun w => ?_
  have hpre : (ι ∘ encW) ⁻¹' {ι w} = encW ⁻¹' {w} := by
    ext s
    simp [hι.eq_iff]
  rw [hpre]
  rfl

/-! ### Section 2: Cauchy Tail Probability Bounds -/

/-- Upper bound `P(|S| > A) ≤ 2 / (π A)` for `A > 0`. -/
lemma cauchy_tail_le {A : ℝ} (hA : 0 < A) :
    (cauchyMeasure {s : ℝ | A < |s|}).toReal ≤ 2 / (Real.pi * A) := by
  have hset : {s : ℝ | A < |s|} = Set.Iio (-A) ∪ Set.Ioi A := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor <;> (rintro (h | h) <;> [right; left] <;> linarith)
  -- Upper bound on `(A, ∞)` using `cauchyPDF s ≤ (π s²)⁻¹`.
  have hIoi : cauchyMeasure (Set.Ioi A) ≤ ENNReal.ofReal (1 / (Real.pi * A)) := by
    unfold cauchyMeasure
    rw [withDensity_apply _ measurableSet_Ioi]
    have hpt : ∀ s ∈ Set.Ioi A, ENNReal.ofReal (cauchyPDF s) ≤
        ENNReal.ofReal (Real.pi⁻¹ * s ^ (-2 : ℝ)) := by
      intro s hs
      rw [Set.mem_Ioi] at hs
      have hs_pos : 0 < s := lt_trans hA hs
      refine ENNReal.ofReal_le_ofReal ?_
      rw [cauchyPDF_eq_mul]
      have hpow : s ^ (-2 : ℝ) = (s ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_pos.le,
          Real.rpow_natCast]
      rw [hpow]
      have h1 : s ^ 2 ≤ 1 + s ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1) (inv_nonneg.mpr Real.pi_pos.le)
    have hint : IntegrableOn (fun s : ℝ => Real.pi⁻¹ * s ^ (-2 : ℝ)) (Set.Ioi A) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hA).const_mul Real.pi⁻¹
    have hval : ∫ s in Set.Ioi A, Real.pi⁻¹ * s ^ (-2 : ℝ) = 1 / (Real.pi * A) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hA]
      have h1 : -A ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1) = A⁻¹ := by
        rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
        ring
      rw [h1]
      field_simp [Real.pi_pos.ne', hA.ne']
    calc ∫⁻ s in Set.Ioi A, ENNReal.ofReal (cauchyPDF s)
        ≤ ∫⁻ s in Set.Ioi A, ENNReal.ofReal (Real.pi⁻¹ * s ^ (-2 : ℝ)) :=
          setLIntegral_mono' measurableSet_Ioi hpt
      _ = ENNReal.ofReal (∫ s in Set.Ioi A, Real.pi⁻¹ * s ^ (-2 : ℝ)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint]
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          have hs_pos : 0 < s := lt_trans hA hs
          positivity
      _ = ENNReal.ofReal (1 / (Real.pi * A)) := by rw [hval]
  -- Symmetry: `cauchyMeasure (Set.Iio (-A)) = cauchyMeasure (Set.Ioi A)`.
  have hIio : cauchyMeasure (Set.Iio (-A)) = cauchyMeasure (Set.Ioi A) := by
    unfold cauchyMeasure
    rw [withDensity_apply _ measurableSet_Iio, withDensity_apply _ measurableSet_Ioi]
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iio (-A) = Set.Ioi A := by
      ext s; simp
    have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
    have h1 := hneg.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun s => ENNReal.ofReal (cauchyPDF s)) (Set.Iio (-A))
    rw [hpre] at h1
    rw [← h1]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp [cauchyPDF]
  have htotal : cauchyMeasure {s : ℝ | A < |s|} ≤ ENNReal.ofReal (2 / (Real.pi * A)) := by
    rw [hset]
    calc cauchyMeasure (Set.Iio (-A) ∪ Set.Ioi A)
        ≤ cauchyMeasure (Set.Iio (-A)) + cauchyMeasure (Set.Ioi A) := measure_union_le _ _
      _ = cauchyMeasure (Set.Ioi A) + cauchyMeasure (Set.Ioi A) := by rw [hIio]
      _ ≤ ENNReal.ofReal (1 / (Real.pi * A)) + ENNReal.ofReal (1 / (Real.pi * A)) :=
          add_le_add hIoi hIoi
      _ = ENNReal.ofReal (2 / (Real.pi * A)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) htotal

/-- Positivity of the Cauchy tail probability `P(|S| > A) > 0`. -/
lemma cauchy_tail_pos {A : ℝ} (hA : 0 < A) :
    0 < (cauchyMeasure {s : ℝ | A < |s|}).toReal := by
  have hsub : Set.Icc (A + 1) (A + 2) ⊆ {s : ℝ | A < |s|} := by
    intro s hs
    simp only [Set.mem_ofPred_eq]
    have : A < s := by linarith [hs.1]
    exact lt_of_lt_of_le this (le_abs_self s)
  have hlow : ENNReal.ofReal (cauchyPDF (A + 2)) ≤ cauchyMeasure (Set.Icc (A + 1) (A + 2)) := by
    unfold cauchyMeasure
    rw [withDensity_apply _ measurableSet_Icc]
    calc ENNReal.ofReal (cauchyPDF (A + 2))
        = ENNReal.ofReal (cauchyPDF (A + 2)) * volume (Set.Icc (A + 1) (A + 2)) := by
          rw [Real.volume_Icc, show A + 2 - (A + 1) = 1 by ring, ENNReal.ofReal_one, mul_one]
      _ = ∫⁻ _ in Set.Icc (A + 1) (A + 2), ENNReal.ofReal (cauchyPDF (A + 2)) :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ s in Set.Icc (A + 1) (A + 2), ENNReal.ofReal (cauchyPDF s) := by
          refine setLIntegral_mono' measurableSet_Icc fun s hs => ENNReal.ofReal_le_ofReal ?_
          unfold cauchyPDF
          have hsq : s ^ 2 ≤ (A + 2) ^ 2 := by nlinarith [hs.1, hs.2]
          exact one_div_le_one_div_of_le (mul_pos Real.pi_pos (by positivity))
            (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)
  have hpos_meas : cauchyMeasure {s : ℝ | A < |s|} ≠ 0 := by
    intro h0
    have h1 : ENNReal.ofReal (cauchyPDF (A + 2)) ≤ 0 := by
      calc ENNReal.ofReal (cauchyPDF (A + 2))
          ≤ cauchyMeasure (Set.Icc (A + 1) (A + 2)) := hlow
        _ ≤ cauchyMeasure {s : ℝ | A < |s|} := measure_mono hsub
        _ = 0 := h0
    have h2 : (0 : ℝ≥0∞) < ENNReal.ofReal (cauchyPDF (A + 2)) :=
      ENNReal.ofReal_pos.mpr (cauchyPDF_pos (A + 2))
    exact not_lt_of_ge h1 h2
  exact ENNReal.toReal_pos hpos_meas (measure_ne_top _ _)

lemma measurableSet_body (A : ℝ) : MeasurableSet {s : ℝ | |s| ≤ A} :=
  measurableSet_le continuous_abs.measurable measurable_const

lemma measurableSet_tail (A : ℝ) : MeasurableSet {s : ℝ | A < |s|} :=
  measurableSet_lt measurable_const continuous_abs.measurable

lemma cauchy_body_add_tail (A : ℝ) :
    (cauchyMeasure {s : ℝ | |s| ≤ A}).toReal + (cauchyMeasure {s : ℝ | A < |s|}).toReal = 1 := by
  have hcompl : {s : ℝ | A < |s|} = {s : ℝ | |s| ≤ A}ᶜ := by
    ext s; simp [not_le]
  rw [hcompl]
  have hsum : cauchyMeasure {s : ℝ | |s| ≤ A} + cauchyMeasure {s : ℝ | |s| ≤ A}ᶜ = 1 := by
    rw [measure_add_measure_compl (measurableSet_body A), measure_univ]
  have := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
  exact this

/-! ### Section 3: Fine Grid Discretization on `[-A, A]` & Body Coupling Lemma -/

/-- Center of bin `j ∈ Fin K` partitioning `[-A, A]` into `K` equal cells of width `2A / K`. -/
noncomputable def binCenter (A : ℝ) (K : ℕ) (j : Fin K) : ℝ :=
  -A + ((j : ℝ) + 1 / 2) * (2 * A / (K : ℝ))

/-- Fine uniform bin index on `[-A, A]` with `K > 0` bins. -/
noncomputable def binA (A : ℝ) (K : ℕ) (hK : 0 < K) (s : ℝ) : Fin K :=
  ⟨min (K - 1) (Int.toNat ⌊(s + A) / (2 * A / (K : ℝ))⌋), by omega⟩

/-- Clamping map onto `[-A, A]`. -/
def clampA (A : ℝ) (y : ℝ) : ℝ := max (-A) (min A y)

/-- Discretized source map `ℝ → Option (Fin K)`: `some (binA s)` on `[-A, A]`, `none` outside. -/
noncomputable def fA (A : ℝ) (K : ℕ) (hK : 0 < K) (s : ℝ) : Option (Fin K) :=
  if |s| ≤ A then some (binA A K hK s) else none

/-- Discretized reproduction map `ℝ → Fin K`: clamp to `[-A, A]` then bin. -/
noncomputable def gA (A : ℝ) (K : ℕ) (hK : 0 < K) (y : ℝ) : Fin K :=
  binA A K hK (clampA A y)

/-- Squared-error distortion on bin centers of `Fin K`. -/
noncomputable def sqDistK (A : ℝ) (K : ℕ) : Distortion (Fin K) (Fin K) where
  dist := fun x y => (binCenter A K x - binCenter A K y) ^ 2
  nonneg := fun _ _ => sq_nonneg _

local instance (K : ℕ) : MeasurableSpace (Option (Fin K)) := ⊤
local instance (K : ℕ) : DiscreteMeasurableSpace (Option (Fin K)) := ⟨fun _ => trivial⟩

lemma measurable_floor_real : Measurable (fun x : ℝ => ⌊x⌋) := by
  refine measurable_to_countable' fun z => ?_
  have hpre : (fun x : ℝ => ⌊x⌋) ⁻¹' {z} = Set.Ico (z : ℝ) ((z : ℝ) + 1) := by
    ext x
    simp
  rw [hpre]
  exact measurableSet_Ico

lemma measurable_binA (A : ℝ) (K : ℕ) (hK : 0 < K) : Measurable (binA A K hK) := by
  unfold binA
  have hfl : Measurable (fun s : ℝ => ⌊(s + A) / (2 * A / (K : ℝ))⌋) :=
    measurable_floor_real.comp ((measurable_id.add measurable_const).div_const _)
  have hnat : Measurable (fun z : ℤ => (⟨min (K - 1) z.toNat, by omega⟩ : Fin K)) :=
    measurable_of_countable _
  exact hnat.comp hfl

lemma measurable_fA (A : ℝ) (K : ℕ) (hK : 0 < K) : Measurable (fA A K hK) := by
  unfold fA
  exact Measurable.ite (measurableSet_body A)
    ((measurable_of_countable Option.some).comp (measurable_binA A K hK))
    measurable_const

lemma measurable_clampA (A : ℝ) : Measurable (clampA A) := by
  unfold clampA
  exact measurable_const.max (measurable_const.min measurable_id)

lemma measurable_gA (A : ℝ) (K : ℕ) (hK : 0 < K) : Measurable (gA A K hK) :=
  (measurable_binA A K hK).comp (measurable_clampA A)

lemma binCenter_mem_Icc {A : ℝ} (hA : 0 < A) {K : ℕ} (hK : 0 < K) (j : Fin K) :
    -A ≤ binCenter A K j ∧ binCenter A K j ≤ A := by
  unfold binCenter
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hη : 0 < 2 * A / (K : ℝ) := div_pos (by linarith) hKr
  have hj_lt : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j.1
  have hprod_le : ((j : ℝ) + 1 / 2) * (2 * A / (K : ℝ)) ≤ 2 * A := by
    calc ((j : ℝ) + 1 / 2) * (2 * A / (K : ℝ))
        ≤ (K : ℝ) * (2 * A / (K : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = 2 * A := mul_div_cancel₀ _ hKr.ne'
  constructor <;> nlinarith

lemma abs_sub_binCenter_le {A : ℝ} (hA : 0 < A) {K : ℕ} (hK : 0 < K) {s : ℝ} (hs : |s| ≤ A) :
    |s - binCenter A K (binA A K hK s)| ≤ (2 * A / (K : ℝ)) / 2 := by
  set η : ℝ := 2 * A / (K : ℝ) with hηdef
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hη : 0 < η := div_pos (by linarith) hKr
  have hKη : (K : ℝ) * η = 2 * A := mul_div_cancel₀ _ hKr.ne'
  have hs_lo : -A ≤ s := (abs_le.mp hs).1
  have hs_hi : s ≤ A := (abs_le.mp hs).2
  by_cases hsA : s = A
  · rw [hsA]
    have hdiv : (A + A) / η = (K : ℝ) := by
      rw [show A + A = 2 * A by ring, ← hKη, mul_div_cancel_right₀ _ hη.ne']
    have hbin : (binA A K hK A).1 = K - 1 := by
      unfold binA
      dsimp only
      rw [← hηdef, hdiv, Int.floor_natCast, Int.toNat_natCast]
      omega
    unfold binCenter
    rw [hbin, ← hηdef]
    have hKm1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hK), Nat.cast_one]
    rw [hKm1]
    have hval : A - (-A + ((K : ℝ) - 1 + 1 / 2) * η) = η / 2 := by nlinarith
    rw [hval, abs_of_pos (half_pos hη)]
  · have hs_lt : s < A := lt_of_le_of_ne hs_hi hsA
    have hratio0 : 0 ≤ (s + A) / η := div_nonneg (by linarith) hη.le
    have hratio_lt : (s + A) / η < (K : ℝ) := by
      rw [div_lt_iff₀ hη, hKη]; linarith
    have hfl0 : 0 ≤ ⌊(s + A) / η⌋ := Int.floor_nonneg.mpr hratio0
    have hfl_lt : ⌊(s + A) / η⌋ < (K : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hratio_lt)
    have htoNat_le : ⌊(s + A) / η⌋.toNat ≤ K - 1 := by omega
    have hbin : (binA A K hK s).1 = ⌊(s + A) / η⌋.toNat := by
      simp only [binA, ← hηdef, min_eq_right htoNat_le]
    have hcast : ((binA A K hK s).1 : ℝ) = (⌊(s + A) / η⌋ : ℝ) := by
      rw [hbin]
      have : ((⌊(s + A) / η⌋.toNat : ℕ) : ℤ) = ⌊(s + A) / η⌋ := Int.toNat_of_nonneg hfl0
      exact_mod_cast this
    unfold binCenter
    rw [hcast, ← hηdef]
    have h1 : (⌊(s + A) / η⌋ : ℝ) * η ≤ s + A := (le_div_iff₀ hη).mp (Int.floor_le _)
    have h2 : s + A < ((⌊(s + A) / η⌋ : ℝ) + 1) * η := (div_lt_iff₀ hη).mp (Int.lt_floor_add_one _)
    rw [abs_le]
    constructor <;> linarith

lemma clampA_abs_le {A : ℝ} (hA : 0 < A) (y : ℝ) : |clampA A y| ≤ A := by
  unfold clampA
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma abs_sub_clampA_le {A : ℝ} (hA : 0 < A) {s : ℝ} (hs : |s| ≤ A) (y : ℝ) :
    |s - clampA A y| ≤ |s - y| := by
  have hs_lo : -A ≤ s := (abs_le.mp hs).1
  have hs_hi : s ≤ A := (abs_le.mp hs).2
  unfold clampA
  by_cases hy1 : A ≤ y
  · have hmin : min A y = A := min_eq_left hy1
    have hmax : max (-A) A = A := max_eq_right (by linarith)
    rw [hmin, hmax, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · push Not at hy1
    have hmin : min A y = y := min_eq_right hy1.le
    rw [hmin]
    by_cases hy2 : y ≤ -A
    · rw [max_eq_left hy2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · push Not at hy2
      rw [max_eq_right hy2.le]

lemma sq_binCenter_sub_le {A : ℝ} (hA : 0 < A) {K : ℕ} (hK : 0 < K) {s : ℝ} (hs : |s| ≤ A)
    (y : ℝ) :
    (binCenter A K (binA A K hK s) - binCenter A K (gA A K hK y)) ^ 2 ≤
      (s - y) ^ 2 + 4 * A * (2 * A / (K : ℝ)) + (2 * A / (K : ℝ)) ^ 2 := by
  set η : ℝ := 2 * A / (K : ℝ)
  have hη : 0 < η := div_pos (by linarith) (Nat.cast_pos.mpr hK)
  have h1 : |s - binCenter A K (binA A K hK s)| ≤ η / 2 := abs_sub_binCenter_le hA hK hs
  have h2 : |clampA A y - binCenter A K (gA A K hK y)| ≤ η / 2 :=
    abs_sub_binCenter_le hA hK (clampA_abs_le hA y)
  have h3 : |s - clampA A y| ≤ |s - y| := abs_sub_clampA_le hA hs y
  have h4 : |s - clampA A y| ≤ 2 * A := by
    have hs_b := abs_le.mp hs
    have hc_b := abs_le.mp (clampA_abs_le hA y)
    rw [abs_le]; constructor <;> linarith
  have htri : |binCenter A K (binA A K hK s) - binCenter A K (gA A K hK y)| ≤
      |s - clampA A y| + η := by
    have heq : binCenter A K (binA A K hK s) - binCenter A K (gA A K hK y) =
        -(s - binCenter A K (binA A K hK s)) + (s - clampA A y) +
        (clampA A y - binCenter A K (gA A K hK y)) := by ring
    rw [heq]
    have ht1 := abs_add_le (-(s - binCenter A K (binA A K hK s)) + (s - clampA A y))
      (clampA A y - binCenter A K (gA A K hK y))
    have ht2 := abs_add_le (-(s - binCenter A K (binA A K hK s))) (s - clampA A y)
    rw [abs_neg] at ht2
    linarith
  have hsq1 : (binCenter A K (binA A K hK s) - binCenter A K (gA A K hK y)) ^ 2 ≤
      (|s - clampA A y| + η) ^ 2 := by
    rw [← sq_abs (binCenter A K (binA A K hK s) - binCenter A K (gA A K hK y))]
    exact pow_le_pow_left₀ (abs_nonneg _) htri 2
  have hsq2 : |s - clampA A y| ^ 2 ≤ (s - y) ^ 2 := by
    rw [← sq_abs (s - y)]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  nlinarith

lemma sq_sub_binCenter_le {A : ℝ} (hA : 0 < A) {K : ℕ} (hK : 0 < K) {s : ℝ} (hs : |s| ≤ A)
    (j : Fin K) :
    (s - binCenter A K j) ^ 2 ≤
      (binCenter A K (binA A K hK s) - binCenter A K j) ^ 2 +
        2 * A * (2 * A / (K : ℝ)) + (2 * A / (K : ℝ)) ^ 2 / 4 := by
  set η : ℝ := 2 * A / (K : ℝ)
  have hη : 0 < η := div_pos (by linarith) (Nat.cast_pos.mpr hK)
  have h1 : |s - binCenter A K (binA A K hK s)| ≤ η / 2 := abs_sub_binCenter_le hA hK hs
  have hc1 := binCenter_mem_Icc hA hK (binA A K hK s)
  have hc2 := binCenter_mem_Icc hA hK j
  have hdiff : |binCenter A K (binA A K hK s) - binCenter A K j| ≤ 2 * A := by
    rw [abs_le]; constructor <;> linarith
  have htri : |s - binCenter A K j| ≤
      |binCenter A K (binA A K hK s) - binCenter A K j| + η / 2 := by
    have heq : s - binCenter A K j =
        (s - binCenter A K (binA A K hK s)) +
        (binCenter A K (binA A K hK s) - binCenter A K j) := by ring
    rw [heq]
    linarith [abs_add_le (s - binCenter A K (binA A K hK s))
      (binCenter A K (binA A K hK s) - binCenter A K j)]
  have hsq : (s - binCenter A K j) ^ 2 ≤
      (|binCenter A K (binA A K hK s) - binCenter A K j| + η / 2) ^ 2 := by
    rw [← sq_abs (s - binCenter A K j)]
    exact pow_le_pow_left₀ (abs_nonneg _) htri 2
  have hsq_eq : |binCenter A K (binA A K hK s) - binCenter A K j| ^ 2 =
      (binCenter A K (binA A K hK s) - binCenter A K j) ^ 2 := sq_abs _
  nlinarith

/-- Finite-alphabet conditioning inequality: for any `Q : ProbDist (Option α × β)` with
    `q = P(X ≠ none) > 0`, conditioning on `X = some _` satisfies `q * I(Q_body) ≤ I(Q)`. -/
lemma mul_mutualInfo_some_le {α β : Type*} [Fintype α] [Fintype β]
    (Q : ProbDist (Option α × β))
    (hq_pos : 0 < ∑ a : α, Q.fst.pmf (some a)) :
    let q := ∑ a : α, Q.fst.pmf (some a)
    let Q_body : ProbDist (α × β) :=
      { pmf := fun ab => Q.pmf (some ab.1, ab.2) / q
        nonneg := fun ab => div_nonneg (Q.nonneg _) hq_pos.le
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.sum_div]
          have hsum : ∑ a : α, ∑ b : β, Q.pmf (some a, b) = q := rfl
          rw [hsum, div_self hq_pos.ne'] }
    q * mutualInfo Q_body ≤ mutualInfo Q := by
  intro q Q_body
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hbody_fst : ∀ a : α, Q_body.fst.pmf a = Q.fst.pmf (some a) / q := fun a => by
    change ∑ b : β, Q.pmf (some a, b) / q = (∑ b : β, Q.pmf (some a, b)) / q
    rw [← Finset.sum_div]
  have hbody_snd : ∀ b : β, Q_body.snd.pmf b = (∑ a : α, Q.pmf (some a, b)) / q := fun b => by
    change ∑ a : α, Q.pmf (some a, b) / q = (∑ a : α, Q.pmf (some a, b)) / q
    rw [← Finset.sum_div]
  have hac_some : AbsCont Q_body.snd Q.snd := by
    intro b hb
    rw [hbody_snd]
    have hsum0 : ∑ a : α, Q.pmf (some a, b) = 0 := by
      have hle : ∑ a : α, Q.pmf (some a, b) ≤ Q.snd.pmf b := by
        change ∑ a : α, Q.pmf (some a, b) ≤ ∑ o : Option α, Q.pmf (o, b)
        rw [Fintype.sum_option]
        linarith [Q.nonneg (none, b)]
      exact le_antisymm (by linarith) (Finset.sum_nonneg fun a _ => Q.nonneg _)
    simp [hsum0]
  have hkl_some_nn : 0 ≤ klDivergence Q_body.snd Q.snd :=
    klDivergence_nonneg Q_body.snd Q.snd hac_some
  -- Split `mutualInfo Q = klDivergence Q (Q.fst.prod Q.snd)` into `none` and `some` parts.
  rw [mutualInfo_eq_klDivergence Q, mutualInfo_eq_klDivergence Q_body]
  have hsplit : klDivergence Q (Q.fst.prod Q.snd) =
      (∑ b : β, if Q.pmf (none, b) ≤ 0 then 0
        else Q.pmf (none, b) * log2 (Q.pmf (none, b) / (Q.fst.pmf none * Q.snd.pmf b))) +
      (∑ a : α, ∑ b : β, if Q.pmf (some a, b) ≤ 0 then 0
        else Q.pmf (some a, b) * log2 (Q.pmf (some a, b) / (Q.fst.pmf (some a) * Q.snd.pmf b))) := by
    unfold klDivergence
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    rfl
  -- Nonnegativity of the `none` part.
  have hnone_nn : 0 ≤ ∑ b : β, if Q.pmf (none, b) ≤ 0 then 0
      else Q.pmf (none, b) * log2 (Q.pmf (none, b) / (Q.fst.pmf none * Q.snd.pmf b)) := by
    by_cases h0 : Q.fst.pmf none = 0
    · have hall0 : ∀ b : β, Q.pmf (none, b) = 0 := fun b =>
        le_antisymm (by
          have hle : Q.pmf (none, b) ≤ Q.fst.pmf none :=
            Finset.single_le_sum (fun b' _ => Q.nonneg (none, b')) (Finset.mem_univ b)
          linarith) (Q.nonneg _)
      simp [hall0]
    · have hpos : 0 < Q.fst.pmf none := lt_of_le_of_ne (Q.fst.nonneg none) (Ne.symm h0)
      let Q_none : ProbDist β :=
        { pmf := fun b => Q.pmf (none, b) / Q.fst.pmf none
          nonneg := fun b => div_nonneg (Q.nonneg _) hpos.le
          sum_one := by
            rw [← Finset.sum_div]
            exact div_self hpos.ne' }
      have hac_none : AbsCont Q_none Q.snd := by
        intro b hb
        have hle : Q.pmf (none, b) ≤ Q.snd.pmf b :=
          Finset.single_le_sum (fun o _ => Q.nonneg (o, b)) (Finset.mem_univ none)
        have : Q.pmf (none, b) = 0 := le_antisymm (by linarith) (Q.nonneg _)
        simp [Q_none, this]
      have heq : (∑ b : β, if Q.pmf (none, b) ≤ 0 then 0
          else Q.pmf (none, b) * log2 (Q.pmf (none, b) / (Q.fst.pmf none * Q.snd.pmf b))) =
          Q.fst.pmf none * klDivergence Q_none Q.snd := by
        unfold klDivergence
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hpb : Q.pmf (none, b) ≤ 0
        · have hp0 : Q.pmf (none, b) = 0 := le_antisymm hpb (Q.nonneg _)
          simp [Q_none, hp0]
        · have hpb_pos : 0 < Q.pmf (none, b) := lt_of_not_ge hpb
          have hqb_pos : 0 < Q_none.pmf b := div_pos hpb_pos hpos
          rw [ite_eq_right_iff.mpr (fun h => absurd h hpb),
            ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hqb_pos))]
          dsimp [Q_none]
          have hdiv : Q.pmf (none, b) / (Q.fst.pmf none * Q.snd.pmf b) =
              Q.pmf (none, b) / Q.fst.pmf none / Q.snd.pmf b := by
            rw [div_div]
          rw [hdiv]
          field_simp [hpos.ne']
      rw [heq]
      exact mul_nonneg hpos.le (klDivergence_nonneg Q_none Q.snd hac_none)
  -- Exact identity for the `some` part.
  have hsome_eq : (∑ a : α, ∑ b : β, if Q.pmf (some a, b) ≤ 0 then 0
      else Q.pmf (some a, b) * log2 (Q.pmf (some a, b) / (Q.fst.pmf (some a) * Q.snd.pmf b))) =
      q * klDivergence Q_body (Q_body.fst.prod Q_body.snd) +
      q * klDivergence Q_body.snd Q.snd := by
    have hlog2_mul : ∀ x y : ℝ, 0 < x → 0 < y → log2 (x * y) = log2 x + log2 y :=
      fun x y hx hy => by unfold log2; rw [Real.log_mul hx.ne' hy.ne', add_div]
    have hterm : ∀ (a : α) (b : β),
        (if Q.pmf (some a, b) ≤ 0 then 0
          else Q.pmf (some a, b) *
            log2 (Q.pmf (some a, b) / (Q.fst.pmf (some a) * Q.snd.pmf b))) =
        (if Q_body.pmf (a, b) ≤ 0 then 0
          else q * (Q_body.pmf (a, b) *
            log2 (Q_body.pmf (a, b) / (Q_body.fst.pmf a * Q_body.snd.pmf b)))) +
        (if Q_body.snd.pmf b ≤ 0 then 0
          else Q.pmf (some a, b) * log2 (Q_body.snd.pmf b / Q.snd.pmf b)) := by
      intro a b
      by_cases hp : Q.pmf (some a, b) ≤ 0
      · have hp0 : Q.pmf (some a, b) = 0 := le_antisymm hp (Q.nonneg _)
        have hbp0 : Q_body.pmf (a, b) = 0 := by simp [Q_body, hp0]
        simp [hp0, hbp0]
      · have hp_pos : 0 < Q.pmf (some a, b) := lt_of_not_ge hp
        have hbp_pos : 0 < Q_body.pmf (a, b) := div_pos hp_pos hq_pos
        have hfst_pos : 0 < Q.fst.pmf (some a) := lt_of_lt_of_le hp_pos
          (Finset.single_le_sum (fun b' _ => Q.nonneg (some a, b')) (Finset.mem_univ b))
        have hbfst_pos : 0 < Q_body.fst.pmf a := by rw [hbody_fst]; exact div_pos hfst_pos hq_pos
        have hbsnd_pos : 0 < Q_body.snd.pmf b := lt_of_lt_of_le hbp_pos
          (Finset.single_le_sum (fun a' _ => Q_body.nonneg (a', b)) (Finset.mem_univ a))
        have hsnd_pos : 0 < Q.snd.pmf b := lt_of_lt_of_le hp_pos
          (Finset.single_le_sum (fun o _ => Q.nonneg (o, b)) (Finset.mem_univ (some a)))
        rw [ite_eq_right_iff.mpr (fun h => absurd h hp),
          ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hbp_pos)),
          ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hbsnd_pos))]
        have hratio : Q.pmf (some a, b) / (Q.fst.pmf (some a) * Q.snd.pmf b) =
            (Q_body.pmf (a, b) / (Q_body.fst.pmf a * Q_body.snd.pmf b)) *
            (Q_body.snd.pmf b / Q.snd.pmf b) := by
          have h1 : Q_body.pmf (a, b) = Q.pmf (some a, b) / q := rfl
          rw [h1, hbody_fst]
          field_simp [hq_ne, hfst_pos.ne', hbsnd_pos.ne', hsnd_pos.ne']
        rw [hratio, hlog2_mul _ _ (div_pos hbp_pos (mul_pos hbfst_pos hbsnd_pos))
          (div_pos hbsnd_pos hsnd_pos)]
        have hqmul : q * Q_body.pmf (a, b) = Q.pmf (some a, b) := by
          change q * (Q.pmf (some a, b) / q) = Q.pmf (some a, b)
          exact mul_div_cancel₀ _ hq_ne
        rw [← hqmul]
        ring
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · unfold klDivergence
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      change _ = q * if Q_body.pmf (a, b) ≤ 0 then 0
        else Q_body.pmf (a, b) * log2 (Q_body.pmf (a, b) / (Q_body.fst.pmf a * Q_body.snd.pmf b))
      split_ifs <;> ring
    · rw [Finset.sum_comm]
      unfold klDivergence
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : Q_body.snd.pmf b ≤ 0
      · simp [hb]
      · simp only [hb, ↓reduceIte, ← Finset.sum_mul]
        have hsum_a : ∑ a : α, Q.pmf (some a, b) = q * Q_body.snd.pmf b := by
          rw [hbody_snd, mul_div_cancel₀ _ hq_ne]
        rw [hsum_a]
        ring
  rw [hsplit, hsome_eq]
  have h1 : 0 ≤ q * klDivergence Q_body.snd Q.snd := mul_nonneg hq_pos.le hkl_some_nn
  linarith

/-- Finite body source distribution `P(binA S = j | |S| ≤ A)` on `Fin K`. -/
noncomputable def bodySourceDist (A : ℝ) (K : ℕ) (hK : 0 < K)
    (hq_pos : 0 < (cauchyMeasure {s : ℝ | |s| ≤ A}).toReal) : ProbDist (Fin K) where
  pmf := fun j =>
    (cauchyMeasure ({s : ℝ | |s| ≤ A} ∩ binA A K hK ⁻¹' {j})).toReal /
      (cauchyMeasure {s : ℝ | |s| ≤ A}).toReal
  nonneg := fun j => div_nonneg ENNReal.toReal_nonneg hq_pos.le
  sum_one := by
    rw [← Finset.sum_div]
    have hunion : {s : ℝ | |s| ≤ A} =
        ⋃ j : Fin K, ({s : ℝ | |s| ≤ A} ∩ binA A K hK ⁻¹' {j}) := by
      ext s
      simp
    have hdisj : Pairwise (Function.onFun Disjoint
        (fun j : Fin K => {s : ℝ | |s| ≤ A} ∩ binA A K hK ⁻¹' {j})) := by
      intro i j hij
      refine Set.disjoint_left.mpr fun s hi hj => hij ?_
      exact hi.2.symm.trans hj.2
    have hmeas : ∀ j : Fin K, MeasurableSet ({s : ℝ | |s| ≤ A} ∩ binA A K hK ⁻¹' {j}) :=
      fun j => (measurableSet_body A).inter (measurable_binA A K hK (measurableSet_singleton j))
    have hsum_enn : ∑ j : Fin K, cauchyMeasure ({s : ℝ | |s| ≤ A} ∩ binA A K hK ⁻¹' {j}) =
        cauchyMeasure {s : ℝ | |s| ≤ A} := by
      conv_rhs => rw [hunion]
      rw [measure_iUnion hdisj hmeas, tsum_fintype]
    have hsum_real : ∑ j : Fin K,
        (cauchyMeasure ({s : ℝ | |s| ≤ A} ∩ binA A K hK ⁻¹' {j})).toReal =
        (cauchyMeasure {s : ℝ | |s| ≤ A}).toReal := by
      rw [← ENNReal.toReal_sum (fun j _ => measure_ne_top _ _), hsum_enn]
    rw [hsum_real, div_self hq_pos.ne']

/-- **Body Discretization Lemma**:
    Any coupling `ν` on `ℝ × ℝ` with `ν.map Prod.fst = cauchyMeasure`, distortion `≤ D_ν`,
    and `klDiv ≤ R_ν` induces a finite-alphabet coupling `Q_body : ProbDist (Fin K × Fin K)`
    with first marginal `bodySourceDist`, distortion `≤ D_ν / q_A + 4Aη + η²`, and
    `q_A * (log 2 * mutualInfo Q_body) ≤ R_ν`. -/
lemma discretize_body {A : ℝ} (hA : 0 < A) {K : ℕ} (hK : 0 < K)
    (hq_pos : 0 < (cauchyMeasure {s : ℝ | |s| ≤ A}).toReal)
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (hfst : ν.map Prod.fst = cauchyMeasure)
    {D_ν R_ν : ℝ} (hD_ν : 0 ≤ D_ν) (hR_ν : 0 ≤ R_ν)
    (hdist : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂ν ≤ ENNReal.ofReal D_ν)
    (hkl : InformationTheory.klDiv ν (cauchyMeasure.prod (ν.map Prod.snd)) ≤ ENNReal.ofReal R_ν) :
    ∃ Q_body : ProbDist (Fin K × Fin K),
      Q_body.fst = bodySourceDist A K hK hq_pos ∧
      expectedDist Q_body (sqDistK A K) ≤
        D_ν / (cauchyMeasure {s : ℝ | |s| ≤ A}).toReal +
          4 * A * (2 * A / (K : ℝ)) + (2 * A / (K : ℝ)) ^ 2 ∧
      (cauchyMeasure {s : ℝ | |s| ≤ A}).toReal * (Real.log 2 * mutualInfo Q_body) ≤ R_ν := by
  classical
  set qA : ℝ := (cauchyMeasure {s : ℝ | |s| ≤ A}).toReal with hqAdef
  set η : ℝ := 2 * A / (K : ℝ) with hηdef
  have hf_m : Measurable (fA A K hK) := measurable_fA A K hK
  have hg_m : Measurable (gA A K hK) := measurable_gA A K hK
  have hfg_m : Measurable (Prod.map (fA A K hK) (gA A K hK)) := hf_m.prodMap hg_m
  -- Push `ν` forward to a finite `ProbDist (Option (Fin K) × Fin K)`.
  let Q_opt : ProbDist (Option (Fin K) × Fin K) :=
    { pmf := fun z => (ν (Prod.map (fA A K hK) (gA A K hK) ⁻¹' {z})).toReal
      nonneg := fun _ => ENNReal.toReal_nonneg
      sum_one := by
        have hunion : (Set.univ : Set (ℝ × ℝ)) =
            ⋃ z ∈ (Finset.univ : Finset (Option (Fin K) × Fin K)),
              Prod.map (fA A K hK) (gA A K hK) ⁻¹' {z} := by
          ext p; simp
        have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Option (Fin K) × Fin K)))
            (fun z : Option (Fin K) × Fin K => Prod.map (fA A K hK) (gA A K hK) ⁻¹' {z}) := by
          intro z₁ _ z₂ _ hne
          refine Set.disjoint_left.mpr fun p h1 h2 => hne ?_
          exact h1.symm.trans h2
        have hsum_enn : ∑ z : Option (Fin K) × Fin K,
            ν (Prod.map (fA A K hK) (gA A K hK) ⁻¹' {z}) = 1 := by
          rw [← measure_biUnion_finset hdisj (fun z _ => hfg_m (measurableSet_singleton z)),
            ← hunion, measure_univ]
        rw [← ENNReal.toReal_sum (fun z _ => measure_ne_top _ _), hsum_enn, ENNReal.toReal_one] }
  -- Identify `Q_opt.fst` and `Q_opt.snd` as pushforwards of `cauchyMeasure` and `ν.map Prod.snd`.
  have hQopt_fst : ∀ o : Option (Fin K),
      Q_opt.fst.pmf o = (cauchyMeasure (fA A K hK ⁻¹' {o})).toReal := by
    intro o
    change ∑ y : Fin K, (ν (Prod.map (fA A K hK) (gA A K hK) ⁻¹' {(o, y)})).toReal = _
    have hunion : Prod.fst ⁻¹' (fA A K hK ⁻¹' {o}) =
        ⋃ y ∈ (Finset.univ : Finset (Fin K)), Prod.map (fA A K hK) (gA A K hK) ⁻¹' {(o, y)} := by
      ext ⟨s, y⟩; simp
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin K)))
        (fun y : Fin K => Prod.map (fA A K hK) (gA A K hK) ⁻¹' {(o, y)}) := by
      intro y₁ _ y₂ _ hne
      refine Set.disjoint_left.mpr fun p h1 h2 => hne ?_
      have e1 : gA A K hK p.2 = y₁ := (Prod.mk.inj h1).2
      have e2 : gA A K hK p.2 = y₂ := (Prod.mk.inj h2).2
      exact e1.symm.trans e2
    have hsum_enn : ∑ y : Fin K, ν (Prod.map (fA A K hK) (gA A K hK) ⁻¹' {(o, y)}) =
        cauchyMeasure (fA A K hK ⁻¹' {o}) := by
      rw [← measure_biUnion_finset hdisj (fun y _ => hfg_m (measurableSet_singleton _)),
        ← hunion, ← Measure.map_apply measurable_fst (hf_m (measurableSet_singleton o)), hfst]
    rw [← ENNReal.toReal_sum (fun y _ => measure_ne_top _ _), hsum_enn]
  have hQopt_snd : ∀ y : Fin K,
      Q_opt.snd.pmf y = ((ν.map Prod.snd) (gA A K hK ⁻¹' {y})).toReal := by
    intro y
    change ∑ o : Option (Fin K), (ν (Prod.map (fA A K hK) (gA A K hK) ⁻¹' {(o, y)})).toReal = _
    have hunion : Prod.snd ⁻¹' (gA A K hK ⁻¹' {y}) =
        ⋃ o ∈ (Finset.univ : Finset (Option (Fin K))),
          Prod.map (fA A K hK) (gA A K hK) ⁻¹' {(o, y)} := by
      ext ⟨s, z⟩; simp
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Option (Fin K))))
        (fun o : Option (Fin K) => Prod.map (fA A K hK) (gA A K hK) ⁻¹' {(o, y)}) := by
      intro o₁ _ o₂ _ hne
      refine Set.disjoint_left.mpr fun p h1 h2 => hne ?_
      have e1 : fA A K hK p.1 = o₁ := (Prod.mk.inj h1).1
      have e2 : fA A K hK p.1 = o₂ := (Prod.mk.inj h2).1
      exact e1.symm.trans e2
    have hsum_enn : ∑ o : Option (Fin K), ν (Prod.map (fA A K hK) (gA A K hK) ⁻¹' {(o, y)}) =
        (ν.map Prod.snd) (gA A K hK ⁻¹' {y}) := by
      rw [← measure_biUnion_finset hdisj (fun o _ => hfg_m (measurableSet_singleton _)),
        ← hunion, Measure.map_apply measurable_snd (hg_m (measurableSet_singleton y))]
    rw [← ENNReal.toReal_sum (fun o _ => measure_ne_top _ _), hsum_enn]
  -- `toMeasure Q_opt = ν.map (Prod.map fA gA)` and similarly for the product of marginals.
  have htoMeas_Qopt : toMeasure Q_opt = ν.map (Prod.map (fA A K hK) (gA A K hK)) := by
    ext E hE
    have hE_eq : E = ⋃ z ∈ E.toFinite.toFinset, ({z} : Set (Option (Fin K) × Fin K)) := by
      ext z; simp
    rw [hE_eq,
      measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
        (fun _ _ => measurableSet_singleton _),
      measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
        (fun _ _ => measurableSet_singleton _)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [toMeasure_singleton, Measure.map_apply hfg_m (measurableSet_singleton z)]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have htoMeas_prod : toMeasure (Q_opt.fst.prod Q_opt.snd) =
      (cauchyMeasure.prod (ν.map Prod.snd)).map (Prod.map (fA A K hK) (gA A K hK)) := by
    have : IsProbabilityMeasure (ν.map Prod.snd) := isProb_map ν measurable_snd
    rw [← Measure.map_prod_map cauchyMeasure (ν.map Prod.snd) hf_m hg_m]
    ext E hE
    have hE_eq : E = ⋃ z ∈ E.toFinite.toFinset, ({z} : Set (Option (Fin K) × Fin K)) := by
      ext z; simp
    rw [hE_eq,
      measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
        (fun _ _ => measurableSet_singleton _),
      measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
        (fun _ _ => measurableSet_singleton _)]
    refine Finset.sum_congr rfl fun ⟨o, y⟩ _ => ?_
    rw [toMeasure_singleton, show ({(o, y)} : Set (Option (Fin K) × Fin K)) = {o} ×ˢ {y} by
      ext p; simp, Measure.prod_prod, Measure.map_apply hf_m (measurableSet_singleton o),
      Measure.map_apply hg_m (measurableSet_singleton y)]
    change ENNReal.ofReal (Q_opt.fst.pmf o * Q_opt.snd.pmf y) = _
    rw [hQopt_fst o, hQopt_snd y, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  -- Data processing inequality for `klDiv`.
  have hmi_Qopt : Real.log 2 * mutualInfo Q_opt ≤ R_ν := by
    rw [mutualInfo_eq_klDivergence Q_opt,
      klDivergence_eq_toReal_klDiv Q_opt (Q_opt.fst.prod Q_opt.snd) (absCont_prod_marginals Q_opt),
      htoMeas_Qopt, htoMeas_prod]
    have hdp := InformationTheory.klDiv_map_le ν (cauchyMeasure.prod (ν.map Prod.snd)) hfg_m
    exact ENNReal.toReal_le_of_le_ofReal hR_ν (hdp.trans hkl)
  -- Check that `∑ j, Q_opt.fst.pmf (some j) = qA`.
  have hpre_some : ∀ j : Fin K,
      fA A K hK ⁻¹' {some j} = {s : ℝ | |s| ≤ A} ∩ binA A K hK ⁻¹' {j} := by
    intro j
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, fA]
    by_cases hs : |s| ≤ A
    · simp [hs]
    · simp [hs]
  have hsum_some : ∑ j : Fin K, Q_opt.fst.pmf (some j) = qA := by
    have hbody_sum := (bodySourceDist A K hK hq_pos).sum_one
    have h1 : ∑ j : Fin K, Q_opt.fst.pmf (some j) =
        ∑ j : Fin K, (cauchyMeasure ({s : ℝ | |s| ≤ A} ∩ binA A K hK ⁻¹' {j})).toReal := by
      refine Finset.sum_congr rfl fun j _ => by rw [hQopt_fst, hpre_some]
    rw [h1]
    have h2 : (∑ j : Fin K, (cauchyMeasure ({s : ℝ | |s| ≤ A} ∩ binA A K hK ⁻¹' {j})).toReal) / qA = 1 := by
      rw [Finset.sum_div]; exact hbody_sum
    exact (div_eq_one_iff_eq hq_pos.ne').mp h2
  have hq_pos' : 0 < ∑ j : Fin K, Q_opt.fst.pmf (some j) := by rwa [hsum_some]
  -- Define `Q_body` by conditioning `Q_opt` on `some _`.
  let Q_body : ProbDist (Fin K × Fin K) :=
    { pmf := fun xy => Q_opt.pmf (some xy.1, xy.2) / ∑ j : Fin K, Q_opt.fst.pmf (some j)
      nonneg := fun xy => div_nonneg (Q_opt.nonneg _) hq_pos'.le
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.sum_div]
        exact div_self hq_pos'.ne' }
  refine ⟨Q_body, ?_, ?_, ?_⟩
  · -- First marginal equals `bodySourceDist`.
    have hpmf : Q_body.fst.pmf = (bodySourceDist A K hK hq_pos).pmf := by
      funext j
      change ∑ y : Fin K, Q_opt.pmf (some j, y) / ∑ i : Fin K, Q_opt.fst.pmf (some i) =
        (bodySourceDist A K hK hq_pos).pmf j
      rw [← Finset.sum_div, hsum_some]
      change Q_opt.fst.pmf (some j) / qA = _
      rw [hQopt_fst, hpre_some]
      rfl
    cases h1 : Q_body.fst
    cases h2 : bodySourceDist A K hK hq_pos
    simp only [h1, h2] at hpmf
    subst hpmf
    rfl
  · -- Expected distortion bound via pointwise `sq_binCenter_sub_le`.
    unfold expectedDist sqDistK
    dsimp only [Q_body]
    simp_rw [hsum_some]
    have hdist_sum :
        ∑ xy : Fin K × Fin K,
          Q_opt.pmf (some xy.1, xy.2) * (binCenter A K xy.1 - binCenter A K xy.2) ^ 2 ≤
        D_ν + qA * (4 * A * η + η ^ 2) := by
      -- Express LHS as a Lebesgue integral over `{p : ℝ × ℝ | |p.1| ≤ A}`.
      let E : Set (ℝ × ℝ) := Prod.fst ⁻¹' {s : ℝ | |s| ≤ A}
      have hE_meas : MeasurableSet E := measurable_fst (measurableSet_body A)
      have hE_parts : E = ⋃ xy : Fin K × Fin K,
          Prod.map (fA A K hK) (gA A K hK) ⁻¹' {(some xy.1, xy.2)} := by
        ext ⟨s, y⟩
        simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion,
          Prod.map_apply, Set.mem_singleton_iff, Prod.mk.injEq, fA]
        constructor
        · intro hs
          refine ⟨(binA A K hK s, gA A K hK y), ?_, rfl⟩
          simp [hs]
        · rintro ⟨⟨x, z⟩, h1, _⟩
          by_contra hs
          simp [hs] at h1
      have hdisj : Pairwise (Function.onFun Disjoint (fun xy : Fin K × Fin K =>
          Prod.map (fA A K hK) (gA A K hK) ⁻¹' {(some xy.1, xy.2)})) := by
        intro xy₁ xy₂ hne
        refine Set.disjoint_left.mpr fun p h1 h2 => hne ?_
        have h1' : (some xy₁.1, xy₁.2) = (some xy₂.1, xy₂.2) := h1.symm.trans h2
        have h1a : xy₁.1 = xy₂.1 := Option.some.inj (Prod.mk.inj h1').1
        have h1b : xy₁.2 = xy₂.2 := (Prod.mk.inj h1').2
        exact Prod.ext h1a h1b
      have hpart_meas : ∀ xy : Fin K × Fin K,
          MeasurableSet (Prod.map (fA A K hK) (gA A K hK) ⁻¹' {(some xy.1, xy.2)}) :=
        fun xy => hfg_m (measurableSet_singleton _)
      let φ : ℝ × ℝ → ℝ := fun p =>
        (binCenter A K (binA A K hK p.1) - binCenter A K (gA A K hK p.2)) ^ 2
      have hlint_eq : ∫⁻ p in E, ENNReal.ofReal (φ p) ∂ν =
          ENNReal.ofReal (∑ xy : Fin K × Fin K,
            Q_opt.pmf (some xy.1, xy.2) * (binCenter A K xy.1 - binCenter A K xy.2) ^ 2) := by
        have hE_fin : E = ⋃ xy ∈ (Finset.univ : Finset (Fin K × Fin K)),
            Prod.map (fA A K hK) (gA A K hK) ⁻¹' {(some xy.1, xy.2)} := by
          rw [hE_parts]; ext p; simp
        have hdisj_fin : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin K × Fin K)))
            (fun xy : Fin K × Fin K => Prod.map (fA A K hK) (gA A K hK) ⁻¹' {(some xy.1, xy.2)}) :=
          fun xy₁ _ xy₂ _ hne => hdisj hne
        rw [hE_fin, lintegral_biUnion_finset hdisj_fin (fun xy _ => hpart_meas xy),
          ENNReal.ofReal_sum_of_nonneg (fun xy _ => mul_nonneg (Q_opt.nonneg _) (sq_nonneg _))]
        refine Finset.sum_congr rfl fun xy _ => ?_
        have hcongr : ∀ p ∈ Prod.map (fA A K hK) (gA A K hK) ⁻¹' {(some xy.1, xy.2)},
            ENNReal.ofReal (φ p) = ENNReal.ofReal ((binCenter A K xy.1 - binCenter A K xy.2) ^ 2) := by
          intro ⟨s, y⟩ hp
          simp only [Set.mem_preimage, Prod.map_apply, Set.mem_singleton_iff, Prod.mk.injEq, fA] at hp
          by_cases hs : |s| ≤ A
          · simp only [hs, ↓reduceIte, Option.some.injEq] at hp
            simp [φ, hp.1, hp.2]
          · simp [hs] at hp
        rw [setLIntegral_congr_fun (hpart_meas xy) hcongr, setLIntegral_const,
          ENNReal.ofReal_mul (Q_opt.nonneg _), mul_comm]
        congr 1
        exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      have hνE : ν E = ENNReal.ofReal qA := by
        have : ν E = cauchyMeasure {s : ℝ | |s| ≤ A} := by
          rw [← hfst, Measure.map_apply measurable_fst (measurableSet_body A)]
        rw [this, hqAdef, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have hη_pos : 0 < η := div_pos (by linarith) (Nat.cast_pos.mpr hK)
      have hlint_le : ∫⁻ p in E, ENNReal.ofReal (φ p) ∂ν ≤
          ENNReal.ofReal (D_ν + qA * (4 * A * η + η ^ 2)) := by
        calc ∫⁻ p in E, ENNReal.ofReal (φ p) ∂ν
            ≤ ∫⁻ p in E, (ENNReal.ofReal ((p.1 - p.2) ^ 2) +
                ENNReal.ofReal (4 * A * η + η ^ 2)) ∂ν := by
              refine setLIntegral_mono' hE_meas fun p hp => ?_
              rw [← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hsq := sq_binCenter_sub_le hA hK hp p.2
              dsimp only [φ]
              rw [← hηdef] at hsq
              linarith
          _ = (∫⁻ p in E, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂ν) +
              (∫⁻ _ in E, ENNReal.ofReal (4 * A * η + η ^ 2) ∂ν) :=
              lintegral_add_left (((measurable_fst.sub measurable_snd).pow_const 2).ennreal_ofReal) _
          _ ≤ (∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂ν) +
              ENNReal.ofReal (4 * A * η + η ^ 2) * ν E := by
              rw [setLIntegral_const]
              exact add_le_add (setLIntegral_le_lintegral E _) le_rfl
          _ ≤ ENNReal.ofReal D_ν + ENNReal.ofReal (4 * A * η + η ^ 2) * ENNReal.ofReal qA := by
              rw [hνE]; gcongr
          _ = ENNReal.ofReal (D_ν + qA * (4 * A * η + η ^ 2)) := by
              rw [← ENNReal.ofReal_mul (by positivity), mul_comm (4 * A * η + η ^ 2) qA,
                ← ENNReal.ofReal_add hD_ν (by positivity)]
      rw [hlint_eq] at hlint_le
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le
    calc ∑ xy : Fin K × Fin K,
          Q_opt.pmf (some xy.1, xy.2) / qA * (binCenter A K xy.1 - binCenter A K xy.2) ^ 2
        = (∑ xy : Fin K × Fin K,
            Q_opt.pmf (some xy.1, xy.2) * (binCenter A K xy.1 - binCenter A K xy.2) ^ 2) / qA := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun xy _ => by ring
      _ ≤ (D_ν + qA * (4 * A * η + η ^ 2)) / qA :=
          div_le_div_of_nonneg_right hdist_sum hq_pos.le
      _ = D_ν / qA + 4 * A * η + η ^ 2 := by
          field_simp [hq_pos.ne']
          ring
  · -- Mutual information bound via `mul_mutualInfo_some_le` and data processing.
    have hcond : (∑ j : Fin K, Q_opt.fst.pmf (some j)) * mutualInfo Q_body ≤ mutualInfo Q_opt :=
      mul_mutualInfo_some_le Q_opt hq_pos'
    have hcond' : qA * mutualInfo Q_body ≤ mutualInfo Q_opt := by
      calc qA * mutualInfo Q_body
          = (∑ j : Fin K, Q_opt.fst.pmf (some j)) * mutualInfo Q_body := by rw [hsum_some]
        _ ≤ mutualInfo Q_opt := hcond
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hcond' hlog2.le
    calc qA * (Real.log 2 * mutualInfo Q_body)
        = Real.log 2 * (qA * mutualInfo Q_body) := by ring
      _ ≤ Real.log 2 * mutualInfo Q_opt := hmul
      _ ≤ R_ν := hmi_Qopt

/-! ### Section 4: Finite-Alphabet Distortion-Covering Codebook Existence -/

private lemma covering_exp_le_sol {I R ε c : ℝ} (hI : 0 ≤ I) (hε : 0 ≤ ε)
    (hR : I + 3 * ε < R) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n ≥ N,
      let M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
      Real.exp (-((M : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (I + 3 * ε))))) ≤ c := by
  let η : ℝ := R - (I + 3 * ε)
  have hη : 0 < η := by dsimp [η]; linarith
  have hR_pos : 0 < R := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / R)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / (c * η * Real.log 2))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  dsimp only
  have hn1 : 1 / R < (n : ℝ) :=
    lt_of_lt_of_le hN₁ (by exact_mod_cast le_trans (le_max_left N₁ N₂) hn)
  have hn2 : 2 / (c * η * Real.log 2) < (n : ℝ) :=
    lt_of_lt_of_le hN₂ (by exact_mod_cast le_trans (le_max_right N₁ N₂) hn)
  set M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
  have h2R_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) * R := by
      have := (div_lt_iff₀ hR_pos).mp hn1; linarith
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * R) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  have hM_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * R) ≤ (M : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((2 : ℝ) ^ ((n : ℝ) * R))
    have hleM : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast Nat.le_max_right 1 _
    linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-((n : ℝ) * (I + 3 * ε))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hprod_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * η) ≤
      (M : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (I + 3 * ε))) := by
    calc (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * η)
        = ((1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * R)) * (2 : ℝ) ^ (-((n : ℝ) * (I + 3 * ε))) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 2; dsimp [η]; ring
      _ ≤ (M : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (I + 3 * ε))) :=
          mul_le_mul_of_nonneg_right hM_ge hpow_pos.le
  have h2η : (n : ℝ) * η * Real.log 2 ≤ (2 : ℝ) ^ ((n : ℝ) * η) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.add_one_le_exp (Real.log 2 * ((n : ℝ) * η))]
  have hlin : 1 / c ≤ (1 / 2 : ℝ) * ((n : ℝ) * η * Real.log 2) := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < c * η * Real.log 2)).mp hn2
    rw [div_le_iff₀ hc]; linarith
  have hexp_ge : 1 / c ≤ Real.exp ((M : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (I + 3 * ε)))) := by
    linarith [Real.add_one_le_exp ((M : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (I + 3 * ε))))]
  rw [Real.exp_neg]
  calc (Real.exp ((M : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (I + 3 * ε)))))⁻¹
      ≤ (1 / c)⁻¹ := inv_anti₀ (by positivity) hexp_ge
    _ = c := by rw [one_div, inv_inv]

private lemma exists_le_of_expectation_le_sol {Ω : Type*} [Fintype Ω] (W : ProbDist Ω)
    (f : Ω → ℝ) {B : ℝ} (h : ∑ ω : Ω, W.pmf ω * f ω ≤ B) :
    ∃ ω : Ω, f ω ≤ B := by
  by_contra hall
  push Not at hall
  have hex_pos : ∃ ω : Ω, 0 < W.pmf ω := by
    by_contra hnone
    push Not at hnone
    have hsum0 : ∑ ω : Ω, W.pmf ω = 0 :=
      Finset.sum_eq_zero fun ω _ => le_antisymm (hnone ω) (W.nonneg ω)
    linarith [W.sum_one]
  rcases hex_pos with ⟨ω₀, hω₀⟩
  have hB : B = ∑ ω : Ω, W.pmf ω * B := by rw [← Finset.sum_mul, W.sum_one, one_mul]
  have hlt : B < ∑ ω : Ω, W.pmf ω * f ω := by
    rw [hB]
    exact Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (hall ω).le (W.nonneg ω))
      ⟨ω₀, Finset.mem_univ ω₀, mul_lt_mul_of_pos_left (hall ω₀) hω₀⟩
  linarith

/-- Deterministic covering codebook extraction from `InfoTheory.Bridge.RateDistortion`:
    for any `Q : ProbDist (α × β)`, distortion `d`, rate `R_bits > I(Q)`, distortion slack
    `δ_d > 0`, and error tolerance `ζ > 0`, for all `m ≥ m₀` there exists a codebook of size
    `M = max 1 ⌊2^(m R_bits)⌋` whose uncovered probability under `Q.fst^⊗m` is at most `ζ`. -/
lemma exists_covering_codebook {α β : Type*} [Fintype α] [Fintype β]
    (Q : ProbDist (α × β)) (d : Distortion α β)
    {R_bits δ_d ζ : ℝ} (hR : mutualInfo Q < R_bits) (hδ : 0 < δ_d) (hζ : 0 < ζ) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀,
      let M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R_bits)))
      ∃ C : Fin M → Fin m → β,
        ∑ x : Fin m → α, (iidDist Q.fst m).pmf x *
          (if ∀ w : Fin M, expectedDist Q d + δ_d < blockDist d x (C w) then (1 : ℝ) else 0) ≤ ζ := by
  classical
  let gap : ℝ := R_bits - mutualInfo Q
  have hgap : 0 < gap := by dsimp [gap]; linarith
  let ε : ℝ := min δ_d (gap / 4)
  have hε : 0 < ε := lt_min hδ (by linarith)
  have hε_le_δ : ε ≤ δ_d := min_le_left _ _
  have hR_eps : mutualInfo Q + 3 * ε < R_bits := by
    have : ε ≤ gap / 4 := min_le_right _ _
    dsimp [gap] at this; linarith
  let V : ℝ := varentropy Q.fst + varentropy Q.snd + varentropy Q + distVariance Q d
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (V / ((ζ / 2) * ε ^ 2))
  obtain ⟨N₂, hN₂⟩ := covering_exp_le_sol (mutualInfo_nonneg Q) hε.le hR_eps (half_pos hζ)
  refine ⟨max (max N₁ N₂) 1, le_max_right _ _, fun m hm => ?_⟩
  dsimp only
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ 1) hm)
  have hm1 : V / ((ζ / 2) * ε ^ 2) < (m : ℝ) :=
    lt_of_lt_of_le hN₁ (by exact_mod_cast le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ 1)) hm)
  have hm2 : N₂ ≤ m := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ 1)) hm
  set M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R_bits)))
  let S := distortionTypicalSet Q d m ε
  have hS_sub : S ⊆ jointTypicalSet Q m ε := Finset.filter_subset _ _
  have hcov := covering_lemma_subset Q m M hε.le S hS_sub
  have htail : 1 - ∑ xy ∈ S, (jointIidDist Q m).pmf xy ≤ ζ / 2 := by
    have ht := jointIidDist_prob_not_distTypical_le Q d hm_pos hε
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hV_le : V / ((m : ℝ) * ε ^ 2) ≤ ζ / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ (by positivity : 0 < (ζ / 2) * ε ^ 2)).mp hm1
      linarith
    exact le_trans ht hV_le
  have hexp : Real.exp (-((M : ℝ) * (2 : ℝ) ^ (-((m : ℝ) * (mutualInfo Q + 3 * ε))))) ≤ ζ / 2 :=
    hN₂ m hm2
  have havg : ∑ C : Fin M → Fin m → β, (codebookDist Q.snd m M).pmf C *
      (∑ x : Fin m → α, (iidDist Q.fst m).pmf x *
        (if ∀ w : Fin M, (x, C w) ∉ S then (1 : ℝ) else 0)) ≤ ζ := by
    linarith
  obtain ⟨C, hC⟩ := exists_le_of_expectation_le_sol (codebookDist Q.snd m M) _ havg
  refine ⟨C, le_trans ?_ hC⟩
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ((iidDist Q.fst m).nonneg x)
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    push Not at h2
    obtain ⟨w, hw⟩ := h2
    have habs : |blockDist d x (C w) - expectedDist Q d| ≤ ε :=
      (Finset.mem_filter.mp hw).2
    have hbd : blockDist d x (C w) ≤ expectedDist Q d + δ_d := by
      linarith [(abs_le.mp habs).2]
    linarith [h1 w]
  · norm_num
  · exact le_rfl

/-! ### Section 5: Binomial Mask Statistics & Chebyshev Lower Tail -/

/-- Bernoulli product weight `p^{out(b)} (1 - p)^{body(b)}` of a mask `b : Fin n → Bool`. -/
def maskWeight (n : ℕ) (p : ℝ) (b : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if b i then p else 1 - p

/-- Number of body (`false`) coordinates in mask `b`. -/
def bodyCount {n : ℕ} (b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => b i = false)).card

/-- Number of outlier (`true`) coordinates in mask `b`. -/
def outCount {n : ℕ} (b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => b i = true)).card

lemma bodyCount_add_outCount {n : ℕ} (b : Fin n → Bool) :
    bodyCount b + outCount b = n := by
  unfold bodyCount outCount
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => b i = false))
      (Finset.univ.filter (fun i : Fin n => b i = true)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    rw [hi1] at hi2; exact Bool.noConfusion hi2
  have hunion : Finset.univ.filter (fun i : Fin n => b i = false) ∪
      Finset.univ.filter (fun i : Fin n => b i = true) = Finset.univ := by
    ext i; cases b i <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

lemma maskWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Fin n → Bool) :
    0 ≤ maskWeight n p b :=
  Finset.prod_nonneg fun i _ => by cases b i <;> simp <;> linarith

lemma maskWeight_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Fin n → Bool) :
    maskWeight n p b ≤ 1 := by
  unfold maskWeight
  have haux : ∀ s : Finset (Fin n), ∏ i ∈ s, (if b i then p else 1 - p) ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 : 0 ≤ (if b a then p else 1 - p) := by cases b a <;> simp <;> linarith
      have ha1 : (if b a then p else 1 - p) ≤ 1 := by cases b a <;> simp <;> linarith
      have hs0 : 0 ≤ ∏ i ∈ s, (if b i then p else 1 - p) :=
        Finset.prod_nonneg fun i _ => by cases b i <;> simp <;> linarith
      nlinarith
  exact haux Finset.univ

private lemma maskWeight_cons {n : ℕ} (p : ℝ) (hd : Bool) (tl : Fin n → Bool) :
    maskWeight (n + 1) p (Fin.cons (α := fun _ => Bool) hd tl) =
      (if hd then p else 1 - p) * maskWeight n p tl := by
  unfold maskWeight
  exact Fin.prod_univ_succ (fun i : Fin (n + 1) =>
    if Fin.cons (α := fun _ => Bool) hd tl i = true then p else 1 - p)

private lemma bodyCount_cons {n : ℕ} (hd : Bool) (tl : Fin n → Bool) :
    bodyCount (Fin.cons (α := fun _ => Bool) hd tl) =
      (if hd = false then 1 else 0) + bodyCount tl := by
  classical
  unfold bodyCount
  let e : Fin (n + 1) ≃ Option (Fin n) := finSuccEquiv n
  have hcard : (Finset.univ.filter (fun i : Fin (n + 1) =>
      Fin.cons (α := fun _ => Bool) hd tl i = false)).card =
      (Finset.univ.filter (fun o : Option (Fin n) =>
        match o with | none => hd = false | some j => tl j = false)).card := by
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      revert hi
      refine Fin.cases ?_ ?_ i
      · intro hi
        simp only [Fin.cons_zero] at hi
        change (match finSuccEquiv n 0 with | none => hd = false | some j => tl j = false)
        rw [finSuccEquiv_zero]; exact hi
      · intro j hi
        simp only [Fin.cons_succ] at hi
        change (match finSuccEquiv n j.succ with | none => hd = false | some k => tl k = false)
        rw [finSuccEquiv_succ]; exact hi
    · intro i₁ _ i₂ _ h; exact e.injective h
    · intro o ho
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
      refine ⟨e.symm o, ?_, e.apply_symm_apply o⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases o with
      | none => simpa [e] using ho
      | some j => simpa [e] using ho
  rw [hcard]
  have hsplit : Finset.univ.filter (fun o : Option (Fin n) =>
        match o with | none => hd = false | some j => tl j = false) =
      (if hd = false then {none} else ∅) ∪
      (Finset.univ.filter (fun j : Fin n => tl j = false)).image Option.some := by
    ext o
    cases o with
    | none => by_cases h : hd = false <;> simp [h]
    | some j => by_cases h : hd = false <;> simp [h]
  rw [hsplit, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (Option.some_injective (Fin n))]
  · by_cases h : hd = false <;> simp [h]
  · rw [Finset.disjoint_left]
    intro o ho1 ho2
    by_cases h : hd = false
    · simp [h] at ho1; subst ho1; simp at ho2
    · simp [h] at ho1

lemma sum_maskWeight (n : ℕ) (p : ℝ) :
    ∑ b : Fin n → Bool, maskWeight n p b = 1 := by
  induction n with
  | zero =>
    simp [maskWeight]
  | succ n ih =>
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) := Fin.consEquiv (fun _ => Bool)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hcons : ∀ (hd : Bool) (tl : Fin n → Bool),
        maskWeight (n + 1) p (e (hd, tl)) = (if hd then p else 1 - p) * maskWeight n p tl :=
      fun hd tl => maskWeight_cons p hd tl
    simp_rw [hcons, ← Finset.mul_sum, ih, mul_one]
    simp

lemma sum_maskWeight_mul_bodyCount (n : ℕ) (p : ℝ) :
    ∑ b : Fin n → Bool, maskWeight n p b * (bodyCount b : ℝ) = (n : ℝ) * (1 - p) := by
  induction n with
  | zero => simp [bodyCount]
  | succ n ih =>
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) := Fin.consEquiv (fun _ => Bool)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hcons : ∀ (hd : Bool) (tl : Fin n → Bool),
        maskWeight (n + 1) p (e (hd, tl)) * (bodyCount (e (hd, tl)) : ℝ) =
        (if hd then p else 1 - p) *
          (maskWeight n p tl * (if hd = false then (1 : ℝ) else 0) +
            maskWeight n p tl * (bodyCount tl : ℝ)) := by
      intro hd tl
      have hw := maskWeight_cons p hd tl
      have hc : (bodyCount (Fin.cons (α := fun _ => Bool) hd tl) : ℝ) =
          (if hd = false then (1 : ℝ) else 0) + (bodyCount tl : ℝ) := by
        rw [bodyCount_cons]
        cases hd <;> simp
      change maskWeight (n + 1) p (Fin.cons (α := fun _ => Bool) hd tl) *
        (bodyCount (Fin.cons (α := fun _ => Bool) hd tl) : ℝ) = _
      rw [hw, hc]; ring
    simp_rw [hcons, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, sum_maskWeight, ih]
    simp only [Fintype.sum_bool, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_add, mul_one]
    push_cast
    ring

lemma sum_maskWeight_mul_outCount (n : ℕ) (p : ℝ) :
    ∑ b : Fin n → Bool, maskWeight n p b * (outCount b : ℝ) = (n : ℝ) * p := by
  have hadd : ∑ b : Fin n → Bool, maskWeight n p b * ((bodyCount b : ℝ) + (outCount b : ℝ)) =
      (n : ℝ) := by
    have heq : ∀ b : Fin n → Bool, (bodyCount b : ℝ) + (outCount b : ℝ) = (n : ℝ) := fun b => by
      exact_mod_cast bodyCount_add_outCount b
    simp_rw [heq, ← Finset.sum_mul, sum_maskWeight, one_mul]
  have hsplit : ∑ b : Fin n → Bool, maskWeight n p b * ((bodyCount b : ℝ) + (outCount b : ℝ)) =
      (∑ b : Fin n → Bool, maskWeight n p b * (bodyCount b : ℝ)) +
      (∑ b : Fin n → Bool, maskWeight n p b * (outCount b : ℝ)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsplit, sum_maskWeight_mul_bodyCount] at hadd
  linarith

lemma sum_maskWeight_mul_bodyCount_var (n : ℕ) (p : ℝ) :
    ∑ b : Fin n → Bool, maskWeight n p b * ((bodyCount b : ℝ) - (n : ℝ) * (1 - p)) ^ 2 =
      (n : ℝ) * p * (1 - p) := by
  induction n with
  | zero => simp [bodyCount]
  | succ n ih =>
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) := Fin.consEquiv (fun _ => Bool)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ (hd : Bool),
        ∑ tl : Fin n → Bool,
          maskWeight (n + 1) p (e (hd, tl)) *
            ((bodyCount (e (hd, tl)) : ℝ) - ((n + 1 : ℕ) : ℝ) * (1 - p)) ^ 2 =
        (if hd then p else 1 - p) *
          ((n : ℝ) * p * (1 - p) +
            ((if hd = false then (1 : ℝ) else 0) - (1 - p)) ^ 2) := by
      intro hd
      set d : ℝ := (if hd = false then (1 : ℝ) else 0) - (1 - p) with hddef
      have hterm : ∀ tl : Fin n → Bool,
          maskWeight (n + 1) p (e (hd, tl)) *
            ((bodyCount (e (hd, tl)) : ℝ) - ((n + 1 : ℕ) : ℝ) * (1 - p)) ^ 2 =
          (if hd then p else 1 - p) *
            (maskWeight n p tl * ((bodyCount tl : ℝ) - (n : ℝ) * (1 - p)) ^ 2 +
              2 * d * (maskWeight n p tl * ((bodyCount tl : ℝ) - (n : ℝ) * (1 - p))) +
              d ^ 2 * maskWeight n p tl) := by
        intro tl
        have hw := maskWeight_cons p hd tl
        have hc : (bodyCount (Fin.cons (α := fun _ => Bool) hd tl) : ℝ) =
            (if hd = false then (1 : ℝ) else 0) + (bodyCount tl : ℝ) := by
          rw [bodyCount_cons]
          cases hd <;> simp
        change maskWeight (n + 1) p (Fin.cons (α := fun _ => Bool) hd tl) *
          ((bodyCount (Fin.cons (α := fun _ => Bool) hd tl) : ℝ) - ((n + 1 : ℕ) : ℝ) * (1 - p)) ^ 2 = _
        rw [hw, hc, Nat.cast_add, Nat.cast_one]
        dsimp [d]
        ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hmean0 : ∑ tl : Fin n → Bool,
          maskWeight n p tl * ((bodyCount tl : ℝ) - (n : ℝ) * (1 - p)) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_maskWeight,
          sum_maskWeight_mul_bodyCount]
        ring
      rw [ih, hmean0, sum_maskWeight]
      ring
    simp_rw [hstep, Fintype.sum_bool]
    simp only [Bool.true_eq_false, ↓reduceIte]
    push_cast
    ring

lemma sum_hNat_maskWeight {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ b : Fin n → Bool, hNat (maskWeight n p b) = (n : ℝ) * (hNat p + hNat (1 - p)) := by
  induction n with
  | zero => simp [maskWeight, hNat_one]
  | succ n ih =>
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) := Fin.consEquiv (fun _ => Bool)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hcons : ∀ (hd : Bool) (tl : Fin n → Bool),
        hNat (maskWeight (n + 1) p (e (hd, tl))) =
        maskWeight n p tl * hNat (if hd then p else 1 - p) +
        (if hd then p else 1 - p) * hNat (maskWeight n p tl) := by
      intro hd tl
      have hw := maskWeight_cons p hd tl
      change hNat (maskWeight (n + 1) p (Fin.cons (α := fun _ => Bool) hd tl)) = _
      rw [hw]
      exact hNat_mul (by cases hd <;> simp <;> linarith) (maskWeight_nonneg hp0 hp1 tl)
    simp_rw [hcons, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_maskWeight, one_mul, ih]
    simp only [Fintype.sum_bool, ↓reduceIte]
    push_cast
    ring

/-- Chebyshev lower tail bound for the body-coordinate count: if `n ≥ 1` and `0 ≤ p ≤ 1/2`,
    then `P(bodyCount B < n / 4) ≤ 4 / n`. -/
lemma binomial_lower_tail_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp_half : p ≤ 1 / 2) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => bodyCount b < n / 4),
      maskWeight n p b ≤ 4 / (n : ℝ) := by
  have hp1 : p ≤ 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hvar := sum_maskWeight_mul_bodyCount_var n p
  have hpq_le : p * (1 - p) ≤ 1 / 4 := by nlinarith
  have h1 : ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => bodyCount b < n / 4),
      maskWeight n p b * ((n : ℝ) / 4) ^ 2 ≤
      ∑ b : Fin n → Bool, maskWeight n p b * ((bodyCount b : ℝ) - (n : ℝ) * (1 - p)) ^ 2 := by
    calc ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => bodyCount b < n / 4),
          maskWeight n p b * ((n : ℝ) / 4) ^ 2
        ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => bodyCount b < n / 4),
          maskWeight n p b * ((bodyCount b : ℝ) - (n : ℝ) * (1 - p)) ^ 2 := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hlt : bodyCount b < n / 4 := (Finset.mem_filter.mp hb).2
          have hlt_r : (bodyCount b : ℝ) < (n : ℝ) / 4 := by
            have hdiv : ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) / 4 := Nat.cast_div_le
            have hcast : (bodyCount b : ℝ) < ((n / 4 : ℕ) : ℝ) := by exact_mod_cast hlt
            linarith
          have hdiff : (n : ℝ) / 4 ≤ (n : ℝ) * (1 - p) - (bodyCount b : ℝ) := by nlinarith
          have hsq : ((n : ℝ) / 4) ^ 2 ≤ ((bodyCount b : ℝ) - (n : ℝ) * (1 - p)) ^ 2 := by
            nlinarith
          exact mul_le_mul_of_nonneg_left hsq (maskWeight_nonneg hp0 hp1 b)
      _ ≤ ∑ b : Fin n → Bool,
          maskWeight n p b * ((bodyCount b : ℝ) - (n : ℝ) * (1 - p)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun b =>
            mul_nonneg (maskWeight_nonneg hp0 hp1 b) (sq_nonneg _)
  rw [← Finset.sum_mul, hvar] at h1
  have h2 : (n : ℝ) * p * (1 - p) ≤ (n : ℝ) / 4 := by nlinarith
  have h3 : (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => bodyCount b < n / 4),
      maskWeight n p b) * ((n : ℝ) / 4) ^ 2 ≤ (n : ℝ) / 4 := le_trans h1 h2
  have hsq_pos : 0 < ((n : ℝ) / 4) ^ 2 := by positivity
  rw [le_div_iff₀ hn_pos]
  nlinarith

/-! ### Section 6: Coordinate Splitting & Blocklength-`n` Variable-Length Code -/

/-- Canonical equivalence enumerating the body (`false`) coordinates of mask `b`. -/
noncomputable def bodyEquiv {n : ℕ} (b : Fin n → Bool) :
    Fin (bodyCount b) ≃ {i : Fin n // b i = false} :=
  (Fintype.equivFinOfCardEq (by
    unfold bodyCount
    rw [Fintype.card_subtype])).symm

/-- Canonical equivalence enumerating the outlier (`true`) coordinates of mask `b`. -/
noncomputable def outEquiv {n : ℕ} (b : Fin n → Bool) :
    Fin (outCount b) ≃ {i : Fin n // b i = true} :=
  (Fintype.equivFinOfCardEq (by
    unfold outCount
    rw [Fintype.card_subtype])).symm

/-- `j`-th body coordinate index in `Fin n`. -/
noncomputable def bodyIdx {n : ℕ} (b : Fin n → Bool) (j : Fin (bodyCount b)) : Fin n :=
  (bodyEquiv b j).1

/-- `j`-th outlier coordinate index in `Fin n`. -/
noncomputable def outIdx {n : ℕ} (b : Fin n → Bool) (j : Fin (outCount b)) : Fin n :=
  (outEquiv b j).1

lemma mask_bodyIdx {n : ℕ} (b : Fin n → Bool) (j : Fin (bodyCount b)) :
    b (bodyIdx b j) = false := (bodyEquiv b j).2

lemma mask_outIdx {n : ℕ} (b : Fin n → Bool) (j : Fin (outCount b)) :
    b (outIdx b j) = true := (outEquiv b j).2

/-- Decomposition `Fin (bodyCount b) ⊕ Fin (outCount b) ≃ Fin n` induced by mask `b`. -/
noncomputable def coordEquiv {n : ℕ} (b : Fin n → Bool) :
    Fin (bodyCount b) ⊕ Fin (outCount b) ≃ Fin n where
  toFun := fun x => match x with
    | Sum.inl j => bodyIdx b j
    | Sum.inr j => outIdx b j
  invFun := fun i =>
    if h : b i = false then Sum.inl ((bodyEquiv b).symm ⟨i, h⟩)
    else Sum.inr ((outEquiv b).symm ⟨i, by cases hb : b i <;> simp_all⟩)
  left_inv := fun x => by
    cases x with
    | inl j =>
      dsimp only
      have h : b (bodyIdx b j) = false := mask_bodyIdx b j
      rw [dif_pos h]
      congr 1
      exact (bodyEquiv b).symm_apply_apply j
    | inr j =>
      dsimp only
      have h : b (outIdx b j) = true := mask_outIdx b j
      have hne : b (outIdx b j) ≠ false := by rw [h]; decide
      rw [dif_neg hne]
      congr 1
      exact (outEquiv b).symm_apply_apply j
  right_inv := fun i => by
    dsimp only
    by_cases h : b i = false
    · rw [dif_pos h]
      dsimp only [bodyIdx]
      exact congrArg Subtype.val ((bodyEquiv b).apply_symm_apply ⟨i, h⟩)
    · rw [dif_neg h]
      dsimp only [outIdx]
      exact congrArg Subtype.val ((outEquiv b).apply_symm_apply ⟨i, _⟩)

lemma coordEquiv_symm_bodyIdx {n : ℕ} (b : Fin n → Bool) (j : Fin (bodyCount b)) :
    (coordEquiv b).symm (bodyIdx b j) = Sum.inl j :=
  (coordEquiv b).symm_apply_apply (Sum.inl j)

lemma coordEquiv_symm_outIdx {n : ℕ} (b : Fin n → Bool) (j : Fin (outCount b)) :
    (coordEquiv b).symm (outIdx b j) = Sum.inr j :=
  (coordEquiv b).symm_apply_apply (Sum.inr j)

/-- Structured countable codeword space for blocklength `n`:
    `Sum.inl u` is the fallback uniform-scalar quantization of all `n` coordinates;
    `Sum.inr ⟨b, (q, w)⟩` is the normal mode (mask `b`, outlier quantizations `q`, body codeword `w`). -/
abbrev CodeWord (n : ℕ) (M : ℕ → ℕ) :=
  (Fin n → ℕ) ⊕ (Σ b : Fin n → Bool, (Fin (outCount b) → ℕ) × Fin (M (bodyCount b)))

/-- Outlier mask `b(s)ᵢ = decide (|sᵢ| > A)` of a source block `s : Fin n → ℝ`. -/
noncomputable def maskOf (A : ℝ) {n : ℕ} (s : Fin n → ℝ) : Fin n → Bool :=
  fun i => decide (A < |s i|)

lemma maskOf_eq_true_iff {A : ℝ} {n : ℕ} {s : Fin n → ℝ} {i : Fin n} :
    maskOf A s i = true ↔ A < |s i| := by
  simp [maskOf]

lemma maskOf_eq_false_iff {A : ℝ} {n : ℕ} {s : Fin n → ℝ} {i : Fin n} :
    maskOf A s i = false ↔ |s i| ≤ A := by
  simp [maskOf]

/-- Auxiliary `ENNReal` `tsum` over a sum type `α ⊕ β`. -/
lemma ennreal_tsum_sum {α β : Type*} (f : α ⊕ β → ℝ≥0∞) :
    (∑' x : α ⊕ β, f x) = (∑' a : α, f (Sum.inl a)) + (∑' b : β, f (Sum.inr b)) :=
  Summable.tsum_sum (f := f) ENNReal.summable ENNReal.summable

/-- Convert an `ENNReal` `tsum` equality with finite value to a real `HasSum`. -/
lemma hasSum_toReal_of_tsum_eq {α : Type*} {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (htsum : (∑' x : α, f x) = c) (hc : c ≠ ⊤) :
    HasSum (fun x : α => (f x).toReal) c.toReal := by
  have hne : (∑' x : α, f x) ≠ ⊤ := htsum ▸ hc
  have hne_each : ∀ x, f x ≠ ⊤ := fun x => ne_top_of_le_ne_top hne (ENNReal.le_tsum x)
  have hval : (∑' x : α, (f x).toReal) = c.toReal := by
    rw [← ENNReal.tsum_toReal_eq hne_each, htsum]
  exact hval ▸ (ENNReal.summable_toReal hne).hasSum

/-- Auxiliary `ENNReal` `tsum` over a sigma type `Σ a, β a` with finite index `α`. -/
lemma ennreal_tsum_sigma_fintype {α : Type*} [Fintype α] {β : α → Type*}
    (f : (Σ a : α, β a) → ℝ≥0∞) :
    (∑' z : (Σ a : α, β a), f z) = ∑ a : α, ∑' y : β a, f ⟨a, y⟩ := by
  rw [tsum_sigma']
  exact tsum_fintype _

/-- Auxiliary `ENNReal` `tsum` over a product `α × β` with finite second factor `β`. -/
lemma ennreal_tsum_prod_fintype_right {α β : Type*} [Fintype β] (f : α × β → ℝ≥0∞) :
    (∑' p : α × β, f p) = ∑' a : α, ∑ b : β, f (a, b) := by
  rw [tsum_prod']
  refine tsum_congr fun a => tsum_fintype _

/-- **Blocklength-`n` Variable-Length Code Construction & Analysis**:
    Given parameters `(D, Δ, A, K, R_bits, D_cut, H_out, m₀, γ₀, ζ, ε_fb)` and a family of
    covering codebooks `C m` for all `m ≥ m₀`, constructs a measurable encoder `enc : ℝⁿ → ℕ`
    and decoder `dec : ℕ → ℝⁿ` achieving pointwise squared error `≤ D` everywhere and
    explicitly bounded discrete Shannon entropy `vlCodeEntropy n enc`. -/
lemma exists_vlCode_of_codebooks
    {D A R_bits D_cut H_out γ₀ ζ ε_fb : ℝ} {K m₀ n : ℕ}
    (hD : 0 < D) (hA : 0 < A) (hK : 0 < K) (hn : 1 ≤ n)
    (hR_bits : 0 < R_bits) (hD_cut_le : D_cut + 2 * A * (2 * A / (K : ℝ)) + (2 * A / (K : ℝ)) ^ 2 / 4 ≤ D)
    (hpA_half : (cauchyMeasure {s : ℝ | A < |s|}).toReal ≤ 1 / 2)
    (hqA_pos : 0 < (cauchyMeasure {s : ℝ | |s| ≤ A}).toReal)
    (hpA_pos : 0 < (cauchyMeasure {s : ℝ | A < |s|}).toReal)
    (_hγ₀_pos : 0 < γ₀) (hγ₀_le1 : γ₀ ≤ 1)
    (hζ_pos : 0 < ζ)
    (hε_fb_pos : 0 < ε_fb)
    (hfb_tail : ∀ q : ℕ → ℝ, (∀ k, 0 ≤ q k) →
      (∀ k, q k ≤ (cauchyMeasure (scalarQuantEnc (2 * Real.sqrt D) ⁻¹' {k})).toReal) →
      (∑' k, q k ≤ γ₀) →
      Summable (fun k => hNat (q k)) ∧ ∑' k, hNat (q k) ≤ ε_fb)
    (hH_out_sum : Summable (fun k : ℕ =>
      hNat ((cauchyMeasure ({s : ℝ | A < |s|} ∩ scalarQuantEnc (2 * Real.sqrt D) ⁻¹' {k})).toReal /
        (cauchyMeasure {s : ℝ | A < |s|}).toReal)))
    (hH_out_eq : H_out = ∑' k : ℕ,
      hNat ((cauchyMeasure ({s : ℝ | A < |s|} ∩ scalarQuantEnc (2 * Real.sqrt D) ⁻¹' {k})).toReal /
        (cauchyMeasure {s : ℝ | A < |s|}).toReal))
    (hm₀_le : m₀ ≤ n / 4) (hm₀_pos : 1 ≤ m₀)
    (hγn_le : 4 / (n : ℝ) + ζ ≤ γ₀)
    (hγn_hNat : hNat (4 / (n : ℝ) + ζ) ≤ ε_fb ∨ ∀ g : ℝ, 0 ≤ g → g ≤ γ₀ → hNat g ≤ ε_fb)
    (M : ℕ → ℕ)
    (hM_def : ∀ m, M m = Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R_bits))))
    (C : ∀ m, Fin (M m) → Fin m → Fin K)
    (hC_cov : ∀ m, m₀ ≤ m →
      ∑ x : Fin m → Fin K, (iidDist (bodySourceDist A K hK hqA_pos) m).pmf x *
        (if ∀ w : Fin (M m), D_cut < blockDist (sqDistK A K) x (C m w) then (1 : ℝ) else 0) ≤ ζ)
    (hγ_hNat_all : ∀ g : ℝ, 0 ≤ g → g ≤ γ₀ → hNat g ≤ ε_fb) :
    ∃ (enc : (Fin n → ℝ) → ℕ) (dec : ℕ → Fin n → ℝ),
      Measurable enc ∧
      vlCodeDistortion n enc dec ≤ ENNReal.ofReal D ∧
      vlCodeEntropy n enc ≤ ENNReal.ofReal
        ((ε_fb + (n : ℝ) * ε_fb) +
          ((n : ℝ) * (hNat (cauchyMeasure {s : ℝ | A < |s|}).toReal +
            hNat (1 - (cauchyMeasure {s : ℝ | A < |s|}).toReal)) + 1 +
            (n : ℝ) * (1 - (cauchyMeasure {s : ℝ | A < |s|}).toReal) * (Real.log 2 * R_bits) +
            (n : ℝ) * (cauchyMeasure {s : ℝ | A < |s|}).toReal * H_out)) := by
  classical
  let _ := hγn_hNat
  set Δ : ℝ := 2 * Real.sqrt D with hΔdef
  have hΔ : 0 < Δ := mul_pos two_pos (Real.sqrt_pos.mpr hD)
  have hΔsq : Δ ^ 2 / 4 = D := by
    rw [hΔdef]; have hsq := Real.sq_sqrt hD.le; nlinarith
  set pA : ℝ := (cauchyMeasure {s : ℝ | A < |s|}).toReal with hpAdef
  set qA : ℝ := (cauchyMeasure {s : ℝ | |s| ≤ A}).toReal with hqAdef
  have hpq : qA + pA = 1 := cauchy_body_add_tail A
  have hqA_eq : qA = 1 - pA := by linarith
  have hpA1 : pA ≤ 1 := by linarith
  let P_body : ProbDist (Fin K) := bodySourceDist A K hK hqA_pos
  -- Outlier conditional quantizer pmf `ρ k = P(Q_Δ(S) = k | |S| > A)`.
  let ρ : ℕ → ℝ := fun k =>
    (cauchyMeasure ({s : ℝ | A < |s|} ∩ scalarQuantEnc Δ ⁻¹' {k})).toReal / pA
  have hρ0 : ∀ k, 0 ≤ ρ k := fun k => div_nonneg ENNReal.toReal_nonneg hpA_pos.le
  have hρ_hasSum : HasSum ρ 1 := by
    have hunion : {s : ℝ | A < |s|} = ⋃ k : ℕ, ({s : ℝ | A < |s|} ∩ scalarQuantEnc Δ ⁻¹' {k}) := by
      ext s; simp
    have hdisj : Pairwise (Function.onFun Disjoint
        (fun k : ℕ => {s : ℝ | A < |s|} ∩ scalarQuantEnc Δ ⁻¹' {k})) := by
      intro i j hij
      refine Set.disjoint_left.mpr fun s hi hj => hij ?_
      exact hi.2.symm.trans hj.2
    have hmeas : ∀ k : ℕ, MeasurableSet ({s : ℝ | A < |s|} ∩ scalarQuantEnc Δ ⁻¹' {k}) :=
      fun k => (measurableSet_tail A).inter
        (measurable_scalarQuantEnc hΔ (measurableSet_singleton k))
    have htsum_enn : ∑' k : ℕ, cauchyMeasure ({s : ℝ | A < |s|} ∩ scalarQuantEnc Δ ⁻¹' {k}) =
        cauchyMeasure {s : ℝ | A < |s|} := by
      conv_rhs => rw [hunion]
      rw [measure_iUnion hdisj hmeas]
    have hsum_num : HasSum (fun k : ℕ =>
        (cauchyMeasure ({s : ℝ | A < |s|} ∩ scalarQuantEnc Δ ⁻¹' {k})).toReal) pA :=
      hasSum_toReal_of_tsum_eq htsum_enn (measure_ne_top _ _)
    simpa [ρ, div_self hpA_pos.ne'] using hsum_num.div_const pA
  have hρ_ent : Summable (fun k => hNat (ρ k)) := hH_out_sum
  have hH_out_nn : 0 ≤ H_out := by
    rw [hH_out_eq]
    refine tsum_nonneg fun k => hNat_nonneg ?_
    rw [← hρ_hasSum.tsum_eq]
    exact Summable.le_tsum hρ_hasSum.summable k (fun j _ => hρ0 j)
  -- Helper: body encoder `bodyEnc m x : Option (Fin (M m))`.
  let bodyEnc : ∀ m, (Fin m → Fin K) → Option (Fin (M m)) := fun m x =>
    if h : ∃ w : Fin (M m), blockDist (sqDistK A K) x (C m w) ≤ D_cut then
      some (Classical.choose h)
    else none
  have hbodyEnc_spec : ∀ {m : ℕ} {x : Fin m → Fin K} {w : Fin (M m)},
      bodyEnc m x = some w → blockDist (sqDistK A K) x (C m w) ≤ D_cut := by
    intro m x w h
    dsimp only [bodyEnc] at h
    split_ifs at h with hex
    cases h; exact Classical.choose_spec hex
  have hM_pos : ∀ m, 0 < M m := fun m => by
    rw [hM_def]; exact lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
  have hlogM_le : ∀ m, 1 ≤ m → Real.log (M m : ℝ) ≤ (m : ℝ) * (Real.log 2 * R_bits) := by
    intro m hm1
    rw [hM_def]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * R_bits) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hfl_ge1 : 1 ≤ Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R_bits)) :=
      Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have := Nat.lt_floor_add_one ((2 : ℝ) ^ ((m : ℝ) * R_bits))
        simp [h0] at this
        linarith)
    have hmax : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R_bits))) =
        Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R_bits)) := Nat.max_eq_right hfl_ge1
    rw [hmax]
    have hle : (Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R_bits)) : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * R_bits) :=
      Nat.floor_le (by positivity)
    have hpos : (0 : ℝ) < (Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R_bits)) : ℝ) := by exact_mod_cast hfl_ge1
    calc Real.log (Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R_bits)) : ℝ)
        ≤ Real.log ((2 : ℝ) ^ ((m : ℝ) * R_bits)) := Real.log_le_log hpos hle
      _ = ((m : ℝ) * R_bits) * Real.log 2 := Real.log_rpow (by norm_num) _
      _ = (m : ℝ) * (Real.log 2 * R_bits) := by ring
  -- Structured encoder `encW` and decoder `decW`.
  let bodyVecOf : (s : Fin n → ℝ) → Fin (bodyCount (maskOf A s)) → Fin K :=
    fun s j => binA A K hK (s (bodyIdx (maskOf A s) j))
  let outVecOf : (s : Fin n → ℝ) → Fin (outCount (maskOf A s)) → ℕ :=
    fun s j => scalarQuantEnc Δ (s (outIdx (maskOf A s) j))
  let encW : (Fin n → ℝ) → CodeWord n M := fun s =>
    if _htyp : n / 4 ≤ bodyCount (maskOf A s) then
      match bodyEnc (bodyCount (maskOf A s)) (bodyVecOf s) with
      | some w => Sum.inr ⟨maskOf A s, (outVecOf s, w)⟩
      | none   => Sum.inl (fun i => scalarQuantEnc Δ (s i))
    else
      Sum.inl (fun i => scalarQuantEnc Δ (s i))
  let decW : CodeWord n M → Fin n → ℝ := fun c =>
    match c with
    | Sum.inl u => fun i => scalarQuantDec Δ (u i)
    | Sum.inr ⟨b, (q, w)⟩ => fun i =>
        match (coordEquiv b).symm i with
        | Sum.inl j => binCenter A K (C (bodyCount b) w j)
        | Sum.inr j => scalarQuantDec Δ (q j)
  -- Injection `ι : CodeWord n M → ℕ`.
  haveI : Nonempty (CodeWord n M) := ⟨Sum.inl (fun _ => 0)⟩
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat (CodeWord n M)
  let enc : (Fin n → ℝ) → ℕ := ι ∘ encW
  let dec : ℕ → Fin n → ℝ := fun k => decW (Function.invFun ι k)
  have hdec_enc : ∀ s : Fin n → ℝ, dec (enc s) = decW (encW s) := fun s => by
    dsimp only [enc, dec, Function.comp_apply]
    rw [Function.leftInverse_invFun hι (encW s)]
  -- Box sets for a fixed mask `b`, body bins `x`, and (optionally) outlier bins `q`.
  let fullBox : (b : Fin n → Bool) → (Fin (bodyCount b) → Fin K) → (Fin (outCount b) → ℕ) →
      Set (Fin n → ℝ) := fun b x q =>
    Set.univ.pi fun i =>
      match (coordEquiv b).symm i with
      | Sum.inl j => {t : ℝ | |t| ≤ A} ∩ binA A K hK ⁻¹' {x j}
      | Sum.inr j => {t : ℝ | A < |t|} ∩ scalarQuantEnc Δ ⁻¹' {q j}
  let bodyBox : (b : Fin n → Bool) → (Fin (bodyCount b) → Fin K) → Set (Fin n → ℝ) := fun b x =>
    Set.univ.pi fun i =>
      match (coordEquiv b).symm i with
      | Sum.inl j => {t : ℝ | |t| ≤ A} ∩ binA A K hK ⁻¹' {x j}
      | Sum.inr _ => {t : ℝ | A < |t|}
  let maskBox : (Fin n → Bool) → Set (Fin n → ℝ) := fun b =>
    Set.univ.pi fun i => if b i = true then {t : ℝ | A < |t|} else {t : ℝ | |t| ≤ A}
  have hfullBox_meas : ∀ b x q, MeasurableSet (fullBox b x q) := fun b x q =>
    MeasurableSet.univ_pi fun i => by
      cases (coordEquiv b).symm i with
      | inl j => exact (measurableSet_body A).inter (measurable_binA A K hK (measurableSet_singleton _))
      | inr j => exact (measurableSet_tail A).inter (measurable_scalarQuantEnc hΔ (measurableSet_singleton _))
  have hbodyBox_meas : ∀ b x, MeasurableSet (bodyBox b x) := fun b x =>
    MeasurableSet.univ_pi fun i => by
      cases (coordEquiv b).symm i with
      | inl j => exact (measurableSet_body A).inter (measurable_binA A K hK (measurableSet_singleton _))
      | inr _ => exact measurableSet_tail A
  have hmaskBox_meas : ∀ b, MeasurableSet (maskBox b) := fun b =>
    MeasurableSet.univ_pi fun i => by
      cases b i
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact measurableSet_body A
      · simp only [↓reduceIte]; exact measurableSet_tail A
  -- Membership characterization of `maskBox`, `bodyBox`, `fullBox`.
  have hmem_maskBox : ∀ (b : Fin n → Bool) (s : Fin n → ℝ), s ∈ maskBox b ↔ maskOf A s = b := by
    intro b s
    simp only [maskBox, Set.mem_univ_pi]
    constructor
    · intro h; funext i
      have hi := h i
      cases hb : b i
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hi
        exact maskOf_eq_false_iff.mpr hi
      · simp only [hb, ↓reduceIte, Set.mem_ofPred_eq] at hi
        exact maskOf_eq_true_iff.mpr hi
    · intro h i
      cases hb : b i
      · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
        exact maskOf_eq_false_iff.mp (by rw [h, hb])
      · simp only [↓reduceIte, Set.mem_ofPred_eq]
        exact maskOf_eq_true_iff.mp (by rw [h, hb])
  have hcoord_inl_eq : ∀ {b : Fin n → Bool} {i : Fin n} {j : Fin (bodyCount b)},
      (coordEquiv b).symm i = Sum.inl j → i = bodyIdx b j := by
    intro b i j heq
    have h1 := congrArg (coordEquiv b) heq
    rw [(coordEquiv b).apply_symm_apply i] at h1
    exact h1
  have hcoord_inr_eq : ∀ {b : Fin n → Bool} {i : Fin n} {j : Fin (outCount b)},
      (coordEquiv b).symm i = Sum.inr j → i = outIdx b j := by
    intro b i j heq
    have h1 := congrArg (coordEquiv b) heq
    rw [(coordEquiv b).apply_symm_apply i] at h1
    exact h1
  have hmem_bodyBox : ∀ (b : Fin n → Bool) (x : Fin (bodyCount b) → Fin K) (s : Fin n → ℝ),
      s ∈ bodyBox b x ↔ ∃ _h : maskOf A s = b,
        (fun j => binA A K hK (s (bodyIdx b j))) = x := by
    intro b x s
    simp only [bodyBox, Set.mem_univ_pi]
    constructor
    · intro h
      have hm : maskOf A s = b := by
        funext i
        have hi := h i
        cases heq : (coordEquiv b).symm i with
        | inl j =>
          rw [heq] at hi
          have hi_eq := hcoord_inl_eq heq
          rw [hi_eq, mask_bodyIdx b j]
          exact maskOf_eq_false_iff.mpr (by simpa [hi_eq] using hi.1)
        | inr j =>
          rw [heq] at hi
          have hi_eq := hcoord_inr_eq heq
          rw [hi_eq, mask_outIdx b j]
          exact maskOf_eq_true_iff.mpr (by simpa [hi_eq] using hi)
      refine ⟨hm, ?_⟩
      funext j
      have hj := h (bodyIdx b j)
      rw [coordEquiv_symm_bodyIdx] at hj
      exact hj.2
    · rintro ⟨hm, hx⟩ i
      cases heq : (coordEquiv b).symm i with
      | inl j =>
        have hi_eq := hcoord_inl_eq heq
        rw [hi_eq]
        refine ⟨maskOf_eq_false_iff.mp (by rw [hm, mask_bodyIdx b j]), ?_⟩
        exact congrFun hx j
      | inr j =>
        have hi_eq := hcoord_inr_eq heq
        rw [hi_eq]
        exact maskOf_eq_true_iff.mp (by rw [hm, mask_outIdx b j])
  have hmem_fullBox : ∀ (b : Fin n → Bool) (x : Fin (bodyCount b) → Fin K)
      (q : Fin (outCount b) → ℕ) (s : Fin n → ℝ),
      s ∈ fullBox b x q ↔
        maskOf A s = b ∧
        (fun j => binA A K hK (s (bodyIdx b j))) = x ∧
        (fun j => scalarQuantEnc Δ (s (outIdx b j))) = q := by
    intro b x q s
    simp only [fullBox, Set.mem_univ_pi]
    constructor
    · intro h
      have hm : maskOf A s = b := by
        funext i
        have hi := h i
        cases heq : (coordEquiv b).symm i with
        | inl j =>
          rw [heq] at hi
          have hi_eq := hcoord_inl_eq heq
          rw [hi_eq, mask_bodyIdx b j]
          exact maskOf_eq_false_iff.mpr (by simpa [hi_eq] using hi.1)
        | inr j =>
          rw [heq] at hi
          have hi_eq := hcoord_inr_eq heq
          rw [hi_eq, mask_outIdx b j]
          exact maskOf_eq_true_iff.mpr (by simpa [hi_eq] using hi.1)
      refine ⟨hm, ?_, ?_⟩
      · funext j; have hj := h (bodyIdx b j); rw [coordEquiv_symm_bodyIdx] at hj; exact hj.2
      · funext j; have hj := h (outIdx b j); rw [coordEquiv_symm_outIdx] at hj; exact hj.2
    · rintro ⟨hm, hx, hq⟩ i
      cases heq : (coordEquiv b).symm i with
      | inl j =>
        have hi_eq := hcoord_inl_eq heq
        rw [hi_eq]
        exact ⟨maskOf_eq_false_iff.mp (by rw [hm, mask_bodyIdx b j]), congrFun hx j⟩
      | inr j =>
        have hi_eq := hcoord_inr_eq heq
        rw [hi_eq]
        exact ⟨maskOf_eq_true_iff.mp (by rw [hm, mask_outIdx b j]), congrFun hq j⟩
  -- Exact measures of `maskBox`, `bodyBox`, `fullBox` via `Measure.pi_pi`.
  have hmeas_maskBox : ∀ b : Fin n → Bool,
      (cauchyMeasureN n (maskBox b)).toReal = maskWeight n pA b := by
    intro b
    unfold cauchyMeasureN maskBox maskWeight
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases b i
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hqA_eq
    · simp only [↓reduceIte]; rfl
  have hmeas_bodyBox : ∀ (b : Fin n → Bool) (x : Fin (bodyCount b) → Fin K),
      (cauchyMeasureN n (bodyBox b x)).toReal =
        maskWeight n pA b * (iidDist P_body (bodyCount b)).pmf x := by
    intro b x
    unfold cauchyMeasureN bodyBox
    rw [Measure.pi_pi, ENNReal.toReal_prod, ← (coordEquiv b).prod_comp, Fintype.prod_sum_type]
    have hbody_prod :
        ∏ j : Fin (bodyCount b),
          (cauchyMeasure (match (coordEquiv b).symm (coordEquiv b (Sum.inl j)) with
            | Sum.inl k => {t : ℝ | |t| ≤ A} ∩ binA A K hK ⁻¹' {x k}
            | Sum.inr _ => {t : ℝ | A < |t|})).toReal =
        (∏ _j : Fin (bodyCount b), (1 - pA)) * (iidDist P_body (bodyCount b)).pmf x := by
      have hterm : ∀ j : Fin (bodyCount b),
          (cauchyMeasure (match (coordEquiv b).symm (coordEquiv b (Sum.inl j)) with
            | Sum.inl k => {t : ℝ | |t| ≤ A} ∩ binA A K hK ⁻¹' {x k}
            | Sum.inr _ => {t : ℝ | A < |t|})).toReal =
          (1 - pA) * P_body.pmf (x j) := by
        intro j
        rw [(coordEquiv b).symm_apply_apply]
        dsimp only [P_body, bodySourceDist]
        rw [← hqAdef, ← hqA_eq, mul_div_cancel₀ _ hqA_pos.ne']
      simp_rw [hterm, Finset.prod_mul_distrib]
      rfl
    have hout_prod :
        ∏ j : Fin (outCount b),
          (cauchyMeasure (match (coordEquiv b).symm (coordEquiv b (Sum.inr j)) with
            | Sum.inl k => {t : ℝ | |t| ≤ A} ∩ binA A K hK ⁻¹' {x k}
            | Sum.inr _ => {t : ℝ | A < |t|})).toReal =
        ∏ _j : Fin (outCount b), pA := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [(coordEquiv b).symm_apply_apply]
    have hmask_split : maskWeight n pA b =
        (∏ _j : Fin (bodyCount b), (1 - pA)) * (∏ _j : Fin (outCount b), pA) := by
      unfold maskWeight
      rw [← (coordEquiv b).prod_comp, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        change (if b (bodyIdx b j) = true then pA else 1 - pA) = 1 - pA
        rw [mask_bodyIdx b j]; simp
      · refine Finset.prod_congr rfl fun j _ => ?_
        change (if b (outIdx b j) = true then pA else 1 - pA) = pA
        rw [mask_outIdx b j]; simp
    rw [hbody_prod, hout_prod, hmask_split]
    ring
  have hmeas_fullBox : ∀ (b : Fin n → Bool) (x : Fin (bodyCount b) → Fin K)
      (q : Fin (outCount b) → ℕ),
      (cauchyMeasureN n (fullBox b x q)).toReal =
        (∏ j : Fin (outCount b), ρ (q j)) *
          (maskWeight n pA b * (iidDist P_body (bodyCount b)).pmf x) := by
    intro b x q
    unfold cauchyMeasureN fullBox
    rw [Measure.pi_pi, ENNReal.toReal_prod, ← (coordEquiv b).prod_comp, Fintype.prod_sum_type]
    have hbody_prod :
        ∏ j : Fin (bodyCount b),
          (cauchyMeasure (match (coordEquiv b).symm (coordEquiv b (Sum.inl j)) with
            | Sum.inl k => {t : ℝ | |t| ≤ A} ∩ binA A K hK ⁻¹' {x k}
            | Sum.inr k => {t : ℝ | A < |t|} ∩ scalarQuantEnc Δ ⁻¹' {q k})).toReal =
        (∏ _j : Fin (bodyCount b), (1 - pA)) * (iidDist P_body (bodyCount b)).pmf x := by
      have hterm : ∀ j : Fin (bodyCount b),
          (cauchyMeasure (match (coordEquiv b).symm (coordEquiv b (Sum.inl j)) with
            | Sum.inl k => {t : ℝ | |t| ≤ A} ∩ binA A K hK ⁻¹' {x k}
            | Sum.inr k => {t : ℝ | A < |t|} ∩ scalarQuantEnc Δ ⁻¹' {q k})).toReal =
          (1 - pA) * P_body.pmf (x j) := by
        intro j
        rw [(coordEquiv b).symm_apply_apply]
        dsimp only [P_body, bodySourceDist]
        rw [← hqAdef, ← hqA_eq, mul_div_cancel₀ _ hqA_pos.ne']
      simp_rw [hterm, Finset.prod_mul_distrib]
      rfl
    have hout_prod :
        ∏ j : Fin (outCount b),
          (cauchyMeasure (match (coordEquiv b).symm (coordEquiv b (Sum.inr j)) with
            | Sum.inl k => {t : ℝ | |t| ≤ A} ∩ binA A K hK ⁻¹' {x k}
            | Sum.inr k => {t : ℝ | A < |t|} ∩ scalarQuantEnc Δ ⁻¹' {q k})).toReal =
        (∏ _j : Fin (outCount b), pA) * (∏ j : Fin (outCount b), ρ (q j)) := by
      have hterm : ∀ j : Fin (outCount b),
          (cauchyMeasure (match (coordEquiv b).symm (coordEquiv b (Sum.inr j)) with
            | Sum.inl k => {t : ℝ | |t| ≤ A} ∩ binA A K hK ⁻¹' {x k}
            | Sum.inr k => {t : ℝ | A < |t|} ∩ scalarQuantEnc Δ ⁻¹' {q k})).toReal =
          pA * ρ (q j) := by
        intro j
        rw [(coordEquiv b).symm_apply_apply]
        dsimp only [ρ]
        rw [mul_div_cancel₀ _ hpA_pos.ne']
      simp_rw [hterm, Finset.prod_mul_distrib]
    have hmask_split : maskWeight n pA b =
        (∏ _j : Fin (bodyCount b), (1 - pA)) * (∏ _j : Fin (outCount b), pA) := by
      unfold maskWeight
      rw [← (coordEquiv b).prod_comp, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        change (if b (bodyIdx b j) = true then pA else 1 - pA) = 1 - pA
        rw [mask_bodyIdx b j]; simp
      · refine Finset.prod_congr rfl fun j _ => ?_
        change (if b (outIdx b j) = true then pA else 1 - pA) = pA
        rw [mask_outIdx b j]; simp
    rw [hbody_prod, hout_prod, hmask_split]
    ring
  -- Characterization of normal fibers `encW ⁻¹' {Sum.inr ⟨b, (q, w)⟩}` and fallback set.
  let normalFiberSet : (b : Fin n → Bool) → (Fin (outCount b) → ℕ) → Fin (M (bodyCount b)) →
      Set (Fin n → ℝ) := fun b q w =>
    if n / 4 ≤ bodyCount b then
      ⋃ x ∈ Finset.univ.filter (fun x : Fin (bodyCount b) → Fin K =>
        bodyEnc (bodyCount b) x = some w), fullBox b x q
    else ∅
  have hpre_inr : ∀ (b : Fin n → Bool) (q : Fin (outCount b) → ℕ) (w : Fin (M (bodyCount b))),
      encW ⁻¹' {Sum.inr ⟨b, (q, w)⟩} = normalFiberSet b q w := by
    intro b q w
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff, encW, normalFiberSet]
    by_cases htyp_b : n / 4 ≤ bodyCount b
    · rw [ite_eq_left_iff.mpr (fun h => absurd htyp_b h)]
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hs
        by_cases htyp_s : n / 4 ≤ bodyCount (maskOf A s)
        · rw [dif_pos htyp_s] at hs
          cases hbe : bodyEnc (bodyCount (maskOf A s)) (bodyVecOf s) with
          | none => rw [hbe] at hs; cases hs
          | some w' =>
            rw [hbe] at hs
            have hsig : (⟨maskOf A s, (outVecOf s, w')⟩ :
                Σ b : Fin n → Bool, (Fin (outCount b) → ℕ) × Fin (M (bodyCount b))) =
                ⟨b, (q, w)⟩ := Sum.inr.inj hs
            have hb_eq : maskOf A s = b := congrArg Sigma.fst hsig
            subst hb_eq
            have hp_eq : (outVecOf s, w') = (q, w) := eq_of_heq (Sigma.mk.inj hsig).2
            have hq_eq : outVecOf s = q := (Prod.mk.inj hp_eq).1
            have hw_eq : w' = w := (Prod.mk.inj hp_eq).2
            refine ⟨bodyVecOf s, by rw [hbe, hw_eq], (hmem_fullBox _ _ _ _).mpr ⟨rfl, rfl, hq_eq⟩⟩
        · rw [dif_neg htyp_s] at hs; cases hs
      · rintro ⟨x, hx, hbox⟩
        obtain ⟨hm, hbv, hov⟩ := (hmem_fullBox b x q s).mp hbox
        subst hm
        have hbv' : bodyVecOf s = x := hbv
        have hov' : outVecOf s = q := hov
        rw [dif_pos htyp_b, hbv', hx, hov']
    · rw [ite_eq_right_iff.mpr (fun h => absurd h htyp_b)]
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hs
      by_cases htyp_s : n / 4 ≤ bodyCount (maskOf A s)
      · rw [dif_pos htyp_s] at hs
        cases hbe : bodyEnc (bodyCount (maskOf A s)) (bodyVecOf s) with
        | none => rw [hbe] at hs; cases hs
        | some w' =>
          rw [hbe] at hs
          have hb_eq : maskOf A s = b := congrArg Sigma.fst (Sum.inr.inj hs)
          rw [hb_eq] at htyp_s
          exact htyp_b htyp_s
      · rw [dif_neg htyp_s] at hs; cases hs
  -- Fallback event `fallbackSet = {s | ∃ u, encW s = Sum.inl u}`.
  let fallbackSet : Set (Fin n → ℝ) :=
    (⋃ b ∈ Finset.univ.filter (fun b : Fin n → Bool => bodyCount b < n / 4), maskBox b) ∪
    (⋃ b ∈ Finset.univ.filter (fun b : Fin n → Bool => n / 4 ≤ bodyCount b),
      ⋃ x ∈ Finset.univ.filter (fun x : Fin (bodyCount b) → Fin K =>
        bodyEnc (bodyCount b) x = none), bodyBox b x)
  have hfallback_meas : MeasurableSet fallbackSet :=
    (Finset.measurableSet_biUnion _ fun b _ => hmaskBox_meas b).union
      (Finset.measurableSet_biUnion _ fun b _ =>
        Finset.measurableSet_biUnion _ fun x _ => hbodyBox_meas b x)
  have hmem_fallback : ∀ s : Fin n → ℝ,
      s ∈ fallbackSet ↔ encW s = Sum.inl (fun i => scalarQuantEnc Δ (s i)) := by
    intro s
    simp only [fallbackSet, Set.mem_union, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, encW]
    constructor
    · rintro (⟨b, hb_lt, hmb⟩ | ⟨b, hb_ge, x, hx_none, hbb⟩)
      · have hm : maskOf A s = b := (hmem_maskBox b s).mp hmb
        subst hm
        rw [dite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hb_lt))]
      · obtain ⟨hm, hbv⟩ := (hmem_bodyBox b x s).mp hbb
        subst hm
        have hbv' : bodyVecOf s = x := hbv
        rw [dite_eq_left_iff.mpr (fun h => absurd hb_ge h), hbv', hx_none]
    · intro h
      by_cases htyp : n / 4 ≤ bodyCount (maskOf A s)
      · rw [dite_eq_left_iff.mpr (fun h' => absurd htyp h')] at h
        cases hbe : bodyEnc (bodyCount (maskOf A s)) (bodyVecOf s) with
        | some w => rw [hbe] at h; cases h
        | none =>
          right
          exact ⟨maskOf A s, htyp, bodyVecOf s, hbe, (hmem_bodyBox _ _ _).mpr ⟨rfl, rfl⟩⟩
      · left
        exact ⟨maskOf A s, lt_of_not_ge htyp, (hmem_maskBox _ _).mpr rfl⟩
  have hpre_inl : ∀ u : Fin n → ℕ,
      encW ⁻¹' {Sum.inl u} =
        fallbackSet ∩ Set.univ.pi (fun i : Fin n => scalarQuantEnc Δ ⁻¹' {u i}) := by
    intro u
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_univ_pi]
    constructor
    · intro hs
      have hfb : s ∈ fallbackSet := by
        rw [hmem_fallback]
        dsimp only [encW] at hs ⊢
        by_cases htyp : n / 4 ≤ bodyCount (maskOf A s)
        · rw [dite_eq_left_iff.mpr (fun h => absurd htyp h)] at hs ⊢
          cases hbe : bodyEnc (bodyCount (maskOf A s)) (bodyVecOf s) with
          | none => rfl
          | some w => rw [hbe] at hs; cases hs
        · rw [dite_eq_right_iff.mpr (fun h => absurd h htyp)]
      have hu : (fun i => scalarQuantEnc Δ (s i)) = u :=
        Sum.inl.inj (((hmem_fallback s).mp hfb).symm.trans hs)
      exact ⟨hfb, fun i => congrFun hu i⟩
    · rintro ⟨hfb, hu⟩
      rw [(hmem_fallback s).mp hfb]
      congr 1; funext i; exact hu i
  -- Provide `(enc, dec)` and verify all 3 properties!
  refine ⟨enc, dec, ?_, ?_, ?_⟩
  · -- (1) `Measurable enc`
    refine measurable_to_countable' fun k => ?_
    by_cases hk : k ∈ Set.range ι
    · obtain ⟨c, rfl⟩ := hk
      have hpre : enc ⁻¹' {ι c} = encW ⁻¹' {c} := by
        ext s; simp [enc, hι.eq_iff]
      rw [hpre]
      cases c with
      | inl u =>
        rw [hpre_inl u]
        exact hfallback_meas.inter
          (MeasurableSet.univ_pi fun i => measurable_scalarQuantEnc hΔ (measurableSet_singleton _))
      | inr z =>
        rcases z with ⟨b, q, w⟩
        rw [hpre_inr b q w]
        dsimp only [normalFiberSet]
        split_ifs
        · exact Finset.measurableSet_biUnion _ fun x _ => hfullBox_meas b x q
        · exact MeasurableSet.empty
    · have hemp : enc ⁻¹' {k} = ∅ := by
        ext s; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, enc, Function.comp_apply]
        intro h; exact hk ⟨encW s, h⟩
      rw [hemp]; exact MeasurableSet.empty
  · -- (2) `vlCodeDistortion n enc dec ≤ ENNReal.ofReal D` (pointwise `≤ D` everywhere!)
    have hpt_dist : ∀ s : Fin n → ℝ,
        ∑ i : Fin n, (s i - dec (enc s) i) ^ 2 ≤ (n : ℝ) * D := by
      intro s
      rw [hdec_enc s]
      dsimp only [encW]
      by_cases htyp : n / 4 ≤ bodyCount (maskOf A s)
      · rw [dif_pos htyp]
        cases hbe : bodyEnc (bodyCount (maskOf A s)) (bodyVecOf s) with
        | none =>
          dsimp only [decW]
          calc ∑ i : Fin n, (s i - scalarQuantDec Δ (scalarQuantEnc Δ (s i))) ^ 2
              ≤ ∑ _i : Fin n, D := Finset.sum_le_sum fun i _ => by
                rw [← hΔsq]; exact scalarQuant_sq_error_le hΔ (s i)
            _ = (n : ℝ) * D := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        | some w =>
          dsimp only [decW]
          let b := maskOf A s
          let m := bodyCount b
          have hw_dist : blockDist (sqDistK A K) (bodyVecOf s) (C m w) ≤ D_cut :=
            hbodyEnc_spec hbe
          -- Split sum over `Fin n` into body and outlier coordinates via `coordEquiv b`.
          rw [← (coordEquiv b).sum_comp, Fintype.sum_sum_type]
          have hbody_sum :
              ∑ j : Fin m,
                (s (coordEquiv b (Sum.inl j)) -
                  match (coordEquiv b).symm (coordEquiv b (Sum.inl j)) with
                  | Sum.inl k => binCenter A K (C m w k)
                  | Sum.inr k => scalarQuantDec Δ (outVecOf s k)) ^ 2 ≤ (m : ℝ) * D := by
            have hterm : ∀ j : Fin m,
                (s (coordEquiv b (Sum.inl j)) -
                  match (coordEquiv b).symm (coordEquiv b (Sum.inl j)) with
                  | Sum.inl k => binCenter A K (C m w k)
                  | Sum.inr k => scalarQuantDec Δ (outVecOf s k)) ^ 2 ≤
                (sqDistK A K).dist (bodyVecOf s j) (C m w j) +
                  (2 * A * (2 * A / (K : ℝ)) + (2 * A / (K : ℝ)) ^ 2 / 4) := by
              intro j
              rw [(coordEquiv b).symm_apply_apply]
              have hs_body : |s (bodyIdx b j)| ≤ A :=
                maskOf_eq_false_iff.mp (mask_bodyIdx b j)
              have hsq := sq_sub_binCenter_le hA hK hs_body (C m w j)
              dsimp only [sqDistK, bodyVecOf]
              change (s (bodyIdx b j) - binCenter A K (C m w j)) ^ 2 ≤ _
              linarith
            have hm_pos : 0 < m := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one hm₀_pos)
              (le_trans hm₀_le htyp)
            have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
            have hsum_bd : ∑ j : Fin m, (sqDistK A K).dist (bodyVecOf s j) (C m w j) ≤
                (m : ℝ) * D_cut := by
              unfold blockDist at hw_dist
              have hmul := mul_le_mul_of_nonneg_left hw_dist hm_r.le
              rw [← mul_assoc, mul_one_div_cancel hm_r.ne', one_mul] at hmul
              exact hmul
            calc ∑ j : Fin m,
                  (s (coordEquiv b (Sum.inl j)) -
                    match (coordEquiv b).symm (coordEquiv b (Sum.inl j)) with
                    | Sum.inl k => binCenter A K (C m w k)
                    | Sum.inr k => scalarQuantDec Δ (outVecOf s k)) ^ 2
                ≤ ∑ j : Fin m, ((sqDistK A K).dist (bodyVecOf s j) (C m w j) +
                    (2 * A * (2 * A / (K : ℝ)) + (2 * A / (K : ℝ)) ^ 2 / 4)) :=
                  Finset.sum_le_sum fun j _ => hterm j
              _ = (∑ j : Fin m, (sqDistK A K).dist (bodyVecOf s j) (C m w j)) +
                  (m : ℝ) * (2 * A * (2 * A / (K : ℝ)) + (2 * A / (K : ℝ)) ^ 2 / 4) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul]
              _ ≤ (m : ℝ) * D_cut +
                  (m : ℝ) * (2 * A * (2 * A / (K : ℝ)) + (2 * A / (K : ℝ)) ^ 2 / 4) := by linarith
              _ = (m : ℝ) * (D_cut + 2 * A * (2 * A / (K : ℝ)) + (2 * A / (K : ℝ)) ^ 2 / 4) := by ring
              _ ≤ (m : ℝ) * D := mul_le_mul_of_nonneg_left hD_cut_le hm_r.le
          have hout_sum :
              ∑ j : Fin (outCount b),
                (s (coordEquiv b (Sum.inr j)) -
                  match (coordEquiv b).symm (coordEquiv b (Sum.inr j)) with
                  | Sum.inl k => binCenter A K (C m w k)
                  | Sum.inr k => scalarQuantDec Δ (outVecOf s k)) ^ 2 ≤ (outCount b : ℝ) * D := by
            calc ∑ j : Fin (outCount b),
                  (s (coordEquiv b (Sum.inr j)) -
                    match (coordEquiv b).symm (coordEquiv b (Sum.inr j)) with
                    | Sum.inl k => binCenter A K (C m w k)
                    | Sum.inr k => scalarQuantDec Δ (outVecOf s k)) ^ 2
                ≤ ∑ _j : Fin (outCount b), D := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [(coordEquiv b).symm_apply_apply]
                  dsimp only [outVecOf]
                  change (s (outIdx b j) - scalarQuantDec Δ (scalarQuantEnc Δ (s (outIdx b j)))) ^ 2 ≤ D
                  rw [← hΔsq]
                  exact scalarQuant_sq_error_le hΔ (s (outIdx b j))
              _ = (outCount b : ℝ) * D := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hcnt : (m : ℝ) + (outCount b : ℝ) = (n : ℝ) := by
            exact_mod_cast bodyCount_add_outCount b
          calc (∑ j : Fin m,
                (s (coordEquiv b (Sum.inl j)) -
                  match (coordEquiv b).symm (coordEquiv b (Sum.inl j)) with
                  | Sum.inl k => binCenter A K (C m w k)
                  | Sum.inr k => scalarQuantDec Δ (outVecOf s k)) ^ 2) +
              (∑ j : Fin (outCount b),
                (s (coordEquiv b (Sum.inr j)) -
                  match (coordEquiv b).symm (coordEquiv b (Sum.inr j)) with
                  | Sum.inl k => binCenter A K (C m w k)
                  | Sum.inr k => scalarQuantDec Δ (outVecOf s k)) ^ 2)
              ≤ (m : ℝ) * D + (outCount b : ℝ) * D := add_le_add hbody_sum hout_sum
            _ = ((m : ℝ) + (outCount b : ℝ)) * D := by ring
            _ = (n : ℝ) * D := by rw [hcnt]
      · rw [dite_eq_right_iff.mpr (fun h => absurd h htyp)]
        dsimp only [decW]
        calc ∑ i : Fin n, (s i - scalarQuantDec Δ (scalarQuantEnc Δ (s i))) ^ 2
            ≤ ∑ _i : Fin n, D := Finset.sum_le_sum fun i _ => by
              rw [← hΔsq]; exact scalarQuant_sq_error_le hΔ (s i)
          _ = (n : ℝ) * D := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold vlCodeDistortion
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_ne0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    calc (n : ℝ≥0∞)⁻¹ * ∫⁻ s : Fin n → ℝ,
          ENNReal.ofReal (∑ i : Fin n, (s i - dec (enc s) i) ^ 2) ∂(cauchyMeasureN n)
        ≤ (n : ℝ≥0∞)⁻¹ * ∫⁻ _ : Fin n → ℝ, ENNReal.ofReal ((n : ℝ) * D) ∂(cauchyMeasureN n) := by
          gcongr with s
          exact hpt_dist s
      _ = (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((n : ℝ) * D) := by
          rw [lintegral_const, measure_univ, mul_one]
      _ = (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * ENNReal.ofReal D) := by
          rw [ENNReal.ofReal_mul hn_r.le, ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal D := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hn_ne0 (ENNReal.natCast_ne_top n), one_mul]
  · -- (3) Entropy bound `vlCodeEntropy n enc ≤ ...`
    rw [vlCodeEntropy_comp_injective encW hι, ennreal_tsum_sum]
    -- Part A: Bound the fallback probability `γ_n = P(fallbackSet) ≤ 4/n + ζ ≤ γ₀`.
    set γn : ℝ := (cauchyMeasureN n fallbackSet).toReal with hγndef
    have hγn_nn : 0 ≤ γn := ENNReal.toReal_nonneg
    have hγn_le_γ₀ : γn ≤ γ₀ := by
      have hsub1 : cauchyMeasureN n fallbackSet ≤
          (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => bodyCount b < n / 4),
            cauchyMeasureN n (maskBox b)) +
          (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => n / 4 ≤ bodyCount b),
            ∑ x ∈ Finset.univ.filter (fun x : Fin (bodyCount b) → Fin K =>
              bodyEnc (bodyCount b) x = none), cauchyMeasureN n (bodyBox b x)) := by
        calc cauchyMeasureN n fallbackSet
            ≤ cauchyMeasureN n (⋃ b ∈ Finset.univ.filter (fun b : Fin n → Bool => bodyCount b < n / 4),
                maskBox b) +
              cauchyMeasureN n (⋃ b ∈ Finset.univ.filter (fun b : Fin n → Bool => n / 4 ≤ bodyCount b),
                ⋃ x ∈ Finset.univ.filter (fun x : Fin (bodyCount b) → Fin K =>
                  bodyEnc (bodyCount b) x = none), bodyBox b x) := measure_union_le _ _
          _ ≤ (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => bodyCount b < n / 4),
                cauchyMeasureN n (maskBox b)) +
              (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => n / 4 ≤ bodyCount b),
                ∑ x ∈ Finset.univ.filter (fun x : Fin (bodyCount b) → Fin K =>
                  bodyEnc (bodyCount b) x = none), cauchyMeasureN n (bodyBox b x)) := by
              gcongr
              · exact measure_biUnion_finset_le _ _
              · refine le_trans (measure_biUnion_finset_le _ _) ?_
                exact Finset.sum_le_sum fun b _ => measure_biUnion_finset_le _ _
      have hreal_le : γn ≤
          (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => bodyCount b < n / 4),
            maskWeight n pA b) +
          (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => n / 4 ≤ bodyCount b),
            maskWeight n pA b *
              ∑ x ∈ Finset.univ.filter (fun x : Fin (bodyCount b) → Fin K =>
                bodyEnc (bodyCount b) x = none), (iidDist P_body (bodyCount b)).pmf x) := by
        have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _,
           ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _⟩) hsub1
        rw [ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)
          (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _),
          ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),
          ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)] at h1
        refine le_trans h1 (le_of_eq ?_)
        congr 1
        · exact Finset.sum_congr rfl fun b _ => hmeas_maskBox b
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
          simp_rw [hmeas_bodyBox, ← Finset.mul_sum]
      have hterm1 : ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => bodyCount b < n / 4),
          maskWeight n pA b ≤ 4 / (n : ℝ) :=
        binomial_lower_tail_le hn hpA_pos.le hpA_half
      have hterm2 : ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => n / 4 ≤ bodyCount b),
          maskWeight n pA b *
            ∑ x ∈ Finset.univ.filter (fun x : Fin (bodyCount b) → Fin K =>
              bodyEnc (bodyCount b) x = none), (iidDist P_body (bodyCount b)).pmf x ≤ ζ := by
        calc ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => n / 4 ≤ bodyCount b),
              maskWeight n pA b *
                ∑ x ∈ Finset.univ.filter (fun x : Fin (bodyCount b) → Fin K =>
                  bodyEnc (bodyCount b) x = none), (iidDist P_body (bodyCount b)).pmf x
            ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => n / 4 ≤ bodyCount b),
                maskWeight n pA b * ζ := by
              refine Finset.sum_le_sum fun b hb => ?_
              have hge : m₀ ≤ bodyCount b := le_trans hm₀_le (Finset.mem_filter.mp hb).2
              refine mul_le_mul_of_nonneg_left ?_ (maskWeight_nonneg hpA_pos.le hpA1 b)
              have hcov_b := hC_cov (bodyCount b) hge
              refine le_trans (le_of_eq ?_) hcov_b
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ => ?_
              have hnone_iff : bodyEnc (bodyCount b) x = none ↔
                  ∀ w : Fin (M (bodyCount b)), D_cut < blockDist (sqDistK A K) x (C (bodyCount b) w) := by
                dsimp only [bodyEnc]
                split_ifs with hex
                · simp only [false_iff, not_forall, not_lt]
                  exact hex
                · push Not at hex
                  simp only [true_iff]
                  exact hex
              by_cases h : bodyEnc (bodyCount b) x = none
              · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn),
                  ite_eq_left_iff.mpr (fun hn => absurd (hnone_iff.mp h) hn), mul_one]
              · rw [ite_eq_right_iff.mpr (fun hy => absurd hy h),
                  ite_eq_right_iff.mpr (fun hy => absurd (hnone_iff.mpr hy) h), mul_zero]
          _ = (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => n / 4 ≤ bodyCount b),
                maskWeight n pA b) * ζ := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * ζ := mul_le_mul_of_nonneg_right
                (by rw [← sum_maskWeight n pA]
                    exact Finset.sum_le_univ_sum_of_nonneg fun b => maskWeight_nonneg hpA_pos.le hpA1 b)
                hζ_pos.le
          _ = ζ := one_mul ζ
      linarith
    -- Part B: Bound the fallback entropy sum `T_fb ≤ ENNReal.ofReal (ε_fb + n * ε_fb)`.
    have hT_fb :
        (∑' u : Fin n → ℕ, ENNReal.ofReal (hNat ((cauchyMeasureN n (encW ⁻¹' {Sum.inl u})).toReal))) ≤
          ENNReal.ofReal (ε_fb + (n : ℝ) * ε_fb) := by
      by_cases hγ0 : γn = 0
      · have hzero : ∀ u : Fin n → ℕ,
            ENNReal.ofReal (hNat ((cauchyMeasureN n (encW ⁻¹' {Sum.inl u})).toReal)) = 0 := by
          intro u
          have hle : (cauchyMeasureN n (encW ⁻¹' {Sum.inl u})).toReal ≤ 0 := by
            rw [← hγ0, hγndef, hpre_inl u]
            exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
          have h0 : (cauchyMeasureN n (encW ⁻¹' {Sum.inl u})).toReal = 0 :=
            le_antisymm hle ENNReal.toReal_nonneg
          simp [h0, hNat_zero]
        simp_rw [hzero, tsum_zero]
        exact bot_le
      · have hγ_pos : 0 < γn := lt_of_le_of_ne hγn_nn (Ne.symm hγ0)
        -- Define normalized fallback distribution `P u = P(encW = inl u) / γn`.
        let P : (Fin n → ℕ) → ℝ := fun u => (cauchyMeasureN n (encW ⁻¹' {Sum.inl u})).toReal / γn
        have hP0 : ∀ u, 0 ≤ P u := fun u => div_nonneg ENNReal.toReal_nonneg hγ_pos.le
        have hdisj_u : Pairwise (Function.onFun Disjoint fun u : Fin n → ℕ => encW ⁻¹' {Sum.inl u}) := by
          intro u₁ u₂ hne
          refine Set.disjoint_left.mpr fun s h1 h2 => hne ?_
          exact Sum.inl.inj (h1.symm.trans h2)
        have hmeas_u : ∀ u : Fin n → ℕ, MeasurableSet (encW ⁻¹' {Sum.inl u}) := fun u => by
          rw [hpre_inl u]
          exact hfallback_meas.inter
            (MeasurableSet.univ_pi fun i => measurable_scalarQuantEnc hΔ (measurableSet_singleton _))
        have hunion_fb : fallbackSet = ⋃ u : Fin n → ℕ, encW ⁻¹' {Sum.inl u} := by
          ext s
          simp only [Set.mem_iUnion, hpre_inl, Set.mem_inter_iff, Set.mem_univ_pi,
            Set.mem_preimage, Set.mem_singleton_iff]
          constructor
          · intro hfb; exact ⟨fun i => scalarQuantEnc Δ (s i), hfb, fun _ => rfl⟩
          · rintro ⟨_, hfb, _⟩; exact hfb
        have hP_hasSum : HasSum P 1 := by
          have htsum_enn : ∑' u : Fin n → ℕ, cauchyMeasureN n (encW ⁻¹' {Sum.inl u}) =
              cauchyMeasureN n fallbackSet := by
            conv_rhs => rw [hunion_fb]
            rw [measure_iUnion hdisj_u hmeas_u]
          have hhs : HasSum (fun u : Fin n → ℕ =>
              (cauchyMeasureN n (encW ⁻¹' {Sum.inl u})).toReal) γn :=
            hasSum_toReal_of_tsum_eq htsum_enn (measure_ne_top _ _)
          simpa [P, div_self hγ_pos.ne'] using hhs.div_const γn
        -- Coordinate marginals of `P`.
        let q_marg : Fin n → ℕ → ℝ := fun i k =>
          (cauchyMeasureN n (fallbackSet ∩ {s : Fin n → ℝ | scalarQuantEnc Δ (s i) = k})).toReal
        let marg : Fin n → ℕ → ℝ := fun i k => q_marg i k / γn
        have hmarg_hasSum : ∀ i k,
            HasSum (fun u : Fin n → ℕ => if u i = k then P u else 0) (marg i k) := by
          intro i k
          have hset : fallbackSet ∩ {s : Fin n → ℝ | scalarQuantEnc Δ (s i) = k} =
              ⋃ u : Fin n → ℕ, if u i = k then encW ⁻¹' {Sum.inl u} else ∅ := by
            ext s
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
            constructor
            · rintro ⟨hfb, hik⟩
              refine ⟨fun j => scalarQuantEnc Δ (s j), ?_⟩
              rw [ite_eq_left_iff.mpr (fun hn => absurd hik hn), hpre_inl]
              exact ⟨hfb, fun j _ => rfl⟩
            · rintro ⟨u, hu⟩
              by_cases huk : u i = k
              · rw [ite_eq_left_iff.mpr (fun hn => absurd huk hn), hpre_inl] at hu
                exact ⟨hu.1, by have := hu.2 i (Set.mem_univ i); simpa [huk] using this⟩
              · rw [ite_eq_right_iff.mpr (fun hy => absurd hy huk)] at hu
                cases hu
          have hdisj_ik : Pairwise (Function.onFun Disjoint fun u : Fin n → ℕ =>
              if u i = k then encW ⁻¹' {Sum.inl u} else ∅) := by
            intro u₁ u₂ hne
            refine Set.disjoint_left.mpr fun s h1s h2s => ?_
            by_cases h1 : u₁ i = k
            · by_cases h2 : u₂ i = k
              · simp only [h1, ↓reduceIte] at h1s
                simp only [h2, ↓reduceIte] at h2s
                exact Set.disjoint_left.mp (hdisj_u hne) h1s h2s
              · simp only [h2, ↓reduceIte] at h2s; cases h2s
            · simp only [h1, ↓reduceIte] at h1s; cases h1s
          have hmeas_ik : ∀ u : Fin n → ℕ,
              MeasurableSet (if u i = k then encW ⁻¹' {Sum.inl u} else ∅) := fun u => by
            split_ifs; exact hmeas_u u; exact MeasurableSet.empty
          have htsum_ik : ∑' u : Fin n → ℕ,
              cauchyMeasureN n (if u i = k then encW ⁻¹' {Sum.inl u} else ∅) =
              cauchyMeasureN n (fallbackSet ∩ {s : Fin n → ℝ | scalarQuantEnc Δ (s i) = k}) := by
            conv_rhs => rw [hset]
            rw [measure_iUnion hdisj_ik hmeas_ik]
          have hhs := (hasSum_toReal_of_tsum_eq htsum_ik (measure_ne_top _ _)).div_const γn
          refine hhs.congr_fun fun u => ?_
          by_cases huk : u i = k <;> simp [huk, P]
        -- Each coordinate marginal satisfies `γn * ∑' k, hNat (marg i k) ≤ ε_fb`.
        have hcoord_ent : ∀ i : Fin n,
            Summable (fun k => hNat (marg i k)) ∧ γn * ∑' k : ℕ, hNat (marg i k) ≤ ε_fb := by
          intro i
          have hqi_nn : ∀ k, 0 ≤ q_marg i k := fun _ => ENNReal.toReal_nonneg
          have hqi_le : ∀ k, q_marg i k ≤ (cauchyMeasure (scalarQuantEnc Δ ⁻¹' {k})).toReal := by
            intro k
            have hsub : fallbackSet ∩ {s : Fin n → ℝ | scalarQuantEnc Δ (s i) = k} ⊆
                Set.univ.pi (fun j : Fin n => if j = i then scalarQuantEnc Δ ⁻¹' {k} else Set.univ) := by
              intro s ⟨_, hik⟩ j _
              by_cases hji : j = i
              · subst hji; simpa using hik
              · simp [hji]
            have hpi : cauchyMeasureN n
                (Set.univ.pi (fun j : Fin n => if j = i then scalarQuantEnc Δ ⁻¹' {k} else Set.univ)) =
                cauchyMeasure (scalarQuantEnc Δ ⁻¹' {k}) := by
              unfold cauchyMeasureN
              rw [Measure.pi_pi]
              have hterm : ∀ j : Fin n,
                  cauchyMeasure (if j = i then scalarQuantEnc Δ ⁻¹' {k} else Set.univ) =
                  if j = i then cauchyMeasure (scalarQuantEnc Δ ⁻¹' {k}) else 1 := by
                intro j; split_ifs <;> simp
              simp only [hterm, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
            calc q_marg i k
                ≤ (cauchyMeasureN n
                    (Set.univ.pi (fun j : Fin n =>
                      if j = i then scalarQuantEnc Δ ⁻¹' {k} else Set.univ))).toReal :=
                  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
              _ = (cauchyMeasure (scalarQuantEnc Δ ⁻¹' {k})).toReal := by rw [hpi]
          have hqi_tsum : ∑' k : ℕ, q_marg i k ≤ γ₀ := by
            have hunion_i : fallbackSet =
                ⋃ k : ℕ, (fallbackSet ∩ {s : Fin n → ℝ | scalarQuantEnc Δ (s i) = k}) := by
              ext s; simp
            have hdisj_i : Pairwise (Function.onFun Disjoint fun k : ℕ =>
                fallbackSet ∩ {s : Fin n → ℝ | scalarQuantEnc Δ (s i) = k}) := by
              intro k₁ k₂ hne
              refine Set.disjoint_left.mpr fun s h1 h2 => hne ?_
              exact h1.2.symm.trans h2.2
            have hmeas_i : ∀ k : ℕ,
                MeasurableSet (fallbackSet ∩ {s : Fin n → ℝ | scalarQuantEnc Δ (s i) = k}) := fun k =>
              hfallback_meas.inter ((measurable_scalarQuantEnc hΔ).comp (measurable_pi_apply i)
                (measurableSet_singleton k))
            have htsum_i : ∑' k : ℕ,
                cauchyMeasureN n (fallbackSet ∩ {s : Fin n → ℝ | scalarQuantEnc Δ (s i) = k}) =
                cauchyMeasureN n fallbackSet := by
              conv_rhs => rw [hunion_i]
              rw [measure_iUnion hdisj_i hmeas_i]
            have hhs := hasSum_toReal_of_tsum_eq htsum_i (measure_ne_top _ _)
            rw [hhs.tsum_eq]
            exact hγn_le_γ₀
          obtain ⟨hqi_sum, hqi_bd⟩ := hfb_tail (q_marg i) hqi_nn hqi_le hqi_tsum
          have hmarg_le1 : ∀ k, marg i k ≤ 1 := by
            intro k
            dsimp only [marg]
            rw [div_le_one hγ_pos]
            exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
          have hle_dom : ∀ k, γn * hNat (marg i k) ≤ hNat (q_marg i k) := by
            intro k
            have hq_eq : q_marg i k = γn * marg i k := by
              dsimp only [marg]; rw [mul_div_cancel₀ _ hγ_pos.ne']
            rw [hq_eq, hNat_mul hγ_pos.le (div_nonneg (hqi_nn k) hγ_pos.le)]
            have h1 : 0 ≤ marg i k * hNat γn :=
              mul_nonneg (div_nonneg (hqi_nn k) hγ_pos.le) (hNat_nonneg (hγn_le_γ₀.trans hγ₀_le1))
            linarith
          have hmul_sum : Summable (fun k => γn * hNat (marg i k)) :=
            Summable.of_nonneg_of_le (fun k => mul_nonneg hγ_pos.le (hNat_nonneg (hmarg_le1 k)))
              hle_dom hqi_sum
          have hmarg_sum : Summable (fun k => hNat (marg i k)) := by
            have := hmul_sum.mul_left γn⁻¹
            simpa [inv_mul_cancel_left₀ hγ_pos.ne'] using this
          refine ⟨hmarg_sum, ?_⟩
          rw [← tsum_mul_left]
          exact le_trans (hmul_sum.tsum_le_tsum hle_dom hqi_sum) hqi_bd
        -- Apply countable subadditivity `tsum_hNat_pi_le_sum` to `P`.
        obtain ⟨hP_ent_sum, hP_subadd⟩ := tsum_hNat_pi_le_sum hP0 hP_hasSum hmarg_hasSum
          (fun i => (hcoord_ent i).1)
        -- Expand `hNat (γn * P u) = P u * hNat γn + γn * hNat (P u)`.
        have hfb_term : ∀ u : Fin n → ℕ,
            hNat ((cauchyMeasureN n (encW ⁻¹' {Sum.inl u})).toReal) =
            P u * hNat γn + γn * hNat (P u) := by
          intro u
          have hu_eq : (cauchyMeasureN n (encW ⁻¹' {Sum.inl u})).toReal = γn * P u := by
            dsimp only [P]; rw [mul_div_cancel₀ _ hγ_pos.ne']
          rw [hu_eq, hNat_mul hγ_pos.le (hP0 u)]
        have hfb_sum : Summable (fun u : Fin n → ℕ =>
            hNat ((cauchyMeasureN n (encW ⁻¹' {Sum.inl u})).toReal)) := by
          simp_rw [hfb_term]
          exact (hP_hasSum.summable.mul_right (hNat γn)).add (hP_ent_sum.mul_left γn)
        have hfb_nn : ∀ u : Fin n → ℕ,
            0 ≤ hNat ((cauchyMeasureN n (encW ⁻¹' {Sum.inl u})).toReal) := fun u =>
          hNat_nonneg (by
            calc (cauchyMeasureN n (encW ⁻¹' {Sum.inl u})).toReal
                ≤ (cauchyMeasureN n Set.univ).toReal :=
                  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
              _ = 1 := by simp)
        rw [← ENNReal.ofReal_tsum_of_nonneg hfb_nn hfb_sum]
        refine ENNReal.ofReal_le_ofReal ?_
        have htsum_eq : ∑' u : Fin n → ℕ,
            hNat ((cauchyMeasureN n (encW ⁻¹' {Sum.inl u})).toReal) =
            hNat γn + γn * ∑' u : Fin n → ℕ, hNat (P u) := by
          simp_rw [hfb_term]
          rw [(hP_hasSum.summable.mul_right (hNat γn)).tsum_add (hP_ent_sum.mul_left γn),
            tsum_mul_right, hP_hasSum.tsum_eq, one_mul, tsum_mul_left]
        rw [htsum_eq]
        have h1 : hNat γn ≤ ε_fb := hγ_hNat_all γn hγn_nn hγn_le_γ₀
        have h2 : γn * ∑' u : Fin n → ℕ, hNat (P u) ≤ (n : ℝ) * ε_fb := by
          calc γn * ∑' u : Fin n → ℕ, hNat (P u)
              ≤ γn * ∑ i : Fin n, ∑' k : ℕ, hNat (marg i k) :=
                mul_le_mul_of_nonneg_left hP_subadd hγ_pos.le
            _ = ∑ i : Fin n, γn * ∑' k : ℕ, hNat (marg i k) := Finset.mul_sum _ _ _
            _ ≤ ∑ _i : Fin n, ε_fb := Finset.sum_le_sum fun i _ => (hcoord_ent i).2
            _ = (n : ℝ) * ε_fb := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
    -- Part C: Bound the normal entropy sum `T_norm`.
    have hT_norm :
        (∑' z : (Σ b : Fin n → Bool, (Fin (outCount b) → ℕ) × Fin (M (bodyCount b))),
          ENNReal.ofReal (hNat ((cauchyMeasureN n (encW ⁻¹' {Sum.inr z})).toReal))) ≤
        ENNReal.ofReal
          ((n : ℝ) * (hNat pA + hNat (1 - pA)) + 1 +
            (n : ℝ) * (1 - pA) * (Real.log 2 * R_bits) + (n : ℝ) * pA * H_out) := by
      rw [ennreal_tsum_sigma_fintype]
      -- Bound each mask `b : Fin n → Bool` individually.
      have hmask_bd : ∀ b : Fin n → Bool,
          (∑' qw : (Fin (outCount b) → ℕ) × Fin (M (bodyCount b)),
            ENNReal.ofReal (hNat ((cauchyMeasureN n (encW ⁻¹' {Sum.inr ⟨b, qw⟩})).toReal))) ≤
          ENNReal.ofReal
            (hNat (maskWeight n pA b) + maskWeight n pA b +
              maskWeight n pA b * ((bodyCount b : ℝ) * (Real.log 2 * R_bits)) +
              maskWeight n pA b * ((outCount b : ℝ) * H_out)) := by
        intro b
        have hrhs_nn : 0 ≤ hNat (maskWeight n pA b) + maskWeight n pA b +
            maskWeight n pA b * ((bodyCount b : ℝ) * (Real.log 2 * R_bits)) +
            maskWeight n pA b * ((outCount b : ℝ) * H_out) := by
          have h1 : 0 ≤ hNat (maskWeight n pA b) := hNat_nonneg (maskWeight_le_one hpA_pos.le hpA1 b)
          have h2 : 0 ≤ maskWeight n pA b := maskWeight_nonneg hpA_pos.le hpA1 b
          have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          positivity
        by_cases htyp : n / 4 ≤ bodyCount b
        · rw [ennreal_tsum_prod_fintype_right]
          let m := bodyCount b
          have hm_ge1 : 1 ≤ m := le_trans hm₀_pos (le_trans hm₀_le htyp)
          -- Define `a w = π_b * P(bodyEnc(X_body) = some w)` and `u q = ∏ j, ρ (q j)`.
          let a : Fin (M m) → ℝ := fun w =>
            maskWeight n pA b *
              ∑ x ∈ Finset.univ.filter (fun x : Fin m → Fin K => bodyEnc m x = some w),
                (iidDist P_body m).pmf x
          let u : (Fin (outCount b) → ℕ) → ℝ := fun q => ∏ j : Fin (outCount b), ρ (q j)
          have ha0 : ∀ w, 0 ≤ a w := fun w =>
            mul_nonneg (maskWeight_nonneg hpA_pos.le hpA1 b)
              (Finset.sum_nonneg fun x _ => (iidDist P_body m).nonneg x)
          have hu0 : ∀ q, 0 ≤ u q := fun q => Finset.prod_nonneg fun j _ => hρ0 (q j)
          have hu_hasSum : HasSum u 1 := hasSum_prod_pi hρ0 hρ_hasSum
          obtain ⟨hu_ent_sum, hu_ent_le⟩ := tsum_hNat_pi_prod_le (m := outCount b) hρ0 hρ_hasSum hρ_ent
          rw [← hH_out_eq] at hu_ent_le
          -- Exact probability factorization `P(encW = inr ⟨b, (q, w)⟩) = u q * a w`.
          have hprob_eq : ∀ (q : Fin (outCount b) → ℕ) (w : Fin (M m)),
              (cauchyMeasureN n (encW ⁻¹' {Sum.inr ⟨b, (q, w)⟩})).toReal = u q * a w := by
            intro q w
            rw [hpre_inr b q w]
            dsimp only [normalFiberSet]
            rw [ite_eq_left_iff.mpr (fun hn => absurd htyp hn)]
            have hdisj_x : Set.PairwiseDisjoint
                (↑(Finset.univ.filter (fun x : Fin m → Fin K => bodyEnc m x = some w)))
                (fun x => fullBox b x q) := by
              intro x₁ _ x₂ _ hne
              refine Set.disjoint_left.mpr fun s h1 h2 => hne ?_
              have hx1 := ((hmem_fullBox b x₁ q s).mp h1).2.1
              have hx2 := ((hmem_fullBox b x₂ q s).mp h2).2.1
              exact hx1.symm.trans hx2
            rw [measure_biUnion_finset hdisj_x (fun x _ => hfullBox_meas b x q),
              ENNReal.toReal_sum (fun x _ => measure_ne_top _ _)]
            simp_rw [hmeas_fullBox]
            dsimp only [a, u]
            rw [Finset.mul_sum, Finset.mul_sum]
          -- Sum `a w` over `w : Fin (M m)` equals `π_b * r` with `0 ≤ r ≤ 1`.
          let r : ℝ := ∑ w : Fin (M m),
            ∑ x ∈ Finset.univ.filter (fun x : Fin m → Fin K => bodyEnc m x = some w),
              (iidDist P_body m).pmf x
          have hr0 : 0 ≤ r := Finset.sum_nonneg fun w _ =>
            Finset.sum_nonneg fun x _ => (iidDist P_body m).nonneg x
          have hr1 : r ≤ 1 := by
            dsimp only [r]
            have hfib : (∑ w : Fin (M m),
                ∑ x ∈ Finset.univ.filter (fun x : Fin m → Fin K => bodyEnc m x = some w),
                  (iidDist P_body m).pmf x) ≤
                ∑ x : Fin m → Fin K, (iidDist P_body m).pmf x := by
              have hdisj_w : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (M m))))
                  (fun w => Finset.univ.filter (fun x : Fin m → Fin K => bodyEnc m x = some w)) := by
                intro w₁ _ w₂ _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro x hx1 hx2
                have e1 : bodyEnc m x = some w₁ := (Finset.mem_filter.mp hx1).2
                have e2 : bodyEnc m x = some w₂ := (Finset.mem_filter.mp hx2).2
                exact hne (Option.some.inj (e1.symm.trans e2))
              rw [← Finset.sum_biUnion hdisj_w]
              exact Finset.sum_le_univ_sum_of_nonneg fun x => (iidDist P_body m).nonneg x
            rwa [(iidDist P_body m).sum_one] at hfib
          have hs_eq : ∑ w : Fin (M m), a w = maskWeight n pA b * r := by
            dsimp only [a, r]; rw [Finset.mul_sum]
          set s_b : ℝ := ∑ w : Fin (M m), a w with hsbdef
          have hsb_nn : 0 ≤ s_b := Finset.sum_nonneg fun w _ => ha0 w
          have hsb_le : s_b ≤ maskWeight n pA b := by
            rw [hs_eq]
            have := mul_le_mul_of_nonneg_left hr1 (maskWeight_nonneg hpA_pos.le hpA1 b)
            linarith
          -- Expand `∑ w, hNat (u q * a w) = s_b * hNat (u q) + u q * ∑ w, hNat (a w)`.
          have hinner : ∀ q : Fin (outCount b) → ℕ,
              (∑ w : Fin (M m),
                ENNReal.ofReal (hNat ((cauchyMeasureN n (encW ⁻¹' {Sum.inr ⟨b, (q, w)⟩})).toReal))) =
              ENNReal.ofReal (s_b * hNat (u q) + u q * ∑ w : Fin (M m), hNat (a w)) := by
            intro q
            simp_rw [hprob_eq]
            rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => hNat_nonneg (by
              have hu1 : u q ≤ 1 := by
                rw [← hu_hasSum.tsum_eq]
                exact Summable.le_tsum hu_hasSum.summable q (fun q' _ => hu0 q')
              have ha1 : a w ≤ 1 :=
                (Finset.single_le_sum (fun w' _ => ha0 w') (Finset.mem_univ w)).trans
                  (hsb_le.trans (maskWeight_le_one hpA_pos.le hpA1 b))
              nlinarith [hu0 q, ha0 w]))]
            congr 1
            have hterm : ∀ w : Fin (M m), hNat (u q * a w) = a w * hNat (u q) + u q * hNat (a w) :=
              fun w => hNat_mul (hu0 q) (ha0 w)
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← hsbdef]
          rw [tsum_congr hinner]
          have houter_sum : Summable (fun q : Fin (outCount b) → ℕ =>
              s_b * hNat (u q) + u q * ∑ w : Fin (M m), hNat (a w)) :=
            (hu_ent_sum.mul_left s_b).add (hu_hasSum.summable.mul_right _)
          have houter_nn : ∀ q : Fin (outCount b) → ℕ,
              0 ≤ s_b * hNat (u q) + u q * ∑ w : Fin (M m), hNat (a w) := by
            intro q
            have hu1 : u q ≤ 1 := by
              rw [← hu_hasSum.tsum_eq]
              exact Summable.le_tsum hu_hasSum.summable q (fun q' _ => hu0 q')
            have ha1 : ∀ w, a w ≤ 1 := fun w =>
              (Finset.single_le_sum (fun w' _ => ha0 w') (Finset.mem_univ w)).trans
                (hsb_le.trans (maskWeight_le_one hpA_pos.le hpA1 b))
            exact add_nonneg (mul_nonneg hsb_nn (hNat_nonneg hu1))
              (mul_nonneg (hu0 q) (Finset.sum_nonneg fun w _ => hNat_nonneg (ha1 w)))
          rw [← ENNReal.ofReal_tsum_of_nonneg houter_nn houter_sum]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [(hu_ent_sum.mul_left s_b).tsum_add (hu_hasSum.summable.mul_right _),
            tsum_mul_left, tsum_mul_right, hu_hasSum.tsum_eq, one_mul]
          -- Bound `∑ w, hNat (a w) ≤ hNat s_b + s_b * log (M m)`.
          haveI : Nonempty (Fin (M m)) := ⟨⟨0, hM_pos m⟩⟩
          have hsum_aw : ∑ w : Fin (M m), hNat (a w) ≤
              hNat s_b + s_b * Real.log (M m : ℝ) := by
            have := sum_hNat_le_add_log_card ha0
            simpa only [Fintype.card_fin] using this
          have hhsb : hNat s_b ≤ hNat (maskWeight n pA b) + maskWeight n pA b := by
            rw [hs_eq, hNat_mul (maskWeight_nonneg hpA_pos.le hpA1 b) hr0]
            have h1 : r * hNat (maskWeight n pA b) ≤ hNat (maskWeight n pA b) := by
              have := mul_le_mul_of_nonneg_right hr1 (hNat_nonneg (maskWeight_le_one hpA_pos.le hpA1 b))
              linarith
            have h2 : maskWeight n pA b * hNat r ≤ maskWeight n pA b := by
              have := mul_le_mul_of_nonneg_left (hNat_le_one hr1) (maskWeight_nonneg hpA_pos.le hpA1 b)
              linarith
            linarith
          have hlog_bd : s_b * Real.log (M m : ℝ) ≤
              maskWeight n pA b * ((m : ℝ) * (Real.log 2 * R_bits)) := by
            have hlog_nn : 0 ≤ Real.log (M m : ℝ) :=
              Real.log_nonneg (by exact_mod_cast hM_pos m)
            calc s_b * Real.log (M m : ℝ)
                ≤ maskWeight n pA b * Real.log (M m : ℝ) :=
                  mul_le_mul_of_nonneg_right hsb_le hlog_nn
              _ ≤ maskWeight n pA b * ((m : ℝ) * (Real.log 2 * R_bits)) :=
                  mul_le_mul_of_nonneg_left (hlogM_le m hm_ge1) (maskWeight_nonneg hpA_pos.le hpA1 b)
          have hout_bd : s_b * ∑' q : Fin (outCount b) → ℕ, hNat (u q) ≤
              maskWeight n pA b * ((outCount b : ℝ) * H_out) := by
            calc s_b * ∑' q : Fin (outCount b) → ℕ, hNat (u q)
                ≤ s_b * ((outCount b : ℝ) * H_out) := mul_le_mul_of_nonneg_left hu_ent_le hsb_nn
              _ ≤ maskWeight n pA b * ((outCount b : ℝ) * H_out) :=
                  mul_le_mul_of_nonneg_right hsb_le (by positivity)
          linarith
        · -- Non-typical mask: all normal fibers are empty, sum is 0.
          have hzero : ∀ qw : (Fin (outCount b) → ℕ) × Fin (M (bodyCount b)),
              ENNReal.ofReal (hNat ((cauchyMeasureN n (encW ⁻¹' {Sum.inr ⟨b, qw⟩})).toReal)) = 0 := by
            rintro ⟨q, w⟩
            rw [hpre_inr b q w]
            dsimp only [normalFiberSet]
            rw [ite_eq_right_iff.mpr (fun hy => absurd hy htyp)]
            simp [hNat_zero]
          simp_rw [hzero, tsum_zero]
          exact bot_le
      calc ∑ b : Fin n → Bool,
            ∑' qw : (Fin (outCount b) → ℕ) × Fin (M (bodyCount b)),
              ENNReal.ofReal (hNat ((cauchyMeasureN n (encW ⁻¹' {Sum.inr ⟨b, qw⟩})).toReal))
          ≤ ∑ b : Fin n → Bool, ENNReal.ofReal
              (hNat (maskWeight n pA b) + maskWeight n pA b +
                maskWeight n pA b * ((bodyCount b : ℝ) * (Real.log 2 * R_bits)) +
                maskWeight n pA b * ((outCount b : ℝ) * H_out)) :=
            Finset.sum_le_sum fun b _ => hmask_bd b
        _ = ENNReal.ofReal (∑ b : Fin n → Bool,
              (hNat (maskWeight n pA b) + maskWeight n pA b +
                maskWeight n pA b * ((bodyCount b : ℝ) * (Real.log 2 * R_bits)) +
                maskWeight n pA b * ((outCount b : ℝ) * H_out))) := by
            rw [← ENNReal.ofReal_sum_of_nonneg]
            intro b _
            have h1 : 0 ≤ hNat (maskWeight n pA b) := hNat_nonneg (maskWeight_le_one hpA_pos.le hpA1 b)
            have h2 : 0 ≤ maskWeight n pA b := maskWeight_nonneg hpA_pos.le hpA1 b
            have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
            positivity
        _ = ENNReal.ofReal
              ((n : ℝ) * (hNat pA + hNat (1 - pA)) + 1 +
                (n : ℝ) * (1 - pA) * (Real.log 2 * R_bits) + (n : ℝ) * pA * H_out) := by
            congr 1
            simp_rw [Finset.sum_add_distrib]
            have h1 := sum_hNat_maskWeight (n := n) hpA_pos.le hpA1
            have h2 := sum_maskWeight n pA
            have h3 : ∑ b : Fin n → Bool,
                maskWeight n pA b * ((bodyCount b : ℝ) * (Real.log 2 * R_bits)) =
                (n : ℝ) * (1 - pA) * (Real.log 2 * R_bits) := by
              have heq : ∀ b : Fin n → Bool,
                  maskWeight n pA b * ((bodyCount b : ℝ) * (Real.log 2 * R_bits)) =
                  (maskWeight n pA b * (bodyCount b : ℝ)) * (Real.log 2 * R_bits) := fun _ => by ring
              simp_rw [heq, ← Finset.sum_mul, sum_maskWeight_mul_bodyCount]
            have h4 : ∑ b : Fin n → Bool,
                maskWeight n pA b * ((outCount b : ℝ) * H_out) =
                (n : ℝ) * pA * H_out := by
              have heq : ∀ b : Fin n → Bool,
                  maskWeight n pA b * ((outCount b : ℝ) * H_out) =
                  (maskWeight n pA b * (outCount b : ℝ)) * H_out := fun _ => by ring
              simp_rw [heq, ← Finset.sum_mul, sum_maskWeight_mul_outCount]
            rw [h1, h2, h3, h4]
    -- Combine `hT_fb` and `hT_norm`.
    have h1_nn : 0 ≤ ε_fb + (n : ℝ) * ε_fb := by positivity
    have h2_nn : 0 ≤ (n : ℝ) * (hNat pA + hNat (1 - pA)) + 1 +
        (n : ℝ) * (1 - pA) * (Real.log 2 * R_bits) + (n : ℝ) * pA * H_out := by
      have ha : 0 ≤ hNat pA := hNat_nonneg hpA1
      have hb : 0 ≤ hNat (1 - pA) := hNat_nonneg (by linarith)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1mp : 0 ≤ 1 - pA := by linarith
      positivity
    calc (∑' u : Fin n → ℕ, ENNReal.ofReal (hNat ((cauchyMeasureN n (encW ⁻¹' {Sum.inl u})).toReal))) +
          (∑' z : (Σ b : Fin n → Bool, (Fin (outCount b) → ℕ) × Fin (M (bodyCount b))),
            ENNReal.ofReal (hNat ((cauchyMeasureN n (encW ⁻¹' {Sum.inr z})).toReal)))
        ≤ ENNReal.ofReal (ε_fb + (n : ℝ) * ε_fb) +
          ENNReal.ofReal ((n : ℝ) * (hNat pA + hNat (1 - pA)) + 1 +
            (n : ℝ) * (1 - pA) * (Real.log 2 * R_bits) + (n : ℝ) * pA * H_out) :=
          add_le_add hT_fb hT_norm
      _ = ENNReal.ofReal ((ε_fb + (n : ℝ) * ε_fb) +
            ((n : ℝ) * (hNat pA + hNat (1 - pA)) + 1 +
              (n : ℝ) * (1 - pA) * (Real.log 2 * R_bits) + (n : ℝ) * pA * H_out)) :=
          (ENNReal.ofReal_add h1_nn h2_nn).symm

/-! ### Section 7: Resolution of `InfoTheory.Problems.VariableLengthRdInfiniteDmax.Statement` -/

/-- Helper mixing two finite body couplings `Q₁, Q₂` with weight `lam ∈ [0, 1]` into an opaque
    joint distribution `Q_mix : ProbDist (Fin K × Fin K)`. -/
private lemma exists_mixed_body_dist {A D δ₀ R ε H₁ lam : ℝ} {K : ℕ} (hK : 0 < K)
    (hqA_pos : 0 < (cauchyMeasure {s : ℝ | |s| ≤ A}).toReal)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hδ₀ : 0 < δ₀) (hR : 0 ≤ R) (hε : 0 < ε)
    (hlam_H₁ : lam * H₁ ≤ ε / 16) (hδ₀_eq : δ₀ = lam * D / 2)
    (Q₁ Q₂ : ProbDist (Fin K × Fin K))
    (hQ₁_fst : Q₁.fst = bodySourceDist A K hK hqA_pos)
    (hQ₂_fst : Q₂.fst = bodySourceDist A K hK hqA_pos)
    (hQ₁_dist : expectedDist Q₁ (sqDistK A K) ≤ D / 2 + δ₀ / 4)
    (hQ₂_dist : expectedDist Q₂ (sqDistK A K) ≤ D + δ₀ / 2)
    (hQ₁_mi : (cauchyMeasure {s : ℝ | |s| ≤ A}).toReal * (Real.log 2 * mutualInfo Q₁) ≤ H₁)
    (hQ₂_mi : (cauchyMeasure {s : ℝ | |s| ≤ A}).toReal * (Real.log 2 * mutualInfo Q₂) ≤ R + ε / 16) :
    ∃ Q_mix : ProbDist (Fin K × Fin K),
      Q_mix.fst = bodySourceDist A K hK hqA_pos ∧
      expectedDist Q_mix (sqDistK A K) ≤ D - δ₀ / 2 ∧
      (cauchyMeasure {s : ℝ | |s| ≤ A}).toReal * (Real.log 2 * mutualInfo Q_mix) ≤ R + ε / 8 := by
  let w_mix : ProbDist Bool := ProbDist.bernoulli lam hlam0 hlam1
  let Q_mix : ProbDist (Fin K × Fin K) := mixtureDist w_mix (fun b => if b then Q₁ else Q₂)
  refine ⟨Q_mix, ?_, ?_, ?_⟩
  · refine probDist_ext ?_
    funext j
    change ∑ y : Fin K, ∑ b : Bool, w_mix.pmf b * (if b then Q₁ else Q₂).pmf (j, y) = _
    rw [Finset.sum_comm]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    simp_rw [← Finset.mul_sum]
    change lam * Q₁.fst.pmf j + (1 - lam) * Q₂.fst.pmf j = _
    rw [hQ₁_fst, hQ₂_fst]; ring
  · have hexp : expectedDist Q_mix (sqDistK A K) =
        lam * expectedDist Q₁ (sqDistK A K) + (1 - lam) * expectedDist Q₂ (sqDistK A K) := by
      unfold expectedDist Q_mix mixtureDist
      dsimp only
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rfl
    rw [hexp]
    have hcomb : lam * expectedDist Q₁ (sqDistK A K) + (1 - lam) * expectedDist Q₂ (sqDistK A K) ≤
        lam * (D / 2 + δ₀ / 4) + (1 - lam) * (D + δ₀ / 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hQ₁_dist hlam0)
        (mul_le_mul_of_nonneg_left hQ₂_dist (by linarith))
    have hδ_eq : lam * (D / 2 + δ₀ / 4) + (1 - lam) * (D + δ₀ / 2) =
        D - δ₀ / 2 - lam * δ₀ / 4 := by
      rw [hδ₀_eq]; ring
    have hpos : 0 ≤ lam * δ₀ / 4 := by positivity
    linarith
  · have hconv : mutualInfo Q_mix ≤ lam * mutualInfo Q₁ + (1 - lam) * mutualInfo Q₂ :=
      mutualInfo_convex_channel hQ₁_fst hQ₂_fst hlam0 hlam1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc (cauchyMeasure {s : ℝ | |s| ≤ A}).toReal * (Real.log 2 * mutualInfo Q_mix)
        ≤ (cauchyMeasure {s : ℝ | |s| ≤ A}).toReal *
            (Real.log 2 * (lam * mutualInfo Q₁ + (1 - lam) * mutualInfo Q₂)) := by gcongr
      _ = lam * ((cauchyMeasure {s : ℝ | |s| ≤ A}).toReal * (Real.log 2 * mutualInfo Q₁)) +
          (1 - lam) * ((cauchyMeasure {s : ℝ | |s| ≤ A}).toReal * (Real.log 2 * mutualInfo Q₂)) := by ring
      _ ≤ lam * H₁ + (1 - lam) * (R + ε / 16) :=
          add_le_add (mul_le_mul_of_nonneg_left hQ₁_mi hlam0)
            (mul_le_mul_of_nonneg_left hQ₂_mi (by linarith))
      _ ≤ ε / 16 + (R + ε / 16) := by
          have h1 : (1 - lam) * (R + ε / 16) ≤ R + ε / 16 := by
            have := mul_le_mul_of_nonneg_right (by linarith : 1 - lam ≤ 1) (by positivity : 0 ≤ R + ε / 16)
            linarith
          linarith
      _ = R + ε / 8 := by ring

/-- Uniform scalar quantizer coupling at distortion `D' > 0` with finite mutual information `H'`. -/
private lemma exists_scalar_quant_coupling {D' : ℝ} (hD' : 0 < D') :
    ∃ (μ : Measure (ℝ × ℝ)) (H' : ℝ),
      IsProbabilityMeasure μ ∧
      0 ≤ H' ∧
      μ.map Prod.fst = cauchyMeasure ∧
      (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂μ) ≤ ENNReal.ofReal D' ∧
      InformationTheory.klDiv μ (cauchyMeasure.prod (μ.map Prod.snd)) ≤ ENNReal.ofReal H' := by
  set Δ₁ : ℝ := 2 * Real.sqrt D' with hΔ₁def
  have hΔ₁ : 0 < Δ₁ := mul_pos two_pos (Real.sqrt_pos.mpr hD')
  have hΔ₁sq : Δ₁ ^ 2 / 4 = D' := by
    rw [hΔ₁def]; have hsq := Real.sq_sqrt hD'.le; nlinarith
  have henc₁_m : Measurable (scalarQuantEnc Δ₁) := measurable_scalarQuantEnc hΔ₁
  have hdec₁_m : Measurable (scalarQuantDec Δ₁) := measurable_of_countable _
  have hpair₁_m : Measurable (fun s : ℝ => (s, scalarQuantDec Δ₁ (scalarQuantEnc Δ₁ s))) :=
    measurable_id.prodMk (hdec₁_m.comp henc₁_m)
  set μ₁ : Measure (ℝ × ℝ) :=
    cauchyMeasure.map (fun s => (s, scalarQuantDec Δ₁ (scalarQuantEnc Δ₁ s))) with hμ₁def
  have hprob : IsProbabilityMeasure μ₁ := isProb_map cauchyMeasure hpair₁_m
  have hμ₁_fst : μ₁.map Prod.fst = cauchyMeasure := by
    rw [hμ₁def, Measure.map_map measurable_fst hpair₁_m]; exact Measure.map_id
  have hμ₁_dist : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂μ₁ ≤ ENNReal.ofReal D' := by
    have hdm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 - p.2) ^ 2)) :=
      ((measurable_fst.sub measurable_snd).pow_const 2).ennreal_ofReal
    rw [hμ₁def, lintegral_map hdm hpair₁_m]
    calc ∫⁻ s : ℝ, ENNReal.ofReal ((s - scalarQuantDec Δ₁ (scalarQuantEnc Δ₁ s)) ^ 2) ∂cauchyMeasure
        ≤ ∫⁻ _ : ℝ, ENNReal.ofReal D' ∂cauchyMeasure :=
          lintegral_mono fun s => ENNReal.ofReal_le_ofReal (by
            rw [← hΔ₁sq]; exact scalarQuant_sq_error_le hΔ₁ s)
      _ = ENNReal.ofReal D' := by rw [lintegral_const, measure_univ, mul_one]
  set H₁ : ℝ := ∑' k : ℕ, hNat ((cauchyMeasure (scalarQuantEnc Δ₁ ⁻¹' {k})).toReal) with hH₁def
  have hH₁_sum : Summable (fun k : ℕ => hNat ((cauchyMeasure (scalarQuantEnc Δ₁ ⁻¹' {k})).toReal)) :=
    summable_scalarQuant_entropy hΔ₁
  have hH₁_nn : 0 ≤ H₁ := tsum_nonneg fun k => hNat_nonneg (by
    calc (cauchyMeasure (scalarQuantEnc Δ₁ ⁻¹' {k})).toReal
        ≤ (cauchyMeasure Set.univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
      _ = 1 := by simp)
  have hμ₁_kl : InformationTheory.klDiv μ₁ (cauchyMeasure.prod (μ₁.map Prod.snd)) ≤
      ENNReal.ofReal H₁ := by
    set μW : Measure (ℝ × ℕ) := cauchyMeasure.map (fun s => (s, scalarQuantEnc Δ₁ s))
    set νW : Measure (ℝ × ℕ) := cauchyMeasure.prod (cauchyMeasure.map (scalarQuantEnc Δ₁))
    have hmap_m : Measurable (Prod.map (id : ℝ → ℝ) (scalarQuantDec Δ₁)) :=
      measurable_id.prodMap hdec₁_m
    have hpairW_m : Measurable (fun s : ℝ => (s, scalarQuantEnc Δ₁ s)) :=
      measurable_id.prodMk henc₁_m
    have hμ_eq : μ₁ = μW.map (Prod.map id (scalarQuantDec Δ₁)) := by
      rw [hμ₁def, Measure.map_map hmap_m hpairW_m]; rfl
    have hν_eq : cauchyMeasure.prod (μ₁.map Prod.snd) = νW.map (Prod.map id (scalarQuantDec Δ₁)) := by
      have : IsProbabilityMeasure (cauchyMeasure.map (scalarQuantEnc Δ₁)) :=
        isProb_map cauchyMeasure henc₁_m
      have hsnd : μ₁.map Prod.snd = (cauchyMeasure.map (scalarQuantEnc Δ₁)).map (scalarQuantDec Δ₁) := by
        rw [hμ₁def, Measure.map_map measurable_snd hpair₁_m, Measure.map_map hdec₁_m henc₁_m]; rfl
      rw [hsnd, ← Measure.map_prod_map cauchyMeasure (cauchyMeasure.map (scalarQuantEnc Δ₁))
        measurable_id hdec₁_m, Measure.map_id]
    have hdp : InformationTheory.klDiv μ₁ (cauchyMeasure.prod (μ₁.map Prod.snd)) ≤
        InformationTheory.klDiv μW νW := by
      rw [hν_eq, hμ_eq]; exact InformationTheory.klDiv_map_le μW νW hmap_m
    have hle := klDiv_discrete_encoder_le henc₁_m hH₁_sum
    have htsum : (∑' k : ℕ,
        let p := (cauchyMeasure (scalarQuantEnc Δ₁ ⁻¹' {k})).toReal
        ENNReal.ofReal (if p ≤ 0 then 0 else -p * Real.log p)) = ENNReal.ofReal H₁ := by
      rw [hH₁def, ENNReal.ofReal_tsum_of_nonneg (fun k => hNat_nonneg (by
        calc (cauchyMeasure (scalarQuantEnc Δ₁ ⁻¹' {k})).toReal
            ≤ (cauchyMeasure Set.univ).toReal :=
              ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
          _ = 1 := by simp)) hH₁_sum]
      rfl
    exact hdp.trans (hle.trans (le_of_eq htsum))
  exact ⟨μ₁, H₁, hprob, hH₁_nn, hμ₁_fst, hμ₁_dist, hμ₁_kl⟩

/-- **Main Theorem (Resolution of Polyanskiy & Wu 2024, Remark 25.1):**
    For the i.i.d. standard Cauchy(0, 1) source under quadratic distortion (`D_max = ∞`),
    variable-length lossy codes asymptotically attain the single-letter information
    rate-distortion function `cauchyInfoRD D` (in nats) for every `D > 0`. -/
theorem proof : InfoTheory.Problems.VariableLengthRdInfiniteDmax.Statement := by
  intro D hD ε hε
  -- Step 1: Extract a near-optimal coupling `μ₂` at distortion `D` from `cauchyInfoRD D < ⊤`.
  have hRD_lt_top : cauchyInfoRD D < ⊤ := cauchyInfoRD_lt_top hD
  set R : ℝ := (cauchyInfoRD D).toReal with hRdef
  have hR_nn : 0 ≤ R := ENNReal.toReal_nonneg
  have hRD_eq : cauchyInfoRD D = ENNReal.ofReal R := (ENNReal.ofReal_toReal hRD_lt_top.ne).symm
  have hlt_inf : cauchyInfoRD D < ENNReal.ofReal (R + ε / 16) := by
    rw [hRD_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨r₂, ⟨μ₂, hμ₂_prob, hμ₂_fst, hμ₂_dist, rfl⟩, hr₂_lt⟩ := sInf_lt_iff.mp hlt_inf
  have : IsProbabilityMeasure μ₂ := hμ₂_prob
  -- Step 2: Construct the quarter-distortion uniform scalar quantizer coupling `μ₁` at `D/4`.
  obtain ⟨μ₁, H₁, hμ₁_prob, hH₁_nn, hμ₁_fst, hμ₁_dist, hμ₁_kl⟩ :=
    exists_scalar_quant_coupling (D' := D / 4) (by linarith)
  have : IsProbabilityMeasure μ₁ := hμ₁_prob
  -- Step 3: Choose mixing weight `lam ∈ (0, 1/2]` and distortion gap `δ₀ = lam * D / 2`.
  let lam : ℝ := min (1 / 2) (ε / (16 * (H₁ + 1)))
  have hlam_pos : 0 < lam := lt_min (by norm_num) (by positivity)
  have hlam_le_half : lam ≤ 1 / 2 := min_le_left _ _
  have hlam_le1 : lam ≤ 1 := by linarith
  have hlam_H₁ : lam * H₁ ≤ ε / 16 := by
    have h1 : lam ≤ ε / (16 * (H₁ + 1)) := min_le_right _ _
    have h2 : lam * (H₁ + 1) ≤ ε / 16 := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ H₁ + 1)
      field_simp [show H₁ + 1 ≠ 0 by positivity] at this
      linarith
    nlinarith
  let δ₀ : ℝ := lam * D / 2
  have hδ₀_pos : 0 < δ₀ := by positivity
  -- Step 4: Tail-conditional entropy threshold `γ₀` for full-distortion scalar quantizer `Δ = 2√D`.
  set Δ : ℝ := 2 * Real.sqrt D with hΔdef
  have hΔ : 0 < Δ := mul_pos two_pos (Real.sqrt_pos.mpr hD)
  let p_sq : ℕ → ℝ := fun k => (cauchyMeasure (scalarQuantEnc Δ ⁻¹' {k})).toReal
  have hp_sq0 : ∀ k, 0 ≤ p_sq k := fun _ => ENNReal.toReal_nonneg
  have hp_sq_hasSum : HasSum p_sq 1 := by
    have hunion : (Set.univ : Set ℝ) = ⋃ k : ℕ, scalarQuantEnc Δ ⁻¹' {k} := by ext s; simp
    have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => scalarQuantEnc Δ ⁻¹' {k}) := by
      intro i j hij; refine Set.disjoint_left.mpr fun s hi hj => hij ?_; exact hi.symm.trans hj
    have htsum_enn : ∑' k : ℕ, cauchyMeasure (scalarQuantEnc Δ ⁻¹' {k}) = 1 := by
      rw [← measure_iUnion hdisj (fun k => measurable_scalarQuantEnc hΔ (measurableSet_singleton k)),
        ← hunion, measure_univ]
    simpa [p_sq] using hasSum_toReal_of_tsum_eq htsum_enn ENNReal.one_ne_top
  have hp_sq_ent : Summable (fun k => hNat (p_sq k)) := summable_scalarQuant_entropy hΔ
  obtain ⟨γ_tail, hγ_tail_pos, hγ_tail_bd⟩ := exists_tail_hNat_bound hp_sq0
    hp_sq_hasSum.summable (by rw [hp_sq_hasSum.tsum_eq]) hp_sq_ent (by positivity : 0 < ε / 16)
  -- Also choose `γ₁ ∈ (0, 1]` so that `∀ g ∈ [0, γ₁], hNat g ≤ ε / 32` and `g ≤ ε / 32`.
  let c₁ : ℝ := min 1 (ε / 128)
  have hc₁_pos : 0 < c₁ := lt_min one_pos (by positivity)
  have hc₁_le1 : c₁ ≤ 1 := min_le_left _ _
  have hc₁_le : c₁ ≤ ε / 128 := min_le_right _ _
  let γ₁ : ℝ := c₁ ^ (2 : ℕ)
  have hγ₁_pos : 0 < γ₁ := pow_pos hc₁_pos 2
  have hγ₁_le1 : γ₁ ≤ 1 := by dsimp [γ₁]; nlinarith
  have hγ₁_hNat : ∀ g : ℝ, 0 ≤ g → g ≤ γ₁ → hNat g ≤ ε / 32 := by
    intro g hg0 hg_le
    have hg_rpow : g ^ ((3 : ℝ) / 4) ≤ c₁ := by
      calc g ^ ((3 : ℝ) / 4) ≤ γ₁ ^ ((3 : ℝ) / 4) := by gcongr
        _ = c₁ ^ ((3 : ℝ) / 2) := by
            dsimp [γ₁]
            rw [← Real.rpow_natCast c₁ 2, ← Real.rpow_mul hc₁_pos.le]; norm_num
        _ ≤ c₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hc₁_pos hc₁_le1 (by norm_num)
        _ = c₁ := Real.rpow_one c₁
    calc hNat g ≤ 4 * g ^ ((3 : ℝ) / 4) := hNat_le_four_rpow hg0
      _ ≤ 4 * c₁ := by gcongr
      _ ≤ 4 * (ε / 128) := by gcongr
      _ = ε / 32 := by ring
  let γ₀ : ℝ := min (min γ_tail γ₁) (1 / 2)
  have hγ₀_pos : 0 < γ₀ := lt_min (lt_min hγ_tail_pos hγ₁_pos) (by norm_num)
  have hγ₀_le1 : γ₀ ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have hγ₀_le_tail : γ₀ ≤ γ_tail := le_trans (min_le_left _ _) (min_le_left _ _)
  have hγ₀_le_γ₁ : γ₀ ≤ γ₁ := le_trans (min_le_left _ _) (min_le_right _ _)
  -- Step 5: Choose truncation threshold `A > 0` so `p_A` is small enough for all 4 constraints.
  let p_target : ℝ := min γ₀ (min (ε / 32) ((δ₀ / 4) / (D + δ₀ / 4)))
  have hp_target_pos : 0 < p_target := lt_min hγ₀_pos (lt_min (by positivity) (by positivity))
  let A : ℝ := max 2 (2 / (Real.pi * p_target))
  have hA_ge2 : 2 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith
  set pA : ℝ := (cauchyMeasure {s : ℝ | A < |s|}).toReal with hpAdef
  set qA : ℝ := (cauchyMeasure {s : ℝ | |s| ≤ A}).toReal with hqAdef
  have hpA_pos : 0 < pA := cauchy_tail_pos hA_pos
  have hpA_le_target : pA ≤ p_target := by
    have h1 := cauchy_tail_le hA_pos
    have hA_ge : 2 / (Real.pi * p_target) ≤ A := le_max_right _ _
    have h2 : 2 / (Real.pi * A) ≤ p_target := by
      rw [div_le_iff₀ (mul_pos Real.pi_pos hA_pos)]
      have h3 := (div_le_iff₀ (mul_pos Real.pi_pos hp_target_pos)).mp hA_ge
      nlinarith
    exact h1.trans h2
  have hpA_le_γ₀ : pA ≤ γ₀ := hpA_le_target.trans (min_le_left _ _)
  have hpA_half : pA ≤ 1 / 2 := hpA_le_γ₀.trans (min_le_right _ _)
  have hpA1 : pA ≤ 1 := by linarith
  have hpq : qA + pA = 1 := cauchy_body_add_tail A
  have hqA_eq : qA = 1 - pA := by linarith
  have hqA_ge_half : 1 / 2 ≤ qA := by linarith
  have hqA_pos : 0 < qA := by linarith
  -- Binary mask entropy `hNat pA + hNat (1 - pA) ≤ ε / 16`.
  have hmask_ent : hNat pA + hNat (1 - pA) ≤ ε / 16 := by
    have h1 : hNat pA ≤ ε / 32 := hγ₁_hNat pA hpA_pos.le (hpA_le_γ₀.trans hγ₀_le_γ₁)
    have h2 : hNat (1 - pA) ≤ pA := hNat_one_sub_le hpA_pos.le hpA1
    have h3 : pA ≤ ε / 32 := hpA_le_target.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  -- Distortion inflation `D / qA ≤ D + δ₀ / 4` and `(D / 4) / qA ≤ D / 2`.
  have hD_infl : D / qA ≤ D + δ₀ / 4 := by
    rw [div_le_iff₀ hqA_pos, hqA_eq]
    have hp_le : pA ≤ (δ₀ / 4) / (D + δ₀ / 4) :=
      hpA_le_target.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmul := (le_div_iff₀ (by positivity : 0 < D + δ₀ / 4)).mp hp_le
    nlinarith
  have hD1_infl : (D / 4) / qA ≤ D / 2 := by
    rw [div_le_iff₀ hqA_pos]; nlinarith
  -- Outlier conditional entropy `pA * H_out ≤ ε / 16`.
  let q_out : ℕ → ℝ := fun k =>
    (cauchyMeasure ({s : ℝ | A < |s|} ∩ scalarQuantEnc Δ ⁻¹' {k})).toReal
  have hq_out0 : ∀ k, 0 ≤ q_out k := fun _ => ENNReal.toReal_nonneg
  have hq_out_le : ∀ k, q_out k ≤ p_sq k := fun k =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_right)
  have hq_out_hasSum : HasSum q_out pA := by
    have hunion : {s : ℝ | A < |s|} = ⋃ k : ℕ, ({s : ℝ | A < |s|} ∩ scalarQuantEnc Δ ⁻¹' {k}) := by
      ext s; simp
    have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ =>
        {s : ℝ | A < |s|} ∩ scalarQuantEnc Δ ⁻¹' {k}) := by
      intro i j hij; refine Set.disjoint_left.mpr fun s hi hj => hij ?_; exact hi.2.symm.trans hj.2
    have htsum : ∑' k : ℕ, cauchyMeasure ({s : ℝ | A < |s|} ∩ scalarQuantEnc Δ ⁻¹' {k}) =
        cauchyMeasure {s : ℝ | A < |s|} := by
      conv_rhs => rw [hunion]
      rw [measure_iUnion hdisj fun k => (measurableSet_tail A).inter
        (measurable_scalarQuantEnc hΔ (measurableSet_singleton k))]
    exact hasSum_toReal_of_tsum_eq htsum (measure_ne_top _ _)
  obtain ⟨hq_out_ent_sum, hq_out_ent_le⟩ := hγ_tail_bd q_out hq_out0 hq_out_le
    (by rw [hq_out_hasSum.tsum_eq]; exact hpA_le_γ₀.trans hγ₀_le_tail)
  have hρ_le1 : ∀ k, q_out k / pA ≤ 1 := fun k => by
    rw [div_le_one hpA_pos]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
  have hρ_dom : ∀ k, pA * hNat (q_out k / pA) ≤ hNat (q_out k) := fun k => by
    have hq_eq : q_out k = pA * (q_out k / pA) := (mul_div_cancel₀ _ hpA_pos.ne').symm
    conv_rhs => rw [hq_eq]
    rw [hNat_mul hpA_pos.le (div_nonneg (hq_out0 k) hpA_pos.le)]
    have : 0 ≤ (q_out k / pA) * hNat pA :=
      mul_nonneg (div_nonneg (hq_out0 k) hpA_pos.le) (hNat_nonneg hpA1)
    linarith
  have hρ_mul_sum : Summable (fun k => pA * hNat (q_out k / pA)) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg hpA_pos.le (hNat_nonneg (hρ_le1 k)))
      hρ_dom hq_out_ent_sum
  have hH_out_sum : Summable (fun k : ℕ => hNat (q_out k / pA)) := by
    have := hρ_mul_sum.mul_left pA⁻¹
    simpa [inv_mul_cancel_left₀ hpA_pos.ne'] using this
  set H_out : ℝ := ∑' k : ℕ, hNat (q_out k / pA) with hH_out_def
  have hpA_Hout : pA * H_out ≤ ε / 16 := by
    rw [hH_out_def, ← tsum_mul_left]
    exact le_trans (hρ_mul_sum.tsum_le_tsum hρ_dom hq_out_ent_sum) hq_out_ent_le
  -- Step 6: Choose grid resolution `K ≥ 1` so `4 A η + η² ≤ δ₀ / 4`.
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max (2 * A) (40 * A ^ 2 / δ₀))
  let K : ℕ := K₀ + 1
  have hK : 0 < K := Nat.succ_pos K₀
  set η : ℝ := 2 * A / (K : ℝ) with hηdef
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hη_pos : 0 < η := div_pos (by linarith) hKr
  have hK_gt1 : 2 * A < (K : ℝ) := by
    have : (K₀ : ℝ) < (K : ℝ) := by exact_mod_cast Nat.lt_succ_self K₀
    linarith [le_max_left (2 * A) (40 * A ^ 2 / δ₀)]
  have hK_gt2 : 40 * A ^ 2 / δ₀ < (K : ℝ) := by
    have : (K₀ : ℝ) < (K : ℝ) := by exact_mod_cast Nat.lt_succ_self K₀
    linarith [le_max_right (2 * A) (40 * A ^ 2 / δ₀)]
  have hη_le1 : η ≤ 1 := by rw [hηdef, div_le_one hKr]; linarith
  have hη_sq_le : 4 * A * η + η ^ 2 ≤ δ₀ / 4 := by
    have hη_le : η ≤ δ₀ / (20 * A) := by
      rw [hηdef, div_le_div_iff₀ hKr (by positivity)]
      have h1 : 40 * A ^ 2 < (K : ℝ) * δ₀ := (div_lt_iff₀ hδ₀_pos).mp hK_gt2
      have h2 : 2 * A * (20 * A) = 40 * A ^ 2 := by ring
      linarith
    have hsq' : η ^ 2 ≤ A * η := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hη_le1.trans (by linarith : (1 : ℝ) ≤ A)) hη_pos.le
    have h5 : 4 * A * η + η ^ 2 ≤ 5 * A * η := by linarith
    have h5' : 5 * A * η ≤ 5 * A * (δ₀ / (20 * A)) :=
      mul_le_mul_of_nonneg_left hη_le (by positivity)
    have hval' : 5 * A * (δ₀ / (20 * A)) = δ₀ / 4 := by field_simp [hA_pos.ne']; ring
    linarith
  -- Step 7: Discretize `μ₁` and `μ₂` onto `Fin K × Fin K`, then mix with weight `lam`.
  obtain ⟨Q₁, hQ₁_fst, hQ₁_dist, hQ₁_mi⟩ := discretize_body hA_pos hK hqA_pos μ₁ hμ₁_fst
    (by positivity) hH₁_nn hμ₁_dist hμ₁_kl
  obtain ⟨Q₂, hQ₂_fst, hQ₂_dist, hQ₂_mi⟩ := discretize_body hA_pos hK hqA_pos μ₂ hμ₂_fst
    hD.le (by positivity) hμ₂_dist hr₂_lt.le
  obtain ⟨Q_mix, hQmix_fst, hQmix_dist, hQmix_mi⟩ := exists_mixed_body_dist hK hqA_pos
    hlam_pos.le hlam_le1 hδ₀_pos hR_nn hε hlam_H₁ rfl Q₁ Q₂ hQ₁_fst hQ₂_fst
    (by rw [← hqAdef, ← hηdef] at hQ₁_dist; linarith)
    (by rw [← hqAdef, ← hηdef] at hQ₂_dist; linarith)
    hQ₁_mi hQ₂_mi
  -- Step 8: Covering codebook family at rate `R_bits = I(Q_mix) + (ε / 16) / log 2`.
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let R_bits : ℝ := mutualInfo Q_mix + (ε / 16) / Real.log 2
  have hR_bits_gt : mutualInfo Q_mix < R_bits := by
    dsimp [R_bits]; linarith [div_pos (by linarith : 0 < ε / 16) hlog2]
  have hR_bits_pos : 0 < R_bits := lt_of_le_of_lt (mutualInfo_nonneg Q_mix) hR_bits_gt
  let ζ : ℝ := γ₀ / 2
  have hζ_pos : 0 < ζ := half_pos hγ₀_pos
  obtain ⟨m₀, hm₀_pos, hcov⟩ := exists_covering_codebook Q_mix (sqDistK A K) hR_bits_gt
    (by positivity : 0 < δ₀ / 4) hζ_pos
  let M : ℕ → ℕ := fun m => Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((m : ℝ) * R_bits)))
  -- Pick a deterministic codebook `C m` for every `m` (using `hcov` for `m ≥ m₀`).
  let C : ∀ m, Fin (M m) → Fin m → Fin K := fun m =>
    if h : m₀ ≤ m then Classical.choose (hcov m h)
    else fun _ _ => ⟨0, hK⟩
  have hC_cov : ∀ m, m₀ ≤ m →
      ∑ x : Fin m → Fin K, (iidDist (bodySourceDist A K hK hqA_pos) m).pmf x *
        (if ∀ w : Fin (M m), expectedDist Q_mix (sqDistK A K) + δ₀ / 4 <
            blockDist (sqDistK A K) x (C m w) then (1 : ℝ) else 0) ≤ ζ := by
    intro m hm
    have hspec := Classical.choose_spec (hcov m hm)
    have hCm : C m = Classical.choose (hcov m hm) := by
      dsimp only [C]
      split_ifs
      rfl
    rw [hCm, ← hQmix_fst]
    exact hspec
  -- Step 9: Choose blocklength threshold `N` and assemble the final code!
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (8 / γ₀)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((1 + ε / 16) / (ε / 2))
  refine ⟨max (max (4 * m₀ + 4) N₁) (max N₂ 1), fun n hn hn1 => ?_⟩
  have hm₀_le : m₀ ≤ n / 4 := by
    have : 4 * m₀ + 4 ≤ n := le_trans (le_trans (le_max_left _ N₁) (le_max_left _ _)) hn
    omega
  have h4n_le : 4 / (n : ℝ) ≤ γ₀ / 2 := by
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn_gt : 8 / γ₀ < (n : ℝ) :=
      lt_of_lt_of_le hN₁ (by exact_mod_cast le_trans (le_trans (le_max_right _ N₁) (le_max_left _ _)) hn)
    rw [div_le_iff₀ hn_r]
    have h1 := (div_lt_iff₀ hγ₀_pos).mp hn_gt
    linarith
  have hconst_le : 1 + ε / 16 ≤ (n : ℝ) * (ε / 2) := by
    have hn_gt : (1 + ε / 16) / (ε / 2) < (n : ℝ) :=
      lt_of_lt_of_le hN₂ (by exact_mod_cast le_trans (le_trans (le_max_left N₂ 1) (le_max_right _ _)) hn)
    have h1 := (div_lt_iff₀ (by linarith : 0 < ε / 2)).mp hn_gt
    linarith
  have hD_cut_le : (expectedDist Q_mix (sqDistK A K) + δ₀ / 4) +
      2 * A * (2 * A / (K : ℝ)) + (2 * A / (K : ℝ)) ^ 2 / 4 ≤ D := by
    rw [← hηdef]
    have h1 : 2 * A * η + η ^ 2 / 4 ≤ 4 * A * η + η ^ 2 := by
      have : 0 ≤ A * η := mul_nonneg hA_pos.le hη_pos.le
      have : 0 ≤ η ^ 2 := sq_nonneg η
      linarith
    linarith
  obtain ⟨enc, dec, henc_m, hdist_le, hent_le⟩ := exists_vlCode_of_codebooks
    (D := D) (A := A) (R_bits := R_bits) (D_cut := expectedDist Q_mix (sqDistK A K) + δ₀ / 4)
    (H_out := H_out) (γ₀ := γ₀) (ζ := ζ) (ε_fb := ε / 16) (K := K) (m₀ := m₀) (n := n)
    hD hA_pos hK hn1 hR_bits_pos hD_cut_le hpA_half hqA_pos hpA_pos hγ₀_pos hγ₀_le1 hζ_pos
    (by positivity)
    (fun q hq0 hq_le hq_tsum => hγ_tail_bd q hq0 hq_le (hq_tsum.trans hγ₀_le_tail))
    hH_out_sum hH_out_def hm₀_le hm₀_pos (by dsimp [ζ]; linarith)
    (Or.inr fun g hg0 hg_le => by linarith [hγ₁_hNat g hg0 (hg_le.trans hγ₀_le_γ₁)])
    M (fun _ => rfl) C hC_cov
    (fun g hg0 hg_le => by linarith [hγ₁_hNat g hg0 (hg_le.trans hγ₀_le_γ₁)])
  refine ⟨enc, dec, henc_m, hdist_le, ?_⟩
  -- Compare the explicit real entropy bound against `(n : ℝ≥0∞) * (cauchyInfoRD D + ENNReal.ofReal ε)`.
  have hrate_real :
      (ε / 16 + (n : ℝ) * (ε / 16)) +
      ((n : ℝ) * (hNat pA + hNat (1 - pA)) + 1 +
        (n : ℝ) * (1 - pA) * (Real.log 2 * R_bits) + (n : ℝ) * pA * H_out) ≤
      (n : ℝ) * (R + ε) := by
    have hbody_rate : (1 - pA) * (Real.log 2 * R_bits) ≤ R + 3 * ε / 16 := by
      have hRb : Real.log 2 * R_bits = Real.log 2 * mutualInfo Q_mix + ε / 16 := by
        dsimp [R_bits]; field_simp [hlog2.ne']
      rw [hRb, ← hqA_eq, mul_add]
      have h1 : qA * (ε / 16) ≤ ε / 16 := by
        have hq1 : qA ≤ 1 := by linarith
        have := mul_le_mul_of_nonneg_right hq1 (by positivity : 0 ≤ ε / 16)
        linarith
      rw [← hqAdef] at hQmix_mi
      linarith
    have hn_r : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : (n : ℝ) * (hNat pA + hNat (1 - pA)) ≤ (n : ℝ) * (ε / 16) :=
      mul_le_mul_of_nonneg_left hmask_ent hn_r
    have h2 : (n : ℝ) * (1 - pA) * (Real.log 2 * R_bits) ≤ (n : ℝ) * (R + 3 * ε / 16) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hbody_rate hn_r
    have h3 : (n : ℝ) * pA * H_out ≤ (n : ℝ) * (ε / 16) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hpA_Hout hn_r
    linarith
  have htarget_eq : ENNReal.ofReal ((n : ℝ) * (R + ε)) =
      (n : ℝ≥0∞) * (cauchyInfoRD D + ENNReal.ofReal ε) := by
    rw [hRD_eq, ← ENNReal.ofReal_add hR_nn hε.le, ← ENNReal.ofReal_natCast n,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  calc vlCodeEntropy n enc
      ≤ ENNReal.ofReal ((ε / 16 + (n : ℝ) * (ε / 16)) +
          ((n : ℝ) * (hNat pA + hNat (1 - pA)) + 1 +
            (n : ℝ) * (1 - pA) * (Real.log 2 * R_bits) + (n : ℝ) * pA * H_out)) := hent_le
    _ ≤ ENNReal.ofReal ((n : ℝ) * (R + ε)) := ENNReal.ofReal_le_ofReal hrate_real
    _ = (n : ℝ≥0∞) * (cauchyInfoRD D + ENNReal.ofReal ε) := htarget_eq

end InfoTheory.Solutions.VariableLengthRdInfiniteDmax
