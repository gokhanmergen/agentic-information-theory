import InfoTheory.Problems.PerfectHashingFourCapacity
import InfoTheory.Known.Certificates.PerfectHashingFourCapacity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation

/-!
# Formal Proof of `InfoTheory.Problems.PerfectHashingFourCapacity.Statement`

We prove `fourHashRate < 6 / 19`, beating the Dalai–Guruswami–Radhakrishnan (2020) upper bound
`6 / 19 ≈ 0.315789` on the zero-error list-of-3 capacity of the `4/3` channel (perfect 4-hashing).

## Proof Overview (Noisy-Channel Posterior Resampling + Hansel's Lemma)

For any 4-hash code `C ⊆ {0, 1, 2, 3}^n` of size `M = |C|`:
1. **Hansel's lemma (`hansel_fourHash`)**: For every distinct pair `x, y ∈ C`,
   `((M - 2) / M) * log₂(M - 2) ≤ ∑ i, 1[x_i ≠ y_i] · Pr_{Z ~ Unif(C)}[Z_i ∉ {x_i, y_i}]`.
2. **Posterior-resampling coupling**: Fix `m = ⌊39n / 100⌋`, pass the prefix `(X_1, …, X_m)` of
   `X ~ Unif(C)` through the memoryless 4-ary symmetric channel `W_{1/4}^m` (crossover probability
   `ρ = 1/4`, so `W(a|a) = 3/4` and `W(u|a) = 1/12` for `u ≠ a`) to obtain `U ∈ {0,1,2,3}^m`, and
   resample `Y ~ P(X | U)` conditionally independently of `X` given `U`.
3. **Chebyshev collision vanishing (`sum_diag_pXY_le`)**: Since `W_{1/4}` has capacity
   `2 - H_4(1/4) = (1/2) log₂ 3`, when `log₂ M / n > 314 / 1000`, Chebyshev's inequality on the
   Hamming distance `d(X_{[m]}, U) ~ Bin(m, 1/4)` plus double-counting high-posterior outputs yields
   `Pr[X = Y] ≤ 3 / 1000` for all sufficiently large `n`.
4. **Coordinate identity + conditional Cauchy–Schwarz (`hansel_channel_bound`)**: For every
   coordinate `i` with marginal symbol frequencies `p_i`,
   `Pr[X_i ≠ Y_i ∧ Z_i ∉ {X_i, Y_i}] = ∑_a (p_{i,a} - P_i(a, a)) (1 - 2 p_{i,a})`.
   Conditional Cauchy–Schwarz bounds `P_i(a, a) ≥ p_{i,a}^2` on `i ≥ m` and
   `P_i(a, a) ≥ Q_sep(p_{i,a})` on `i < m`.
5. **Exact polynomial certificates (`psi_quarter_le`, `psi_three_quarters_le`)**: Each prefix
   coordinate contributes `≤ 5/24` and each suffix coordinate contributes `≤ 3/8`, giving total
   Hansel upper bound `(5/24) m + (3/8)(n - m) ≤ (31/100) n + 1/6`.
6. Comparing `(997/1000) * ((M - 2)/M) * log₂(M - 2) ≤ (31/100) n + 1/6` against
   `log₂ M > (314/1000) n` gives a contradiction for `n ≥ 10^9`, hence
   `fourHashRate ≤ 314 / 1000 < 6 / 19`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.PerfectHashingFourCapacity

namespace InfoTheory.Solutions.PerfectHashingFourCapacity

/-! ### Section 1: Elementary Inequalities (Engel / Cauchy–Schwarz and `2^{-t}` Jensen) -/

/-- Sedrakyan's / Engel's form of Cauchy–Schwarz:
    `(∑ i ∈ s, a i)^2 / (∑ i ∈ s, b i) ≤ ∑ i ∈ s, (a i)^2 / b i` when `b i > 0` on `s`. -/
private lemma engel_sum_div_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 < b i) (hB : 0 < ∑ i ∈ s, b i) :
    (∑ i ∈ s, a i) ^ 2 / (∑ i ∈ s, b i) ≤ ∑ i ∈ s, (a i) ^ 2 / b i := by
  set A := ∑ i ∈ s, a i
  set B := ∑ i ∈ s, b i
  set t := A / B
  have hnonneg : 0 ≤ ∑ i ∈ s, (a i - t * b i) ^ 2 / b i :=
    Finset.sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (hb i hi).le
  have hexpand :
      ∑ i ∈ s, (a i - t * b i) ^ 2 / b i =
        (∑ i ∈ s, (a i) ^ 2 / b i) - A ^ 2 / B := by
    have hterm : ∀ i ∈ s,
        (a i - t * b i) ^ 2 / b i = (a i) ^ 2 / b i - 2 * t * a i + t ^ 2 * b i := by
      intro i hi
      have hbi : b i ≠ 0 := (hb i hi).ne'
      field_simp [hbi]
      ring
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hBne : B ≠ 0 := hB.ne'
    dsimp only [t, A, B]
    field_simp [hBne]
    ring
  linarith

/-- Weighted Cauchy–Schwarz: `(∑ i ∈ s, w i * f i)^2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * (f i)^2)`
    for nonnegative weights `w`. -/
private lemma weighted_sq_sum_le {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * f i) ^ 2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * (f i) ^ 2) := by
  by_cases hW : ∑ i ∈ s, w i = 0
  · have hzero : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).1 hW
    have h1 : ∑ i ∈ s, w i * f i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_mul]
    rw [h1, hW]
    norm_num
  · have hWpos : 0 < ∑ i ∈ s, w i :=
      lt_of_le_of_ne (Finset.sum_nonneg hw) (Ne.symm hW)
    set t := (∑ i ∈ s, w i * f i) / (∑ i ∈ s, w i)
    have hnn : 0 ≤ ∑ i ∈ s, w i * (f i - t) ^ 2 :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
    have hexp :
        ∑ i ∈ s, w i * (f i - t) ^ 2 =
          (∑ i ∈ s, w i * (f i) ^ 2) - (∑ i ∈ s, w i * f i) ^ 2 / (∑ i ∈ s, w i) := by
      have hterm : ∀ i ∈ s,
          w i * (f i - t) ^ 2 = w i * (f i) ^ 2 - 2 * t * (w i * f i) + t ^ 2 * w i := by
        intro i _; ring
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp only [t]
      field_simp [hW]
      ring
    have hdiv : (∑ i ∈ s, w i * f i) ^ 2 / (∑ i ∈ s, w i) ≤ ∑ i ∈ s, w i * (f i) ^ 2 := by
      linarith
    exact (div_le_iff₀ hWpos).1 hdiv |>.trans_eq (mul_comm _ _)

/-- Elementary Jensen inequality for `2^{-t}` via `1 + x ≤ exp x`:
    if `∑ v ∈ V, 2^(-(τ v : ℝ)) ≤ 1` and `V.Nonempty`, then `log2 |V| ≤ (∑ v ∈ V, τ v) / |V|`. -/
private lemma log2_le_avg_of_kraft {α : Type*} (V : Finset α) (hV : V.Nonempty) (τ : α → ℕ)
    (hkraft : ∑ v ∈ V, ((2 : ℝ) ^ (τ v))⁻¹ ≤ 1) :
    log2 (V.card : ℝ) ≤ (∑ v ∈ V, (τ v : ℝ)) / (V.card : ℝ) := by
  have hVpos : (0 : ℝ) < V.card := by exact_mod_cast hV.card_pos
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set μ := (∑ v ∈ V, (τ v : ℝ)) / (V.card : ℝ)
  have hsum_diff : ∑ v ∈ V, (μ - (τ v : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp only [μ]
    field_simp [hVpos.ne']
    ring
  have hstep : ∀ v ∈ V, 1 + (μ - (τ v : ℝ)) * Real.log 2 ≤
      Real.exp (μ * Real.log 2) * ((2 : ℝ) ^ (τ v))⁻¹ := by
    intro v _
    have h1 := Real.add_one_le_exp ((μ - (τ v : ℝ)) * Real.log 2)
    have h2 : Real.exp ((μ - (τ v : ℝ)) * Real.log 2) =
        Real.exp (μ * Real.log 2) * ((2 : ℝ) ^ (τ v))⁻¹ := by
      rw [sub_mul, Real.exp_sub, div_eq_mul_inv]
      congr 1
      have hpow : Real.exp ((τ v : ℝ) * Real.log 2) = (2 : ℝ) ^ (τ v) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
      rw [hpow]
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul,
    hsum_diff, zero_mul, add_zero, ← Finset.mul_sum] at hsum
  have hcard_le : (V.card : ℝ) ≤ Real.exp (μ * Real.log 2) :=
    hsum.trans (mul_le_of_le_one_right (Real.exp_pos _).le hkraft)
  have hlog := Real.log_le_log hVpos hcard_le
  rw [Real.log_exp] at hlog
  exact (div_le_iff₀ hlog2pos).2 hlog

/-! ### Section 2: Hansel's Lemma for Bipartite Coverings and 4-Hash Codes -/

/-- **Hansel's Lemma (1964)**: if bipartite graphs with disjoint parts `(A i, B i)` on `V`
    cover all edges of the complete graph `K_V`, then
    `log₂ |V| ≤ (∑ i, (|A i| + |B i|)) / |V|`. -/
private lemma hansel_bipartite_cover {α : Type*} [DecidableEq α] {n : ℕ}
    (V : Finset α) (hV : V.Nonempty) (A B : Fin n → Finset α)
    (hA : ∀ i, A i ⊆ V) (hB : ∀ i, B i ⊆ V) (hdisj : ∀ i, Disjoint (A i) (B i))
    (hcov : ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
      ∃ i : Fin n, (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)) :
    log2 (V.card : ℝ) ≤ (∑ i : Fin n, ((A i).card + (B i).card : ℝ)) / (V.card : ℝ) := by
  classical
  -- For each coin-flip string `b : Fin n → Bool`, keep vertices not excluded at any coordinate.
  let S : (Fin n → Bool) → Finset α := fun b =>
    V.filter (fun v => ∀ i : Fin n, if b i then v ∉ A i else v ∉ B i)
  -- Every `S b` has at most 1 vertex.
  have hS_le : ∀ b : Fin n → Bool, (S b).card ≤ 1 := by
    intro b
    refine Finset.card_le_one.2 fun u hu v hv => ?_
    by_contra huv
    simp only [S, Finset.mem_filter] at hu hv
    obtain ⟨i, hi⟩ := hcov u hu.1 v hv.1 huv
    have hui := hu.2 i
    have hvi := hv.2 i
    cases hb : b i <;> simp only [hb, Bool.true_eq_false, ↓reduceIte] at hui hvi
    · rcases hi with ⟨_, hvB⟩ | ⟨_, huB⟩
      · exact hvi hvB
      · exact hui huB
    · rcases hi with ⟨huA, _⟩ | ⟨hvA, _⟩
      · exact hui huA
      · exact hvi hvA
  -- Sum `|S b|` over all `2^n` strings `b`.
  have hsum_b : ∑ b : Fin n → Bool, (S b).card ≤ 2 ^ n := by
    calc ∑ b : Fin n → Bool, (S b).card
        ≤ ∑ _b : Fin n → Bool, 1 := Finset.sum_le_sum fun b _ => hS_le b
      _ = 2 ^ n := by simp [Fintype.card_pi, Fintype.card_bool]
  -- Count strings `b` containing a given `v ∈ V`: exact product `2^(n - τ v)`.
  let τ : α → ℕ := fun v => (Finset.univ.filter (fun i : Fin n => v ∈ A i ∨ v ∈ B i)).card
  have hcount_v : ∀ v ∈ V,
      (Finset.univ.filter (fun b : Fin n → Bool => v ∈ S b)).card * 2 ^ (τ v) = 2 ^ n := by
    intro v hv
    let allowed : Fin n → Finset Bool := fun i =>
      Finset.univ.filter (fun bit : Bool => if bit then v ∉ A i else v ∉ B i)
    have hfilter_eq :
        Finset.univ.filter (fun b : Fin n → Bool => v ∈ S b) =
          Fintype.piFinset allowed := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, hv, Fintype.mem_piFinset,
        allowed]
    rw [hfilter_eq, Fintype.card_piFinset]
    have hcard_i : ∀ i : Fin n,
        (allowed i).card * (if v ∈ A i ∨ v ∈ B i then 2 else 1) = 2 := by
      intro i
      by_cases h1 : v ∈ A i
      · have h2 : v ∉ B i := Finset.disjoint_left.1 (hdisj i) h1
        have ha : allowed i = {false} := by
          ext bit; cases bit <;> simp [allowed, h1, h2]
        simp [ha, h1]
      · by_cases h2 : v ∈ B i
        · have ha : allowed i = {true} := by
            ext bit; cases bit <;> simp [allowed, h1, h2]
          simp [ha, h2]
        · have ha : allowed i = Finset.univ := by
            ext bit; cases bit <;> simp [allowed, h1, h2]
          simp [ha, h1, h2]
    have hprod2 : (∏ i : Fin n, if v ∈ A i ∨ v ∈ B i then (2 : ℕ) else 1) = 2 ^ (τ v) := by
      rw [← Finset.prod_filter]
      simp [τ]
    rw [← hprod2, ← Finset.prod_mul_distrib]
    calc ∏ i : Fin n, (allowed i).card * (if v ∈ A i ∨ v ∈ B i then 2 else 1)
        = ∏ _i : Fin n, 2 := Finset.prod_congr rfl fun i _ => hcard_i i
      _ = 2 ^ n := by simp
  -- Double counting gives the Kraft inequality `∑ v ∈ V, (2^(τ v))⁻¹ ≤ 1`.
  have hdouble :
      ∑ b : Fin n → Bool, (S b).card =
        ∑ v ∈ V, (Finset.univ.filter (fun b : Fin n → Bool => v ∈ S b)).card := by
    have h1 : ∀ b : Fin n → Bool, (S b).card = ∑ v ∈ V, if v ∈ S b then 1 else 0 := by
      intro b
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext v
      simp only [Finset.mem_filter, S]
      constructor
      · intro hv; exact ⟨hv.1, hv⟩
      · intro hv; exact hv.2
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [Finset.sum_boole]
  have hkraft : ∑ v ∈ V, ((2 : ℝ) ^ (τ v))⁻¹ ≤ 1 := by
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hterm : ∀ v ∈ V,
        ((2 : ℝ) ^ (τ v))⁻¹ =
          ((Finset.univ.filter (fun b : Fin n → Bool => v ∈ S b)).card : ℝ) / (2 : ℝ) ^ n := by
      intro v hv
      have hcv : ((Finset.univ.filter (fun b : Fin n → Bool => v ∈ S b)).card : ℝ) *
          (2 : ℝ) ^ (τ v) = (2 : ℝ) ^ n := by exact_mod_cast hcount_v v hv
      have h2t : (2 : ℝ) ^ (τ v) ≠ 0 := by positivity
      rw [eq_div_iff h2n.ne', ← hcv]
      field_simp [h2t]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_le_one h2n]
    exact_mod_cast hdouble ▸ hsum_b
  -- Relate `∑ v ∈ V, τ v` to `∑ i, (|A i| + |B i|)`.
  have hsum_tau : ∑ v ∈ V, (τ v : ℝ) = ∑ i : Fin n, ((A i).card + (B i).card : ℝ) := by
    have hnat : ∑ v ∈ V, τ v = ∑ i : Fin n, ((A i).card + (B i).card) := by
      have h1 : ∀ v ∈ V, τ v = ∑ i : Fin n, if v ∈ A i ∨ v ∈ B i then 1 else 0 := by
        intro v _; simp [τ, Finset.sum_boole]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : V.filter (fun v => v ∈ A i ∨ v ∈ B i) = A i ∪ B i := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · exact And.right
        · intro h; exact ⟨h.elim (fun h' => hA i h') (fun h' => hB i h'), h⟩
      rw [hfilt, Finset.card_union_of_disjoint (hdisj i)]
    exact_mod_cast hnat
  rw [← hsum_tau]
  exact log2_le_avg_of_kraft V hV τ hkraft

/-- Hansel's inequality specialized to a pair of distinct codewords `x ≠ y` in a 4-hash code `C`. -/
private lemma hansel_fourHash {n : ℕ} {C : Finset (Fin n → Fin 4)} (hC : IsFourHashCode n C)
    (hcard : 3 ≤ C.card) {x y : Fin n → Fin 4} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    ((C.card - 2 : ℝ) / C.card) * log2 (C.card - 2 : ℝ) ≤
      ∑ i : Fin n,
        if x i ≠ y i then
          ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card
        else 0 := by
  classical
  let V := (C.erase x).erase y
  have hy' : y ∈ C.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
  have hVcard : V.card = C.card - 2 := by
    have h1 : V.card = (C.erase x).card - 1 := Finset.card_erase_of_mem hy'
    have h2 : (C.erase x).card = C.card - 1 := Finset.card_erase_of_mem hx
    omega
  have hVne : V.Nonempty := Finset.card_pos.1 (by omega)
  -- For each coordinate `i`, pick the two symbols outside `{x i, y i}` when `x i ≠ y i`.
  have hrem_exists : ∀ a b : Fin 4, a ≠ b →
      ∃ r1 r2 : Fin 4, r1 ≠ r2 ∧ r1 ≠ a ∧ r1 ≠ b ∧ r2 ≠ a ∧ r2 ≠ b ∧
        ∀ s : Fin 4, s ≠ a → s ≠ b → s = r1 ∨ s = r2 := by
    decide
  let A : Fin n → Finset (Fin n → Fin 4) := fun i =>
    if h : x i ≠ y i then V.filter (fun z => z i = (hrem_exists (x i) (y i) h).choose) else ∅
  let B : Fin n → Finset (Fin n → Fin 4) := fun i =>
    if h : x i ≠ y i then V.filter (fun z => z i = (hrem_exists (x i) (y i) h).choose_spec.choose)
    else ∅
  have hA_sub : ∀ i, A i ⊆ V := by
    intro i; dsimp only [A]; split_ifs; exact Finset.filter_subset _ _; exact Finset.empty_subset _
  have hB_sub : ∀ i, B i ⊆ V := by
    intro i; dsimp only [B]; split_ifs; exact Finset.filter_subset _ _; exact Finset.empty_subset _
  have hdisj : ∀ i, Disjoint (A i) (B i) := by
    intro i; dsimp only [A, B]
    split_ifs with h
    · refine Finset.disjoint_left.2 fun z hzA hzB => ?_
      simp only [Finset.mem_filter] at hzA hzB
      have hne := (hrem_exists (x i) (y i) h).choose_spec.choose_spec.1
      exact hne (hzA.2.symm.trans hzB.2)
    · exact Finset.disjoint_empty_left _
  have hcov : ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
      ∃ i : Fin n, (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i) := by
    intro u hu v hv huv
    simp only [V, Finset.mem_erase] at hu hv
    obtain ⟨i, h1, h2, h3, h4, h5, h6⟩ :=
      hC x hx y hy u hu.2.2 v hv.2.2 hxy hu.2.1.symm hv.2.1.symm hu.1.symm hv.1.symm huv
    refine ⟨i, ?_⟩
    have hspec := (hrem_exists (x i) (y i) h1).choose_spec.choose_spec
    have hu_or := hspec.2.2.2.2.2 (u i) h2.symm h4.symm
    have hv_or := hspec.2.2.2.2.2 (v i) h3.symm h5.symm
    have huV : u ∈ V := by simp [V, hu]
    have hvV : v ∈ V := by simp [V, hv]
    rcases hu_or with hu1 | hu2 <;> rcases hv_or with hv1 | hv2
    · exact absurd (hu1.trans hv1.symm) h6
    · left; exact ⟨by simp [A, h1, huV, hu1], by simp [B, h1, hvV, hv2]⟩
    · right; exact ⟨by simp [A, h1, hvV, hv1], by simp [B, h1, huV, hu2]⟩
    · exact absurd (hu2.trans hv2.symm) h6
  have hhansel := hansel_bipartite_cover V hVne A B hA_sub hB_sub hdisj hcov
  -- Match `|A i| + |B i|` with `|C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)|` when `x i ≠ y i`.
  have hAB_eq : ∀ i : Fin n, ((A i).card + (B i).card : ℝ) =
      if x i ≠ y i then ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) else 0 := by
    intro i
    by_cases h : x i ≠ y i
    · rw [if_pos h]
      have hcard_eq : (A i).card + (B i).card =
          (C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card := by
        rw [← Finset.card_union_of_disjoint (hdisj i)]
        congr 1
        ext z
        dsimp only [A, B]
        rw [dif_pos h, dif_pos h]
        simp only [Finset.mem_union, Finset.mem_filter, V, Finset.mem_erase]
        have hspec := (hrem_exists (x i) (y i) h).choose_spec.choose_spec
        constructor
        · rintro (⟨⟨_, _, hzC⟩, hzr⟩ | ⟨⟨_, _, hzC⟩, hzr⟩)
          · exact ⟨hzC, hzr.symm ▸ hspec.2.1, hzr.symm ▸ hspec.2.2.1⟩
          · exact ⟨hzC, hzr.symm ▸ hspec.2.2.2.1, hzr.symm ▸ hspec.2.2.2.2.1⟩
        · rintro ⟨hzC, hzx, hzy⟩
          have hzx' : z ≠ x := fun heq => hzx (congrArg (fun f => f i) heq)
          have hzy' : z ≠ y := fun heq => hzy (congrArg (fun f => f i) heq)
          rcases hspec.2.2.2.2.2 (z i) hzx hzy with hr1 | hr2
          · left; exact ⟨⟨hzy', hzx', hzC⟩, hr1⟩
          · right; exact ⟨⟨hzy', hzx', hzC⟩, hr2⟩
      exact_mod_cast hcard_eq
    · rw [if_neg h]; dsimp only [A, B]; rw [dif_neg h, dif_neg h]; simp
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast (show 0 < C.card by omega)
  have hVpos : (0 : ℝ) < V.card := by exact_mod_cast hVne.card_pos
  have hVcardR : (V.card : ℝ) = (C.card : ℝ) - 2 := by
    rw [hVcard]; exact Nat.cast_sub (by omega)
  have hh1 : (V.card : ℝ) * log2 (V.card : ℝ) ≤
      ∑ i : Fin n, ((A i).card + (B i).card : ℝ) := by
    rwa [le_div_iff₀ hVpos, mul_comm] at hhansel
  rw [Finset.sum_congr rfl fun i _ => hAB_eq i] at hh1
  have hh2 := div_le_div_of_nonneg_right hh1 hCpos.le
  rw [Finset.sum_div] at hh2
  have hrhs : ∀ i : Fin n,
      (if x i ≠ y i then ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) else 0) /
        (C.card : ℝ) =
      if x i ≠ y i then
        ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / (C.card : ℝ)
      else 0 := by
    intro i; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun i _ => hrhs i] at hh2
  rw [hVcardR] at hh2
  simpa only [mul_div_assoc, div_mul_eq_mul_div] using hh2

/-! ### Section 3: Exact Rational Polynomial Certificates on `Δ₄` -/

/-- Separable upper-bound function for a `ρ = 1/4` coordinate:
    `φ_sep(x) = (x - Q_sep(x)) (1 - 2x) = x(1-x)(11+16x)(1-2x) / ((1+8x)(11-8x))`. -/
private noncomputable def Qsep (x : ℝ) : ℝ :=
  (x ^ 2 / 12) * (81 / (1 + 8 * x) + 9 / (11 - 8 * x))

private lemma Qsep_sub_identity {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (x - Qsep x) * (1 - 2 * x) =
      x * (1 - x) * (11 + 16 * x) * (1 - 2 * x) / ((1 + 8 * x) * (11 - 8 * x)) := by
  have hd1 : (1 + 8 * x : ℝ) ≠ 0 := by linarith
  have hd2 : (11 - 8 * x : ℝ) ≠ 0 := by linarith
  have hden : (1 + 8 * x) * (11 - 8 * x) ≠ 0 := mul_ne_zero hd1 hd2
  dsimp only [Qsep]
  rw [eq_div_iff hden]
  have h1 : (81 / (1 + 8 * x) + 9 / (11 - 8 * x)) * ((1 + 8 * x) * (11 - 8 * x)) =
      81 * (11 - 8 * x) + 9 * (1 + 8 * x) := by
    rw [add_mul]
    congr 1
    · rw [← mul_assoc, div_mul_cancel₀ _ hd1]
    · rw [mul_comm (1 + 8 * x), ← mul_assoc, div_mul_cancel₀ _ hd2]
  calc (x - x ^ 2 / 12 * (81 / (1 + 8 * x) + 9 / (11 - 8 * x))) * (1 - 2 * x) *
        ((1 + 8 * x) * (11 - 8 * x))
      = (x * ((1 + 8 * x) * (11 - 8 * x)) -
          x ^ 2 / 12 * ((81 / (1 + 8 * x) + 9 / (11 - 8 * x)) * ((1 + 8 * x) * (11 - 8 * x)))) *
        (1 - 2 * x) := by ring
    _ = (x * ((1 + 8 * x) * (11 - 8 * x)) - x ^ 2 / 12 * (81 * (11 - 8 * x) + 9 * (1 + 8 * x))) *
        (1 - 2 * x) := by rw [h1]
    _ = x * (1 - x) * (11 + 16 * x) * (1 - 2 * x) := by ring

/-- Case 1 certificate for `ρ = 1/4`: tangent line `(17 - 23 x)/216` dominates `φ_sep(x)`
    on `[0, 1/2]`. -/
private lemma phi_sep_le_tangent {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (x - Qsep x) * (1 - 2 * x) ≤ (17 - 23 * x) / 216 := by
  rw [Qsep_sub_identity hx0 (by linarith)]
  have hden : 0 < (1 + 8 * x) * (11 - 8 * x) := by nlinarith
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 216)]
  have hfac :
      (17 - 23 * x) * ((1 + 8 * x) * (11 - 8 * x)) -
          x * (1 - x) * (11 + 16 * x) * (1 - 2 * x) * 216 =
        (4 * x - 1) ^ 2 * (187 + 11 * x + 432 * x * (1 / 2 - x)) := by ring
  have hpos : 0 ≤ (4 * x - 1) ^ 2 * (187 + 11 * x + 432 * x * (1 / 2 - x)) := by
    refine mul_nonneg (sq_nonneg _) ?_
    nlinarith
  linarith

/-- Case 2 certificate for `ρ = 1/4`: `φ_sep(x) ≤ 5/72` on `[0, 1/2]`. -/
private lemma phi_sep_le_5_72 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (x - Qsep x) * (1 - 2 * x) ≤ 5 / 72 := by
  rw [Qsep_sub_identity hx0 (by linarith)]
  have hden : 0 < (1 + 8 * x) * (11 - 8 * x) := by nlinarith
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 72)]
  have hfac :
      5 * ((1 + 8 * x) * (11 - 8 * x)) -
          x * (1 - x) * (11 + 16 * x) * (1 - 2 * x) * 72 =
        (7 - 28 * x) ^ 2 + 6 + 120 * x ^ 2 + 720 * x ^ 3 + 2304 * x ^ 3 * (1 / 2 - x) := by
    ring
  have hpos : 0 ≤ (7 - 28 * x) ^ 2 + 6 + 120 * x ^ 2 + 720 * x ^ 3 +
      2304 * x ^ 3 * (1 / 2 - x) := by
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
    have hrem : 0 ≤ 1 / 2 - x := by linarith
    have hmul : 0 ≤ 2304 * x ^ 3 * (1 / 2 - x) := by positivity
    nlinarith [sq_nonneg (7 - 28 * x)]
  linarith

/-- Global simplex bound for `ρ = 1/4`: `∑_{p_a ≤ 1/2} (p_a - Q_sep(p_a))(1 - 2 p_a) ≤ 5/24`. -/
private lemma psi_quarter_le (p : Fin 4 → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hsum : ∑ a : Fin 4, p a = 1) :
    (∑ a : Fin 4, if p a ≤ 1 / 2 then (p a - Qsep (p a)) * (1 - 2 * p a) else 0) ≤ 5 / 24 := by
  by_cases hall : ∀ a : Fin 4, p a ≤ 1 / 2
  · calc (∑ a : Fin 4, if p a ≤ 1 / 2 then (p a - Qsep (p a)) * (1 - 2 * p a) else 0)
        = ∑ a : Fin 4, (p a - Qsep (p a)) * (1 - 2 * p a) :=
          Finset.sum_congr rfl fun a _ => if_pos (hall a)
      _ ≤ ∑ a : Fin 4, (17 - 23 * p a) / 216 :=
          Finset.sum_le_sum fun a _ => phi_sep_le_tangent (hp0 a) (hall a)
      _ = (4 * 17 - 23 * ∑ a : Fin 4, p a) / 216 := by
          simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          norm_num
      _ = 5 / 24 := by rw [hsum]; norm_num
  · push Not at hall
    obtain ⟨a0, ha0⟩ := hall
    have hsplit :
        (∑ a : Fin 4, if p a ≤ 1 / 2 then (p a - Qsep (p a)) * (1 - 2 * p a) else 0) =
          ∑ a ∈ Finset.univ.erase a0,
            if p a ≤ 1 / 2 then (p a - Qsep (p a)) * (1 - 2 * p a) else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0), if_neg (not_le.2 ha0), zero_add]
    rw [hsplit]
    calc ∑ a ∈ Finset.univ.erase a0,
            (if p a ≤ 1 / 2 then (p a - Qsep (p a)) * (1 - 2 * p a) else 0)
        ≤ ∑ _a ∈ Finset.univ.erase a0, ((5 : ℝ) / 72) := by
          refine Finset.sum_le_sum fun a _ => ?_
          split_ifs with ha
          · exact phi_sep_le_5_72 (hp0 a) ha
          · norm_num
      _ = 5 / 24 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_univ,
            Fintype.card_fin]
          norm_num

/-- Global simplex bound for `ρ = 3/4` (unconditioned coordinates):
    `∑_{p_a ≤ 1/2} p_a (1 - p_a)(1 - 2 p_a) ≤ 3/8`. -/
private lemma psi_three_quarters_le (p : Fin 4 → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hsum : ∑ a : Fin 4, p a = 1) :
    (∑ a : Fin 4, if p a ≤ 1 / 2 then p a * (1 - p a) * (1 - 2 * p a) else 0) ≤ 3 / 8 := by
  have h1 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → x * (1 - x) * (1 - 2 * x) ≤ (1 - x) / 8 := by
    intro x _ hx1
    have hfac : (1 - x) / 8 - x * (1 - x) * (1 - 2 * x) = (1 - x) * (4 * x - 1) ^ 2 / 8 := by
      ring
    have hpos : 0 ≤ (1 - x) * (4 * x - 1) ^ 2 / 8 := by nlinarith [sq_nonneg (4 * x - 1)]
    linarith
  have h2 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → x * (1 - x) * (1 - 2 * x) ≤ 1 / 8 := by
    intro x hx0 hx1
    linarith [h1 x hx0 hx1]
  by_cases hall : ∀ a : Fin 4, p a ≤ 1 / 2
  · calc (∑ a : Fin 4, if p a ≤ 1 / 2 then p a * (1 - p a) * (1 - 2 * p a) else 0)
        = ∑ a : Fin 4, p a * (1 - p a) * (1 - 2 * p a) :=
          Finset.sum_congr rfl fun a _ => if_pos (hall a)
      _ ≤ ∑ a : Fin 4, (1 - p a) / 8 := Finset.sum_le_sum fun a _ => h1 (p a) (hp0 a) (hall a)
      _ = (4 - ∑ a : Fin 4, p a) / 8 := by
          simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          norm_num
      _ = 3 / 8 := by rw [hsum]; norm_num
  · push Not at hall
    obtain ⟨a0, ha0⟩ := hall
    have hsplit :
        (∑ a : Fin 4, if p a ≤ 1 / 2 then p a * (1 - p a) * (1 - 2 * p a) else 0) =
          ∑ a ∈ Finset.univ.erase a0,
            if p a ≤ 1 / 2 then p a * (1 - p a) * (1 - 2 * p a) else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0), if_neg (not_le.2 ha0), zero_add]
    rw [hsplit]
    calc ∑ a ∈ Finset.univ.erase a0,
            (if p a ≤ 1 / 2 then p a * (1 - p a) * (1 - 2 * p a) else 0)
        ≤ ∑ _a ∈ Finset.univ.erase a0, ((1 : ℝ) / 8) := by
          refine Finset.sum_le_sum fun a _ => ?_
          split_ifs with ha
          · exact h2 (p a) (hp0 a) ha
          · norm_num
      _ = 3 / 8 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_univ,
            Fintype.card_fin]
          norm_num

/-! ### Section 4: 4-ary Symmetric Channel `W_{1/4}^m`, Posterior Resampling, and Chebyshev Bound -/

/-- Single-letter 4-ary symmetric channel transition probability at `ρ = 1/4`. -/
private noncomputable def w1 (a u : Fin 4) : ℝ :=
  if a = u then 3 / 4 else 1 / 12

private lemma w1_pos (a u : Fin 4) : 0 < w1 a u := by
  dsimp only [w1]; split_ifs <;> norm_num

private lemma sum_w1 (a : Fin 4) : ∑ u : Fin 4, w1 a u = 1 := by
  fin_cases a <;> simp [w1, Fin.sum_univ_four] <;> norm_num

private lemma sum_w1_neq (a : Fin 4) : ∑ u : Fin 4, w1 a u * (if a ≠ u then (1 : ℝ) else 0) = 1 / 4 := by
  fin_cases a <;> simp [w1, Fin.sum_univ_four] <;> norm_num

private lemma sum_w1_sq_diff (a : Fin 4) :
    ∑ u : Fin 4, w1 a u * ((if a ≠ u then (1 : ℝ) else 0) - 1 / 4) ^ 2 = 3 / 16 := by
  fin_cases a <;> simp [w1, Fin.sum_univ_four] <;> norm_num

/-- Product channel `W_{1/4}^m` on vectors of length `m`. -/
private noncomputable def Wm (m : ℕ) (x u : Fin m → Fin 4) : ℝ :=
  ∏ i : Fin m, w1 (x i) (u i)

private lemma Wm_pos (m : ℕ) (x u : Fin m → Fin 4) : 0 < Wm m x u :=
  Finset.prod_pos fun i _ => w1_pos (x i) (u i)

private lemma sum_Wm (m : ℕ) (x : Fin m → Fin 4) : ∑ u : Fin m → Fin 4, Wm m x u = 1 := by
  dsimp only [Wm]
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => sum_w1 (x i)

/-- Prefix Hamming distance between `x, u : Fin m → Fin 4`. -/
private def hdist (m : ℕ) (x u : Fin m → Fin 4) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => x i ≠ u i)).card

private lemma Wm_eq_pow_hdist (m : ℕ) (x u : Fin m → Fin 4) :
    Wm m x u = ((3 : ℝ) / 4) ^ m * ((9 : ℝ) ^ (hdist m x u))⁻¹ := by
  have h1 : ∀ i : Fin m, w1 (x i) (u i) = ((3 : ℝ) / 4) * (if x i ≠ u i then (9 : ℝ)⁻¹ else 1) := by
    intro i; dsimp only [w1]
    by_cases h : x i = u i
    · simp [h]
    · simp [h]; norm_num
  dsimp only [Wm]
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← Finset.prod_filter, Finset.prod_const, inv_pow]
  rfl

/-- Mean and variance of `hdist m x U` under `U ~ W_{1/4}^m(· | x)`, proved by induction on `m`. -/
private lemma mean_var_hdist : ∀ (m : ℕ) (x : Fin m → Fin 4),
    (∑ u : Fin m → Fin 4, Wm m x u * (hdist m x u : ℝ) = (m : ℝ) / 4) ∧
    (∑ u : Fin m → Fin 4, Wm m x u * ((hdist m x u : ℝ) - (m : ℝ) / 4) ^ 2 = 3 * (m : ℝ) / 16)
  | 0, x => by
    constructor
    · simp [Wm, hdist]
    · simp [Wm, hdist]
  | m + 1, x => by
    let x' : Fin m → Fin 4 := fun i => x i.succ
    obtain ⟨hmean, hvar⟩ := mean_var_hdist m x'
    let e : (Fin (m + 1) → Fin 4) ≃ Fin 4 × (Fin m → Fin 4) := Fin.consEquiv (fun _ => Fin 4) |>.symm
    have hWm_cons : ∀ (a : Fin 4) (u' : Fin m → Fin 4),
        Wm (m + 1) x (Fin.cons a u') = w1 (x 0) a * Wm m x' u' := by
      intro a u'
      simp [Wm, Fin.prod_univ_succ, x']
    have hdist_cons : ∀ (a : Fin 4) (u' : Fin m → Fin 4),
        (hdist (m + 1) x (Fin.cons a u') : ℝ) =
          (if x 0 ≠ a then (1 : ℝ) else 0) + (hdist m x' u' : ℝ) := by
      intro a u'
      have hnat : hdist (m + 1) x (Fin.cons a u') =
          (if x 0 ≠ a then 1 else 0) + hdist m x' u' := by
        simp only [hdist, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Fin.sum_univ_succ]
        simp [x']
      exact_mod_cast hnat
    have hsum_equiv : ∀ f : (Fin (m + 1) → Fin 4) → ℝ,
        ∑ u : Fin (m + 1) → Fin 4, f u =
          ∑ a : Fin 4, ∑ u' : Fin m → Fin 4, f (Fin.cons a u') := by
      intro f
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e f (fun p => f (Fin.cons p.1 p.2)) fun u => ?_
      congr 1
      have hinv := (Fin.consEquiv (fun _ : Fin (m + 1) => Fin 4)).apply_symm_apply u
      exact hinv.symm
    constructor
    · rw [hsum_equiv]
      simp_rw [hWm_cons, hdist_cons]
      calc ∑ a : Fin 4, ∑ u' : Fin m → Fin 4,
              w1 (x 0) a * Wm m x' u' *
                ((if x 0 ≠ a then (1 : ℝ) else 0) + (hdist m x' u' : ℝ))
          = (∑ a : Fin 4, w1 (x 0) a * (if x 0 ≠ a then (1 : ℝ) else 0)) *
              (∑ u' : Fin m → Fin 4, Wm m x' u') +
            (∑ a : Fin 4, w1 (x 0) a) *
              (∑ u' : Fin m → Fin 4, Wm m x' u' * (hdist m x' u' : ℝ)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u' _ => by ring
        _ = 1 / 4 * 1 + 1 * ((m : ℝ) / 4) := by
            rw [sum_w1_neq, sum_Wm, sum_w1, hmean]
        _ = ((m + 1 : ℕ) : ℝ) / 4 := by push_cast; ring
    · rw [hsum_equiv]
      simp_rw [hWm_cons, hdist_cons]
      have hshift : ∀ (a : Fin 4) (u' : Fin m → Fin 4),
          ((if x 0 ≠ a then (1 : ℝ) else 0) + (hdist m x' u' : ℝ) - ((m + 1 : ℕ) : ℝ) / 4) ^ 2 =
            ((if x 0 ≠ a then (1 : ℝ) else 0) - 1 / 4) ^ 2 +
            2 * ((if x 0 ≠ a then (1 : ℝ) else 0) - 1 / 4) * ((hdist m x' u' : ℝ) - (m : ℝ) / 4) +
            ((hdist m x' u' : ℝ) - (m : ℝ) / 4) ^ 2 := by
        intro a u'; push_cast; ring
      simp_rw [hshift]
      have hzero_a : ∑ a : Fin 4, w1 (x 0) a * ((if x 0 ≠ a then (1 : ℝ) else 0) - 1 / 4) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [sum_w1_neq, sum_w1]; norm_num
      calc ∑ a : Fin 4, ∑ u' : Fin m → Fin 4,
              w1 (x 0) a * Wm m x' u' *
                (((if x 0 ≠ a then (1 : ℝ) else 0) - 1 / 4) ^ 2 +
                 2 * ((if x 0 ≠ a then (1 : ℝ) else 0) - 1 / 4) * ((hdist m x' u' : ℝ) - (m : ℝ) / 4) +
                 ((hdist m x' u' : ℝ) - (m : ℝ) / 4) ^ 2)
          = (∑ a : Fin 4, w1 (x 0) a * ((if x 0 ≠ a then (1 : ℝ) else 0) - 1 / 4) ^ 2) *
              (∑ u' : Fin m → Fin 4, Wm m x' u') +
            2 * (∑ a : Fin 4, w1 (x 0) a * ((if x 0 ≠ a then (1 : ℝ) else 0) - 1 / 4)) *
              (∑ u' : Fin m → Fin 4, Wm m x' u' * ((hdist m x' u' : ℝ) - (m : ℝ) / 4)) +
            (∑ a : Fin 4, w1 (x 0) a) *
              (∑ u' : Fin m → Fin 4, Wm m x' u' * ((hdist m x' u' : ℝ) - (m : ℝ) / 4) ^ 2) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · congr 1
              · rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun u' _ => by ring
              · have h2mul :
                    (2 : ℝ) * (∑ a : Fin 4, w1 (x 0) a * ((if x 0 ≠ a then (1 : ℝ) else 0) - 1 / 4)) =
                      ∑ a : Fin 4, 2 * (w1 (x 0) a * ((if x 0 ≠ a then (1 : ℝ) else 0) - 1 / 4)) :=
                  Finset.mul_sum _ _ _
                rw [h2mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun u' _ => by ring
            · rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u' _ => by ring
        _ = (3 / 16) * 1 + 2 * 0 * _ + 1 * (3 * (m : ℝ) / 16) := by
            rw [sum_w1_sq_diff, sum_Wm, hzero_a, sum_w1, hvar]
        _ = 3 * ((m + 1 : ℕ) : ℝ) / 16 := by push_cast; ring

/-- Chebyshev tail bound: `Pr[hdist m x U < (249/1000) m] ≤ 187500 / m`. -/
private lemma chebyshev_low_hdist {m : ℕ} (hm : 0 < m) (x : Fin m → Fin 4) :
    (∑ u : Fin m → Fin 4, if (hdist m x u : ℝ) < (249 : ℝ) / 1000 * m then Wm m x u else 0) ≤
      187500 / (m : ℝ) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hvar := (mean_var_hdist m x).2
  have hpt : ∀ u : Fin m → Fin 4,
      (if (hdist m x u : ℝ) < (249 : ℝ) / 1000 * m then Wm m x u else 0) *
        ((m : ℝ) / 1000) ^ 2 ≤
      Wm m x u * ((hdist m x u : ℝ) - (m : ℝ) / 4) ^ 2 := by
    intro u
    have hW := (Wm_pos m x u).le
    split_ifs with h
    · refine mul_le_mul_of_nonneg_left ?_ hW
      have hdiff : (m : ℝ) / 1000 ≤ (m : ℝ) / 4 - (hdist m x u : ℝ) := by linarith
      nlinarith
    · rw [zero_mul]
      exact mul_nonneg hW (sq_nonneg _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun u _ => hpt u
  rw [← Finset.sum_mul, hvar] at hsum
  have hsqpos : (0 : ℝ) < ((m : ℝ) / 1000) ^ 2 := by positivity
  calc (∑ u : Fin m → Fin 4, if (hdist m x u : ℝ) < (249 : ℝ) / 1000 * m then Wm m x u else 0)
      ≤ (3 * (m : ℝ) / 16) / ((m : ℝ) / 1000) ^ 2 := (le_div_iff₀ hsqpos).2 hsum
    _ = 187500 / (m : ℝ) := by field_simp [hmR.ne']; ring

/-- Prefix projection `Fin n → Fin 4` to `Fin m → Fin 4` for `m ≤ n`. -/
private def pref {n m : ℕ} (hmn : m ≤ n) (x : Fin n → Fin 4) : Fin m → Fin 4 :=
  fun i => x ⟨i.1, lt_of_lt_of_le i.2 hmn⟩

/-- Output distribution `P(U = u)` of passing `X ~ Unif(C)` through `W_{1/4}^m` on the prefix. -/
private noncomputable def pU {n m : ℕ} (hmn : m ≤ n) (C : Finset (Fin n → Fin 4))
    (u : Fin m → Fin 4) : ℝ :=
  (∑ x ∈ C, Wm m (pref hmn x) u) / (C.card : ℝ)

private lemma pU_pos {n m : ℕ} (hmn : m ≤ n) {C : Finset (Fin n → Fin 4)} (hne : C.Nonempty)
    (u : Fin m → Fin 4) : 0 < pU hmn C u := by
  dsimp only [pU]
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  exact div_pos (Finset.sum_pos (fun x _ => Wm_pos m (pref hmn x) u) hne) hCpos

/-- Posterior probability `P(X = x | U = u)`. -/
private noncomputable def post {n m : ℕ} (hmn : m ≤ n) (C : Finset (Fin n → Fin 4))
    (x : Fin n → Fin 4) (u : Fin m → Fin 4) : ℝ :=
  Wm m (pref hmn x) u / ((C.card : ℝ) * pU hmn C u)

private lemma post_pos {n m : ℕ} (hmn : m ≤ n) {C : Finset (Fin n → Fin 4)} (hne : C.Nonempty)
    (x : Fin n → Fin 4) (u : Fin m → Fin 4) : 0 < post hmn C x u := by
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  exact div_pos (Wm_pos m (pref hmn x) u) (mul_pos hCpos (pU_pos hmn hne u))

private lemma sum_post {n m : ℕ} (hmn : m ≤ n) {C : Finset (Fin n → Fin 4)} (hne : C.Nonempty)
    (u : Fin m → Fin 4) : ∑ x ∈ C, post hmn C x u = 1 := by
  dsimp only [post, pU]
  have hCpos : (C.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have hSpos : (∑ x ∈ C, Wm m (pref hmn x) u) ≠ 0 :=
    (Finset.sum_pos (fun x _ => Wm_pos m (pref hmn x) u) hne).ne'
  rw [← Finset.sum_div, mul_div_cancel₀ _ hCpos, div_self hSpos]

private lemma post_le_one {n m : ℕ} (hmn : m ≤ n) {C : Finset (Fin n → Fin 4)} (hne : C.Nonempty)
    {x : Fin n → Fin 4} (hx : x ∈ C) (u : Fin m → Fin 4) : post hmn C x u ≤ 1 := by
  rw [← sum_post hmn hne u]
  exact Finset.single_le_sum (fun y _ => (post_pos hmn hne y u).le) hx

/-- Posterior-resampling joint law `P(X = x, Y = y) = ∑_u P(U = u) P(X = x | U = u) P(Y = y | U = u)`. -/
private noncomputable def pXY {n m : ℕ} (hmn : m ≤ n) (C : Finset (Fin n → Fin 4))
    (x y : Fin n → Fin 4) : ℝ :=
  ∑ u : Fin m → Fin 4, pU hmn C u * post hmn C x u * post hmn C y u

private lemma pXY_nonneg {n m : ℕ} (hmn : m ≤ n) {C : Finset (Fin n → Fin 4)} (hne : C.Nonempty)
    (x y : Fin n → Fin 4) : 0 ≤ pXY hmn C x y :=
  Finset.sum_nonneg fun u _ =>
    mul_nonneg (mul_nonneg (pU_pos hmn hne u).le (post_pos hmn hne x u).le)
      (post_pos hmn hne y u).le

private lemma pXY_symm {n m : ℕ} (hmn : m ≤ n) (C : Finset (Fin n → Fin 4))
    (x y : Fin n → Fin 4) : pXY hmn C x y = pXY hmn C y x := by
  dsimp only [pXY]
  refine Finset.sum_congr rfl fun u _ => by ring

private lemma pXY_marginal {n m : ℕ} (hmn : m ≤ n) {C : Finset (Fin n → Fin 4)} (hne : C.Nonempty)
    (x : Fin n → Fin 4) : ∑ y ∈ C, pXY hmn C x y = 1 / (C.card : ℝ) := by
  dsimp only [pXY]
  rw [Finset.sum_comm]
  have hinner : ∀ u : Fin m → Fin 4,
      ∑ y ∈ C, pU hmn C u * post hmn C x u * post hmn C y u = Wm m (pref hmn x) u / (C.card : ℝ) := by
    intro u
    rw [← Finset.mul_sum, sum_post hmn hne u, mul_one]
    dsimp only [post]
    have hpU : pU hmn C u ≠ 0 := (pU_pos hmn hne u).ne'
    have hCne : (C.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    field_simp [hpU, hCne]
  rw [Finset.sum_congr rfl fun u _ => hinner u, ← Finset.sum_div, sum_Wm]

/-- Master collision upper bound: if `C` is a code with `m = (39*n)/100`, `n ≥ 10^9`,
    and `log2 |C| / n > 314 / 1000`, then `Pr[X = Y] = ∑_{x ∈ C} pXY(x, x) ≤ 3 / 1000`. -/
private lemma sum_diag_pXY_le {n : ℕ} (hn : 1000000000 ≤ n)
    {C : Finset (Fin n → Fin 4)} (hne : C.Nonempty)
    (hrate : (314 : ℝ) / 1000 < log2 (C.card : ℝ) / (n : ℝ)) :
    let m := 39 * n / 100
    have hmn : m ≤ n := by omega
    ∑ x ∈ C, pXY hmn C x x ≤ 3 / 1000 := by
  intro m hmn
  have hm_pos : 0 < m := by omega
  have hm_ge : (187500000 : ℝ) ≤ (m : ℝ) := by
    have : 187500000 ≤ m := by omega
    exact_mod_cast this
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- Step 1: Bound `4^m * Wm(x, u) / |C| ≤ 10^(-6)` on typical `u` (`hdist ≥ 249/1000 * m`).
  have hW_ratio : ∀ (x : Fin n → Fin 4) (u : Fin m → Fin 4),
      (249 : ℝ) / 1000 * m ≤ (hdist m (pref hmn x) u : ℝ) →
      (4 : ℝ) ^ m * Wm m (pref hmn x) u / (C.card : ℝ) ≤ 1 / 1000000 := by
    intro x u hd
    -- Compare logarithms (using `log 3 ≤ (16/10) * log 2` from `3^10 ≤ 2^16`, zero big powers!):
    have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog3_le : Real.log 3 ≤ (16 : ℝ) / 10 * Real.log 2 := by
      have h1 : Real.log ((3 : ℝ) ^ 10) ≤ Real.log ((2 : ℝ) ^ 16) :=
        Real.log_le_log (by positivity) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      linarith
    have hlog10_6 : Real.log 1000000 ≤ 20 * Real.log 2 := by
      have h1 : Real.log (1000000 : ℝ) ≤ Real.log ((2 : ℝ) ^ 20) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h1
      push_cast at h1
      exact h1
    have hWpos : 0 < (4 : ℝ) ^ m * Wm m (pref hmn x) u :=
      mul_pos (by positivity) (Wm_pos m (pref hmn x) u)
    have hlogW : Real.log ((4 : ℝ) ^ m * Wm m (pref hmn x) u) ≤
        (502 : ℝ) / 1000 * (m : ℝ) * Real.log 3 := by
      have h1 : (4 : ℝ) ^ m * Wm m (pref hmn x) u =
          (3 : ℝ) ^ m / ((3 : ℝ) ^ (2 * hdist m (pref hmn x) u)) := by
        rw [Wm_eq_pow_hdist, div_pow, ← mul_assoc, mul_div_cancel₀ _ (by positivity),
          div_eq_mul_inv]
        congr 2
        have h9 : (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
        rw [h9, ← pow_mul]
      rw [h1, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have h3pos : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      push_cast
      nlinarith
    have hm_ub : (m : ℝ) ≤ (39 : ℝ) / 100 * (n : ℝ) := by
      have : 100 * m ≤ 39 * n := by omega
      have hR : (100 * m : ℝ) ≤ 39 * (n : ℝ) := by exact_mod_cast this
      linarith
    have hlogC : (314 : ℝ) / 1000 * (n : ℝ) * Real.log 2 < Real.log (C.card : ℝ) := by
      have hlt : (314 : ℝ) / 1000 * (n : ℝ) < log2 (C.card : ℝ) := (lt_div_iff₀ hnR).1 hrate
      exact (lt_div_iff₀ hlog2pos).1 hlt
    have hn_ge : (1000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_final :
        Real.log ((4 : ℝ) ^ m * Wm m (pref hmn x) u / (C.card : ℝ)) ≤
          Real.log ((1 : ℝ) / 1000000) := by
      rw [Real.log_div hWpos.ne' hCpos.ne', Real.log_div one_ne_zero (by norm_num),
        Real.log_one, zero_sub]
      have h3pos : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hA : (502 : ℝ) / 1000 * (m : ℝ) * Real.log 3 ≤
          (502 : ℝ) / 1000 * ((39 : ℝ) / 100 * (n : ℝ)) * ((16 : ℝ) / 10 * Real.log 2) := by
        have h1 : (502 : ℝ) / 1000 * (m : ℝ) ≤ (502 : ℝ) / 1000 * ((39 : ℝ) / 100 * (n : ℝ)) := by
          linarith
        exact mul_le_mul h1 hlog3_le h3pos (by positivity)
      nlinarith
    exact (Real.log_le_log_iff (div_pos hWpos hCpos) (by norm_num)).1 hlog_final
  -- Step 2: Rewrite `pXY x x` as `(1/|C|) ∑_u Wm(x, u) * post(x, u)` and split into 3 regions.
  have hdiag : ∀ x ∈ C,
      pXY hmn C x x = (∑ u : Fin m → Fin 4, Wm m (pref hmn x) u * post hmn C x u) / (C.card : ℝ) := by
    intro x _
    dsimp only [pXY]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [post]
    have hpU : pU hmn C u ≠ 0 := (pU_pos hmn hne u).ne'
    field_simp [hpU, hCpos.ne']
  rw [Finset.sum_congr rfl hdiag, ← Finset.sum_div]
  -- Split each term `Wm(x, u) * post(x, u)` into:
  -- (A) `hdist < 249/1000 * m` -> bounded by `Wm(x, u)`
  -- (B) `hdist ≥ 249/1000 * m ∧ post < 1/1000` -> bounded by `(1/1000) * Wm(x, u)`
  -- (C) `hdist ≥ 249/1000 * m ∧ post ≥ 1/1000` -> bounded by `1000 * post(x, u) * ((10^-6 * |C|) / 4^m)`
  have hterm_split : ∀ x ∈ C, ∀ u : Fin m → Fin 4,
      Wm m (pref hmn x) u * post hmn C x u ≤
        (if (hdist m (pref hmn x) u : ℝ) < (249 : ℝ) / 1000 * m then Wm m (pref hmn x) u else 0) +
        (1 / 1000) * Wm m (pref hmn x) u +
        (1 / 1000) * ((C.card : ℝ) / (4 : ℝ) ^ m) * post hmn C x u := by
    intro x hx u
    have hW := (Wm_pos m (pref hmn x) u).le
    have hP0 := (post_pos hmn hne x u).le
    have hP1 := post_le_one hmn hne hx u
    by_cases hd : (hdist m (pref hmn x) u : ℝ) < (249 : ℝ) / 1000 * m
    · rw [if_pos hd]
      have h1 : Wm m (pref hmn x) u * post hmn C x u ≤ Wm m (pref hmn x) u :=
        mul_le_of_le_one_right hW hP1
      have h2 : 0 ≤ (1 / 1000 : ℝ) * Wm m (pref hmn x) u := by positivity
      have h3 : 0 ≤ (1 / 1000 : ℝ) * ((C.card : ℝ) / (4 : ℝ) ^ m) * post hmn C x u := by positivity
      linarith
    · rw [if_neg hd]
      push Not at hd
      by_cases hp : post hmn C x u < 1 / 1000
      · have h1 : Wm m (pref hmn x) u * post hmn C x u ≤ (1 / 1000) * Wm m (pref hmn x) u := by
          nlinarith
        have h3 : 0 ≤ (1 / 1000 : ℝ) * ((C.card : ℝ) / (4 : ℝ) ^ m) * post hmn C x u := by positivity
        linarith
      · push Not at hp
        have hr := hW_ratio x u hd
        have hW_le : Wm m (pref hmn x) u ≤ (1 / 1000000) * ((C.card : ℝ) / (4 : ℝ) ^ m) := by
          have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
          have h1 := (div_le_iff₀ hCpos).1 hr
          rw [mul_div_assoc', le_div_iff₀ h4pos]
          linarith
        have h1 : Wm m (pref hmn x) u * post hmn C x u ≤
            (1 / 1000) * ((C.card : ℝ) / (4 : ℝ) ^ m) * post hmn C x u := by
          calc Wm m (pref hmn x) u * post hmn C x u
              ≤ Wm m (pref hmn x) u * 1 := mul_le_mul_of_nonneg_left hP1 hW
            _ = Wm m (pref hmn x) u := mul_one _
            _ ≤ (1 / 1000000) * ((C.card : ℝ) / (4 : ℝ) ^ m) := hW_le
            _ = (1 / 1000) * ((C.card : ℝ) / (4 : ℝ) ^ m) * (1 / 1000) := by ring
            _ ≤ (1 / 1000) * ((C.card : ℝ) / (4 : ℝ) ^ m) * post hmn C x u :=
                mul_le_mul_of_nonneg_left hp (by positivity)
        have h2 : 0 ≤ (1 / 1000 : ℝ) * Wm m (pref hmn x) u := by positivity
        linarith
  have hsum_all :=
    Finset.sum_le_sum (s := C) fun x hx =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m → Fin 4))) fun u _ => hterm_split x hx u
  simp only [Finset.sum_add_distrib] at hsum_all
  -- Bound the three double sums!
  have hS1 : (∑ x ∈ C, ∑ u : Fin m → Fin 4,
      if (hdist m (pref hmn x) u : ℝ) < (249 : ℝ) / 1000 * m then Wm m (pref hmn x) u else 0) ≤
      (C.card : ℝ) * (1 / 1000) := by
    calc _ ≤ ∑ _x ∈ C, (187500 / (m : ℝ)) :=
          Finset.sum_le_sum fun x _ => chebyshev_low_hdist hm_pos (pref hmn x)
      _ = (C.card : ℝ) * (187500 / (m : ℝ)) := by simp [Finset.sum_const]
      _ ≤ (C.card : ℝ) * (1 / 1000) := by
          refine mul_le_mul_of_nonneg_left ?_ hCpos.le
          rw [div_le_div_iff₀ (by exact_mod_cast hm_pos) (by norm_num : (0 : ℝ) < 1000)]
          linarith
  have hS2 : (∑ x ∈ C, ∑ u : Fin m → Fin 4, (1 / 1000 : ℝ) * Wm m (pref hmn x) u) =
      (C.card : ℝ) * (1 / 1000) := by
    simp only [← Finset.mul_sum, sum_Wm, Finset.sum_const, nsmul_eq_mul]
    ring
  have hS3 : (∑ x ∈ C, ∑ u : Fin m → Fin 4,
      (1 / 1000 : ℝ) * ((C.card : ℝ) / (4 : ℝ) ^ m) * post hmn C x u) =
      (C.card : ℝ) * (1 / 1000) := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_post hmn hne, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Fintype.card_fin, Finset.prod_const, nsmul_eq_mul]
    have h4ne : ((4 : ℝ) ^ m) ≠ 0 := by positivity
    push_cast
    field_simp [h4ne]
  rw [div_le_iff₀ hCpos]
  linarith

/-! ### Section 5: Coordinate Identity + Conditional Cauchy–Schwarz -/

/-- Exact algebraic identity on a single coordinate with symmetric joint law `P` and marginals `p`. -/
private lemma coord_identity (p : Fin 4 → ℝ) (P : Fin 4 → Fin 4 → ℝ)
    (hsym : ∀ a b, P a b = P b a) (hmarg : ∀ a, ∑ b : Fin 4, P a b = p a) :
    (∑ a : Fin 4, ∑ b : Fin 4, if a ≠ b then P a b * (1 - p a - p b) else 0) =
      ∑ a : Fin 4, (p a - P a a) * (1 - 2 * p a) := by
  have hsum_off : ∀ a : Fin 4, (∑ b : Fin 4, if a ≠ b then P a b else 0) = p a - P a a := by
    intro a
    have h1 := hmarg a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h1
    have h2 : (∑ b : Fin 4, if a ≠ b then P a b else 0) = ∑ b ∈ Finset.univ.erase a, P a b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_neg (not_not.2 rfl), zero_add]
      refine Finset.sum_congr rfl fun b hb => if_pos (Ne.symm (Finset.mem_erase.1 hb).1)
    linarith
  have hsplit : ∀ a b : Fin 4,
      (if a ≠ b then P a b * (1 - p a - p b) else 0) =
        (if a ≠ b then P a b else 0) - p a * (if a ≠ b then P a b else 0) -
          p b * (if a ≠ b then P a b else 0) := by
    intro a b; split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hterm1 : (∑ a : Fin 4, ∑ b : Fin 4, if a ≠ b then P a b else 0) =
      ∑ a : Fin 4, (p a - P a a) := Finset.sum_congr rfl fun a _ => hsum_off a
  have hterm2 : (∑ a : Fin 4, ∑ b : Fin 4, p a * (if a ≠ b then P a b else 0)) =
      ∑ a : Fin 4, p a * (p a - P a a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, hsum_off a]
  have hterm3 : (∑ a : Fin 4, ∑ b : Fin 4, p b * (if a ≠ b then P a b else 0)) =
      ∑ b : Fin 4, p b * (p b - P b b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have : (∑ a : Fin 4, if a ≠ b then P a b else 0) = ∑ a : Fin 4, if b ≠ a then P b a else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : a = b
      · simp [h]
      · simp [h, Ne.symm h, hsym a b]
    rw [this, hsum_off b]
  rw [hterm1, hterm2, hterm3]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- Marginal symbol distribution on coordinate `i` of `C`. -/
private noncomputable def colFreq {n : ℕ} (C : Finset (Fin n → Fin 4)) (i : Fin n) (a : Fin 4) : ℝ :=
  ((C.filter (fun x => x i = a)).card : ℝ) / (C.card : ℝ)

private lemma colFreq_nonneg {n : ℕ} (C : Finset (Fin n → Fin 4)) (i : Fin n) (a : Fin 4) :
    0 ≤ colFreq C i a := by dsimp only [colFreq]; positivity

private lemma sum_colFreq {n : ℕ} {C : Finset (Fin n → Fin 4)} (hne : C.Nonempty) (i : Fin n) :
    ∑ a : Fin 4, colFreq C i a = 1 := by
  dsimp only [colFreq]
  rw [← Finset.sum_div]
  have hnat : ∑ a : Fin 4, (C.filter (fun x => x i = a)).card = C.card :=
    (Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (x i))).symm
  have hCne : (C.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  rw [show (∑ a : Fin 4, ((C.filter (fun x => x i = a)).card : ℝ)) = (C.card : ℝ) by exact_mod_cast hnat]
  exact div_self hCne

/-- Joint coordinate distribution `P_i(a, b) = Pr[X_i = a, Y_i = b]` under `pXY`. -/
private noncomputable def coordJoint {n m : ℕ} (hmn : m ≤ n) (C : Finset (Fin n → Fin 4))
    (i : Fin n) (a b : Fin 4) : ℝ :=
  ∑ x ∈ C.filter (fun x => x i = a), ∑ y ∈ C.filter (fun y => y i = b), pXY hmn C x y

private lemma coordJoint_diag_eq {n m : ℕ} (hmn : m ≤ n) (C : Finset (Fin n → Fin 4))
    (i : Fin n) (a : Fin 4) :
    coordJoint hmn C i a a =
      ∑ u : Fin m → Fin 4,
        pU hmn C u * (∑ x ∈ C.filter (fun x => x i = a), post hmn C x u) ^ 2 := by
  dsimp only [coordJoint, pXY]
  rw [Finset.sum_comm]
  have h1 : ∀ x ∈ C.filter (fun x => x i = a),
      ∑ y ∈ C.filter (fun y => y i = a), ∑ u : Fin m → Fin 4,
        pU hmn C u * post hmn C x u * post hmn C y u =
      ∑ u : Fin m → Fin 4,
        pU hmn C u * post hmn C x u * (∑ y ∈ C.filter (fun y => y i = a), post hmn C y u) := by
    intro x _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sq, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- Unconditioned Jensen lower bound: `P_i(a, a) ≥ p_{i, a}^2` on EVERY coordinate `i`. -/
private lemma coordJoint_diag_ge_sq {n m : ℕ} (hmn : m ≤ n) {C : Finset (Fin n → Fin 4)}
    (hne : C.Nonempty) (i : Fin n) (a : Fin 4) :
    (colFreq C i a) ^ 2 ≤ coordJoint hmn C i a a := by
  rw [coordJoint_diag_eq]
  have hWsum : ∑ u : Fin m → Fin 4, pU hmn C u = 1 := by
    dsimp only [pU]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [sum_Wm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hCne : (C.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    exact div_self hCne
  have hmean :
      ∑ u : Fin m → Fin 4, pU hmn C u * (∑ x ∈ C.filter (fun x => x i = a), post hmn C x u) =
        colFreq C i a := by
    have hCne : (C.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    have hterm : ∀ u : Fin m → Fin 4,
        pU hmn C u * (∑ x ∈ C.filter (fun x => x i = a), post hmn C x u) =
          (∑ x ∈ C.filter (fun x => x i = a), Wm m (pref hmn x) u) / (C.card : ℝ) := by
      intro u
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [post]
      have hpU : pU hmn C u ≠ 0 := (pU_pos hmn hne u).ne'
      field_simp [hpU, hCne]
    rw [Finset.sum_congr rfl fun u _ => hterm u, ← Finset.sum_div, Finset.sum_comm]
    simp only [sum_Wm, Finset.sum_const, nsmul_eq_mul, mul_one, colFreq]
  have hcs := weighted_sq_sum_le Finset.univ (pU hmn C)
    (fun u => ∑ x ∈ C.filter (fun x => x i = a), post hmn C x u)
    (fun u _ => (pU_pos hmn hne u).le)
  rw [hmean, hWsum, one_mul] at hcs
  exact hcs

/-- Prefix-coordinate conditional Cauchy–Schwarz lower bound: for `i < m`,
    `P_i(a, a) ≥ Q_sep(p_{i, a})`. -/
private lemma coordJoint_diag_ge_Qsep {n m : ℕ} (hmn : m ≤ n) {C : Finset (Fin n → Fin 4)}
    (hne : C.Nonempty) (i : Fin n) (him : i.1 < m) (a : Fin 4) :
    Qsep (colFreq C i a) ≤ coordJoint hmn C i a a := by
  classical
  let j : Fin m := ⟨i.1, him⟩
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  -- Step 1: Group the sum over `u : Fin m → Fin 4` by `u j = v` and apply weighted Cauchy–Schwarz!
  rw [coordJoint_diag_eq]
  have hgroup :
      (∑ u : Fin m → Fin 4,
          pU hmn C u * (∑ x ∈ C.filter (fun x => x i = a), post hmn C x u) ^ 2) =
        ∑ v : Fin 4, ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin 4 => u j = v),
          pU hmn C u * (∑ x ∈ C.filter (fun x => x i = a), post hmn C x u) ^ 2 := by
    exact (Finset.sum_fiberwise_of_maps_to (fun u _ => Finset.mem_univ (u j)) _).symm
  rw [hgroup]
  -- Exact marginal of `(X_i, U_j)` when `u j = v`:
  have hWm_fiber : ∀ (x : Fin n → Fin 4) (v : Fin 4),
      (∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin 4 => u j = v), Wm m (pref hmn x) u) =
        w1 (x i) v := by
    intro x v
    -- Sum over all `u` with `u j = v` splits off factor `j`!
    let f : Fin m → Fin 4 → ℝ := fun k s =>
      if k = j then (if s = v then w1 (pref hmn x k) s else 0) else w1 (pref hmn x k) s
    have hprod_sum :
        ∑ u : Fin m → Fin 4, ∏ k : Fin m, f k (u k) = ∏ k : Fin m, ∑ s : Fin 4, f k s :=
      (Fintype.prod_sum f).symm
    have hlhs :
        (∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin 4 => u j = v), Wm m (pref hmn x) u) =
          ∑ u : Fin m → Fin 4, ∏ k : Fin m, f k (u k) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases huj : u j = v
      · rw [if_pos huj]
        dsimp only [Wm]
        refine Finset.prod_congr rfl fun k _ => ?_
        by_cases hk : k = j
        · subst hk; simp [f, huj]
        · simp [f, hk]
      · rw [if_neg huj]
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp [f, huj]
    rw [hlhs, hprod_sum]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have hterm_j : ∑ s : Fin 4, f j s = w1 (x i) v := by
      have : ∀ s : Fin 4, f j s = if s = v then w1 (x i) s else 0 := by
        intro s; simp [f, pref, j]
      simp_rw [this]
      simp
    have hterm_other : ∀ k ∈ Finset.univ.erase j, ∑ s : Fin 4, f k s = 1 := by
      intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
      have : ∀ s : Fin 4, f k s = w1 (pref hmn x k) s := fun s => by simp [f, hkj]
      simp_rw [this]
      exact sum_w1 _
    rw [hterm_j, Finset.prod_eq_one hterm_other, mul_one]
  -- Compute `q_v := ∑_{u : u j = v} pU(u) = (1 + 8 * colFreq C i v) / 12`!
  have hqv : ∀ v : Fin 4,
      (∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin 4 => u j = v), pU hmn C u) =
        (1 + 8 * colFreq C i v) / 12 := by
    intro v
    dsimp only [pU]
    rw [← Finset.sum_div, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun x _ => hWm_fiber x v]
    have hsplit : ∀ x ∈ C, w1 (x i) v = (1 / 12 : ℝ) + (2 / 3 : ℝ) * (if x i = v then 1 else 0) := by
      intro x _; dsimp only [w1]; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_boole]
    dsimp only [colFreq]
    field_simp [hCpos.ne']
    ring
  -- Compute numerator `∑_{u : u j = v} pU(u) * ∑_{x_i = a} post(x, u) = colFreq C i a * w1 a v`!
  have hnum : ∀ v : Fin 4,
      (∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin 4 => u j = v),
        pU hmn C u * (∑ x ∈ C.filter (fun x => x i = a), post hmn C x u)) =
      colFreq C i a * w1 a v := by
    intro v
    have hterm : ∀ u : Fin m → Fin 4,
        pU hmn C u * (∑ x ∈ C.filter (fun x => x i = a), post hmn C x u) =
          (∑ x ∈ C.filter (fun x => x i = a), Wm m (pref hmn x) u) / (C.card : ℝ) := by
      intro u
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [post]
      have hpU : pU hmn C u ≠ 0 := (pU_pos hmn hne u).ne'
      field_simp [hpU, hCpos.ne']
    rw [Finset.sum_congr rfl fun u _ => hterm u, ← Finset.sum_div, Finset.sum_comm]
    have hfilt : ∀ x ∈ C.filter (fun x => x i = a),
        (∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin 4 => u j = v), Wm m (pref hmn x) u) =
          w1 a v := by
      intro x hx
      rw [hWm_fiber x v, (Finset.mem_filter.1 hx).2]
    rw [Finset.sum_congr rfl hfilt, Finset.sum_const, nsmul_eq_mul, colFreq]
    ring
  -- Apply weighted Cauchy–Schwarz on each fiber `u j = v`!
  have hfiber_lb : ∀ v : Fin 4,
      (colFreq C i a * w1 a v) ^ 2 / ((1 + 8 * colFreq C i v) / 12) ≤
        ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin 4 => u j = v),
          pU hmn C u * (∑ x ∈ C.filter (fun x => x i = a), post hmn C x u) ^ 2 := by
    intro v
    have hqpos : 0 < (1 + 8 * colFreq C i v) / 12 := by
      have := colFreq_nonneg C i v; linarith
    have hcs := weighted_sq_sum_le
      (Finset.univ.filter (fun u : Fin m → Fin 4 => u j = v))
      (pU hmn C)
      (fun u => ∑ x ∈ C.filter (fun x => x i = a), post hmn C x u)
      (fun u _ => (pU_pos hmn hne u).le)
    rw [hqv v, hnum v] at hcs
    exact (div_le_iff₀ hqpos).2 (hcs.trans_eq (mul_comm _ _))
  -- Step 2: Apply Engel's inequality on the 3 terms `v ≠ a` to pass from `Q(p, 1/4; a)` to `Q_sep(p_a)`!
  have hstep1 :
      (∑ v : Fin 4, (colFreq C i a * w1 a v) ^ 2 / ((1 + 8 * colFreq C i v) / 12)) ≤
        ∑ v : Fin 4, ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin 4 => u j = v),
          pU hmn C u * (∑ x ∈ C.filter (fun x => x i = a), post hmn C x u) ^ 2 :=
    Finset.sum_le_sum fun v _ => hfiber_lb v
  refine le_trans ?_ hstep1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hdiag_term :
      (colFreq C i a * w1 a a) ^ 2 / ((1 + 8 * colFreq C i a) / 12) =
        ((colFreq C i a) ^ 2 / 12) * (81 / (1 + 8 * colFreq C i a)) := by
    have hd : (1 + 8 * colFreq C i a : ℝ) ≠ 0 := by linarith [colFreq_nonneg C i a]
    simp only [w1, ↓reduceIte]
    field_simp [hd]; ring
  have hoff_term : ∀ v ∈ Finset.univ.erase a,
      (colFreq C i a * w1 a v) ^ 2 / ((1 + 8 * colFreq C i v) / 12) =
        ((colFreq C i a) ^ 2 / 12) * (1 ^ 2 / (1 + 8 * colFreq C i v)) := by
    intro v hv
    have hva : a ≠ v := Ne.symm (Finset.mem_erase.1 hv).1
    have hd : (1 + 8 * colFreq C i v : ℝ) ≠ 0 := by linarith [colFreq_nonneg C i v]
    simp only [w1, if_neg hva]
    field_simp [hd]
  rw [hdiag_term, Finset.sum_congr rfl hoff_term, ← Finset.mul_sum, ← mul_add]
  dsimp only [Qsep]
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
  -- Engel's inequality on `Finset.univ.erase a` (cardinality 3) with `a_v = 1`, `b_v = 1 + 8 * p_v`!
  have hsum_b : ∑ v ∈ Finset.univ.erase a, (1 + 8 * colFreq C i v) = 11 - 8 * colFreq C i a := by
    have h1 := sum_colFreq hne i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hc3 : (((4 - 1 : ℕ) : ℝ) * 1) = 3 := by norm_num
    rw [hc3]
    linarith
  have hBpos : 0 < ∑ v ∈ Finset.univ.erase a, (1 + 8 * colFreq C i v) :=
    Finset.sum_pos (fun v _ => by linarith [colFreq_nonneg C i v])
      (Finset.card_pos.1 (by simp))
  have heng := engel_sum_div_le (Finset.univ.erase a) (fun _ => (1 : ℝ))
    (fun v => 1 + 8 * colFreq C i v) (fun v _ => by linarith [colFreq_nonneg C i v]) hBpos
  have hnum3 : (∑ _v ∈ Finset.univ.erase a, (1 : ℝ)) ^ 2 = 9 := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_fin]
    norm_num
  rw [hnum3, hsum_b] at heng
  exact heng

/-- Combined Hansel + channel-coupling inequality for any 4-hash code `C` with `|C| ≥ 3`. -/
private lemma hansel_channel_bound {n m : ℕ} (hmn : m ≤ n) {C : Finset (Fin n → Fin 4)}
    (hC : IsFourHashCode n C) (hcard : 3 ≤ C.card) :
    (1 - ∑ x ∈ C, pXY hmn C x x) * ((C.card - 2 : ℝ) / C.card) * log2 (C.card - 2 : ℝ) ≤
      (5 / 24 : ℝ) * m + (3 / 8 : ℝ) * (n - m : ℝ) := by
  classical
  have hne : C.Nonempty := Finset.card_pos.1 (by omega)
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  -- Step 1: Total mass of `pXY` is 1, so `∑_{x ≠ y} pXY(x, y) = 1 - ∑_x pXY(x, x)`.
  have htot : ∑ x ∈ C, ∑ y ∈ C, pXY hmn C x y = 1 := by
    simp only [pXY_marginal hmn hne, Finset.sum_const, nsmul_eq_mul]
    field_simp [hCpos.ne']
  have hneq_sum :
      (∑ x ∈ C, ∑ y ∈ C, if x ≠ y then pXY hmn C x y else 0) = 1 - ∑ x ∈ C, pXY hmn C x x := by
    have hsplit : ∀ x ∈ C,
        (∑ y ∈ C, pXY hmn C x y) = pXY hmn C x x + ∑ y ∈ C, if x ≠ y then pXY hmn C x y else 0 := by
      intro x hx
      rw [← Finset.add_sum_erase _ _ hx]
      congr 1
      rw [← Finset.add_sum_erase _ _ hx, if_neg (not_not.2 rfl), zero_add]
      refine Finset.sum_congr rfl fun y hy => (if_pos (Ne.symm (Finset.mem_erase.1 hy).1)).symm
    have h1 := Finset.sum_congr rfl hsplit
    rw [Finset.sum_add_distrib, htot] at h1
    linarith
  -- Step 2: Average `hansel_fourHash` over `(x, y) ∈ C × C` weighted by `pXY(x, y)`.
  have havg :
      (1 - ∑ x ∈ C, pXY hmn C x x) * ((C.card - 2 : ℝ) / C.card) * log2 (C.card - 2 : ℝ) ≤
        ∑ i : Fin n, ∑ x ∈ C, ∑ y ∈ C,
          pXY hmn C x y *
            (if x i ≠ y i then
              ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card
             else 0) := by
    have hpair : ∀ x ∈ C, ∀ y ∈ C,
        (if x ≠ y then pXY hmn C x y else 0) * (((C.card - 2 : ℝ) / C.card) * log2 (C.card - 2 : ℝ)) ≤
          pXY hmn C x y * ∑ i : Fin n,
            if x i ≠ y i then
              ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card
            else 0 := by
      intro x hx y hy
      by_cases hxy : x ≠ y
      · rw [if_pos hxy]
        exact mul_le_mul_of_nonneg_left (hansel_fourHash hC hcard hx hy hxy) (pXY_nonneg hmn hne x y)
      · rw [if_neg hxy, zero_mul]
        exact mul_nonneg (pXY_nonneg hmn hne x y) (Finset.sum_nonneg fun i _ => by
          split_ifs <;> positivity)
    have hsum := Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpair x hx y hy
    simp only [← Finset.sum_mul, hneq_sum] at hsum
    rw [mul_assoc]
    refine hsum.trans_eq ?_
    simp_rw [Finset.mul_sum]
    have h1 : ∀ x ∈ C,
        (∑ y ∈ C, ∑ i : Fin n,
          pXY hmn C x y *
            (if x i ≠ y i then
              ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card
             else 0)) =
        ∑ i : Fin n, ∑ y ∈ C,
          pXY hmn C x y *
            (if x i ≠ y i then
              ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card
             else 0) := fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  -- Step 3: Rewrite each coordinate `i` in terms of `coordJoint` and `colFreq`, then bound!
  have hcoord : ∀ i : Fin n,
      (∑ x ∈ C, ∑ y ∈ C,
          pXY hmn C x y *
            (if x i ≠ y i then
              ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card
             else 0)) ≤
        if i.1 < m then (5 : ℝ) / 24 else (3 : ℝ) / 8 := by
    intro i
    -- Express the `(x, y)` sum by grouping on `(x i, y i) = (a, b)`:
    have hfreq_comp : ∀ a b : Fin 4, a ≠ b →
        ((C.filter (fun z => z i ≠ a ∧ z i ≠ b)).card : ℝ) / C.card =
          1 - colFreq C i a - colFreq C i b := by
      intro a b hab
      have hdisj : Disjoint (C.filter (fun z => z i = a)) (C.filter (fun z => z i = b)) := by
        refine Finset.disjoint_left.2 fun z hza hzb => hab ?_
        exact (Finset.mem_filter.1 hza).2.symm.trans (Finset.mem_filter.1 hzb).2
      have hcard_eq :
          (C.filter (fun z => z i ≠ a ∧ z i ≠ b)).card +
            (C.filter (fun z => z i = a)).card + (C.filter (fun z => z i = b)).card = C.card := by
        have hunion :
            (C.filter (fun z => z i ≠ a ∧ z i ≠ b)) ∪
              ((C.filter (fun z => z i = a)) ∪ (C.filter (fun z => z i = b))) = C := by
          ext z; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hz
            by_cases h1 : z i = a
            · right; left; exact ⟨hz, h1⟩
            · by_cases h2 : z i = b
              · right; right; exact ⟨hz, h2⟩
              · left; exact ⟨hz, h1, h2⟩
        have hdisj2 : Disjoint (C.filter (fun z => z i ≠ a ∧ z i ≠ b))
            ((C.filter (fun z => z i = a)) ∪ (C.filter (fun z => z i = b))) := by
          refine Finset.disjoint_left.2 fun z h1 h2 => ?_
          simp only [Finset.mem_filter, Finset.mem_union] at h1 h2
          rcases h2 with ⟨_, hza⟩ | ⟨_, hzb⟩
          · exact h1.2.1 hza
          · exact h1.2.2 hzb
        have := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj] at this
        omega
      have hR : ((C.filter (fun z => z i ≠ a ∧ z i ≠ b)).card : ℝ) +
          ((C.filter (fun z => z i = a)).card : ℝ) +
          ((C.filter (fun z => z i = b)).card : ℝ) = (C.card : ℝ) := by exact_mod_cast hcard_eq
      dsimp only [colFreq]
      field_simp [hCpos.ne']
      linarith
    have hgroup_ab :
        (∑ x ∈ C, ∑ y ∈ C,
            pXY hmn C x y *
              (if x i ≠ y i then
                ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card
               else 0)) =
          ∑ a : Fin 4, ∑ b : Fin 4,
            if a ≠ b then coordJoint hmn C i a b * (1 - colFreq C i a - colFreq C i b) else 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := C) (t := (Finset.univ : Finset (Fin 4)))
        (g := fun x => x i) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hy_fib : ∀ x ∈ C.filter (fun x => x i = a),
          (∑ y ∈ C, pXY hmn C x y *
              (if x i ≠ y i then
                ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card
               else 0)) =
            ∑ b : Fin 4, ∑ y ∈ C.filter (fun y => y i = b),
              pXY hmn C x y *
                (if a ≠ b then (1 - colFreq C i a - colFreq C i b) else 0) := by
        intro x hx
        have hxi : x i = a := (Finset.mem_filter.1 hx).2
        rw [← Finset.sum_fiberwise_of_maps_to (s := C) (t := (Finset.univ : Finset (Fin 4)))
          (g := fun y => y i) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y hy => ?_
        have hyi : y i = b := (Finset.mem_filter.1 hy).2
        rw [hxi, hyi]
        by_cases hab : a ≠ b
        · rw [if_pos hab, if_pos hab, hfreq_comp a b hab]
        · rw [if_neg hab, if_neg hab]
      rw [Finset.sum_congr rfl hy_fib, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a ≠ b
      · rw [if_pos hab, if_pos hab]
        simp only [← Finset.sum_mul, coordJoint]
      · simp [hab]
    rw [hgroup_ab]
    -- Apply `coord_identity`!
    have hsym_j : ∀ a b : Fin 4, coordJoint hmn C i a b = coordJoint hmn C i b a := by
      intro a b; dsimp only [coordJoint]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => pXY_symm hmn C x y
    have hmarg_j : ∀ a : Fin 4, ∑ b : Fin 4, coordJoint hmn C i a b = colFreq C i a := by
      intro a; dsimp only [coordJoint]
      rw [Finset.sum_comm]
      have hinner : ∀ x ∈ C.filter (fun x => x i = a),
          (∑ b : Fin 4, ∑ y ∈ C.filter (fun y => y i = b), pXY hmn C x y) = 1 / (C.card : ℝ) := by
        intro x _
        rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
        exact pXY_marginal hmn hne x
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, colFreq]
      ring
    rw [coord_identity (colFreq C i) (coordJoint hmn C i) hsym_j hmarg_j]
    have hdiag_le : ∀ a : Fin 4, coordJoint hmn C i a a ≤ colFreq C i a := by
      intro a
      rw [← hmarg_j a]
      exact Finset.single_le_sum (fun b _ =>
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => pXY_nonneg hmn hne x y)
        (Finset.mem_univ a)
    by_cases him : i.1 < m
    · rw [if_pos him]
      refine le_trans (Finset.sum_le_sum fun a _ => ?_)
        (psi_quarter_le (colFreq C i) (colFreq_nonneg C i) (sum_colFreq hne i))
      by_cases ha : colFreq C i a ≤ 1 / 2
      · rw [if_pos ha]
        have hq := coordJoint_diag_ge_Qsep hmn hne i him a
        nlinarith
      · rw [if_neg ha]
        have hle := hdiag_le a
        nlinarith
    · rw [if_neg him]
      refine le_trans (Finset.sum_le_sum fun a _ => ?_)
        (psi_three_quarters_le (colFreq C i) (colFreq_nonneg C i) (sum_colFreq hne i))
      by_cases ha : colFreq C i a ≤ 1 / 2
      · rw [if_pos ha]
        have hq := coordJoint_diag_ge_sq hmn hne i a
        have : (colFreq C i a - (colFreq C i a) ^ 2) * (1 - 2 * colFreq C i a) =
            colFreq C i a * (1 - colFreq C i a) * (1 - 2 * colFreq C i a) := by ring
        nlinarith
      · rw [if_neg ha]
        have hle := hdiag_le a
        nlinarith
  -- Sum the coordinate bounds over `i : Fin n`: `m` prefix coords + `n - m` suffix coords!
  refine havg.trans ((Finset.sum_le_sum fun i _ => hcoord i).trans_eq ?_)
  have hcount_lt : (Finset.univ.filter (fun i : Fin n => i.1 < m)).card = m := by
    let e : Fin m ↪ Fin n := ⟨fun k => ⟨k.1, lt_of_lt_of_le k.2 hmn⟩, fun a b h => by
      exact Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hmap : Finset.univ.map e = Finset.univ.filter (fun i : Fin n => i.1 < m) := by
      ext i
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, e]
      constructor
      · rintro ⟨k, rfl⟩; exact k.2
      · intro hi; exact ⟨⟨i.1, hi⟩, rfl⟩
    rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcount_ge : (Finset.univ.filter (fun i : Fin n => ¬ i.1 < m)).card = n - m := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => i.1 < m)
    rw [hcount_lt, Finset.card_univ, Fintype.card_fin] at hadd
    omega
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcount_lt, hcount_ge, nsmul_eq_mul,
    nsmul_eq_mul, Nat.cast_sub hmn]
  ring

/-! ### Section 6: Final Eventual Rate Bound and Main Theorem -/

/-- Eventual upper bound: every nonempty 4-hash code of length `n ≥ 10^9` has rate `≤ 314 / 1000`. -/
private lemma rate_le_314_1000 {n : ℕ} (hn : 1000000000 ≤ n)
    {C : Finset (Fin n → Fin 4)} (hne : C.Nonempty) (hC : IsFourHashCode n C) :
    log2 (C.card : ℝ) / (n : ℝ) ≤ 314 / 1000 := by
  by_contra hgt
  push Not at hgt
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- From `log2 |C| > (314/1000) n ≥ 314000000`, deduce `|C| ≥ 4000`.
  have hlog_big : (314 : ℝ) / 1000 * n < log2 (C.card : ℝ) := (lt_div_iff₀ hnR).1 hgt
  have hcard_ge_4000 : (4000 : ℝ) ≤ C.card := by
    have h1 : Real.log 4000 < Real.log (C.card : ℝ) := by
      have h2 : (4000 : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num
      have h3 : Real.log 4000 ≤ 12 * Real.log 2 := by
        calc Real.log 4000 ≤ Real.log ((2 : ℝ) ^ 12) := Real.log_le_log (by norm_num) h2
          _ = 12 * Real.log 2 := by rw [Real.log_pow]; norm_num
      have h4 : (12 : ℝ) < (314 : ℝ) / 1000 * n := by
        have : (1000000000 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have h5 : (314 : ℝ) / 1000 * n * Real.log 2 < Real.log (C.card : ℝ) :=
        (lt_div_iff₀ hlog2pos).1 hlog_big
      nlinarith
    exact (Real.log_lt_log_iff (by norm_num) hCpos).1 h1 |>.le
  have hcard_ge_3 : 3 ≤ C.card := by
    have : (3 : ℝ) ≤ C.card := by linarith
    exact_mod_cast this
  -- Apply `hansel_channel_bound` and `sum_diag_pXY_le` with `m = 39 * n / 100`.
  let m := 39 * n / 100
  have hmn : m ≤ n := by omega
  have hhansel := hansel_channel_bound hmn hC hcard_ge_3
  have hcoll : ∑ x ∈ C, pXY hmn C x x ≤ 3 / 1000 := sum_diag_pXY_le hn hne hgt
  -- Lower bound LHS:
  have h1_coll : (997 : ℝ) / 1000 ≤ 1 - ∑ x ∈ C, pXY hmn C x x := by linarith
  have hfrac_M : (999 : ℝ) / 1000 ≤ ((C.card : ℝ) - 2) / C.card := by
    rw [le_div_iff₀ hCpos]; linarith
  have hlog_M2 : (314 : ℝ) / 1000 * n - 1 ≤ log2 ((C.card : ℝ) - 2) := by
    have hhalf : (C.card : ℝ) / 2 ≤ (C.card : ℝ) - 2 := by linarith
    have hlog_half : log2 (C.card : ℝ) - 1 ≤ log2 ((C.card : ℝ) - 2) := by
      have hdiv : log2 ((C.card : ℝ) / 2) = log2 (C.card : ℝ) - 1 := by
        simp only [log2]
        rw [Real.log_div hCpos.ne' (by norm_num), sub_div, div_self hlog2pos.ne']
      rw [← hdiv]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hhalf) hlog2pos.le
    linarith
  have hlog_M2_nn : (0 : ℝ) ≤ (314 : ℝ) / 1000 * n - 1 := by
    have : (1000000000 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlhs_lb :
      ((997 : ℝ) / 1000) * ((999 : ℝ) / 1000) * ((314 : ℝ) / 1000 * n - 1) ≤
        (1 - ∑ x ∈ C, pXY hmn C x x) * ((C.card - 2 : ℝ) / C.card) * log2 (C.card - 2 : ℝ) := by
    have hprod : ((997 : ℝ) / 1000) * ((999 : ℝ) / 1000) ≤
        (1 - ∑ x ∈ C, pXY hmn C x x) * ((C.card - 2 : ℝ) / C.card) :=
      mul_le_mul h1_coll hfrac_M (by norm_num) (by linarith)
    exact mul_le_mul hprod hlog_M2 hlog_M2_nn (by linarith)
  -- Upper bound RHS using `39 * n < 100 * (m + 1)`:
  have hm_lb : (39 : ℝ) / 100 * n - 1 ≤ (m : ℝ) := by
    have : 39 * n ≤ 100 * m + 99 := by omega
    have hR : (39 * n : ℝ) ≤ 100 * (m : ℝ) + 99 := by exact_mod_cast this
    linarith
  have hrhs_ub : (5 / 24 : ℝ) * m + (3 / 8 : ℝ) * ((n : ℝ) - m) ≤ (31 : ℝ) / 100 * n + 1 / 6 := by
    linarith
  -- Contradiction: `0.997 * 0.999 * (0.314 n - 1) > 0.31 n + 1/6` for `n ≥ 10^9`!
  have hn_big : (1000000000 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- **Main Theorem.** The zero-error list-of-3 capacity of the `4/3` channel (perfect 4-hashing
    rate) satisfies `R₄ ≤ 314 / 1000 < 6 / 19`, strictly improving the Dalai–Guruswami–Radhakrishnan
    (2020) bound `6 / 19`. -/
theorem proof : InfoTheory.Problems.PerfectHashingFourCapacity.Statement := by
  have hmem : (314 : ℝ) / 1000 ∈
      InfoTheory.Known.Certificates.PerfectHashingFourCapacity.capSet :=
    ⟨1000000000, by norm_num, fun n hn C hne hC => rate_le_314_1000 hn hne hC⟩
  have hle : fourHashRate ≤ (314 : ℝ) / 1000 :=
    csInf_le InfoTheory.Known.Certificates.PerfectHashingFourCapacity.capSet_bddBelow hmem
  exact lt_of_le_of_lt hle (by norm_num)

end InfoTheory.Solutions.PerfectHashingFourCapacity
