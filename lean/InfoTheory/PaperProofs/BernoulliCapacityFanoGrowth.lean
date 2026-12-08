import InfoTheory.Known.Certificates.BernoulliCapacityPriorAtoms
import InfoTheory.Known.Entropy
import Mathlib.RingTheory.Polynomial.Bernstein

/-!
# Fano lower bound on the capacity and atom count of the binomial channel

For the `n`-sample Bernoulli channel `Θ ↦ Bin(n, Θ)` of
`InfoTheory.Problems.BernoulliCapacityPriorAtoms`, we prove (kernel-checked):

* `binom_variance` — `∑ₛ P(S = s | θ) (s - nθ)² = nθ(1 - θ)` (from Mathlib's Bernstein variance);
* `binomChannelCapacity_ge_fano` — for all `1 ≤ m` and `1 ≤ n`,
  `C_n ≥ (1 - m²/n) log₂ m - 1` (bits), witnessed by the uniform prior on the `m` bin midpoints
  `(2j+1)/(2m)`, the bin decoder `s ↦ ⌊ms/n⌋`, Chebyshev and Fano;
* `capacity_le_log2_card_of_achieves` — every capacity-achieving `k`-atom prior has
  `C_n ≤ log₂ k`;
* `cube_le_of_achieves` — every capacity-achieving `k`-atom prior with `4m² ≤ n`, `1 ≤ m`
  satisfies `m³ ≤ 16 k⁴`;
* `pow_three_le_of_achieves` — every capacity-achieving `k`-atom prior for `n ≥ 4` satisfies
  `n³ ≤ 2²⁰ k⁸`, i.e. `k ≥ n^{3/8} / 2^{5/2}`;
* `pow_three_le_minAtoms` — the same bound for `binomCapacityMinAtoms n` whenever an achieving
  finite prior exists.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BernoulliCapacityFanoGrowth

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.BernoulliCapacityPriorAtoms
open InfoTheory.Known.Certificates.BernoulliCapacityPriorAtoms

/-! ### 1. Binomial variance -/

theorem binom_variance (n : ℕ) (θ : ℝ) :
    ∑ s : Fin (n + 1), binomProb n θ s * ((s : ℝ) - n * θ) ^ 2 = n * θ * (1 - θ) := by
  have h := congrArg (Polynomial.eval θ) (bernsteinPolynomial.variance ℝ n)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
    nsmul_eq_mul, bernsteinPolynomial, Polynomial.eval_one] at h
  unfold binomProb
  rw [Fin.sum_univ_eq_sum_range (fun s => (Nat.choose n s : ℝ) * θ ^ s * (1 - θ) ^ (n - s) *
    ((s : ℝ) - n * θ) ^ 2), ← h]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-! ### 2. The bin-midpoint prior and its decoder -/

/-- Midpoint atoms `(2j + 1) / (2m)`. -/
noncomputable def midAtoms (m : ℕ) (j : Fin m) : ℝ := (2 * (j : ℝ) + 1) / (2 * m)

lemma midAtoms_mem (m : ℕ) : ∀ j : Fin m, 0 ≤ midAtoms m j ∧ midAtoms m j ≤ 1 := by
  intro j
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt j.2)
  have hj : (j : ℝ) + 1 ≤ m := by exact_mod_cast j.2
  unfold midAtoms
  constructor
  · positivity
  · rw [div_le_one (by positivity)]
    linarith

/-- Bin decoder `s ↦ min (⌊m s / n⌋) (m - 1)`. -/
def binDecoder (n m : ℕ) (hm : 1 ≤ m) (s : Fin (n + 1)) : Fin m :=
  ⟨min (m * s.1 / n) (m - 1), by omega⟩

lemma binDecoder_eq (n m : ℕ) (hm : 1 ≤ m) (s : Fin (n + 1)) (j : Fin m)
    (hlo : j.1 * n ≤ m * s.1) (hhi : m * s.1 < (j.1 + 1) * n) :
    binDecoder n m hm s = j := by
  apply Fin.ext
  simp only [binDecoder]
  have hdiv : m * s.1 / n = j.1 := Nat.div_eq_of_lt_le hlo hhi
  rw [hdiv]
  have := j.2
  omega

/-- If the bin decoder errs at atom `j`, the count is at least `n / (2m)` from its mean. -/
lemma sq_ge_of_ne (n m : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (s : Fin (n + 1)) (j : Fin m)
    (hne : binDecoder n m hm s ≠ j) :
    ((n : ℝ) / (2 * m)) ^ 2 ≤ ((s : ℝ) - n * midAtoms m j) ^ 2 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ((s : ℝ) - n * midAtoms m j) = (2 * m * s - (2 * j + 1) * n) / (2 * m) := by
    unfold midAtoms; field_simp
  rw [key, div_pow, div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hcase : m * s.1 < j.1 * n ∨ (j.1 + 1) * n ≤ m * s.1 := by
    by_contra hc
    push Not at hc
    exact hne (binDecoder_eq n m hm s j hc.1 hc.2)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  rcases hcase with h | h
  · have h' : (m : ℝ) * s ≤ j * n := by exact_mod_cast h.le
    nlinarith
  · have h' : ((j : ℝ) + 1) * n ≤ m * s := by exact_mod_cast h
    nlinarith

/-- Chebyshev: the bin decoder errs at atom `j` with probability at most `m² / n`. -/
lemma err_le (n m : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (j : Fin m) :
    ∑ s : Fin (n + 1), (if binDecoder n m hm s ≠ j then binomProb n (midAtoms m j) s else 0)
      ≤ (m : ℝ) ^ 2 / n := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h0, h1⟩ := midAtoms_mem m j
  set θ := midAtoms m j
  set c : ℝ := ((n : ℝ) / (2 * m)) ^ 2
  have hc : 0 < c := by positivity
  have hpt : ∀ s : Fin (n + 1),
      (if binDecoder n m hm s ≠ j then binomProb n θ s else 0)
        ≤ binomProb n θ s * ((s : ℝ) - n * θ) ^ 2 / c := by
    intro s
    have hb := binomProb_nonneg n h0 h1 s
    split_ifs with hne
    · rw [le_div_iff₀ hc]
      exact mul_le_mul_of_nonneg_left (sq_ge_of_ne n m hm hn s j hne) hb
    · positivity
  calc _ ≤ ∑ s : Fin (n + 1), binomProb n θ s * ((s : ℝ) - n * θ) ^ 2 / c :=
        Finset.sum_le_sum fun s _ => hpt s
    _ = n * θ * (1 - θ) / c := by rw [← Finset.sum_div, binom_variance]
    _ ≤ (n / 4) / c := by
        apply div_le_div_of_nonneg_right _ hc.le
        have : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
        nlinarith
    _ = (m : ℝ) ^ 2 / n := by
        simp only [c]; field_simp; ring

/-! ### 3. Fano lower bound on the capacity -/

lemma bddAbove_capacitySet (n : ℕ) :
    BddAbove { v : ℝ | ∃ (k : ℕ) (atoms : Fin k → ℝ) (hatoms : ∀ j, 0 ≤ atoms j ∧ atoms j ≤ 1)
      (w : ProbDist (Fin k)), v = binomMI n atoms hatoms w } := by
  refine ⟨log2 ((n : ℝ) + 1), ?_⟩
  rintro v ⟨k, atoms, hatoms, w, rfl⟩
  exact binomMI_le_log2 n atoms hatoms w

lemma shannonEntropy_binomJoint_fst (n : ℕ) {k : ℕ} (atoms : Fin k → ℝ)
    (hatoms : ∀ j, 0 ≤ atoms j ∧ atoms j ≤ 1) (w : ProbDist (Fin k)) :
    shannonEntropy (binomJoint n atoms hatoms w).fst = shannonEntropy w := by
  unfold shannonEntropy
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  change ∑ s : Fin (n + 1), w.pmf j * binomProb n (atoms j) s = w.pmf j
  rw [← Finset.mul_sum, binomProb_sum_one, mul_one]

/-- Fano lower bound: the uniform prior on the `m` bin midpoints carries at least
`(1 - m²/n) log₂ m - 1` bits through `Bin(n, ·)`. -/
theorem binomMI_ge_fano (n m : ℕ) [NeZero m] (hn : 1 ≤ n) :
    (1 - (m : ℝ) ^ 2 / n) * log2 m - 1 ≤
      binomMI n (midAtoms m) (midAtoms_mem m) ProbDist.uniform := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  set P := binomJoint n (midAtoms m) (midAtoms_mem m) (ProbDist.uniform : ProbDist (Fin m))
  set g := binDecoder n m hm
  have hfano := fano_inequality_card P g
  have hHfst : shannonEntropy P.fst = log2 m := by
    rw [shannonEntropy_binomJoint_fst, InfoTheory.Known.shannonEntropy_uniform, Fintype.card_fin]
  have hpe0 := estErrorProb_nonneg P g
  have hpe1 := estErrorProb_le_one P g
  have hh := InfoTheory.Known.binaryEntropy_le_one hpe0 hpe1
  have hpe : estErrorProb P g ≤ (m : ℝ) ^ 2 / n := by
    unfold estErrorProb
    rw [Fintype.sum_prod_type]
    calc _ = ∑ j : Fin m, (1 / (m : ℝ)) * ∑ s : Fin (n + 1),
            (if binDecoder n m hm s ≠ j then binomProb n (midAtoms m j) s else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases h : binDecoder n m hm s = j
          · simp [h, g]
          · simp [h, g, P, binomJoint, ProbDist.uniform]
      _ ≤ ∑ _j : Fin m, (1 / (m : ℝ)) * ((m : ℝ) ^ 2 / n) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (err_le n m hm hn j) (by positivity)
      _ = (m : ℝ) ^ 2 / n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hlog : 0 ≤ log2 (m : ℝ) := by
    unfold log2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (Real.log_nonneg (by norm_num))
  have hMI : binomMI n (midAtoms m) (midAtoms_mem m) ProbDist.uniform =
      shannonEntropy P.fst - condEntropy P := by
    unfold binomMI mutualInfo condEntropy; ring
  rw [hMI, hHfst]
  rw [Fintype.card_fin] at hfano
  have : estErrorProb P g * log2 m ≤ (m : ℝ) ^ 2 / n * log2 m :=
    mul_le_mul_of_nonneg_right hpe hlog
  nlinarith

/-- `C_n ≥ (1 - m²/n) log₂ m - 1` bits for all `1 ≤ m` and `1 ≤ n`. -/
theorem binomChannelCapacity_ge_fano (n m : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (1 - (m : ℝ) ^ 2 / n) * log2 m - 1 ≤ binomChannelCapacity n := by
  have : NeZero m := ⟨by omega⟩
  exact le_trans (binomMI_ge_fano n m hn)
    (le_csSup (bddAbove_capacitySet n) ⟨m, midAtoms m, midAtoms_mem m, ProbDist.uniform, rfl⟩)

/-! ### 4. From capacity to atom counts -/

/-- A capacity-achieving prior with `k` atoms has `C_n ≤ log₂ k`. -/
theorem capacity_le_log2_card_of_achieves (n : ℕ) {k : ℕ} (atoms : Fin k → ℝ)
    (hatoms : ∀ j, 0 ≤ atoms j ∧ atoms j ≤ 1) (w : ProbDist (Fin k))
    (hach : binomMI n atoms hatoms w = binomChannelCapacity n) :
    binomChannelCapacity n ≤ log2 k := by
  have hk : k ≠ 0 := by
    rintro rfl
    have hsum := w.sum_one
    simp at hsum
  have : NeZero k := ⟨hk⟩
  rw [← hach]
  have h1 := mutualInfo_le_shannonEntropy_fst (binomJoint n atoms hatoms w)
  have h2 := shannonEntropy_le_log2_card (binomJoint n atoms hatoms w).fst
  rw [Fintype.card_fin] at h2
  exact le_trans h1 h2

/-- If `1 ≤ m` and `4m² ≤ n`, every capacity-achieving `k`-atom prior has `m³ ≤ 16 k⁴`. -/
theorem cube_le_of_achieves (n m : ℕ) (hm : 1 ≤ m) (hmn : 4 * m ^ 2 ≤ n) {k : ℕ}
    (atoms : Fin k → ℝ) (hatoms : ∀ j, 0 ≤ atoms j ∧ atoms j ≤ 1) (w : ProbDist (Fin k))
    (hach : binomMI n atoms hatoms w = binomChannelCapacity n) :
    m ^ 3 ≤ 16 * k ^ 4 := by
  have hn : 1 ≤ n := by nlinarith
  have hk : 1 ≤ k := by
    have := two_le_of_achieves_binomChannelCapacity n hn atoms hatoms w hach
    omega
  have hup := capacity_le_log2_card_of_achieves n atoms hatoms w hach
  have hlo := binomChannelCapacity_ge_fano n m hm hn
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hratio : (m : ℝ) ^ 2 / n ≤ 1 / 4 := by
    rw [div_le_iff₀ hnR]
    have : (4 * (m : ℝ) ^ 2) ≤ n := by exact_mod_cast hmn
    linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlm : 0 ≤ Real.log m := Real.log_nonneg hmR
  have hmain : 3 * Real.log m ≤ 4 * Real.log k + 4 * Real.log 2 := by
    have hcomb : (1 - (m : ℝ) ^ 2 / n) * log2 m - 1 ≤ log2 k := le_trans hlo hup
    unfold log2 at hcomb
    have hA : (3 / 4 : ℝ) * (Real.log m / Real.log 2) ≤
        (1 - (m : ℝ) ^ 2 / n) * (Real.log m / Real.log 2) := by
      apply mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hlm hlog2pos.le)
    have hB : (3 / 4 : ℝ) * (Real.log m / Real.log 2) - 1 ≤ Real.log k / Real.log 2 := by
      linarith
    have hC : (3 / 4 : ℝ) * Real.log m - Real.log 2 ≤ Real.log k := by
      have := mul_le_mul_of_nonneg_right hB hlog2pos.le
      field_simp at this
      linarith
    linarith
  have hreal : ((m : ℝ)) ^ 3 ≤ 16 * (k : ℝ) ^ 4 := by
    have hpos1 : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
    have hpos2 : (0 : ℝ) < 16 * (k : ℝ) ^ 4 := by positivity
    rw [← Real.log_le_log_iff hpos1 hpos2, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    rw [h16]
    push_cast
    linarith
  exact_mod_cast hreal

/-- For `n ≥ 4`, every capacity-achieving `k`-atom prior satisfies `n³ ≤ 2²⁰ k⁸`,
i.e. `k ≥ 2^{-5/2} n^{3/8}`. -/
theorem pow_three_le_of_achieves (n : ℕ) (hn : 4 ≤ n) {k : ℕ}
    (atoms : Fin k → ℝ) (hatoms : ∀ j, 0 ≤ atoms j ∧ atoms j ≤ 1) (w : ProbDist (Fin k))
    (hach : binomMI n atoms hatoms w = binomChannelCapacity n) :
    n ^ 3 ≤ 2 ^ 20 * k ^ 8 := by
  set r := Nat.sqrt n with hr
  have hr2 : 2 ≤ r := by rw [hr, Nat.le_sqrt]; omega
  have hrn : r * r ≤ n := Nat.sqrt_le n
  have hnr : n < (r + 1) * (r + 1) := Nat.lt_succ_sqrt n
  set m := r / 2 with hmdef
  have hm1 : 1 ≤ m := by omega
  have h2m : 2 * m ≤ r := by omega
  have hr4 : r + 1 ≤ 4 * m := by omega
  have hmn : 4 * m ^ 2 ≤ n := by nlinarith
  have hcube := cube_le_of_achieves n m hm1 hmn atoms hatoms w hach
  have hn16 : n ≤ 16 * m ^ 2 := by nlinarith
  have h1 : n ^ 3 ≤ (16 * m ^ 2) ^ 3 := Nat.pow_le_pow_left hn16 3
  have h2 : (m ^ 3) ^ 2 ≤ (16 * k ^ 4) ^ 2 := Nat.pow_le_pow_left hcube 2
  calc n ^ 3 ≤ (16 * m ^ 2) ^ 3 := h1
    _ = 4096 * (m ^ 3) ^ 2 := by ring
    _ ≤ 4096 * (16 * k ^ 4) ^ 2 := Nat.mul_le_mul_left _ h2
    _ = 2 ^ 20 * k ^ 8 := by ring

/-- The same bound for the minimum atom count `k_n`, whenever some finite prior achieves
capacity (the frozen `binomCapacityMinAtoms` is an `sInf`, which is `0` on the empty set). -/
theorem pow_three_le_minAtoms (n : ℕ) (hn : 4 ≤ n)
    (hex : ∃ (k : ℕ) (atoms : Fin k → ℝ) (hatoms : ∀ j, 0 ≤ atoms j ∧ atoms j ≤ 1)
      (w : ProbDist (Fin k)), binomMI n atoms hatoms w = binomChannelCapacity n) :
    n ^ 3 ≤ 2 ^ 20 * binomCapacityMinAtoms n ^ 8 := by
  have hne : ({ k : ℕ | ∃ (atoms : Fin k → ℝ) (hatoms : ∀ j, 0 ≤ atoms j ∧ atoms j ≤ 1)
      (w : ProbDist (Fin k)), binomMI n atoms hatoms w = binomChannelCapacity n }).Nonempty := by
    obtain ⟨k, hk⟩ := hex
    exact ⟨k, hk⟩
  obtain ⟨atoms, hatoms, w, hach⟩ := Nat.sInf_mem hne
  exact pow_three_le_of_achieves n hn atoms hatoms w hach

run_cmd do
  for result in #[``binom_variance, ``binomMI_ge_fano, ``binomChannelCapacity_ge_fano,
      ``capacity_le_log2_card_of_achieves, ``cube_le_of_achieves, ``pow_three_le_of_achieves,
      ``pow_three_le_minAtoms] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.BernoulliCapacityFanoGrowth
