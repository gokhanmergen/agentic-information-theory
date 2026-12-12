import InfoTheory.PaperProofs.GvBinaryPlotkinRate
import InfoTheory.Bridge.MrsGerber
import Mathlib.Algebra.Order.Chebyshev

/-!
# Asymptotic Elias–Bassalygo bound on the frozen binary rate object

For the exact objects of `InfoTheory.Problems.GilbertVarshamovBinary.Statement`
(`maxCodeSize 2 n d` and `asymptoticCodeRate 2 δ`) we prove:

* `card_mul_le_of_ball` (Johnson-type column count): a binary code `F` of minimum distance `d`
  inside a Hamming ball of radius `w ≤ n/2` satisfies `|F| (n d - 2 w (n - w)) ≤ n d`.
* `exists_center` (Bassalygo averaging): some radius-`w` ball contains at least
  `|C| V(n,w) / 2^n` words of `C`.
* `maxCodeSize_mul_le_elias`: the finite Elias–Bassalygo bound
  `A_2(n,d) · C(n,w) · (n d - 2 w (n - w)) ≤ 2^n · n d` for `2w ≤ n`, `2w(n-w) ≤ nd`.
* `log_choose_ge`: `n·h(w/n)·ln 2 - ln(n+1) ≤ ln C(n,w)`.
* `asymptoticCodeRate_two_le_of_lt`: `R_2(δ) ≤ 1 - h(ω')` whenever `0 < ω' < ω ≤ 1/2` and
  `2ω(1-ω) < δ ≤ 1`.
* `asymptoticCodeRate_two_le_elias`: **`R_2(δ) ≤ 1 - h((1 - √(1-2δ))/2)`** for `0 < δ < 1/2`
  (Elias–Bassalygo; MacWilliams–Sloane Ch. 17 §7 Thm 34, Bassalygo 1965).
* `elias_lt_hamming`: the Elias–Bassalygo value is strictly below the Hamming value
  `1 - h(δ/2)`.
* `gv_elias_sandwich`: `1 - h(δ) ≤ R_2(δ) ≤ 1 - h((1 - √(1-2δ))/2)` on `(0, 1/2)`.

Textbook bound; nothing here decides the open `Statement`.
-/

open scoped BigOperators Classical
open Finset

namespace InfoTheory.PaperProofs.GvBinaryEliasBassalygoRate

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.GvBinaryPlotkinRate (hammingDistVec_eq_sum rate_set_bddBelow
  log_le_two_sqrt)

/-! ### 1. Johnson-type column count inside a ball -/

/-- Indicator that `x` differs from the centre `y` at coordinate `k`. -/
noncomputable def ind {n : ℕ} (y x : Fin n → Fin 2) (k : Fin n) : ℝ :=
  if x k = y k then 0 else 1

/-- In the binary alphabet, `x` and `z` disagree at `k` iff exactly one of them disagrees
with the centre `y` at `k`. -/
theorem disagree_eq {n : ℕ} (x z y : Fin n → Fin 2) (k : Fin n) :
    (if x k = z k then (0 : ℝ) else 1) =
      ind y x k * (1 - ind y z k) + (1 - ind y x k) * ind y z k := by
  have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  unfold ind
  rcases h01 (x k) with h1 | h1 <;> rcases h01 (z k) with h2 | h2 <;>
    rcases h01 (y k) with h3 | h3 <;> simp [h1, h2, h3]

/-- The total ordered pairwise distance as a sum of column terms `2 c_k (M - c_k)`. -/
theorem sum_dist_eq {n : ℕ} (F : Finset (Fin n → Fin 2)) (y : Fin n → Fin 2) :
    (∑ x ∈ F, ∑ z ∈ F, (hammingDistVec x z : ℝ)) =
      ∑ k : Fin n, 2 * (∑ x ∈ F, ind y x k) * ((F.card : ℝ) - ∑ x ∈ F, ind y x k) := by
  simp_rw [hammingDistVec_eq_sum]
  rw [show (∑ x ∈ F, ∑ z ∈ F, ∑ k : Fin n, if x k = z k then (0 : ℝ) else 1) =
      ∑ k : Fin n, ∑ x ∈ F, ∑ z ∈ F, if x k = z k then (0 : ℝ) else 1 by
    simp_rw [Finset.sum_comm (s := F) (t := (Finset.univ : Finset (Fin n)))]]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [disagree_eq _ _ y k, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-- **Johnson-type bound in a ball.** A binary code of minimum distance `d` whose words lie
within distance `w` of a centre `y`, with `2w ≤ n`, has `|F| (n d - 2 w (n - w)) ≤ n d`. -/
theorem card_mul_le_of_ball {n d w : ℕ} (F : Finset (Fin n → Fin 2)) (y : Fin n → Fin 2)
    (hF : IsCode 2 n d F) (hw : ∀ x ∈ F, hammingDistVec x y ≤ w) (hwn : 2 * w ≤ n) :
    (F.card : ℝ) * ((n : ℝ) * d - 2 * w * (n - w)) ≤ n * d := by
  set M : ℝ := (F.card : ℝ) with hM
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hd0 : (0 : ℝ) ≤ d := by positivity
  rcases Nat.eq_zero_or_pos F.card with h0 | hpos
  · rw [hM, h0]; simp; positivity
  have hMpos : (0 : ℝ) < M := by rw [hM]; exact_mod_cast hpos
  -- lower bound on the pair-distance sum
  have hrow : ∀ x ∈ F, (M - 1) * d ≤ ∑ z ∈ F, (hammingDistVec x z : ℝ) := by
    intro x hx
    rw [← Finset.sum_erase_add F _ hx, hammingDistVec_self, Nat.cast_zero, add_zero]
    have := Finset.card_nsmul_le_sum (F.erase x) (fun z => (hammingDistVec x z : ℝ)) (d : ℝ)
      (fun z hz => by
        have hz' := Finset.mem_erase.mp hz
        exact_mod_cast hF x hx z hz'.2 (Ne.symm hz'.1))
    rw [nsmul_eq_mul, Finset.card_erase_of_mem hx, Nat.cast_sub hpos, Nat.cast_one] at this
    exact this
  have hlow : M * ((M - 1) * d) ≤ ∑ x ∈ F, ∑ z ∈ F, (hammingDistVec x z : ℝ) := by
    have := Finset.card_nsmul_le_sum F (fun x => ∑ z ∈ F, (hammingDistVec x z : ℝ)) _ hrow
    rwa [nsmul_eq_mul] at this
  -- column sums
  set c : Fin n → ℝ := fun k => ∑ x ∈ F, ind y x k with hc
  set S : ℝ := ∑ k : Fin n, c k with hS
  have hsum : (∑ x ∈ F, ∑ z ∈ F, (hammingDistVec x z : ℝ)) =
      2 * M * S - 2 * ∑ k : Fin n, c k ^ 2 := by
    rw [sum_dist_eq F y, hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hc]; ring
  have hS_eq : S = ∑ x ∈ F, (hammingDistVec x y : ℝ) := by
    rw [hS, hc]
    simp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hammingDistVec_eq_sum]; rfl
  have hS0 : 0 ≤ S := by
    rw [hS_eq]; exact Finset.sum_nonneg fun x _ => by positivity
  have hSw : S ≤ M * w := by
    rw [hS_eq]
    calc (∑ x ∈ F, (hammingDistVec x y : ℝ)) ≤ ∑ _x ∈ F, (w : ℝ) :=
          Finset.sum_le_sum fun x hx => by exact_mod_cast hw x hx
      _ = M * w := by rw [Finset.sum_const, nsmul_eq_mul]
  have hCS : S ^ 2 ≤ n * ∑ k : Fin n, c k ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := c)
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hwn' : (2 : ℝ) * w ≤ n := by exact_mod_cast hwn
  -- n · M(M-1)d ≤ n(2MS - 2Σc²) ≤ 2nMS - 2S² ≤ 2M²w(n-w)
  have h1 : (n : ℝ) * (M * ((M - 1) * d)) ≤ 2 * n * M * S - 2 * S ^ 2 := by
    have := mul_le_mul_of_nonneg_left (hlow.trans_eq hsum) hn0
    nlinarith
  have h2 : 2 * n * M * S - 2 * S ^ 2 ≤ 2 * M ^ 2 * w * (n - w) := by
    have hA : 0 ≤ M * w - S := by linarith
    have hB : 0 ≤ n * M - M * w - S := by nlinarith
    nlinarith [mul_nonneg hA hB]
  have h3 : M * ((n : ℝ) * ((M - 1) * d)) ≤ M * (2 * M * w * (n - w)) := by nlinarith
  have h4 := le_of_mul_le_mul_left h3 hMpos
  nlinarith

/-! ### 2. Bassalygo averaging -/

/-- Some radius-`w` ball contains at least `|C| V(n,w) / 2^n` words of `C`. -/
theorem exists_center {n : ℕ} (C : Finset (Fin n → Fin 2)) (w : ℕ) :
    ∃ y : Fin n → Fin 2, C.card * (∑ i ∈ Finset.range (w + 1), n.choose i) ≤
      2 ^ n * (C.filter (fun x => hammingDistVec x y ≤ w)).card := by
  have hV : ∀ x : Fin n → Fin 2,
      (∑ y : Fin n → Fin 2, if hammingDistVec x y ≤ w then 1 else 0) =
        ∑ i ∈ Finset.range (w + 1), n.choose i := by
    intro x
    rw [← Finset.card_filter]
    have := card_hammingBall (q := 2) x w
    simp only [show (2 - 1 : ℕ) = 1 from rfl, one_pow, mul_one] at this
    rw [← this]; rfl
  have htot : (∑ y : Fin n → Fin 2, (C.filter (fun x => hammingDistVec x y ≤ w)).card) =
      C.card * ∑ i ∈ Finset.range (w + 1), n.choose i := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [hV]
    rw [Finset.sum_const, smul_eq_mul]
  have hle : (∑ _y : Fin n → Fin 2, C.card * ∑ i ∈ Finset.range (w + 1), n.choose i) ≤
      ∑ y : Fin n → Fin 2, 2 ^ n * (C.filter (fun x => hammingDistVec x y ≤ w)).card := by
    have hL : (∑ _y : Fin n → Fin 2, C.card * ∑ i ∈ Finset.range (w + 1), n.choose i) =
        2 ^ n * (C.card * ∑ i ∈ Finset.range (w + 1), n.choose i) := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin]
    rw [hL, ← Finset.mul_sum, htot]
  obtain ⟨y, -, hy⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle
  exact ⟨y, hy⟩

/-! ### 3. Finite Elias–Bassalygo bound -/

/-- **Finite Elias–Bassalygo bound.** For `2w ≤ n` and `2w(n-w) ≤ nd`,
`A_2(n,d) · C(n,w) · (n d - 2 w (n - w)) ≤ 2^n · n d`. -/
theorem maxCodeSize_mul_le_elias {n d w : ℕ} (hwn : 2 * w ≤ n)
    (hgap : 2 * (w : ℝ) * (n - w) ≤ n * d) :
    (maxCodeSize 2 n d : ℝ) * (n.choose w) * ((n : ℝ) * d - 2 * w * (n - w)) ≤
      2 ^ n * ((n : ℝ) * d) := by
  obtain ⟨C, hC, hcard⟩ := exists_code_card_eq_maxCodeSize 2 n d
  obtain ⟨y, hy⟩ := exists_center C w
  set F := C.filter (fun x => hammingDistVec x y ≤ w) with hF
  have hFcode : IsCode 2 n d F := fun x hx z hz hxz =>
    hC x (Finset.mem_filter.mp hx).1 z (Finset.mem_filter.mp hz).1 hxz
  have hJ := card_mul_le_of_ball F y hFcode (fun x hx => (Finset.mem_filter.mp hx).2) hwn
  have hchoose : n.choose w ≤ ∑ i ∈ Finset.range (w + 1), n.choose i :=
    Finset.single_le_sum (f := fun i => n.choose i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self w))
  have hAV : (maxCodeSize 2 n d : ℝ) * (n.choose w) ≤ 2 ^ n * (F.card : ℝ) := by
    have h := Nat.mul_le_mul_left C.card hchoose
    have h' : C.card * n.choose w ≤ 2 ^ n * F.card := h.trans hy
    rw [← hcard]; exact_mod_cast h'
  have hg0 : 0 ≤ (n : ℝ) * d - 2 * w * (n - w) := by linarith
  calc (maxCodeSize 2 n d : ℝ) * (n.choose w) * ((n : ℝ) * d - 2 * w * (n - w))
      ≤ 2 ^ n * (F.card : ℝ) * ((n : ℝ) * d - 2 * w * (n - w)) :=
        mul_le_mul_of_nonneg_right hAV hg0
    _ = 2 ^ n * ((F.card : ℝ) * ((n : ℝ) * d - 2 * w * (n - w))) := by ring
    _ ≤ 2 ^ n * ((n : ℝ) * d) := mul_le_mul_of_nonneg_left hJ (by positivity)

/-! ### 4. Entropy lower bound on a binomial coefficient -/

/-- `K · binEntropy(r/K) - ln(K+1) ≤ ln C(K,r)` (natural logarithms). -/
theorem log_choose_ge_binEntropy {K r : ℕ} (hK : 1 ≤ K) (hr : r ≤ K) :
    (K : ℝ) * Real.binEntropy ((r : ℝ) / K) - Real.log ((K : ℝ) + 1) ≤
      Real.log (K.choose r) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hlogK : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg (by linarith)
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp; exact hlogK
  rcases hr.eq_or_lt with rfl | hrK
  · rw [div_self hKpos.ne']; simp; exact hlogK
  set q : ℝ := (r : ℝ) / K with hqdef
  have hq0 : 0 < q := div_pos (Nat.cast_pos.mpr hr0) hKpos
  have hq1 : q < 1 := (div_lt_one hKpos).mpr (Nat.cast_lt.mpr hrK)
  have hKq : (K : ℝ) * q = r := by rw [hqdef]; field_simp
  let term : ℕ → ℝ := fun j => (K.choose j : ℝ) * q ^ j * (1 - q) ^ (K - j)
  have hstep : ∀ j < K, (j + 1 : ℝ) * (1 - q) * term (j + 1) = (K - j : ℝ) * q * term j := by
    intro j hj
    dsimp [term]
    have hnat : (j + 1) * K.choose (j + 1) = (K - j) * K.choose j := by
      have := Nat.choose_succ_right_eq K j
      linarith
    have hchoose : ((j : ℝ) + 1) * (K.choose (j + 1) : ℝ) =
        ((K : ℝ) - j) * (K.choose j : ℝ) := by
      have h := congrArg (fun m : ℕ => (m : ℝ)) hnat
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj.le] at h
      exact h
    have hKsub : K - j = (K - (j + 1)) + 1 := by omega
    rw [hKsub, pow_succ (1 - q), pow_succ q]
    calc ((j : ℝ) + 1) * (1 - q) * ((K.choose (j + 1) : ℝ) * (q ^ j * q) *
            (1 - q) ^ (K - (j + 1)))
        = (((j : ℝ) + 1) * (K.choose (j + 1) : ℝ)) * q ^ j * q *
            ((1 - q) ^ (K - (j + 1)) * (1 - q)) := by ring
      _ = (((K : ℝ) - j) * (K.choose j : ℝ)) * q ^ j * q *
            ((1 - q) ^ (K - (j + 1)) * (1 - q)) := by rw [hchoose]
      _ = ((K : ℝ) - j) * q * ((K.choose j : ℝ) * q ^ j *
            ((1 - q) ^ (K - (j + 1)) * (1 - q))) := by ring
  have hterm_nn : ∀ j, 0 ≤ term j := fun j => by
    dsimp [term]; exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hq0.le _))
      (pow_nonneg (by linarith) _)
  have hinc : ∀ j < r, term j ≤ term (j + 1) := by
    intro j hj
    have hs := hstep j (lt_trans hj hrK)
    have hjr : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
    have hle : ((j : ℝ) + 1) * (1 - q) ≤ ((K : ℝ) - j) * q := by nlinarith
    have hpos : 0 < ((j : ℝ) + 1) * (1 - q) := mul_pos (by positivity) (by linarith)
    nlinarith [hterm_nn j, hterm_nn (j + 1)]
  have hdec : ∀ j, r ≤ j → j < K → term (j + 1) ≤ term j := by
    intro j hge hj
    have hs := hstep j hj
    have hrj : (r : ℝ) ≤ j := by exact_mod_cast hge
    have hle : ((K : ℝ) - j) * q ≤ ((j : ℝ) + 1) * (1 - q) := by nlinarith
    have hpos : 0 < ((j : ℝ) + 1) * (1 - q) := mul_pos (by positivity) (by linarith)
    nlinarith [hterm_nn j, hterm_nn (j + 1)]
  have hmax : ∀ j ≤ K, term j ≤ term r := by
    have hinc_chain : ∀ d a, a + d ≤ r → term a ≤ term (a + d) := by
      intro d
      induction d with
      | zero => intro a _; simp
      | succ d ih =>
        intro a hle
        exact le_trans (ih a (by omega)) (hinc (a + d) (by omega))
    have hdec_chain : ∀ d, r + d ≤ K → term (r + d) ≤ term r := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hle
        exact le_trans (hdec (r + d) (by omega) (by omega)) (ih (by omega))
    intro j hj
    by_cases h : j ≤ r
    · have := hinc_chain (r - j) j (by omega)
      rwa [show j + (r - j) = r by omega] at this
    · have := hdec_chain (j - r) (by omega)
      rwa [show r + (j - r) = j by omega] at this
  have hsum_one : ∑ j ∈ Finset.range (K + 1), term j = 1 := by
    have hbin := add_pow q (1 - q) K
    rw [add_sub_cancel, one_pow] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [term]; ring
  have hsum_le : (1 : ℝ) ≤ ((K : ℝ) + 1) * term r := by
    calc (1 : ℝ) = ∑ j ∈ Finset.range (K + 1), term j := hsum_one.symm
      _ ≤ ∑ _j ∈ Finset.range (K + 1), term r :=
          Finset.sum_le_sum fun j hj => hmax j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = ((K : ℝ) + 1) * term r := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hCpos : (0 : ℝ) < K.choose r := by exact_mod_cast Nat.choose_pos hr
  have hqr : 0 < q ^ r := pow_pos hq0 r
  have hqKr : 0 < (1 - q) ^ (K - r) := pow_pos (by linarith) _
  have hlogterm : Real.log (term r) =
      Real.log (K.choose r) - (K : ℝ) * Real.binEntropy q := by
    dsimp [term]
    rw [Real.log_mul (by positivity) hqKr.ne', Real.log_mul hCpos.ne' hqr.ne', Real.log_pow,
      Real.log_pow, Nat.cast_sub hrK.le, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.negMulLog, Real.negMulLog]
    have : (K : ℝ) - r = K * (1 - q) := by rw [mul_sub, hKq]; ring
    rw [this, ← hKq]; ring
  have hlog1 : 0 ≤ Real.log ((K : ℝ) + 1) + Real.log (term r) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_nonneg hsum_le
  rw [hlogterm] at hlog1
  linarith

/-! ### 5. Per-blocklength rate estimate -/

/-- Per-blocklength Elias–Bassalygo estimate on the normalised rate term. -/
theorem elias_term_le {δ ω' ω : ℝ} (hω'0 : 0 < ω') (hω'ω : ω' < ω) (hω : ω ≤ 1 / 2)
    (hγ : 2 * ω * (1 - ω) < δ) (hδ1 : δ ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    (hnω : 1 ≤ (ω - ω') * n) :
    (Real.log (maxCodeSize 2 n (Nat.ceil (δ * (n : ℝ))) : ℝ) / Real.log 2) / (n : ℝ)
      ≤ 1 - binaryEntropy ω' +
        (Real.log ((n : ℝ) + 1) - Real.log (δ - 2 * ω * (1 - ω))) / (n * Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hω0 : 0 < ω := lt_trans hω'0 hω'ω
  have hωω : 0 ≤ 2 * ω * (1 - ω) := by
    have : 0 ≤ 1 - ω := by linarith
    positivity
  set γ := δ - 2 * ω * (1 - ω) with hγdef
  have hγpos : 0 < γ := by rw [hγdef]; linarith
  set d := Nat.ceil (δ * (n : ℝ)) with hd
  set w := Nat.floor (ω * (n : ℝ)) with hwdef
  have hωn0 : 0 ≤ ω * n := by positivity
  have hωnh : ω * n ≤ 1 / 2 * n := mul_le_mul_of_nonneg_right hω hnpos.le
  have hw_le : (w : ℝ) ≤ ω * n := Nat.floor_le hωn0
  have hw_gt : ω * n - 1 < w := by have := Nat.lt_floor_add_one (ω * (n : ℝ)); linarith
  have hdge : δ * n ≤ d := Nat.le_ceil _
  have hδn : δ * n ≤ n := mul_le_of_le_one_left hnpos.le hδ1
  have hdn : (d : ℝ) ≤ n := by
    have : d ≤ n := Nat.ceil_le.mpr hδn
    exact_mod_cast this
  have h2w : 2 * w ≤ n := by
    have : (2 * w : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hwn : w ≤ n := by omega
  have hww : (w : ℝ) * (n - w) ≤ ω * n * (n - ω * n) := by
    have h1 : 0 ≤ ω * n - w := by linarith
    have h2 : 0 ≤ n - ω * n - w := by linarith
    have e : ω * n * (n - ω * n) - w * (n - w) = (ω * n - w) * (n - ω * n - w) := by ring
    have := mul_nonneg h1 h2
    linarith
  have hnd : (n : ℝ) * (δ * n) ≤ n * d := mul_le_mul_of_nonneg_left hdge hnpos.le
  have hgap : γ * n ^ 2 ≤ (n : ℝ) * d - 2 * w * (n - w) := by
    have e : γ * n ^ 2 = (n : ℝ) * (δ * n) - 2 * (ω * n * (n - ω * n)) := by rw [hγdef]; ring
    rw [e]; linarith
  have hgn : 0 ≤ γ * (n : ℝ) ^ 2 := by positivity
  have hgap0 : 2 * (w : ℝ) * (n - w) ≤ n * d := by linarith
  have hE := maxCodeSize_mul_le_elias (d := d) h2w hgap0
  have hA1 : (1 : ℝ) ≤ maxCodeSize 2 n d := by
    exact_mod_cast one_le_maxCodeSize (q := 2) (by norm_num) n d
  have hC1 : (1 : ℝ) ≤ n.choose w := by exact_mod_cast Nat.choose_pos hwn
  have hkey : (maxCodeSize 2 n d : ℝ) * n.choose w * γ ≤ 2 ^ n := by
    have hAC : 0 ≤ (maxCodeSize 2 n d : ℝ) * n.choose w := by positivity
    have h1 : (maxCodeSize 2 n d : ℝ) * n.choose w * (γ * n ^ 2) ≤ 2 ^ n * ((n : ℝ) * d) :=
      (mul_le_mul_of_nonneg_left hgap hAC).trans hE
    have h2 : (2 : ℝ) ^ n * ((n : ℝ) * d) ≤ 2 ^ n * n ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [sq]; exact mul_le_mul_of_nonneg_left hdn hnpos.le
    have h3 : ((maxCodeSize 2 n d : ℝ) * n.choose w * γ) * n ^ 2 ≤ 2 ^ n * n ^ 2 := by
      have e : ((maxCodeSize 2 n d : ℝ) * n.choose w * γ) * n ^ 2 =
          (maxCodeSize 2 n d : ℝ) * n.choose w * (γ * n ^ 2) := by ring
      rw [e]; exact h1.trans h2
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hlogkey : Real.log (maxCodeSize 2 n d) + Real.log (n.choose w) + Real.log γ ≤
      n * Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) hγpos.ne', ← Real.log_pow]
    exact Real.log_le_log (by positivity) hkey
  have hbin := log_choose_ge_binEntropy hn hwn
  have hwn_ge : ω' ≤ (w : ℝ) / n := by
    rw [le_div_iff₀ hnpos]
    have e : (ω - ω') * n = ω * n - ω' * n := by ring
    linarith
  have hwn_le : (w : ℝ) / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hnpos]; linarith
  have hwn0 : 0 ≤ (w : ℝ) / n := by positivity
  have hmono : binaryEntropy ω' ≤ binaryEntropy ((w : ℝ) / n) :=
    InfoTheory.Bridge.binaryEntropy_strictMonoOn.monotoneOn ⟨hω'0.le, by linarith⟩
      ⟨hwn0, hwn_le⟩ hwn_ge
  have hconv : Real.binEntropy ((w : ℝ) / n) = binaryEntropy ((w : ℝ) / n) * Real.log 2 := by
    rw [binaryEntropy_eq_binEntropy hwn0 (by linarith)]
    field_simp
  rw [hconv] at hbin
  have hmono' : (n : ℝ) * (binaryEntropy ω' * Real.log 2) ≤
      n * (binaryEntropy ((w : ℝ) / n) * Real.log 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmono hl2.le) hnpos.le
  rw [div_div, div_le_iff₀ (by positivity)]
  have hfrac : (Real.log ((n : ℝ) + 1) - Real.log γ) / (n * Real.log 2) * (Real.log 2 * n) =
      Real.log ((n : ℝ) + 1) - Real.log γ := by field_simp
  rw [add_mul, hfrac]
  have e : (1 - binaryEntropy ω') * (Real.log 2 * n) =
      n * Real.log 2 - n * (binaryEntropy ω' * Real.log 2) := by ring
  rw [e]
  linarith

/-- The error term is at most `ε` once `√n ≥ (4 - ln γ)/(ε ln 2)`. -/
theorem error_le {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    (hN : (4 - Real.log γ) / (ε * Real.log 2) ≤ Real.sqrt n) :
    (Real.log ((n : ℝ) + 1) - Real.log γ) / (n * Real.log 2) ≤ ε := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 ≤ -Real.log γ := by have := Real.log_nonpos hγ0.le hγ1; linarith
  have hsn : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
  have hlog : Real.log ((n : ℝ) + 1) ≤ 4 * Real.sqrt n := by
    have h1 := log_le_two_sqrt (x := (n : ℝ) + 1) (by positivity)
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (4 * n) := Real.sqrt_le_sqrt (by linarith)
    have h3 : Real.sqrt (4 * n) = 2 * Real.sqrt n := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    linarith
  have hεl : 0 < ε * Real.log 2 := by positivity
  have hN' : 4 - Real.log γ ≤ ε * Real.log 2 * Real.sqrt n := by
    rw [div_le_iff₀ hεl] at hN; linarith
  rw [div_le_iff₀ (by positivity)]
  have : Real.log ((n : ℝ) + 1) - Real.log γ ≤ (4 - Real.log γ) * Real.sqrt n := by
    nlinarith
  nlinarith

/-! ### 6. Asymptotic bounds -/

/-- `R_2(δ) ≤ 1 - h(ω')` whenever `0 < ω' < ω ≤ 1/2` and `2ω(1-ω) < δ ≤ 1`. -/
theorem asymptoticCodeRate_two_le_of_lt {δ ω' ω : ℝ} (hω'0 : 0 < ω') (hω'ω : ω' < ω)
    (hω : ω ≤ 1 / 2) (hγ : 2 * ω * (1 - ω) < δ) (hδ1 : δ ≤ 1) :
    asymptoticCodeRate 2 δ ≤ 1 - binaryEntropy ω' := by
  have hω0 : 0 < ω := lt_trans hω'0 hω'ω
  have hγ0 : 0 < δ - 2 * ω * (1 - ω) := by linarith
  have hγ1 : δ - 2 * ω * (1 - ω) ≤ 1 := by nlinarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt
    (((4 - Real.log (δ - 2 * ω * (1 - ω))) / (ε * Real.log 2)) ^ 2)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / (ω - ω'))
  unfold asymptoticCodeRate
  refine csInf_le (rate_set_bddBelow δ) ⟨N₁ + N₂ + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnR1 : (N₁ : ℝ) ≤ n := by exact_mod_cast (by omega : N₁ ≤ n)
  have hnR2 : (N₂ : ℝ) ≤ n := by exact_mod_cast (by omega : N₂ ≤ n)
  have hnω : 1 ≤ (ω - ω') * n := by
    have hpos : 0 < ω - ω' := by linarith
    rw [div_lt_iff₀ hpos] at hN₂; nlinarith
  have hsq : (4 - Real.log (δ - 2 * ω * (1 - ω))) / (ε * Real.log 2) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by linarith)
  have h1 := elias_term_le hω'0 hω'ω hω hγ hδ1 hn1 hnω
  have h2 := error_le hγ0 hγ1 hε hn1 hsq
  push_cast
  linarith

/-- The Elias radius `J(δ) = (1 - √(1 - 2δ))/2` solves `2J(1-J) = δ`. -/
theorem two_mul_J_one_sub {δ : ℝ} (hδ : δ ≤ 1 / 2) :
    2 * ((1 - Real.sqrt (1 - 2 * δ)) / 2) * (1 - (1 - Real.sqrt (1 - 2 * δ)) / 2) = δ := by
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - 2 * δ)
  nlinarith

/-- **Asymptotic Elias–Bassalygo bound** on the frozen object:
`R_2(δ) ≤ 1 - h((1 - √(1 - 2δ))/2)` for `0 < δ < 1/2`. -/
theorem asymptoticCodeRate_two_le_elias {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    asymptoticCodeRate 2 δ ≤ 1 - binaryEntropy ((1 - Real.sqrt (1 - 2 * δ)) / 2) := by
  have hJeq := two_mul_J_one_sub h1.le
  set s := Real.sqrt (1 - 2 * δ) with hsdef
  set J := (1 - s) / 2 with hJdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s < 1 := by
    have := Real.sqrt_lt_sqrt (by linarith : (0 : ℝ) ≤ 1 - 2 * δ) (by linarith : 1 - 2 * δ < 1)
    rwa [Real.sqrt_one] at this
  have hJ0 : 0 < J := by rw [hJdef]; linarith
  have hJh : J ≤ 1 / 2 := by rw [hJdef]; linarith
  set R := asymptoticCodeRate 2 δ
  have hall : ∀ x ∈ Set.Ioo (0 : ℝ) J, binaryEntropy x ≤ (fun _ => 1 - R) x := by
    intro x hx
    have hxω : x < (x + J) / 2 := by linarith [hx.2]
    have hωJ : (x + J) / 2 < J := by linarith [hx.2]
    have hγ : 2 * ((x + J) / 2) * (1 - (x + J) / 2) < δ := by
      rw [← hJeq]; nlinarith [hx.1]
    have := asymptoticCodeRate_two_le_of_lt hx.1 hxω (by linarith) hγ (by linarith)
    show binaryEntropy x ≤ 1 - R
    linarith
  have hcl : closure (Set.Ioo (0 : ℝ) J) = Set.Icc 0 J := closure_Ioo hJ0.ne
  have hcont : ContinuousOn binaryEntropy (closure (Set.Ioo (0 : ℝ) J)) := by
    rw [hcl]
    exact InfoTheory.Bridge.binaryEntropy_continuousOn.mono
      (Set.Icc_subset_Icc_right (by linarith))
  have hJmem : J ∈ closure (Set.Ioo (0 : ℝ) J) := by rw [hcl]; exact ⟨hJ0.le, le_rfl⟩
  have h' : binaryEntropy J ≤ 1 - R := le_on_closure hall hcont continuousOn_const hJmem
  linarith

/-- The Elias–Bassalygo value is strictly below the asymptotic Hamming value `1 - h(δ/2)`. -/
theorem elias_lt_hamming {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    1 - binaryEntropy ((1 - Real.sqrt (1 - 2 * δ)) / 2) < 1 - binaryEntropy (δ / 2) := by
  have hs0 : 0 ≤ Real.sqrt (1 - 2 * δ) := Real.sqrt_nonneg _
  have hs : Real.sqrt (1 - 2 * δ) < 1 - δ := by
    rw [show 1 - δ = Real.sqrt ((1 - δ) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_lt_sqrt (by linarith) (by nlinarith)
  have hlt : δ / 2 < (1 - Real.sqrt (1 - 2 * δ)) / 2 := by linarith
  have := InfoTheory.Bridge.binaryEntropy_strictMonoOn ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ hlt
  linarith

/-- **Sandwich.** For `δ ∈ (0, 1/2)`: `1 - h(δ) ≤ R_2(δ) ≤ 1 - h((1 - √(1-2δ))/2)`. -/
theorem gv_elias_sandwich {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    gilbertVarshamov δ ≤ asymptoticCodeRate 2 δ ∧
      asymptoticCodeRate 2 δ ≤ 1 - binaryEntropy ((1 - Real.sqrt (1 - 2 * δ)) / 2) :=
  ⟨gilbertVarshamov_le_asymptoticCodeRate h0 h1, asymptoticCodeRate_two_le_elias h0 h1⟩

run_cmd do
  for result in #[``card_mul_le_of_ball, ``exists_center, ``maxCodeSize_mul_le_elias,
      ``log_choose_ge_binEntropy, ``elias_term_le, ``asymptoticCodeRate_two_le_of_lt,
      ``asymptoticCodeRate_two_le_elias, ``elias_lt_hamming, ``gv_elias_sandwich] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GvBinaryEliasBassalygoRate
