import InfoTheory.Problems.PrimitiveRelayChannelBsc
import InfoTheory.Known
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Elementary Binary Entropy Bounds and Concrete Witness Inequality

Provides:
1. Two elementary algebraic bounds on `1 - binaryEntropy x`:
   - `one_sub_binaryEntropy_ge`: `(1 - 2 x)^2 / (2 ln 2) ≤ 1 - h(x)` for `x ∈ (0, 1)`.
   - `one_sub_binaryEntropy_le`: `1 - h(x) ≤ ((1 - 2 x)^2 + (1 - 2 x)^4 / 2) / (2 ln 2)` for `x ∈ [1/4, 3/4]`.
2. Exact mutual information of `bscRelayBroadcast q q` under uniform input:
   - `bscRelayBroadcast_mutualInfo_uniform`:
     `I(X; Y, Y_r) = (q^2 + (1 - q)^2) * (1 - h(q^2 / (q^2 + (1 - q)^2)))`
   - `bscRelayBroadcast_mutualInfo_uniform_ge`:
     `(1 - 2 q)^2 / ((1 + (1 - 2 q)^2) * ln 2) ≤ I(X; Y, Y_r)`.
3. Strict witness separation at `p = 19 / 40`, `R₀ = 1 / 3`, `q = 3 p^2 (1 - p) + p^3`:
   `1 - h(19/40) + ((1 - 2p)^2 / (1 + (1 - 2p)^2)) * (1/3) < I_unif(bscRelayBroadcast q q) / 3`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Known InfoTheory.Problems.PrimitiveRelayChannelBsc

namespace InfoTheory.Solutions.PrimitiveRelayChannelBscSupport

/-! ### 1. Exact rewrite of `1 - binaryEntropy x` in symmetric coordinate `t = 1 - 2x` -/

private lemma negPLogP_of_pos {x : ℝ} (hx : 0 < x) :
    negPLogP x = -x * (Real.log x / Real.log 2) := by
  unfold negPLogP log2
  exact ite_eq_right (not_le.mpr hx)

lemma two_mul_log_two_mul_one_sub_binaryEntropy {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    2 * Real.log 2 * (1 - binaryEntropy x) =
      (1 - (1 - 2 * x)) * Real.log (1 - (1 - 2 * x)) +
        (1 + (1 - 2 * x)) * Real.log (1 + (1 - 2 * x)) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hx1_pos : 0 < 1 - x := by linarith
  have h1 : 1 - (1 - 2 * x) = 2 * x := by ring
  have h2 : 1 + (1 - 2 * x) = 2 * (1 - x) := by ring
  rw [h1, h2, Real.log_mul (by norm_num) hx0.ne', Real.log_mul (by norm_num) hx1_pos.ne']
  unfold binaryEntropy
  rw [negPLogP_of_pos hx0, negPLogP_of_pos hx1_pos]
  field_simp [hlog2]
  ring

/-! ### 2. Lower bound: `(1 - 2x)^2 / (2 ln 2) ≤ 1 - binaryEntropy x` -/

private lemma hasDerivAt_one_sub (u : ℝ) : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
  simpa using (hasDerivAt_id' u).const_sub (1 : ℝ)

private lemma hasDerivAt_one_add (u : ℝ) : HasDerivAt (fun t : ℝ => 1 + t) 1 u := by
  simpa using (hasDerivAt_id' u).const_add (1 : ℝ)

private lemma hasDerivAt_symmLog (u : ℝ) (hu1 : -1 < u) (hu2 : u < 1) :
    HasDerivAt (fun t => (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t))
      (Real.log (1 + u) - Real.log (1 - u)) u := by
  have h1m : 1 - u ≠ 0 := by linarith
  have h1p : 1 + u ≠ 0 := by linarith
  have hd1 := hasDerivAt_one_sub u
  have hd2 := hasDerivAt_one_add u
  have hsum := (hd1.mul (hd1.log h1m)).add (hd2.mul (hd2.log h1p))
  convert hsum using 1
  field_simp [h1m, h1p]
  ring

private lemma hasDerivAt_logDiff (u : ℝ) (hu1 : -1 < u) (hu2 : u < 1) :
    HasDerivAt (fun t => Real.log (1 + t) - Real.log (1 - t))
      (1 / (1 + u) + 1 / (1 - u)) u := by
  have h1m : 1 - u ≠ 0 := by linarith
  have h1p : 1 + u ≠ 0 := by linarith
  have hsub := ((hasDerivAt_one_add u).log h1p).sub ((hasDerivAt_one_sub u).log h1m)
  convert hsub using 1
  field_simp [h1m, h1p]
  ring

private lemma symmLog_ge_sq_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t ^ 2 ≤ (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t) := by
  let f : ℝ → ℝ := fun u => (1 - u) * Real.log (1 - u) + (1 + u) * Real.log (1 + u) - u ^ 2
  let f' : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (1 - u) - 2 * u
  have hf'_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt f' (1 / (1 + u) + 1 / (1 - u) - 2) u := by
    intro u hu
    have h1 : -1 < u := by linarith [hu.1]
    have h2 : u < 1 := lt_of_le_of_lt hu.2 ht1
    have hd2 : HasDerivAt (fun s : ℝ => 2 * s) 2 u := by
      simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
    exact (hasDerivAt_logDiff u h1 h2).sub hd2
  have hf'_mono : MonotoneOn f' (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun u hu => (hf'_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hf'_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' := interior_subset hu
      rw [(hf'_deriv u hu').deriv]
      have h1m : 0 < 1 - u := by linarith [hu'.2]
      have h1p : 0 < 1 + u := by linarith [hu'.1]
      have hrewrite : 1 / (1 + u) + 1 / (1 - u) - 2 = 2 * u ^ 2 / ((1 + u) * (1 - u)) := by
        field_simp [h1p.ne', h1m.ne']
        ring
      rw [hrewrite]
      positivity
  have hf'_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) t, 0 ≤ f' u := by
    intro u hu
    have h0 : f' 0 = 0 := by simp [f']
    rw [← h0]
    exact hf'_mono ⟨le_rfl, ht0⟩ hu hu.1
  have hf_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt f (f' u) u := by
    intro u hu
    have h1 : -1 < u := by linarith [hu.1]
    have h2 : u < 1 := lt_of_le_of_lt hu.2 ht1
    have hd := (hasDerivAt_symmLog u h1 h2).sub ((hasDerivAt_pow 2 u))
    convert hd using 1
    simp [f']
  have hf_mono : MonotoneOn f (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hf_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' := interior_subset hu
      rw [(hf_deriv u hu').deriv]
      exact hf'_nonneg u hu'
  have h0 : f 0 = 0 := by simp [f]
  have hle : f 0 ≤ f t := hf_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  dsimp only [f] at hle h0
  linarith

/-- Elementary quadratic lower bound (Pinsker): `(1 - 2x)^2 / (2 ln 2) ≤ 1 - h(x)` for `x ∈ (0, 1)`. -/
theorem one_sub_binaryEntropy_ge {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (1 - 2 * x) ^ 2 / (2 * Real.log 2) ≤ 1 - binaryEntropy x := by
  have hlog2 : 0 < 2 * Real.log 2 := by positivity [Real.log_pos one_lt_two]
  rw [div_le_iff₀ hlog2, mul_comm (1 - binaryEntropy x)]
  rw [two_mul_log_two_mul_one_sub_binaryEntropy hx0 hx1]
  set t : ℝ := 1 - 2 * x
  by_cases ht : 0 ≤ t
  · exact symmLog_ge_sq_nonneg ht (by dsimp [t]; linarith)
  · push Not at ht
    have hneg := symmLog_ge_sq_nonneg (by linarith : 0 ≤ -t) (by dsimp [t]; linarith)
    have hsym : (1 - -t) * Real.log (1 - -t) + (1 + -t) * Real.log (1 + -t) =
        (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t) := by
      have h1 : 1 - -t = 1 + t := by ring
      have h2 : 1 + -t = 1 - t := by ring
      rw [h1, h2, add_comm]
    rw [hsym] at hneg
    nlinarith

/-! ### 3. Upper bound: `1 - binaryEntropy x ≤ ((1 - 2x)^2 + (1 - 2x)^4 / 2) / (2 ln 2)` on `[1/4, 3/4]` -/

private lemma symmLog_le_quartic_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t) ≤ t ^ 2 + t ^ 4 / 2 := by
  let g : ℝ → ℝ := fun u => u ^ 2 + u ^ 4 / 2 -
    ((1 - u) * Real.log (1 - u) + (1 + u) * Real.log (1 + u))
  let g' : ℝ → ℝ := fun u => 2 * u + 2 * u ^ 3 - (Real.log (1 + u) - Real.log (1 - u))
  have hg'_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g' (2 + 6 * u ^ 2 - (1 / (1 + u) + 1 / (1 - u))) u := by
    intro u hu
    have h1 : -1 < u := by linarith [hu.1]
    have h2 : u < 1 := by linarith [hu.2]
    have hp1 : HasDerivAt (fun s => 2 * s) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    have hp3 : HasDerivAt (fun s => 2 * s ^ 3) (6 * u ^ 2) u := by
      have h := (hasDerivAt_pow 3 u).const_mul (2 : ℝ)
      convert h using 1
      ring
    exact (hp1.add hp3).sub (hasDerivAt_logDiff u h1 h2)
  have hg'_mono : MonotoneOn g' (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun u hu => (hg'_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hg'_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' := interior_subset hu
      rw [(hg'_deriv u hu').deriv]
      have h1m : 0 < 1 - u := by linarith [hu'.2]
      have h1p : 0 < 1 + u := by linarith [hu'.1]
      have hrewrite :
          2 + 6 * u ^ 2 - (1 / (1 + u) + 1 / (1 - u)) =
            2 * u ^ 2 * (2 - 3 * u ^ 2) / ((1 + u) * (1 - u)) := by
        field_simp [h1p.ne', h1m.ne']
        ring
      rw [hrewrite]
      have hu_half : u ≤ 1 / 2 := le_trans hu'.2 ht1
      have h23 : 0 ≤ 2 - 3 * u ^ 2 := by nlinarith [hu'.1]
      positivity
  have hg'_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) t, 0 ≤ g' u := by
    intro u hu
    have h0 : g' 0 = 0 := by simp [g']
    rw [← h0]
    exact hg'_mono ⟨le_rfl, ht0⟩ hu hu.1
  have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (g' u) u := by
    intro u hu
    have h1 : -1 < u := by linarith [hu.1]
    have h2 : u < 1 := by linarith [hu.2]
    have hp2 : HasDerivAt (fun s => s ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    have hp4 : HasDerivAt (fun s => s ^ 4 / 2) (2 * u ^ 3) u := by
      have h := (hasDerivAt_pow 4 u).div_const (2 : ℝ)
      convert h using 1
      ring
    exact (hp2.add hp4).sub (hasDerivAt_symmLog u h1 h2)
  have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' := interior_subset hu
      rw [(hg_deriv u hu').deriv]
      exact hg'_nonneg u hu'
  have h0 : g 0 = 0 := by simp [g]
  have hle : g 0 ≤ g t := hg_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  dsimp only [g] at hle h0
  linarith

/-- Elementary quartic upper bound: `1 - h(x) ≤ ((1 - 2x)^2 + (1 - 2x)^4 / 2) / (2 ln 2)`
    for `x ∈ [1/4, 3/4]`. -/
theorem one_sub_binaryEntropy_le {x : ℝ} (hx0 : 1 / 4 ≤ x) (hx1 : x ≤ 3 / 4) :
    1 - binaryEntropy x ≤ ((1 - 2 * x) ^ 2 + (1 - 2 * x) ^ 4 / 2) / (2 * Real.log 2) := by
  have hlog2 : 0 < 2 * Real.log 2 := by positivity [Real.log_pos one_lt_two]
  rw [le_div_iff₀ hlog2, mul_comm (1 - binaryEntropy x)]
  rw [two_mul_log_two_mul_one_sub_binaryEntropy (by linarith) (by linarith)]
  set t : ℝ := 1 - 2 * x
  by_cases ht : 0 ≤ t
  · exact symmLog_le_quartic_nonneg ht (by dsimp [t]; linarith)
  · push Not at ht
    have hneg := symmLog_le_quartic_nonneg (by linarith : 0 ≤ -t) (by dsimp [t]; linarith)
    have hsym : (1 - -t) * Real.log (1 - -t) + (1 + -t) * Real.log (1 + -t) =
        (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t) := by
      have h1 : 1 - -t = 1 + t := by ring
      have h2 : 1 + -t = 1 - t := by ring
      rw [h1, h2, add_comm]
    rw [hsym] at hneg
    nlinarith

/-! ### 4. Mutual information of `bscRelayBroadcast q q` under uniform input -/

/-- Exact mutual information `I(X; Y, Y_r)` of `BSC(q) × BSC(q)` under uniform input `X`. -/
theorem bscRelayBroadcast_mutualInfo_uniform {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (bscRelayBroadcast q q hq0.le hq1.le hq0.le hq1.le).mutualInfo ProbDist.uniform =
      (q ^ 2 + (1 - q) ^ 2) * (1 - binaryEntropy (q ^ 2 / (q ^ 2 + (1 - q) ^ 2))) := by
  set W := bscRelayBroadcast q q hq0.le hq1.le hq0.le hq1.le
  set P := W.joint (ProbDist.uniform : ProbDist Bool)
  set w : ℝ := q ^ 2 + (1 - q) ^ 2
  have h1q : 0 < 1 - q := by linarith
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hq2_pos : 0 < q ^ 2 := by positivity
  have h1q2_pos : 0 < (1 - q) ^ 2 := by positivity
  have hq1q_pos : 0 < q * (1 - q) := by positivity
  have h_one_sub : 1 - q ^ 2 / w = (1 - q) ^ 2 / w := by
    dsimp [w]
    field_simp [hw_pos.ne']
    ring
  have hfst : shannonEntropy P.fst = 1 := by
    unfold shannonEntropy
    rw [Fintype.sum_bool]
    have hpmf : ∀ x : Bool, P.fst.pmf x = 1 / 2 := fun x => by
      simp [P, W, ProbDist.fst, DMC.joint, ProbDist.uniform, bscRelayBroadcast,
        Fintype.sum_prod_type]
      cases x <;> simp <;> ring
    rw [hpmf false, hpmf true, negPLogP_of_pos (by norm_num)]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
    field_simp [hlog2]
    ring
  have hsnd : shannonEntropy P.snd =
      -(w * (Real.log (w / 2) / Real.log 2)) - 2 * (q * (1 - q)) * (Real.log (q * (1 - q)) / Real.log 2) := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    have h00 : P.snd.pmf (false, false) = w / 2 := by
      simp [P, W, w, ProbDist.snd, DMC.joint, ProbDist.uniform, bscRelayBroadcast]
      ring
    have h11 : P.snd.pmf (true, true) = w / 2 := by
      simp [P, W, w, ProbDist.snd, DMC.joint, ProbDist.uniform, bscRelayBroadcast]
      ring
    have h01 : P.snd.pmf (false, true) = q * (1 - q) := by
      simp [P, W, ProbDist.snd, DMC.joint, ProbDist.uniform, bscRelayBroadcast]
      ring
    have h10 : P.snd.pmf (true, false) = q * (1 - q) := by
      simp [P, W, ProbDist.snd, DMC.joint, ProbDist.uniform, bscRelayBroadcast]
      ring
    rw [h00, h11, h01, h10, negPLogP_of_pos (by positivity), negPLogP_of_pos hq1q_pos]
    ring
  have hjoint : shannonEntropy P =
      -((1 - q) ^ 2 * (Real.log ((1 - q) ^ 2 / 2) / Real.log 2)) -
      q ^ 2 * (Real.log (q ^ 2 / 2) / Real.log 2) -
      2 * (q * (1 - q)) * (Real.log (q * (1 - q) / 2) / Real.log 2) := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have hp : ∀ a b c : Bool, P.pmf (a, (b, c)) =
        (1 / 2 : ℝ) * ((if a = b then 1 - q else q) * (if a = c then 1 - q else q)) := fun a b c => by
      simp [P, W, DMC.joint, ProbDist.uniform, bscRelayBroadcast]
    simp only [hp]
    have heq1 : (1 / 2 : ℝ) * ((1 - q) * (1 - q)) = (1 - q) ^ 2 / 2 := by ring
    have heq2 : (1 / 2 : ℝ) * (q * q) = q ^ 2 / 2 := by ring
    have heq3 : (1 / 2 : ℝ) * ((1 - q) * q) = q * (1 - q) / 2 := by ring
    have heq4 : (1 / 2 : ℝ) * (q * (1 - q)) = q * (1 - q) / 2 := by ring
    simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, heq1, heq2, heq3, heq4]
    rw [negPLogP_of_pos (by positivity), negPLogP_of_pos (by positivity),
        negPLogP_of_pos (by positivity)]
    ring
  have hbin : binaryEntropy (q ^ 2 / w) =
      -((q ^ 2 / w) * (Real.log (q ^ 2 / w) / Real.log 2)) -
      ((1 - q) ^ 2 / w) * (Real.log ((1 - q) ^ 2 / w) / Real.log 2) := by
    unfold binaryEntropy
    rw [h_one_sub, negPLogP_of_pos (by positivity), negPLogP_of_pos (by positivity)]
    ring
  change mutualInfo P = w * (1 - binaryEntropy (q ^ 2 / w))
  unfold mutualInfo
  rw [hfst, hsnd, hjoint, hbin]
  rw [Real.log_div hw_pos.ne' (by norm_num),
      Real.log_div h1q2_pos.ne' (by norm_num),
      Real.log_div hq2_pos.ne' (by norm_num),
      Real.log_div hq1q_pos.ne' (by norm_num),
      Real.log_div hq2_pos.ne' hw_pos.ne',
      Real.log_div h1q2_pos.ne' hw_pos.ne']
  have hw_id : w + 2 * (q * (1 - q)) = 1 := by dsimp [w]; ring
  field_simp [hlog2, hw_pos.ne']
  nlinarith [hw_id]

/-- Lower bound on `I_unif(BSC(q) × BSC(q))` in pure rational form divided by `ln 2`. -/
theorem bscRelayBroadcast_mutualInfo_uniform_ge {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (1 - 2 * q) ^ 2 / ((1 + (1 - 2 * q) ^ 2) * Real.log 2) ≤
      (bscRelayBroadcast q q hq0.le hq1.le hq0.le hq1.le).mutualInfo ProbDist.uniform := by
  rw [bscRelayBroadcast_mutualInfo_uniform hq0 hq1]
  set w : ℝ := q ^ 2 + (1 - q) ^ 2
  have h1q : 0 < 1 - q := by linarith
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hr0 : 0 < q ^ 2 / w := by positivity
  have hr1 : q ^ 2 / w < 1 := by
    rw [div_lt_one hw_pos]
    dsimp [w]
    nlinarith
  have hge := one_sub_binaryEntropy_ge hr0 hr1
  have hmul := mul_le_mul_of_nonneg_left hge hw_pos.le
  refine le_trans ?_ hmul
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1k2_pos : 0 < 1 + (1 - 2 * q) ^ 2 := by positivity
  have h2w : 2 * w = 1 + (1 - 2 * q) ^ 2 := by dsimp [w]; ring
  have h12r : 1 - 2 * (q ^ 2 / w) = (1 - 2 * q) / w := by
    field_simp [hw_pos.ne']
    dsimp [w]
    ring
  rw [h12r]
  have heq : w * (((1 - 2 * q) / w) ^ 2 / (2 * Real.log 2)) =
      (1 - 2 * q) ^ 2 / ((1 + (1 - 2 * q) ^ 2) * Real.log 2) := by
    rw [← h2w]
    field_simp [hw_pos.ne', hlog2_pos.ne']
  exact le_of_eq heq.symm

/-! ### 5. Concrete strict separation at `p = 19 / 40`, `R₀ = 1 / 3` -/

/-- Witness crossover probability `p = 19 / 40`. -/
noncomputable def witnessP : ℝ := 19 / 40

/-- Majority-of-3 crossover probability `q = 3 p^2 (1 - p) + p^3 = 14801 / 32000`. -/
noncomputable def witnessQ : ℝ := 3 * witnessP ^ 2 * (1 - witnessP) + witnessP ^ 3

/-- CF tangent slope `s_p = (1 - 2p)^2 / (1 + (1 - 2p)^2) = 1 / 401` at `p = 19 / 40`. -/
noncomputable def witnessSlope : ℝ := (1 - 2 * witnessP) ^ 2 / (1 + (1 - 2 * witnessP) ^ 2)

lemma witnessP_pos : 0 < witnessP := by unfold witnessP; norm_num
lemma witnessP_lt_half : witnessP < 1 / 2 := by unfold witnessP; norm_num
lemma witnessQ_pos : 0 < witnessQ := by unfold witnessQ witnessP; norm_num
lemma witnessQ_lt_one : witnessQ < 1 := by unfold witnessQ witnessP; norm_num

/-- Strict separation between the single-letter CF linear upper bound at `(p = 19/40, R₀ = 1/3)`
    and the 3-repetition majority-forwarding achievable rate `I_unif(BSC(q) × BSC(q)) / 3`. -/
theorem witness_strict_gap :
    1 - binaryEntropy witnessP + witnessSlope * (1 / 3) <
      (bscRelayBroadcast witnessQ witnessQ
        witnessQ_pos.le witnessQ_lt_one.le witnessQ_pos.le witnessQ_lt_one.le).mutualInfo
          ProbDist.uniform / 3 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hub_h : 1 - binaryEntropy witnessP ≤
      ((1 - 2 * witnessP) ^ 2 + (1 - 2 * witnessP) ^ 4 / 2) / (2 * Real.log 2) :=
    one_sub_binaryEntropy_le (by unfold witnessP; norm_num) (by unfold witnessP; norm_num)
  have hlb_mi :
      (1 - 2 * witnessQ) ^ 2 / ((1 + (1 - 2 * witnessQ) ^ 2) * Real.log 2) ≤
        (bscRelayBroadcast witnessQ witnessQ
          witnessQ_pos.le witnessQ_lt_one.le witnessQ_pos.le witnessQ_lt_one.le).mutualInfo
            ProbDist.uniform :=
    bscRelayBroadcast_mutualInfo_uniform_ge witnessQ_pos witnessQ_lt_one
  -- Multiply the desired strict inequality by `Real.log 2 > 0`
  suffices hscaled :
      (1 - binaryEntropy witnessP + witnessSlope * (1 / 3)) * Real.log 2 <
        ((1 - 2 * witnessQ) ^ 2 / ((1 + (1 - 2 * witnessQ) ^ 2) * Real.log 2) / 3) * Real.log 2 by
    have hlt : 1 - binaryEntropy witnessP + witnessSlope * (1 / 3) <
        (1 - 2 * witnessQ) ^ 2 / ((1 + (1 - 2 * witnessQ) ^ 2) * Real.log 2) / 3 :=
      lt_of_mul_lt_mul_right hscaled hlog2_pos.le
    linarith
  have h1 : (1 - binaryEntropy witnessP) * Real.log 2 ≤
      ((1 - 2 * witnessP) ^ 2 + (1 - 2 * witnessP) ^ 4 / 2) / 2 := by
    have hm := mul_le_mul_of_nonneg_right hub_h hlog2_pos.le
    have hcancel :
        ((1 - 2 * witnessP) ^ 2 + (1 - 2 * witnessP) ^ 4 / 2) / (2 * Real.log 2) * Real.log 2 =
          ((1 - 2 * witnessP) ^ 2 + (1 - 2 * witnessP) ^ 4 / 2) / 2 := by
      field_simp [hlog2_pos.ne']
    linarith
  have h2 : (witnessSlope * (1 / 3)) * Real.log 2 < witnessSlope * (1 / 3) * (7 / 10) := by
    have hs_pos : 0 < witnessSlope * (1 / 3) := by unfold witnessSlope witnessP; norm_num
    exact mul_lt_mul_of_pos_left hlog2_lt hs_pos
  have h3 : ((1 - 2 * witnessQ) ^ 2 / ((1 + (1 - 2 * witnessQ) ^ 2) * Real.log 2) / 3) * Real.log 2 =
      (1 - 2 * witnessQ) ^ 2 / (3 * (1 + (1 - 2 * witnessQ) ^ 2)) := by
    field_simp [hlog2_pos.ne']
  have hnum :
      ((1 - 2 * witnessP) ^ 2 + (1 - 2 * witnessP) ^ 4 / 2) / 2 +
        witnessSlope * (1 / 3) * (7 / 10) <
      (1 - 2 * witnessQ) ^ 2 / (3 * (1 + (1 - 2 * witnessQ) ^ 2)) := by
    unfold witnessSlope witnessQ witnessP
    norm_num
  rw [add_mul, h3]
  linarith

end InfoTheory.Solutions.PrimitiveRelayChannelBscSupport
