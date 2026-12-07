import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite Laplace-transform averaging for the KL generator

All integrations take place on compact positive intervals. The scalar
generator is recovered by a limit at both endpoints using Frullani's formula.
-/

open scoped BigOperators Topology
open Set Filter MeasureTheory intervalIntegral

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

/-- The natural-log, nonnegative KL summand, including its value at zero. -/
noncomputable def klKernel (x a : ℝ) : ℝ := x * Real.log (x / a) - x + a

private noncomputable def laplaceBoundary (x a t : ℝ) : ℝ :=
  (Real.exp (-x * t) - Real.exp (-a * t)) / t

private noncomputable def laplaceKernel (x a t : ℝ) : ℝ :=
  (Real.exp (-x * t) - Real.exp (-a * t) + t * Real.exp (-a * t) * (x - a)) / t ^ 2

private theorem hasDerivAt_exp_neg_mul (x t : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-x * y)) (-x * Real.exp (-x * t)) t := by
  simpa [mul_comm] using (((hasDerivAt_id t).const_mul (-x)).exp)

private theorem laplaceBoundary_tendsto_zero (x a : ℝ) :
    Tendsto (laplaceBoundary x a) (𝓝[>] 0) (𝓝 (a - x)) := by
  have h := (hasDerivAt_exp_neg_mul x 0).sub (hasDerivAt_exp_neg_mul a 0)
  have h' := h.tendsto_slope_zero_right
  convert h' using 1
  · funext t
    simp [laplaceBoundary, div_eq_mul_inv, mul_comm]
  · simp
    ring

private theorem laplaceBoundary_tendsto_top {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    Tendsto (laplaceBoundary x a) atTop (𝓝 0) := by
  have hexp (b : ℝ) (hb : 0 < b) :
      Tendsto (fun t : ℝ => Real.exp (-b * t)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos hb).mpr tendsto_id)
    convert h using 1
    funext t
    simp
  rcases eq_or_lt_of_le hx with rfl | hx
  · have h₁ : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    unfold laplaceBoundary
    simp only [neg_zero, zero_mul, Real.exp_zero, div_eq_mul_inv]
    simpa only [sub_zero, mul_zero] using (h₁.sub (hexp a ha)).mul
      (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))
  · unfold laplaceBoundary
    simp only [div_eq_mul_inv]
    simpa only [sub_zero, mul_zero] using ((hexp x hx).sub (hexp a ha)).mul
      (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))

private theorem laplaceBoundary_deriv (x a : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (laplaceBoundary x a)
      (x * (t⁻¹ * (Real.exp (-a * t) - Real.exp (-x * t))) - laplaceKernel x a t) t := by
  have h :=
    ((hasDerivAt_exp_neg_mul x t).sub (hasDerivAt_exp_neg_mul a t)).div (hasDerivAt_id t) ht
  convert h using 1
  · rfl
  · simp only [laplaceKernel, Pi.sub_apply, id_eq]
    field_simp [ht]
    ring

private theorem uIcc_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ uIcc a b) :
    0 < t := (lt_min ha hb).trans_le ht.1

private theorem laplaceKernel_intervalIntegrable (x a : ℝ) {ε R : ℝ} (hε : 0 < ε)
    (hR : 0 < R) : IntervalIntegrable (laplaceKernel x a) volume ε R := by
  have hn : Continuous (fun t : ℝ =>
      Real.exp (-x * t) - Real.exp (-a * t) + t * Real.exp (-a * t) * (x - a)) := by
    fun_prop
  have hd : Continuous (fun t : ℝ => t ^ 2) := by fun_prop
  exact (hn.continuousOn.div hd.continuousOn
    (fun _ ht => pow_ne_zero 2 (uIcc_pos hε hR ht).ne')).intervalIntegrable

private theorem frullaniKernel_intervalIntegrable (x a : ℝ) {ε R : ℝ} (hε : 0 < ε)
    (hR : 0 < R) :
    IntervalIntegrable (fun t => t⁻¹ * (Real.exp (-a * t) - Real.exp (-x * t))) volume ε R := by
  apply ContinuousOn.intervalIntegrable
  exact (continuousOn_inv₀.mono fun _ ht => (uIcc_pos hε hR ht).ne').mul (by fun_prop)

private theorem laplaceKernel_integral (x a : ℝ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    (∫ t in ε..R, laplaceKernel x a t) =
      laplaceBoundary x a ε - laplaceBoundary x a R +
        x * ∫ t in ε..R, t⁻¹ * (Real.exp (-a * t) - Real.exp (-x * t)) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => laplaceBoundary_deriv x a (uIcc_pos hε hR ht).ne')
    (((frullaniKernel_intervalIntegrable x a hε hR).const_mul x).sub
      (laplaceKernel_intervalIntegrable x a hε hR))
  rw [intervalIntegral.integral_sub ((frullaniKernel_intervalIntegrable x a hε hR).const_mul x)
    (laplaceKernel_intervalIntegrable x a hε hR), intervalIntegral.integral_const_mul] at h
  linarith

private theorem tendsto_frullaniKernel {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Tendsto (fun p : ℝ × ℝ =>
      ∫ t in p.1..p.2, t⁻¹ * (Real.exp (-a * t) - Real.exp (-x * t)))
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 (Real.log (x / a))) := by
  let f : ℝ → ℝ := fun t => Real.exp (-t)
  have hf : Continuous f := by unfold f; fun_prop
  have hzero : Tendsto f (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      (hf.continuousAt (x := 0)).continuousWithinAt
    simpa only [f, neg_zero, Real.exp_zero] using h
  convert Frullani.tendsto_intervalIntegral
    (hf.continuousOn.locallyIntegrableOn (μ := volume) measurableSet_Ioi)
    ha hx hzero Real.tendsto_exp_neg_atTop_nhds_zero using 1
  · funext p
    simp [f, neg_mul]
  · simp

/-- The compact-cutoff Laplace representation of the scalar KL summand.
The endpoints approach (0) from above and (+\infty) independently. -/
theorem tendsto_laplaceKernel {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    Tendsto (fun p : ℝ × ℝ => ∫ t in p.1..p.2, laplaceKernel x a t)
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 (klKernel x a)) := by
  have heq : (fun p : ℝ × ℝ => ∫ t in p.1..p.2, laplaceKernel x a t) =ᶠ[
      ((𝓝[>] 0) ×ˢ atTop)]
      fun p : ℝ × ℝ => laplaceBoundary x a p.1 - laplaceBoundary x a p.2 +
        x * ∫ t in p.1..p.2, t⁻¹ * (Real.exp (-a * t) - Real.exp (-x * t)) := by
    filter_upwards [prod_mem_prod
      (self_mem_nhdsWithin : (Ioi 0 : Set ℝ) ∈ 𝓝[>] 0)
      (eventually_gt_atTop (0 : ℝ))] with p hp
    exact laplaceKernel_integral x a hp.1 hp.2
  apply Tendsto.congr' heq.symm
  have hdiff := ((laplaceBoundary_tendsto_zero x a).comp tendsto_fst).sub
    ((laplaceBoundary_tendsto_top hx ha).comp tendsto_snd)
  rcases eq_or_lt_of_le hx with rfl | hx
  · simpa [klKernel] using hdiff
  · have hlim := hdiff.add ((tendsto_frullaniKernel hx ha).const_mul x)
    convert hlim using 1
    · rfl
    · unfold klKernel
      ring

/-- The Laplace transform of a finite real-valued random variable. -/
noncomputable def laplaceMoment {ι : Type*} [Fintype ι] (w X : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i * Real.exp (-X i * t)

private theorem compact_laplaceMoment_identity {ι : Type*} [Fintype ι]
    (w X : ι → ℝ) {a ε R : ℝ} (hw : ∑ i, w i = 1)
    (hμ : ∑ i, w i * X i = a) (hε : 0 < ε) (hR : 0 < R) :
    (∫ t in ε..R, (laplaceMoment w X t - Real.exp (-a * t)) / t ^ 2) =
      ∑ i, w i * ∫ t in ε..R, laplaceKernel (X i) a t := by
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum (fun i _ =>
    (laplaceKernel_intervalIntegrable (X i) a hε hR).const_mul (w i))]
  apply intervalIntegral.integral_congr
  intro t _
  let e := Real.exp (-a * t)
  have hz : ∑ i, w i * (X i - a) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hμ, hw, one_mul, sub_self]
  symm
  calc
    (∑ i, w i * laplaceKernel (X i) a t) =
        ((∑ i, w i * Real.exp (-X i * t)) - (∑ i, w i) * e +
          (t * e) * ∑ i, w i * (X i - a)) / t ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by unfold laplaceKernel e; ring
    _ = _ := by rw [hw, hz]; simp [laplaceMoment, e]

/-- The Laplace representation for a finite random variable of positive mean.
All expectations are finite sums and the integral is the limit over compact
cutoffs. -/
theorem tendsto_laplaceMoment {ι : Type*} [Fintype ι]
    (w X : ι → ℝ) {a : ℝ} (hw : ∑ i, w i = 1)
    (hX : ∀ i, 0 ≤ X i) (hμ : ∑ i, w i * X i = a) (ha : 0 < a) :
    Tendsto (fun p : ℝ × ℝ =>
      ∫ t in p.1..p.2, (laplaceMoment w X t - Real.exp (-a * t)) / t ^ 2)
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 (∑ i, w i * klKernel (X i) a)) := by
  refine (tendsto_finsetSum Finset.univ (fun i _ =>
    (tendsto_laplaceKernel (hX i) ha).const_mul (w i))).congr' ?_
  filter_upwards [prod_mem_prod
    (self_mem_nhdsWithin : (Ioi 0 : Set ℝ) ∈ 𝓝[>] 0)
    (eventually_gt_atTop (0 : ℝ))] with p hp
  exact (compact_laplaceMoment_identity w X hw hμ hp.1 hp.2).symm

private theorem laplaceMoment_exp_le {ι : Type*} [Fintype ι]
    (w X : ι → ℝ) {a : ℝ} (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hμ : ∑ i, w i * X i = a) (t : ℝ) :
    Real.exp (-a * t) ≤ laplaceMoment w X t := by
  have h (i : ι) : w i * (Real.exp (-a * t) * (1 + (-X i + a) * t)) ≤
      w i * Real.exp (-X i * t) := by
    apply mul_le_mul_of_nonneg_left _ (hw i)
    calc
      Real.exp (-a * t) * (1 + (-X i + a) * t) ≤
          Real.exp (-a * t) * Real.exp ((-X i + a) * t) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((-X i + a) * t)])
          (Real.exp_pos _).le
      _ = Real.exp (-X i * t) := by rw [← Real.exp_add]; congr 1; ring
  have hsum : (∑ i, w i * (Real.exp (-a * t) * (1 + (-X i + a) * t))) =
      Real.exp (-a * t) := by
    calc
      _ = Real.exp (-a * t) *
          (∑ i, (w i + t * (w i * a - w i * X i))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = Real.exp (-a * t) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          ← Finset.sum_mul, hw₁, one_mul, hμ, sub_self, mul_zero, add_zero, mul_one]
  rw [← hsum]
  exact Finset.sum_le_sum fun i _ => h i

/-- The pointwise power comparison in Laplace averaging. -/
theorem mul_pow_sub_le_pow_sub {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (k : ℕ) :
    (k : ℝ) * (x - y) * y ^ (k - 1) ≤ x ^ k - y ^ k := by
  cases k with
  | zero => simp
  | succ n =>
    induction n with
    | zero => simp
    | succ n ih =>
      have he : x ^ (n + 1 + 1) - y ^ (n + 1 + 1) =
          y * (x ^ (n + 1) - y ^ (n + 1)) +
            (x - y) * x ^ (n + 1) := by rw [pow_succ x, pow_succ y]; ring
      rw [he]
      have hl := mul_le_mul_of_nonneg_left ih hy
      have hp := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hy hyx (n + 1)) (sub_nonneg.mpr hyx)
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at *
      have hsum := add_le_add hl hp
      convert hsum using 1
      rw [pow_succ y n]
      ring

/-- Product weights of an ordered sample of size `k`. -/
noncomputable def iidWeight {ι : Type*} {k : ℕ} (w : ι → ℝ) (s : Fin k → ι) : ℝ :=
  ∏ j, w (s j)

theorem sum_iidWeight {ι : Type*} [Fintype ι] {k : ℕ} (w : ι → ℝ)
    (hw : ∑ i, w i = 1) : ∑ s : Fin k → ι, iidWeight w s = 1 := by
  classical
  simp only [iidWeight, ← Fintype.sum_pow, hw, one_pow]

theorem sum_iidWeight_mul_coordinate {ι : Type*} [Fintype ι] {k : ℕ}
    (w X : ι → ℝ) (hw : ∑ i, w i = 1) (j : Fin k) :
    ∑ s : Fin k → ι, iidWeight w s * X (s j) = ∑ i, w i * X i := by
  classical
  calc
    (∑ s : Fin k → ι, iidWeight w s * X (s j)) =
        ∑ s : Fin k → ι, ∏ l, w (s l) * (if l = j then X (s l) else 1) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq', iidWeight]
    _ = ∏ l : Fin k, ∑ i, w i * (if l = j then X i else 1) := by
      rw [Fintype.prod_sum]
    _ = ∏ l : Fin k, if l = j then (∑ i, w i * X i) else 1 := by
      apply Finset.prod_congr rfl
      intro l _
      by_cases h : l = j <;> simp [h, hw]
    _ = _ := Fintype.prod_ite_eq' _ _

private theorem shift_laplaceMoment {ι : Type*} [Fintype ι] (w X : ι → ℝ)
    (q t : ℝ) :
    laplaceMoment w (fun i => X i + q) t =
      laplaceMoment w X t * Real.exp (-q * t) := by
  unfold laplaceMoment
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem iid_laplaceMoment {ι : Type*} [Fintype ι] (w X : ι → ℝ) (k : ℕ) (t : ℝ) :
    laplaceMoment (iidWeight (k := k) w) (fun s => ∑ j, X (s j)) t =
      laplaceMoment w X t ^ k := by
  classical
  unfold laplaceMoment
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro s _
  rw [iidWeight, Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_mul, ← Finset.sum_neg_distrib]

private theorem laplaceMoment_intervalIntegrable {ι : Type*} [Fintype ι]
    (w X : ι → ℝ) (a : ℝ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    IntervalIntegrable (fun t => (laplaceMoment w X t - Real.exp (-a * t)) / t ^ 2) volume ε R := by
  have hn : Continuous (fun t : ℝ => laplaceMoment w X t - Real.exp (-a * t)) := by
    unfold laplaceMoment
    fun_prop
  have hd : Continuous (fun t : ℝ => t ^ 2) := by fun_prop
  exact (hn.continuousOn.div hd.continuousOn
    (fun _ ht => pow_ne_zero 2 (uIcc_pos hε hR ht).ne')).intervalIntegrable

private theorem compact_laplace_averaging {ι : Type*} [Fintype ι]
    (w X : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hμ : ∑ i, w i * X i = 1) {k : ℕ} (hk : 0 < k) {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) :
    (k : ℝ) * (∫ t in ε..R,
      (laplaceMoment w (fun i => X i + ((k : ℝ) - 1)) t - Real.exp (-(k : ℝ) * t)) / t ^ 2) ≤
    ∫ t in ε..R, (laplaceMoment (iidWeight (k := k) w) (fun s => ∑ j, X (s j)) t -
      Real.exp (-(k : ℝ) * t)) / t ^ 2 := by
  rw [← intervalIntegral.integral_const_mul]
  have hR := hε.trans_le hεR
  apply intervalIntegral.integral_mono_on hεR
    ((laplaceMoment_intervalIntegrable w _ (k : ℝ) hε hR).const_mul (k : ℝ))
    (laplaceMoment_intervalIntegrable (iidWeight w) _ (k : ℝ) hε hR)
  intro t _
  have hV := laplaceMoment_exp_le w X hw hw₁ hμ t
  have he (n : ℕ) : Real.exp (-(n : ℝ) * t) = Real.exp (-1 * t) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hshift : Real.exp (-((k : ℝ) - 1) * t) = Real.exp (-1 * t) ^ (k - 1) := by
    rw [← he, Nat.cast_sub hk, Nat.cast_one]
  rw [shift_laplaceMoment, iid_laplaceMoment, he, hshift, ← mul_div_assoc]
  have hfactor : Real.exp (-1 * t) ^ k =
      Real.exp (-1 * t) * Real.exp (-1 * t) ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  conv in laplaceMoment w X t * _ - _ => rw [hfactor, ← sub_mul]
  apply div_le_div_of_nonneg_right _ (sq_nonneg t)
  rw [← mul_assoc]
  exact mul_pow_sub_le_pow_sub (Real.exp_pos _).le hV k

/-- Laplace-transform averaging for a mean-one random variable.
The left side uses `k` independent draws and the right side retains one draw
and replaces the remaining draws by their means. This is Eq. (2) multiplied
by `k`, so both sides use natural-log KL summands with reference mass `k`. -/
theorem laplace_averaging {ι : Type*} [Fintype ι] (w X : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (hX : ∀ i, 0 ≤ X i)
    (hμ : ∑ i, w i * X i = 1) {k : ℕ} (hk : 0 < k) :
    (k : ℝ) * (∑ i, w i * klKernel (X i + ((k : ℝ) - 1)) k) ≤
      ∑ s : Fin k → ι, iidWeight w s * klKernel (∑ j, X (s j)) k := by
  classical
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hshift : ∑ i, w i * (X i + ((k : ℝ) - 1)) = k := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw₁, hμ]
    ring
  have hiid : ∑ s : Fin k → ι, iidWeight w s * ∑ j, X (s j) = k := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [sum_iidWeight_mul_coordinate w X hw₁, hμ]
    simp
  have hlim₁ := (tendsto_laplaceMoment w (fun i => X i + ((k : ℝ) - 1)) hw₁
    (fun i => add_nonneg (hX i) (sub_nonneg.mpr hk₁)) hshift hk').const_mul (k : ℝ)
  have hlim₂ := tendsto_laplaceMoment (iidWeight (k := k) w)
    (fun s => ∑ j, X (s j)) (sum_iidWeight w hw₁)
    (fun s => Finset.sum_nonneg fun j _ => hX (s j)) hiid hk'
  apply le_of_tendsto_of_tendsto hlim₁ hlim₂
  filter_upwards [prod_mem_prod
    (inter_mem (self_mem_nhdsWithin : (Ioi 0 : Set ℝ) ∈ 𝓝[>] 0)
      (nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))))
    (eventually_ge_atTop (1 : ℝ))] with p hp
  exact compact_laplace_averaging w X hw hw₁ hμ hk hp.1.1 (hp.1.2.le.trans hp.2)

end InfoTheory.PaperProofs.EssentialMIFixedReduction
