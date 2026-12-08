import InfoTheory.PaperProofs.CeoSymmetricExactRegionSupport.Scalar
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.LinearCombination

namespace InfoTheory.PaperProofs.CeoSymmetricExactRegion

open Finset Real

noncomputable section

private def dualBeta (p r : ℝ) : ℝ :=
  2 * p * (1 - p) * (2 / (p ^ r + (1 - p) ^ r)) ^ (1 / r)

private theorem dualBeta_nonneg {p r : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ dualBeta p r := by
  unfold dualBeta
  positivity

private theorem dualBeta_one {p r : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 1 ≤ r) :
    dualBeta p r ≤ 1 := by
  have hr₀ : 0 < r := by linarith
  have hq : 0 ≤ 1 - p := by linarith
  have hconv := (convexOn_rpow hr).2
    (show p ∈ Set.Ici 0 from hp.le) (show 1 - p ∈ Set.Ici 0 from hq)
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hconv
  rw [show (1 / 2 : ℝ) * p + 1 / 2 * (1 - p) = 1 / 2 by ring] at hconv
  have hsum : 0 < p ^ r + (1 - p) ^ r := by positivity
  have hquot : 2 / (p ^ r + (1 - p) ^ r) ≤ (2 : ℝ) ^ r := by
    apply (div_le_iff₀ hsum).mpr
    have h := mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r)
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.one_rpow] at h
    nlinarith
  have hroot := Real.rpow_le_rpow (by positivity) hquot (by positivity : 0 ≤ 1 / r)
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), show r * (1 / r) = 1 by field_simp,
    Real.rpow_one] at hroot
  unfold dualBeta
  calc
    _ ≤ 2 * p * (1 - p) * 2 := by gcongr
    _ ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]

private theorem dualBeta_linear_of_half {p : ℝ} {n : ℕ} (hp : 1 / 2 ≤ p) (hp' : p < 1)
    (hn : Odd n) : dualBeta p n ≤ 2 * (1 - p ^ (1 + 1 / (n : ℝ))) := by
  have hp₀ : 0 < p := by linarith
  have hq : 0 < 1 - p := by linarith
  have hr : 0 < (n : ℝ) := by exact_mod_cast hn.pos
  let y := (1 - p) / p
  have hy : 0 < y := div_pos hq hp₀
  have hy₁ : y ≤ 1 := (div_le_one hp₀).mpr (by linarith)
  have h := scalar_inequality hy hy₁ hn
  change (1 + (1 - (1 + y) ^ (-1 / (n : ℝ))) / y) ^ (n : ℝ) *
    (1 + y ^ (n : ℝ)) ≥ 2 at h
  have hc : 0 ≤ 1 + (1 - (1 + y) ^ (-1 / (n : ℝ))) / y := by
    have hle := Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ 1 + y by linarith)
      (show -1 / (n : ℝ) ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by norm_num) hr.le)
    exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr hle) hy.le)
  have hh : (2 / (1 + y ^ (n : ℝ))) ^ (1 / (n : ℝ)) ≤
      1 + (1 - (1 + y) ^ (-1 / (n : ℝ))) / y := by
    apply (Real.rpow_le_rpow_iff (by positivity) hc hr).mp
    rw [← Real.rpow_mul (by positivity), show 1 / (n : ℝ) * n = 1 by field_simp, Real.rpow_one]
    exact (div_le_iff₀ (by positivity)).mpr h
  have hrel : 1 + y = p⁻¹ := by dsimp [y]; field_simp; ring
  have hrel' : (1 + y) ^ (-1 / (n : ℝ)) = p ^ (1 / (n : ℝ)) := by
    rw [hrel, ← Real.rpow_neg_eq_inv_rpow, neg_div, neg_neg]
  have hden : p ^ (n : ℝ) + (1 - p) ^ (n : ℝ) = p ^ (n : ℝ) * (1 + y ^ (n : ℝ)) := by
    dsimp [y]
    rw [Real.div_rpow hq.le hp₀.le]
    field_simp [Real.rpow_ne_zero _ hp₀.ne']
  have hbeta : dualBeta p n = 2 * (1 - p) * (2 / (1 + y ^ (n : ℝ))) ^ (1 / (n : ℝ)) := by
    unfold dualBeta
    rw [hden, show 2 / (p ^ (n : ℝ) * (1 + y ^ (n : ℝ))) =
      (2 / (1 + y ^ (n : ℝ))) / p ^ (n : ℝ) by rw [div_div, mul_comm],
      Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hp₀.le,
      show (n : ℝ) * (1 / (n : ℝ)) = 1 by field_simp, Real.rpow_one]
    field_simp
  rw [hbeta]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  rw [hrel', Real.rpow_add hp₀, Real.rpow_one]
  have hy' : 1 - p = p * y := by dsimp [y]; field_simp
  calc
    _ = 2 * (1 - p) + 2 * p * (1 - p ^ (1 / (n : ℝ))) := by
      rw [mul_add, mul_one, show 2 * (1 - p) * ((1 - p ^ (1 / (n : ℝ))) / y) =
        2 * p * (1 - p ^ (1 / (n : ℝ))) by rw [hy']; field_simp]
    _ = _ := by ring

private theorem dualBeta_linear {p : ℝ} {n : ℕ} (hp : 0 < p) (hp' : p < 1) (hn : Odd n) :
    dualBeta p n ≤ 2 * (1 - p ^ (1 + 1 / (n : ℝ))) := by
  by_cases hp₂ : 1 / 2 ≤ p
  · exact dualBeta_linear_of_half hp₂ hp' hn
  have hsym : dualBeta p n = dualBeta (1 - p) n := by
    unfold dualBeta
    rw [show 1 - (1 - p) = p by ring, add_comm (p ^ (n : ℝ))]
    ring
  rw [hsym]
  refine (dualBeta_linear_of_half (by linarith) (by linarith) hn).trans ?_
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn.pos
  have hpow := Real.rpow_le_rpow hp.le (show p ≤ 1 - p by linarith)
    (show 0 ≤ 1 + 1 / (n : ℝ) by positivity)
  linarith

private theorem cross_le_one {a b c d : ℝ} (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (ha₁ : a ≤ 1) (hb₁ : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) (hc' : c ≤ 2 * (1 - a)) (hd' : d ≤ 2 * (1 - b)) :
    b * c + a * d ≤ 1 := by
  by_cases ha : a ≤ 1 / 2 <;> by_cases hb : b ≤ 1 / 2
  · nlinarith [mul_le_mul_of_nonneg_left hc hb₀, mul_le_mul_of_nonneg_left hd ha₀]
  · nlinarith [mul_le_mul_of_nonneg_left hc hb₀, mul_le_mul_of_nonneg_left hd' ha₀,
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb₁)]
  · nlinarith [mul_le_mul_of_nonneg_left hc' hb₀, mul_le_mul_of_nonneg_left hd ha₀,
      mul_nonneg (sub_nonneg.mpr ha₁) (sub_nonneg.mpr hb)]
  · nlinarith [mul_le_mul_of_nonneg_left hc' hb₀, mul_le_mul_of_nonneg_left hd' ha₀,
      mul_nonneg (show 0 ≤ a - 1 / 2 by linarith) (show 0 ≤ b - 1 / 2 by linarith)]

private def momentWeight (p r : ℝ) : ℝ :=
  p ^ (-r) + (1 - p) ^ (-r)

private theorem momentWeight_pos {p r : ℝ} (hp : 0 < p) (hp' : p < 1) :
    0 < momentWeight p r :=
  add_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (sub_pos.mpr hp') _)

private theorem dualBeta_eq_weight {p r : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r) :
    (2 / momentWeight p r ^ (1 / (r + 1))) ^ (1 + 1 / r) = dualBeta p r := by
  have hq := sub_pos.mpr hp'
  have hc := momentWeight_pos (r := r) hp hp'
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hexp : 1 / (r + 1) * (1 + 1 / r) = 1 / r := by
    field_simp [hr.ne', show r + 1 ≠ 0 by positivity]
    <;> ring
  have hw : momentWeight p r = (p ^ r + (1 - p) ^ r) / (p * (1 - p)) ^ r := by
    unfold momentWeight
    rw [Real.rpow_neg hp.le, Real.rpow_neg hq.le, Real.mul_rpow hp.le hq.le]
    field_simp
    <;> ring
  rw [Real.div_rpow htwo.le (by positivity), ← Real.rpow_mul hc.le, hexp, hw,
    Real.div_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (mul_nonneg hp.le hq.le), show r * (1 / r) = 1 by field_simp,
    Real.rpow_one, Real.rpow_add htwo, Real.rpow_one]
  unfold dualBeta
  rw [Real.div_rpow htwo.le (by positivity)]
  field_simp
  <;> ring

private theorem weighted_sum_power {p t x z : ℝ} {n : ℕ}
    (hp : 0 < p) (hp' : p < 1) (ht : 0 < t) (ht' : t < 1)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hn : Odd n) :
    (2 * (t * x + p * z)) ^ (n + 1) ≤
      momentWeight p n * x ^ (n + 1) + momentWeight t n * z ^ (n + 1) := by
  let r : ℝ := n
  let q := r + 1
  let q' := 1 + 1 / r
  have hr : 0 < r := by dsimp [r]; exact_mod_cast hn.pos
  have hr₁ : 1 ≤ r := by dsimp [r]; exact_mod_cast hn.pos
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : 0 < q' := by dsimp [q']; positivity
  have hconj : Real.HolderConjugate q q' := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨by dsimp [q]; linarith, ?_⟩
    dsimp [q, q']
    field_simp [hr.ne', show r + 1 ≠ 0 by positivity]
    <;> ring
  have hcp := momentWeight_pos (r := r) hp hp'
  have hct := momentWeight_pos (r := r) ht ht'
  let A := momentWeight p r ^ (1 / q)
  let B := momentWeight t r ^ (1 / q)
  have hA : 0 < A := Real.rpow_pos_of_pos hcp _
  have hB : 0 < B := Real.rpow_pos_of_pos hct _
  let f : Bool → ℝ := fun b => if b then A * x else B * z
  let g : Bool → ℝ := fun b => if b then 2 * t / A else 2 * p / B
  have hf₀ : ∀ i ∈ (univ : Finset Bool), 0 ≤ f i := by intro i _; cases i <;> simp [f] <;> positivity
  have hg₀ : ∀ i ∈ (univ : Finset Bool), 0 ≤ g i := by intro i _; cases i <;> simp [g] <;> positivity
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg univ hconj hf₀ hg₀
  have hfg : ∑ i : Bool, f i * g i = 2 * (t * x + p * z) := by
    simp only [Fintype.sum_bool, f, g, Bool.false_eq_true, if_false, if_true]
    field_simp
    <;> ring
  have hexp : 1 / q * q = 1 := by field_simp
  have hf : ∑ i : Bool, f i ^ q = momentWeight p r * x ^ q + momentWeight t r * z ^ q := by
    simp only [Fintype.sum_bool, f, Bool.false_eq_true, if_false, if_true]
    rw [Real.mul_rpow hA.le hx, Real.mul_rpow hB.le hz]
    dsimp [A, B]
    rw [← Real.rpow_mul hcp.le, ← Real.rpow_mul hct.le, hexp, Real.rpow_one, Real.rpow_one]
  have hg : ∑ i : Bool, g i ^ q' ≤ 1 := by
    have h₁ : 2 * p / B = (2 / B) * p := by ring
    have h₂ : 2 * t / A = (2 / A) * t := by ring
    simp only [Fintype.sum_bool, g, Bool.false_eq_true, if_false, if_true]
    rw [h₁, h₂, Real.mul_rpow (by positivity) hp.le, Real.mul_rpow (by positivity) ht.le]
    have hpa : 0 ≤ p ^ q' := by positivity
    have hta : 0 ≤ t ^ q' := by positivity
    have hβ₁ : (2 / A) ^ q' = dualBeta p r := dualBeta_eq_weight hp hp' hr
    have hβ₂ : (2 / B) ^ q' = dualBeta t r := dualBeta_eq_weight ht ht' hr
    rw [hβ₁, hβ₂]
    simpa only [mul_comm, add_comm] using
      (cross_le_one hpa hta
        (Real.rpow_le_one hp.le hp'.le hq'.le) (Real.rpow_le_one ht.le ht'.le hq'.le)
        (dualBeta_one hp hp' hr₁) (dualBeta_one ht ht' hr₁)
        (dualBeta_linear hp hp' hn) (dualBeta_linear ht ht' hn))
  have hroot : (∑ i : Bool, g i ^ q') ^ (1 / q') ≤ 1 :=
    Real.rpow_le_one (sum_nonneg fun i hi => Real.rpow_nonneg (hg₀ i hi) _) hg (by positivity)
  rw [hfg, hf] at hh
  have hmoment : 0 ≤ momentWeight p r * x ^ q + momentWeight t r * z ^ q := by positivity
  have hh' := hh.trans (mul_le_of_le_one_right (Real.rpow_nonneg hmoment _) hroot)
  have hh'' := Real.rpow_le_rpow (show 0 ≤ 2 * (t * x + p * z) by positivity) hh' hq.le
  rw [← Real.rpow_mul hmoment, hexp, Real.rpow_one] at hh''
  have hqcast : q = ((n + 1 : ℕ) : ℝ) := by simp [q, r]
  simpa only [hqcast, Real.rpow_natCast] using hh''

/-- The absolute sum of two independent, centered variables bounded by one has mean at most one. -/
theorem expected_abs_add_le_one {A B : Type*} [Fintype A] [Fintype B]
    (w : A → ℝ) (v : B → ℝ) (x : A → ℝ) (y : B → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j)
    (hw₁ : ∑ i, w i = 1) (hv₁ : ∑ j, v j = 1)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1)
    (hy₀ : ∑ j, v j * y j = 0) :
    (∑ i, ∑ j, w i * v j * |x i + y j|) ≤ 1 := by
  have hpoint (i : A) (j : B) : |x i + y j| ≤ 1 + x i * y j := by
    obtain ⟨hxl, hxu⟩ := abs_le.mp (hx i)
    obtain ⟨hyl, hyu⟩ := abs_le.mp (hy j)
    apply abs_le.mpr
    constructor
    · have hu : 0 ≤ 1 + x i := by linarith
      have hv : 0 ≤ 1 + y j := by linarith
      nlinarith only [mul_nonneg hu hv]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hxu) (sub_nonneg.mpr hyu)]
  calc
    _ ≤ ∑ i, ∑ j, w i * v j * (1 + x i * y j) := by
      exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hpoint i j) (mul_nonneg (hw i) (hv j))
    _ = ∑ i, (w i * (∑ j, v j) + (w i * x i) * (∑ j, v j * y j)) := by
      apply sum_congr rfl
      intro i _
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring
    _ = 1 := by simp [hy₀, hv₁, hw₁]

private def pairMean (p x : ℝ) (f : ℝ → ℝ) : ℝ :=
  p * f (-(x / p)) + (1 - p) * f (x / (1 - p))

private theorem pairMean_moment {p x : ℝ} {n : ℕ} (hp : 0 < p) (hp' : p < 1) (hx : 0 ≤ x) :
    pairMean p x (fun a => |a| ^ (n + 1)) = momentWeight p n * x ^ (n + 1) := by
  have hq := sub_pos.mpr hp'
  have ha : 0 ≤ x / p := div_nonneg hx hp.le
  have hb : 0 ≤ x / (1 - p) := div_nonneg hx hq.le
  unfold pairMean momentWeight
  simp only [abs_neg, abs_of_nonneg ha, abs_of_nonneg hb, Real.rpow_neg hp.le,
    Real.rpow_neg hq.le, Real.rpow_natCast, div_pow, pow_succ _ n]
  field_simp
  <;> ring

private theorem pairMean_jensen {p x : ℝ} {n : ℕ} (hp : 0 < p) (hp' : p < 1) (hx : 0 ≤ x) :
    (2 * x) ^ (n + 1) ≤ pairMean p x (fun a => |a| ^ (n + 1)) := by
  have ha : 0 ≤ x / p := by positivity
  have hb : 0 ≤ x / (1 - p) := by positivity
  have hj := (convexOn_rpow (p := ((n + 1 : ℕ) : ℝ)) (by exact_mod_cast (Nat.succ_pos n))).2
    (show x / p ∈ Set.Ici 0 from ha) (show x / (1 - p) ∈ Set.Ici 0 from hb)
    hp.le (sub_nonneg.mpr hp'.le) (show p + (1 - p) = 1 by ring)
  simp only [smul_eq_mul, Real.rpow_natCast] at hj
  have hsum : p * (x / p) + (1 - p) * (x / (1 - p)) = 2 * x := by
    field_simp
    <;> ring
  rw [hsum] at hj
  simpa only [pairMean, abs_neg, abs_of_nonneg ha, abs_of_nonneg hb] using hj

private theorem pair_power_sum {p t x z : ℝ} {n : ℕ}
    (hp : 0 < p) (hp' : p < 1) (ht : 0 < t) (ht' : t < 1)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hn : Odd n) :
    (pairMean p x (fun a => pairMean t z (fun b => |a + b|))) ^ (n + 1) ≤
      pairMean p x (fun a => |a| ^ (n + 1)) + pairMean t z (fun b => |b| ^ (n + 1)) := by
  let a := x / p
  let b := x / (1 - p)
  let c := z / t
  let d := z / (1 - t)
  have ha : 0 ≤ a := div_nonneg hx hp.le
  have hb : 0 ≤ b := div_nonneg hx (sub_nonneg.mpr hp'.le)
  have hc : 0 ≤ c := div_nonneg hz ht.le
  have hd : 0 ≤ d := div_nonneg hz (sub_nonneg.mpr ht'.le)
  have hax : p * a = x := mul_div_cancel₀ _ hp.ne'
  have hbx : (1 - p) * b = x := mul_div_cancel₀ _ (sub_pos.mpr hp').ne'
  have hcz : t * c = z := mul_div_cancel₀ _ ht.ne'
  have hdz : (1 - t) * d = z := mul_div_cancel₀ _ (sub_pos.mpr ht').ne'
  let E := p * (t * (a + c) + (1 - t) * |d - a|) +
    (1 - p) * (t * |b - c| + (1 - t) * (b + d))
  have hform : pairMean p x (fun a => pairMean t z (fun b => |a + b|)) = E := by
    unfold pairMean E
    change p * (t * |-a + -c| + (1 - t) * |-a + d|) +
      (1 - p) * (t * |b + -c| + (1 - t) * |b + d|) = _
    rw [← neg_add, abs_neg, abs_of_nonneg (add_nonneg ha hc), abs_of_nonneg (add_nonneg hb hd),
      add_comm (-a) d]
    rfl
  have hm {u v : ℝ} (hu : 0 < u) (hv : u < 1) :
      0 ≤ pairMean u v (fun a => |a| ^ (n + 1)) := by
    unfold pairMean
    exact add_nonneg (mul_nonneg hu.le (pow_nonneg (abs_nonneg _) _))
      (mul_nonneg (sub_nonneg.mpr hv.le) (pow_nonneg (abs_nonneg _) _))
  rw [hform]
  by_cases hda : a ≤ d <;> by_cases hbc : c ≤ b
  · have hE : E = 2 * (t * x + p * z) := by
      dsimp [E]
      rw [abs_of_nonneg (sub_nonneg.mpr hda), abs_of_nonneg (sub_nonneg.mpr hbc)]
      linear_combination (2 * t - 1) * hax + hbx + p * hcz + p * hdz +
        (1 - p) * (hdz - hcz)
    rw [hE, pairMean_moment hp hp' hx, pairMean_moment ht ht' hz]
    exact weighted_sum_power hp hp' ht ht' hx hz hn
  · have hE : E = 2 * z := by
      dsimp [E]
      rw [abs_of_nonneg (sub_nonneg.mpr hda), abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hbc))]
      linear_combination (2 * t - 1) * (hax - hbx) + hcz + hdz
    rw [hE]
    exact (pairMean_jensen ht ht' hz).trans (le_add_of_nonneg_left (hm hp hp'))
  · have hE : E = 2 * x := by
      dsimp [E]
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hda)), abs_of_nonneg (sub_nonneg.mpr hbc)]
      linear_combination hax + hbx + (2 * p - 1) * (hcz - hdz)
    rw [hE]
    exact (pairMean_jensen hp hp' hx).trans (le_add_of_nonneg_right (hm ht ht'))
  · have hE : E = 2 * ((1 - t) * x + (1 - p) * z) := by
      dsimp [E]
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hda)),
        abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hbc))]
      linear_combination hax + (1 - 2 * t) * hbx + hcz + (1 - 2 * p) * hdz
    have hsym (u : ℝ) : momentWeight (1 - u) n = momentWeight u n := by
      unfold momentWeight
      rw [show 1 - (1 - u) = u by ring, add_comm]
    rw [hE, pairMean_moment hp hp' hx, pairMean_moment ht ht' hz]
    simpa only [hsym] using weighted_sum_power (sub_pos.mpr hp') (by linarith : 1 - p < 1)
      (sub_pos.mpr ht') (by linarith : 1 - t < 1) hx hz hn

private theorem meanZero_expect_nonneg {A : Type*} [Fintype A]
    (w x : A → ℝ) (f : ℝ → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∑ i, w i * x i = 0)
    (hpair : ∀ p t : ℝ, 0 < p → p < 1 → 0 ≤ t → 0 ≤ pairMean p t f) :
    0 ≤ ∑ i, w i * f (x i) := by
  classical
  let negs := univ.filter fun i => x i < 0
  let poss := univ.filter fun i => 0 < x i
  let zeros := univ.filter fun i => x i = 0
  have hn (i) (hi : i ∈ negs) : x i < 0 := (mem_filter.mp hi).2
  have hp (i) (hi : i ∈ poss) : 0 < x i := (mem_filter.mp hi).2
  have hz (i) (hi : i ∈ zeros) : x i = 0 := (mem_filter.mp hi).2
  have hsplit (g : A → ℝ) :
      (∑ i ∈ negs, g i) + (∑ i ∈ poss, g i) + (∑ i ∈ zeros, g i) = ∑ i, g i := by
    simp only [negs, poss, zeros, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy (x i) 0 with hi | hi | hi
    · simp [hi, hi.ne, not_lt_of_gt hi]
    · simp [hi]
    · simp [hi, hi.ne', not_lt_of_gt hi]
  have hf₀ : 0 ≤ f 0 := by
    have h := hpair (1 / 2) 0 (by norm_num) (by norm_num) le_rfl
    norm_num [pairMean] at h
    linarith only [h]
  let T := ∑ i ∈ poss, w i * x i
  have hT₀ : 0 ≤ T := sum_nonneg fun i hi => mul_nonneg (hw i) (hp i hi).le
  have hneg : ∑ i ∈ negs, w i * (-x i) = T := by
    have hzeros : ∑ i ∈ zeros, w i * x i = 0 :=
      sum_eq_zero fun i hi => by rw [hz i hi, mul_zero]
    have h := hsplit (fun i => w i * x i)
    rw [hx, hzeros, add_zero] at h
    simp only [mul_neg, sum_neg_distrib]
    change _ + T = 0 at h
    linarith only [h]
  have hzero : 0 ≤ ∑ i ∈ zeros, w i * f (x i) :=
    sum_nonneg fun i hi => by rw [hz i hi]; exact mul_nonneg (hw i) hf₀
  rw [← hsplit (fun i => w i * f (x i))]
  apply add_nonneg _ hzero
  rcases hT₀.eq_or_lt with hT | hT
  · have hpos_terms : ∀ i ∈ poss, w i * x i = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun i hi => mul_nonneg (hw i) (hp i hi).le)).mp hT.symm
    have hneg_terms : ∀ i ∈ negs, w i * (-x i) = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun i hi => mul_nonneg (hw i) (neg_nonneg.mpr (hn i hi).le))).mp
        (hneg.trans hT.symm)
    have hposf : ∑ i ∈ poss, w i * f (x i) = 0 := sum_eq_zero fun i hi => by
      rw [(mul_eq_zero.mp (hpos_terms i hi)).resolve_right (hp i hi).ne', zero_mul]
    have hnegf : ∑ i ∈ negs, w i * f (x i) = 0 := sum_eq_zero fun i hi => by
      rw [(mul_eq_zero.mp (hneg_terms i hi)).resolve_right (neg_ne_zero.mpr (hn i hi).ne), zero_mul]
    rw [hposf, hnegf, add_zero]
  · have hpoint (i j : A) (hi : i ∈ negs) (hj : j ∈ poss) :
        0 ≤ x j * f (x i) + (-x i) * f (x j) := by
      let a := - x i
      let b := x j
      let p := b / (a + b)
      have ha : 0 < a := neg_pos.mpr (hn i hi)
      have hb : 0 < b := hp j hj
      have hp₀ : 0 < p := div_pos hb (add_pos ha hb)
      have hp₁ : p < 1 := (div_lt_one (add_pos ha hb)).mpr (by linarith only [ha])
      have hp' : 1 - p = a / (a + b) := by dsimp [p]; field_simp; ring
      have h₁ : p * a / p = a := mul_div_cancel_left₀ _ hp₀.ne'
      have h₂ : p * a / (1 - p) = b := by
        rw [hp']
        dsimp [p]
        field_simp
      have h := hpair p (p * a) hp₀ hp₁ (mul_nonneg hp₀.le ha.le)
      unfold pairMean at h
      rw [h₁, h₂, hp'] at h
      change 0 ≤ b / (a + b) * f (-a) + a / (a + b) * f b at h
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ (add_pos ha hb), zero_mul] at h
      simpa only [a, b, neg_neg] using h
    have hsum : 0 ≤ ∑ i ∈ negs, ∑ j ∈ poss,
        w i * w j * (x j * f (x i) + (-x i) * f (x j)) :=
      sum_nonneg fun i hi => sum_nonneg fun j hj =>
        mul_nonneg (mul_nonneg (hw i) (hw j)) (hpoint i j hi hj)
    have hfactor : (∑ i ∈ negs, ∑ j ∈ poss,
        w i * w j * (x j * f (x i) + (-x i) * f (x j))) =
        ((∑ i ∈ negs, w i * f (x i)) + (∑ i ∈ poss, w i * f (x i))) * T := by
      calc
        _ = ∑ i ∈ negs, ((w i * f (x i)) * T + (w i * (-x i)) * (∑ j ∈ poss, w j * f (x j))) := by
          apply sum_congr rfl
          intro i _
          simp only [T, mul_sum, ← sum_add_distrib]
          apply sum_congr rfl
          intro j _
          ring
        _ = _ := by rw [sum_add_distrib, ← sum_mul, ← sum_mul, hneg, add_mul]; ring
    rw [hfactor] at hsum
    exact nonneg_of_mul_nonneg_left hsum hT

private theorem tangent_power {u T : ℝ} (hu : 0 ≤ u) (hT : 0 ≤ T) (n : ℕ) :
    (T ^ n * ((n : ℝ) + 1)) * u - (n : ℝ) * T ^ (n + 1) ≤ u ^ (n + 1) := by
  let f : ℝ → ℝ := fun x => x ^ (n + 1)
  have hf : ConvexOn ℝ (Set.Ici 0) f := by
    simpa only [f, Real.rpow_natCast] using
      (convexOn_rpow (p := ((n + 1 : ℕ) : ℝ)) (by exact_mod_cast Nat.succ_pos n))
  have hder : HasDerivAt f (((n : ℝ) + 1) * T ^ n) T := by
    simpa [f] using hasDerivAt_pow (n + 1) T
  have hTm : T ∈ Set.Ici 0 := hT
  have hum : u ∈ Set.Ici 0 := hu
  have hlin : f T + ((n : ℝ) + 1) * T ^ n * (u - T) ≤ f u := by
    rcases lt_trichotomy T u with h | rfl | h
    · have hs := hf.le_slope_of_hasDerivAt hTm hum h hder
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
      linarith only [hs]
    · simp
    · have hs := hf.slope_le_of_hasDerivAt hum hTm h hder
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
      linarith only [hs]
  dsimp [f] at hlin
  rw [pow_succ T] at hlin ⊢
  nlinarith only [hlin]

private theorem pairMean_add (p s : ℝ) (f g : ℝ → ℝ) :
    pairMean p s (fun x => f x + g x) = pairMean p s f + pairMean p s g := by
  unfold pairMean
  ring

private theorem pairMean_const (p s c : ℝ) : pairMean p s (fun _ => c) = c := by
  unfold pairMean
  ring

private theorem pairMean_mul (p s c : ℝ) (f : ℝ → ℝ) :
    pairMean p s (fun x => c * f x) = c * pairMean p s f := by
  unfold pairMean
  ring

/-- Even moments of two independent, centered finite laws dominate the matching
power of their mean absolute sum. Independence is expressed by product weights. -/
theorem two_variable_power_sum {A B : Type*} [Fintype A] [Fintype B]
    (w : A → ℝ) (v : B → ℝ) (x : A → ℝ) (y : B → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j)
    (hw₁ : ∑ i, w i = 1) (hv₁ : ∑ j, v j = 1)
    (hx : ∑ i, w i * x i = 0) (hy : ∑ j, v j * y j = 0) (m : ℕ) (hm : 0 < m) :
    (∑ i, ∑ j, w i * v j * |x i + y j|) ^ (2 * m) ≤
      (∑ i, w i * |x i| ^ (2 * m)) + (∑ j, v j * |y j| ^ (2 * m)) := by
  let T := ∑ i, ∑ j, w i * v j * |x i + y j|
  have hT : 0 ≤ T := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hw i) (hv j)) (abs_nonneg _)
  let n := 2 * m - 1
  have hn : Odd n := ⟨m - 1, by dsimp [n]; omega⟩
  have hnm : n + 1 = 2 * m := by dsimp [n]; omega
  let c := T ^ n * ((n : ℝ) + 1)
  let d := (n : ℝ) * T ^ (n + 1)
  let F := fun a b : ℝ => |a| ^ (n + 1) + |b| ^ (n + 1) + d + (-c) * |a + b|
  have hpair (p t s z : ℝ) (hp : 0 < p) (hp' : p < 1) (ht : 0 < t) (ht' : t < 1)
      (hs : 0 ≤ s) (hz : 0 ≤ z) :
      0 ≤ pairMean p s (fun a => pairMean t z (F a)) := by
    let U := pairMean p s (fun a => pairMean t z (fun b => |a + b|))
    have hU : 0 ≤ U := by unfold U pairMean; positivity
    have hh := (tangent_power hU hT n).trans (pair_power_sum hp hp' ht ht' hs hz hn)
    change c * U - d ≤ _ at hh
    have hform : pairMean p s (fun a => pairMean t z (F a)) =
        pairMean p s (fun a => |a| ^ (n + 1)) + pairMean t z (fun b => |b| ^ (n + 1)) +
          d + (-c) * U := by
      simp only [F, pairMean_add, pairMean_const, pairMean_mul, U]
    rw [hform]
    linarith only [hh]
  have hl (p s : ℝ) (hp : 0 < p) (hp' : p < 1) (hs : 0 ≤ s) :
      0 ≤ ∑ j, v j * pairMean p s (fun a => F a (y j)) := by
    apply meanZero_expect_nonneg v y (fun b => pairMean p s (fun a => F a b)) hv hy
    intro t z ht ht' hz
    have h := hpair p t s z hp hp' ht ht' hs hz
    unfold pairMean at h ⊢
    linarith only [h]
  have hsum : 0 ≤ ∑ i, w i * (∑ j, v j * F (x i) (y j)) := by
    apply meanZero_expect_nonneg w x (fun a => ∑ j, v j * F a (y j)) hw hx
    intro p s hp hp' hs
    have h := hl p s hp hp' hs
    unfold pairMean at h ⊢
    rwa [mul_sum, mul_sum, ← sum_add_distrib, show
      (fun j => p * (v j * F (-(s / p)) (y j)) +
          (1 - p) * (v j * F (s / (1 - p)) (y j))) =
        (fun j => v j * (p * F (-(s / p)) (y j) + (1 - p) * F (s / (1 - p)) (y j))) by
      funext j; ring]
  have hcalc : (∑ i, w i * (∑ j, v j * F (x i) (y j))) =
      (∑ i, w i * |x i| ^ (n + 1)) + (∑ j, v j * |y j| ^ (n + 1)) + d - c * T := by
    calc
      _ = ∑ i, (w i * |x i| ^ (n + 1) +
          w i * (∑ j, v j * |y j| ^ (n + 1)) + w i * d -
          c * (∑ j, w i * v j * |x i + y j|)) := by
        apply sum_congr rfl
        intro i _
        simp only [F, mul_add, sum_add_distrib, ← sum_mul, hv₁, one_mul, mul_sum]
        rw [sub_eq_add_neg, ← sum_neg_distrib]
        congr 1
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, hw₁,
          one_mul, one_mul, ← mul_sum]
  rw [hcalc] at hsum
  have hcancel : c * T = d + T ^ (n + 1) := by dsimp [c, d]; rw [pow_succ T]; ring
  rw [hcancel] at hsum
  change T ^ (2 * m) ≤ _
  rw [← hnm]
  linarith only [hsum]

end

end InfoTheory.PaperProofs.CeoSymmetricExactRegion
