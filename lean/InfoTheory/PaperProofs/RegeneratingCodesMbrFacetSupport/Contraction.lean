import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open Finset Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.RegeneratingCodesMbrFacet

abbrev Interior (K : ℕ) := ↥(Icc 2 K : Finset ℕ)

noncomputable def coordinate {K : ℕ} (w : Interior K → ℝ) (i : ℕ) : ℝ :=
  if hi : i ∈ (Icc 2 K : Finset ℕ) then w ⟨i, hi⟩ else 0

@[simp] theorem coordinate_apply {K : ℕ} (w : Interior K → ℝ) (i : Interior K) :
    coordinate w i = w i := dite_eq_left i.property

noncomputable def moment (w : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ Icc 2 r, (j : ℝ) * (j - 1) * w j

noncomputable def denominator (r : ℕ) : ℝ := (r - 1 : ℝ) * r * (r + 1)

theorem denominator_pos {r : ℕ} (hr : 2 ≤ r) : 0 < denominator r := by
  have : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have : 0 < (r : ℝ) - 1 := by linarith
  unfold denominator
  positivity

theorem moment_one (r : ℕ) (hr : 1 ≤ r) :
    moment (fun _ => 1) r = denominator r / 3 := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr' : 1 ≤ r
    · unfold moment at *
      rw [sum_Icc_succ_top (by omega : 2 ≤ r + 1), ih hr']
      simp [denominator]
      ring
    · obtain rfl : r = 0 := by omega
      norm_num [moment, denominator, Icc_eq_empty_of_lt]

/-- The linear part of the dual recurrence, with interior indexed by `2 ≤ i ≤ K`
    and reverse index `r = K + 2 - i`. -/
noncomputable def dualOperator (K : ℕ) (t : ℝ) (w : Interior K → ℝ)
    (i : Interior K) : ℝ :=
  (t / (t + 1)) * coordinate w (i.val - 1) +
    moment (coordinate w) (K + 2 - i.val) / ((t + 1) * denominator (K + 2 - i.val))

theorem dualOperator_linear (K : ℕ) (t : ℝ) :
    IsLinearMap ℝ (dualOperator K t) where
  map_add x y := by
    have hc (j : ℕ) : coordinate (x + y) j = coordinate x j + coordinate y j := by
      unfold coordinate
      split <;> simp
    funext i
    simp only [Pi.add_apply, dualOperator, moment, hc, mul_add, sum_add_distrib, add_div]
    ring
  map_smul c x := by
    have hc (j : ℕ) : coordinate (c • x) j = c * coordinate x j := by
      unfold coordinate
      split <;> simp
    have hm (r : ℕ) : moment (coordinate (c • x)) r = c * moment (coordinate x) r := by
      unfold moment
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [hc]
      ring
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, dualOperator, hc, hm]
    ring

noncomputable def dualForcing (K : ℕ) (t : ℝ) (i : Interior K) : ℝ :=
  if i.val = 2 then t / (t + 1) else 0

noncomputable def dualRatio (t : ℝ) : NNReal := Real.toNNReal ((3 * t + 1) / (3 * t + 3))

theorem dualRatio_coe (t : ℝ) (ht : 0 ≤ t) :
    (dualRatio t : ℝ) = (3 * t + 1) / (3 * t + 3) :=
  Real.coe_toNNReal _ (by positivity)

theorem dualOperator_nonneg {K : ℕ} {t : ℝ} (ht : 0 ≤ t) {w : Interior K → ℝ}
    (hw : ∀ i, 0 ≤ w i) (i : Interior K) : 0 ≤ dualOperator K t w i := by
  have hc (j : ℕ) : 0 ≤ coordinate w j := by
    unfold coordinate
    split
    · exact hw _
    · rfl
  have hi := mem_Icc.mp i.property
  have hr : 2 ≤ K + 2 - i.val := by omega
  have hd := denominator_pos hr
  have hm : 0 ≤ moment (coordinate w) (K + 2 - i.val) := by
    refine sum_nonneg fun j hj => ?_
    have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (hc j)
  exact add_nonneg (mul_nonneg (by positivity) (hc _)) (div_nonneg hm (by positivity))

theorem dualOperator_contracting (K : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ContractingWith (dualRatio t) (dualOperator K t) := by
  have ht1 : 0 < t + 1 := by linarith
  have hratio := dualRatio_coe t ht
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun w z => ?_⟩
  · change (dualRatio t : ℝ) < 1
    rw [hratio, div_lt_iff₀ (by linarith : 0 < 3 * t + 3)]
    linarith
  · rw [dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    let r := K + 2 - i.val
    have hi := mem_Icc.mp i.property
    have hr : 2 ≤ r := by dsimp [r]; omega
    have hd := denominator_pos hr
    have hc (j : ℕ) : |coordinate w j - coordinate z j| ≤ ‖w - z‖ := by
      unfold coordinate
      split
      · exact norm_le_pi_norm (w - z) _
      · simp
    have hm :
        |moment (coordinate w) r - moment (coordinate z) r| ≤
          (denominator r / 3) * ‖w - z‖ := by
      unfold moment
      rw [← sum_sub_distrib]
      calc
        _ ≤ ∑ j ∈ Icc 2 r, |(j : ℝ) * (j - 1) * coordinate w j -
             (j : ℝ) * (j - 1) * coordinate z j| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Icc 2 r, (j : ℝ) * (j - 1) * ‖w - z‖ := by
          refine sum_le_sum fun j hj => ?_
          have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
          have hjp : 0 ≤ (j : ℝ) - 1 := by linarith
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) * (j - 1))]
          exact mul_le_mul_of_nonneg_left (hc j) (by positivity)
        _ = _ := by
          rw [← sum_mul, ← moment_one r (by omega)]
          simp [moment]
    have hcoeff : 0 ≤ t / (t + 1) := by positivity
    change |dualOperator K t w i - dualOperator K t z i| ≤ (dualRatio t : ℝ) * ‖w - z‖
    unfold dualOperator
    change |t / (t + 1) * coordinate w (i.val - 1) +
          moment (coordinate w) r / ((t + 1) * denominator r) -
        (t / (t + 1) * coordinate z (i.val - 1) +
          moment (coordinate z) r / ((t + 1) * denominator r))| ≤ _
    rw [add_sub_add_comm, ← mul_sub, ← sub_div]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_of_nonneg hcoeff, abs_div, abs_of_pos (mul_pos ht1 hd)]
    calc
      _ ≤ t / (t + 1) * ‖w - z‖ + (denominator r / 3 * ‖w - z‖) / ((t + 1) * denominator r) :=
        add_le_add (mul_le_mul_of_nonneg_left (hc _) hcoeff)
          (div_le_div_of_nonneg_right hm (by positivity))
      _ = _ := by rw [hratio]; field_simp

theorem exists_nonnegative_fixedPoint (K : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∃ w : Interior K → ℝ, (∀ i, 0 ≤ w i) ∧
      ∀ i, w i - dualOperator K t w i = dualForcing K t i := by
  let f : (Interior K → ℝ) → (Interior K → ℝ) := fun w i =>
    dualOperator K t w i + dualForcing K t i
  have hf : ContractingWith (dualRatio t) f := by
    obtain ⟨hρ, hT⟩ := dualOperator_contracting K t ht
    refine ⟨hρ, LipschitzWith.of_dist_le_mul fun w z => ?_⟩
    have he : f w - f z = dualOperator K t w - dualOperator K t z := by
      ext i
      simp [f]
    simpa only [dist_eq_norm, he] using hT.dist_le_mul w z
  obtain ⟨w, hw, hlim, _⟩ := hf.exists_fixedPoint 0 (edist_ne_top _ _)
  refine ⟨w, ?_, fun i => ?_⟩
  · have hn (n : ℕ) (i : Interior K) : 0 ≤ (f^[n] 0) i := by
      induction n generalizing i with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact add_nonneg (dualOperator_nonneg ht ih i)
          (by unfold dualForcing; split <;> positivity)
    intro i
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      ((continuous_apply i).continuousAt.tendsto.comp hlim) (fun n => hn n i)
  · have hi := congrFun hw.eq i
    change dualOperator K t w i + dualForcing K t i = w i at hi
    linarith

noncomputable def momentAverage (w : ℕ → ℝ) (r : ℕ) : ℝ :=
  moment w r / denominator r

theorem momentAverage_nonneg {w : ℕ → ℝ} (hw : ∀ r, 0 ≤ w r) (r : ℕ) :
    0 ≤ momentAverage w r := by
  by_cases hr : 2 ≤ r
  · refine div_nonneg (sum_nonneg fun j hj => ?_) (denominator_pos hr).le
    have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (hw j)
  · have he : Icc 2 r = ∅ := Icc_eq_empty_of_lt (by omega)
    simp [momentAverage, moment, he]

@[simp] theorem momentAverage_one (w : ℕ → ℝ) : momentAverage w 1 = 0 := by
  norm_num [momentAverage, moment, Icc_eq_empty_of_lt]

theorem moment_succ (w : ℕ → ℝ) {r : ℕ} (hr : 1 ≤ r) :
    moment w (r + 1) = moment w r + (r + 1 : ℝ) * r * w (r + 1) := by
  unfold moment
  rw [sum_Icc_succ_top (by omega : 2 ≤ r + 1)]
  push_cast
  ring

theorem momentAverage_recurrence (w : ℕ → ℝ) {r : ℕ} (hr : 2 ≤ r) :
    ((r : ℝ) + 1) * momentAverage w r -
      ((r : ℝ) - 2) * momentAverage w (r - 1) = w r := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hs : 1 ≤ s := by omega
  rw [Nat.add_sub_cancel, show (s + 1 : ℕ) = s + 1 by rfl]
  rw [momentAverage, moment_succ w hs, momentAverage]
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  by_cases hs' : s = 1
  · subst s
    norm_num [moment, denominator, Icc_eq_empty_of_lt]
    ring
  · have hs2 : 2 ≤ s := by omega
    have ha := (denominator_pos hs2).ne'
    have hb := (denominator_pos (r := s + 1) (by omega)).ne'
    field_simp
    simp [denominator]
    ring

theorem momentAverage_sum (w : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    (∑ r ∈ Icc 2 K, momentAverage w r) =
      ((∑ r ∈ Icc 2 K, w r) - ((K : ℝ) - 1) * momentAverage w K) / 2 := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases hK' : 1 ≤ K
    · rw [sum_Icc_succ_top (by omega : 2 ≤ K + 1), ih hK',
        sum_Icc_succ_top (by omega : 2 ≤ K + 1)]
      have he := momentAverage_recurrence w (r := K + 1) (by omega)
      rw [Nat.add_sub_cancel] at he
      push_cast at he ⊢
      linarith
    · obtain rfl : K = 0 := by omega
      norm_num [Icc_eq_empty_of_lt]

theorem sum_reverse_interior (K : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ Icc 2 K, f (K + 2 - r)) = ∑ i ∈ Icc 2 K, f i := by
  refine sum_bij (fun r _ => K + 2 - r) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    rw [mem_Icc] at hr ⊢
    omega
  · intro r hr s hs he
    rw [mem_Icc] at hr hs
    omega
  · intro r hr
    rw [mem_Icc] at hr
    refine ⟨K + 2 - r, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

theorem sum_diff_interval (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b + 1) :
    (∑ i ∈ Icc a b, (f (i + 1) - f i)) = f (b + 1) - f a := by
  induction b with
  | zero =>
    interval_cases a <;> simp
  | succ b ih =>
    by_cases h : a ≤ b + 1
    · rw [sum_Icc_succ_top h, ih h]
      ring
    · have he : a = b + 2 := by omega
      subst a
      simp [Icc_eq_empty_of_lt]

theorem sum_shift_endpoints (f : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ i ∈ Icc a b, f (i - 1)) =
      (∑ i ∈ Icc a b, f i) + f (a - 1) - f b := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, b = e + 1 := ⟨b - 1, by omega⟩
  have hs : (∑ i ∈ Icc (c + 1) (e + 1), (f i - f (i - 1))) =
      ∑ i ∈ Icc c e, (f (i + 1) - f i) := by
    refine sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_Icc] at hi ⊢
      omega
    · intro i hi j hj he
      rw [mem_Icc] at hi hj
      omega
    · intro i hi
      rw [mem_Icc] at hi
      exact ⟨i + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rw [mem_Icc] at hi
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]
  rw [sum_diff_interval f (by omega), sum_sub_distrib] at hs
  simp only [Nat.add_sub_cancel]
  linarith

/-- The nonnegative solution extended by the boundary weights. -/
theorem exists_dual_weights (K : ℕ) (hK : 2 ≤ K) (t : ℝ) (ht : 0 ≤ t) :
    ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i) ∧ w 1 = 1 ∧
      w (K + 1) = momentAverage w K ∧
      (∀ r ∈ Icc 2 K,
        (t + 1) * w (K + 2 - r) - t * w (K + 1 - r) = momentAverage w r) ∧
      (∑ i ∈ Icc 2 K, w i) + 2 * t * w K + ((K : ℝ) - 1) * w (K + 1) = 2 * t := by
  obtain ⟨v, hv, he⟩ := exists_nonnegative_fixedPoint K t ht
  have hc (j : ℕ) : 0 ≤ coordinate v j := by
    unfold coordinate
    split
    · exact hv _
    · rfl
  let w (i : ℕ) : ℝ := if i = 1 then 1 else
    if i = K + 1 then momentAverage (coordinate v) K else coordinate v i
  have hw (j : ℕ) (hj : j ∈ Icc 2 K) : w j = coordinate v j := by
    rw [mem_Icc] at hj
    simp [w, show j ≠ 1 by omega, show j ≠ K + 1 by omega]
  have hw1 : w 1 = 1 := by simp [w]
  have hm (r : ℕ) (hr : r ≤ K) : momentAverage w r = momentAverage (coordinate v) r := by
    unfold momentAverage moment
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [hw j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans hr⟩)]
  have hb : w (K + 1) = momentAverage w K := by
    simp [w, hm K le_rfl, show K ≠ 0 by omega]
  have hFP (r : ℕ) (hr : r ∈ Icc 2 K) :
      (t + 1) * w (K + 2 - r) - t * w (K + 1 - r) = momentAverage w r := by
    obtain ⟨hr2, hrK⟩ := mem_Icc.mp hr
    let i : Interior K := ⟨K + 2 - r, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hi : i.val = K + 2 - r := rfl
    have hre : K + 2 - i.val = r := by rw [hi]; omega
    have hprev : i.val - 1 = K + 1 - r := by rw [hi]; omega
    have eq := he i
    unfold dualOperator dualForcing at eq
    rw [hre, hprev, ← coordinate_apply v i, ← hw i.val i.property, hi] at eq
    rw [hm r hrK]
    have ht1 : t + 1 ≠ 0 := by linarith
    have hden := (denominator_pos hr2).ne'
    by_cases hri : r = K
    · have hip : K + 1 - r = 1 := by omega
      have hif : K + 2 - r = 2 := by omega
      rw [hip, hw1, hif]
      rw [hif, hip, ite_eq_left rfl] at eq
      have hcoord : coordinate v 1 = 0 := by norm_num [coordinate]
      rw [hcoord, mul_zero, zero_add] at eq
      unfold momentAverage
      field_simp at eq ⊢
      linarith
    · have hp : K + 1 - r ∈ Icc 2 K := mem_Icc.mpr ⟨by omega, by omega⟩
      rw [hw _ hp]
      rw [ite_eq_right (show K + 2 - r ≠ 2 by omega)] at eq
      unfold momentAverage
      field_simp at eq ⊢
      linarith
  refine ⟨w, fun i => ?_, hw1, hb, hFP, ?_⟩
  · unfold w
    split
    · norm_num
    · split
      · exact momentAverage_nonneg hc _
      · exact hc _
  · have hs := sum_congr rfl (fun r hr => hFP r hr)
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum,
      sum_reverse_interior K w] at hs
    have hshiftIndex :
        (∑ r ∈ Icc 2 K, w (K + 1 - r)) = ∑ i ∈ Icc 2 K, w (i - 1) := by
      rw [← sum_reverse_interior K (fun i => w (i - 1))]
      refine sum_congr rfl fun r _ => ?_
      congr 1
      omega
    rw [hshiftIndex, sum_shift_endpoints w (by decide : 1 ≤ 2) hK,
      momentAverage_sum w (by omega), ← hb] at hs
    norm_num at hs
    rw [hw1] at hs
    linarith

end InfoTheory.PaperProofs.RegeneratingCodesMbrFacet
