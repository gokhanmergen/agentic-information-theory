import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Cone
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.Order.Floor.Ring

/-! Bounded integral separators for points outside the normalized entropy slice. -/

open scoped BigOperators
open Set

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

private noncomputable def squaredDistance {n : ℕ} (x y : Vector n) : ℝ :=
  ∑ S, (y S - x S) ^ 2

private theorem continuous_squaredDistance {n : ℕ} (x : Vector n) :
    Continuous (squaredDistance x) := by
  unfold squaredDistance
  fun_prop

/-- The Euclidean squared-distance minimizer gives a separating normal. -/
private theorem closest_normal {n : ℕ} {x y z : Vector n} (hy : y ∈ slice n)
    (hz : z ∈ slice n) (hmin : ∀ w ∈ slice n, squaredDistance x y ≤ squaredDistance x w) :
    squaredDistance x y ≤ pairing (y - x) (z - x) := by
  let p : ℝ := ∑ S, (y S - x S) * (z S - y S)
  let q : ℝ := ∑ S, (z S - y S) ^ 2
  have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 ≤ p := by
    by_contra! hp
    let t := min 1 (-p / (q + 1))
    have ht : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
    have ht₁ : t ≤ 1 := min_le_left _ _
    have ht₂ : t ≤ -p / (q + 1) := min_le_right _ _
    let w := (1 - t) • y + t • z
    have hw : w ∈ slice n :=
      convex_slice n hy hz (sub_nonneg.mpr ht₁) ht.le (sub_add_cancel _ _)
    have he : squaredDistance x w = squaredDistance x y + t * (2 * p + t * q) := by
      unfold squaredDistance
      calc
        (∑ S, (w S - x S) ^ 2) =
            ∑ S, (((y S - x S) ^ 2 + (2 * t) * ((y S - x S) * (z S - y S))) +
              t ^ 2 * (z S - y S) ^ 2) := by
          apply Finset.sum_congr rfl
          intro S _
          change ((1 - t) * y S + t * z S - x S) ^ 2 = _
          ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, p, q]
          ring
    have htq : t * q ≤ -p := by
      calc
        _ ≤ t * (q + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.le
        _ ≤ -p := (le_div_iff₀ (by linarith)).mp ht₂
    have hneg : t * (2 * p + t * q) < 0 :=
      mul_neg_of_pos_of_neg ht (by linarith only [hp, htq])
    have hh := hmin w hw
    rw [he] at hh
    linarith
  have he : pairing (y - x) (z - x) = squaredDistance x y + p := by
    unfold pairing squaredDistance p
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    simp only [Pi.sub_apply]
    ring
  rw [he]
  exact le_add_of_nonneg_right hp

private theorem squaredDistance_gt_sq {n : ℕ} {x y : Vector n} {ε : ℝ}
    (hε : 0 ≤ ε) (hxy : ε < dist x y) : ε ^ 2 < squaredDistance x y := by
  rw [dist_eq_norm] at hxy
  have hh : ¬ ∀ S : Finset (Fin n), ‖(x - y) S‖ ≤ ε :=
    fun h => (not_le_of_gt hxy) ((pi_norm_le_iff_of_nonneg hε).mpr h)
  push Not at hh
  obtain ⟨S, hS⟩ := hh
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hS
  have hsx := (sq_lt_sq₀ hε (abs_nonneg _)).mpr hS
  rw [sq_abs] at hsx
  exact hsx.trans_le (Finset.single_le_sum (fun T _ => sq_nonneg (y T - x T)) (Finset.mem_univ S))

/-- Rounding a separating normal to a bounded integer vector loses at most one unit
of margin per coordinate. The unrounded margin is bounded below by the squared
sup-distance of the point from the normalized slice. -/
theorem exists_integer_separator {n : ℕ} (hn : 0 < n) (scale : ℕ) {x : Vector n}
    (hx : ∀ S, 0 ≤ x S ∧ x S ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : ε < Metric.infDist x (slice n)) :
    ∃ c : Finset (Fin n) → ℤ,
      (∀ S, -(scale : ℤ) ≤ c S ∧ c S ≤ (scale : ℤ)) ∧
      pairing (fun S => (c S : ℝ)) x + (scale : ℝ) * ε ^ 2 -
          (Fintype.card (Finset (Fin n)) : ℝ) ≤ support (fun S => (c S : ℝ)) := by
  classical
  obtain ⟨y, hy, hmin⟩ := (isCompact_slice n).exists_isMinOn (slice_nonempty hn)
    (continuous_squaredDistance x).continuousOn
  have hnorm := squaredDistance_gt_sq hε (hdist.trans_le (Metric.infDist_le_dist_of_mem hy))
  let f := y - x
  let c : Finset (Fin n) → ℤ := fun S => ⌊(scale : ℝ) * f S⌋
  have hf (S) : -1 ≤ f S ∧ f S ≤ 1 := by
    have hyS := slice_coord_bounds hy S
    exact ⟨by simp only [f, Pi.sub_apply]; linarith [hyS.1, (hx S).2],
      by simp only [f, Pi.sub_apply]; linarith [hyS.2, (hx S).1]⟩
  have hc (S) : -(scale : ℤ) ≤ c S ∧ c S ≤ (scale : ℤ) := by
    have hlo : (↑(-(scale : ℤ)) : ℝ) ≤ (scale : ℝ) * f S := by
      have h := mul_le_mul_of_nonneg_left (hf S).1 (Nat.cast_nonneg scale : (0 : ℝ) ≤ scale)
      simpa using h
    have hhi : (scale : ℝ) * f S ≤ (↑(scale : ℤ) : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (hf S).2 (Nat.cast_nonneg scale : (0 : ℝ) ≤ scale)
      simpa using h
    refine ⟨?_, ?_⟩
    · have h := Int.floor_mono hlo
      rwa [Int.floor_intCast] at h
    · have h := Int.floor_mono hhi
      rwa [Int.floor_intCast] at h
  have hc_round (S) : |(c S : ℝ) - (scale : ℝ) * f S| ≤ 1 := by
    have hl := Int.floor_le ((scale : ℝ) * f S)
    have hu := Int.lt_floor_add_one ((scale : ℝ) * f S)
    change (c S : ℝ) ≤ (scale : ℝ) * f S at hl
    change (scale : ℝ) * f S < (c S : ℝ) + 1 at hu
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨c, hc, (le_support_iff hn).mpr fun z hz => ?_⟩
  have hlp : ε ^ 2 ≤ pairing f (z - x) :=
    hnorm.le.trans (closest_normal hy hz hmin)
  have hErr : -(Fintype.card (Finset (Fin n)) : ℝ) ≤
      pairing (fun S => (c S : ℝ)) (z - x) - (scale : ℝ) * pairing f (z - x) := by
    rw [pairing, pairing, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      _ = ∑ _ : Finset (Fin n), (-1 : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro S _
        have hzS := slice_coord_bounds hz S
        have hbox : |(z - x) S| ≤ 1 := abs_le.mpr
          ⟨by simp only [Pi.sub_apply]; linarith [hzS.1, (hx S).2],
            by simp only [Pi.sub_apply]; linarith [hzS.2, (hx S).1]⟩
        have he : |((c S : ℝ) - (scale : ℝ) * f S) * (z - x) S| ≤ 1 := by
          rw [abs_mul, ← one_mul (1 : ℝ)]
          exact mul_le_mul (hc_round S) hbox (abs_nonneg _) zero_le_one
        have hh := (abs_le.mp he).1
        convert hh using 1
        ring
  rw [pairing_sub_right] at hErr
  have hScale := mul_le_mul_of_nonneg_left hlp (Nat.cast_nonneg scale : (0 : ℝ) ≤ scale)
  linarith only [hErr, hScale]

/-- A fixed finite coefficient grid suffices to separate a point outside the sup-distance
`1/(k+1)` neighborhood of the normalized slice by margin at least fifteen times
the number of coordinates. -/
theorem exists_bounded_grid_separator {n k : ℕ} (hn : 0 < n) {x : Vector n}
    (hx : ∀ S, 0 ≤ x S ∧ x S ≤ 1)
    (hdist : 1 / ((k : ℝ) + 1) < Metric.infDist x (slice n)) :
    let D := Fintype.card (Finset (Fin n))
    let B : ℕ := 16 * D * (k + 1) ^ 2
    ∃ c : Finset (Fin n) → ℤ,
      (∀ S, -(B : ℤ) ≤ c S ∧ c S ≤ (B : ℤ)) ∧
      pairing (fun S => (c S : ℝ)) x + 15 * (D : ℝ) ≤ support (fun S => (c S : ℝ)) := by
  let D := Fintype.card (Finset (Fin n))
  let B : ℕ := 16 * D * (k + 1) ^ 2
  obtain ⟨c, hc, hm⟩ := exists_integer_separator hn B hx (by positivity) hdist
  have hscale : (B : ℝ) * (1 / ((k : ℝ) + 1)) ^ 2 = 16 * (D : ℝ) := by
    dsimp [B]
    push_cast
    field_simp
  rw [hscale] at hm
  exact ⟨c, hc, by linarith only [hm]⟩

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.StrictLinearIipUndecidability.exists_integer_separator,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.exists_bounded_grid_separator] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on nonstandard axiom {dependency}"
