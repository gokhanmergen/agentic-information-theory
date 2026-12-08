import InfoTheory.PaperProofs.BscFeedbackSingletonSupport.Walk
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Fin

namespace InfoTheory.PaperProofs.BscFeedbackSingleton

open Filter Topology

/-- For `k+2` messages, the first coordinate counts high nonleaders, and the
second is the gap between the two lowest mismatch counts. -/
abbrev Lane (k : ℕ) := Fin (k+1) × ℕ

def laneUp {k : ℕ} (s : Lane k) : Lane k := (s.1, s.2+1)

def laneDown {k : ℕ} (s : Lane k) : Lane k :=
  match s.2 with
  | x+1 => (s.1, x)
  | 0 => if h : s.1.val < k then (⟨s.1.val+1, by omega⟩, 0) else (0, 1)

private theorem laneDown_exit {k : ℕ} (b : Fin k) :
    laneDown (b.castSucc, 0) = (b.succ, 0) := by
  simp only [laneDown, Fin.val_castSucc, b.isLt, dite_true]
  rfl

@[simp] private theorem laneDown_last (k : ℕ) :
    laneDown (Fin.last k, 0) = (0, 1) := by simp [laneDown]

/-- Unnormalized invariant weight, with a correction for the return into lane zero. -/
noncomputable def laneMass {k : ℕ} (r : ℝ) (s : Lane k) : ℝ :=
  r ^ s.2 + if s.1 = 0 ∧ 0 < s.2 then r ^ (s.2-1) else 0

private theorem laneMass_pos {k : ℕ} {r : ℝ} (hr : 0 < r) (s : Lane k) :
    0 < laneMass r s := by
  unfold laneMass
  split <;> positivity

private theorem summable_geom_mul {r K : ℝ} (hr : 0 < r) (hr' : r < 1)
    {f : ℕ → ℝ} (hf : ∀ x, |f x| ≤ K) : Summable (fun x => r^x * f x) :=
  summable_weight_mul (summable_geometric_of_norm_lt_one (by simpa [abs_of_pos hr] using hr'))
    (fun _ => pow_nonneg hr.le _) hf

theorem laneMass_summable {k : ℕ} {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Summable (laneMass (k := k) r) := by
  apply (summable_prod_of_nonneg (fun s => (laneMass_pos hr s).le)).mpr
  have hg : Summable (fun x : ℕ => r ^ x) :=
    summable_geometric_of_norm_lt_one (by simpa [abs_of_pos hr] using hr')
  constructor
  · intro b
    by_cases hb : b = 0
    · subst b
      apply (summable_nat_add_iff 1).mp
      simpa [laneMass, pow_succ, mul_add] using hg.mul_right (r+1)
    · simpa [laneMass, hb] using hg
  · exact Summable.of_finite

noncomputable def geometricLane (r : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑' x, r ^ x * f x

private theorem geometricLane_split {r K : ℝ} (hr : 0 < r) (hr' : r < 1)
    {f : ℕ → ℝ} (hf : ∀ x, |f x| ≤ K) :
    geometricLane r f = f 0 + r * geometricLane r (fun x => f (x+1)) := by
  rw [geometricLane, ← (summable_geom_mul hr hr' hf).sum_add_tsum_nat_add 1]
  simp only [geometricLane, Finset.sum_range_one, pow_zero, one_mul, pow_succ', mul_assoc,
    tsum_mul_left]

theorem laneMass_eq {k : ℕ} {r K : ℝ} (hr : 0 < r) (hr' : r < 1)
    (f : Lane k → ℝ) (hf : ∀ s, |f s| ≤ K) :
    (∑' s, laneMass r s * f s) =
      (∑ b : Fin (k+1), geometricLane r (fun x => f (b,x))) +
        geometricLane r (fun x => f (0,x+1)) := by
  have hsum := summable_weight_mul (laneMass_summable (k := k) hr hr')
    (fun s => (laneMass_pos hr s).le) hf
  classical
  have hextra : (∑ b : Fin (k+1), if b = 0 then geometricLane r (fun x => f (0,x+1)) else 0) =
      geometricLane r (fun x => f (0,x+1)) := by simp
  conv_rhs => rw [← hextra]
  have hs (b : Fin (k+1)) : Summable (fun x => laneMass r (b,x) * f (b,x)) :=
    summable_weight_mul
        (((summable_prod_of_nonneg (fun s : Lane k => (laneMass_pos hr s).le)).mp
          (laneMass_summable hr hr')).1 b) (fun x => (laneMass_pos hr (b,x)).le) (fun x => hf (b,x))
  rw [hsum.tsum_prod' hs, tsum_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b = 0
  · subst b
    simp only [ite_true]
    have ha := summable_geom_mul hr hr' (fun x => hf (0,x))
    have hc : Summable (fun x : ℕ => (if 0 < x then r ^ (x-1) else 0) * f (0,x)) := by
      apply (summable_nat_add_iff 1).mp
      simpa using summable_geom_mul hr hr' (fun x => hf (0,x+1))
    simp only [laneMass, true_and, add_mul, ha.tsum_add hc]
    rw [← hc.sum_add_tsum_nat_add 1]
    simp [geometricLane]
  · simp [laneMass, hb, geometricLane]

/-- The lane weights satisfy stationarity against every bounded observable. -/
theorem laneMass_invariant {k : ℕ} {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    WalkInvariant (1/(1+r)) (@laneDown k) laneUp (laneMass r) := by
  intro f K hf
  let A := ∑ b : Fin (k+1), geometricLane r (fun x => f (b,x))
  let C := geometricLane r (fun x => f (0,x+1))
  let Z := ∑ b : Fin (k+1), f (b,0)
  have hM := laneMass_eq hr hr' f hf
  have hD := laneMass_eq hr hr' (f ∘ laneDown) (fun s => hf _)
  have hU := laneMass_eq hr hr' (f ∘ laneUp) (fun s => hf _)
  simp only [Function.comp_apply] at hD hU
  have hZ : (∑ b : Fin (k+1), f (laneDown (b,0))) = Z - f (0,0) + f (0,1) := by
    rw [Fin.sum_univ_castSucc]
    unfold Z
    rw [Fin.sum_univ_succ]
    simp only [laneDown_exit, laneDown_last]
    ring
  have hdown : (∑' s : Lane k, laneMass r s * f (laneDown s)) =
      r * (A + C) + Z + f (0,1) := by
    rw [hD]
    conv_lhs =>
      congr
      · enter [2, b]
        rw [geometricLane_split hr hr' (fun x => hf (laneDown (b,x)))]
    simp only [laneDown, Prod.snd, Prod.fst, Nat.succ_eq_add_one]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0 := geometricLane_split hr hr' (fun x => hf ((0 : Fin (k+1)),x))
    unfold A C Z
    simp only [laneDown] at hZ
    rw [hZ, h0]
    ring
  have hup : r * (∑' s : Lane k, laneMass r s * f (laneUp s)) =
      A - Z + C - f (0,1) := by
    rw [hU, mul_add]
    simp only [laneUp]
    unfold A C Z
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have h0 := geometricLane_split hr hr' (fun x => hf ((0 : Fin (k+1)),x+1))
    have h1 : (∑ b : Fin (k+1), r * geometricLane r (fun x => f (b,x+1))) =
        ∑ b : Fin (k+1), (geometricLane r (fun x => f (b,x)) - f (b,0)) := by
      apply Finset.sum_congr rfl
      intro b _
      linarith [geometricLane_split hr hr' (fun x => hf (b,x))]
    rw [h1]
    linarith
  have hsumD := summable_weight_mul (laneMass_summable (k := k) hr hr')
    (fun s => (laneMass_pos hr s).le) (fun s => hf (laneDown s))
  have hsumU := summable_weight_mul (laneMass_summable (k := k) hr hr')
    (fun s => (laneMass_pos hr s).le) (fun s => hf (laneUp s))
  have huv : 1 - 1/(1+r) = (1/(1+r))*r := by
    field_simp
    <;> ring
  have hstep (x : Lane k) :
      laneMass r x * walkStep (1/(1+r)) laneDown laneUp f x =
        (1/(1+r)) * (laneMass r x * f (laneDown x)) +
          (1/(1+r)*r) * (laneMass r x * f (laneUp x)) := by
    rw [walkStep, huv]
    ring
  simp only [hstep]
  rw [(hsumD.mul_left (1/(1+r))).tsum_add (hsumU.mul_left (1/(1+r)*r)),
    tsum_mul_left, tsum_mul_left, mul_assoc, hdown, hup, hM]
  change 1/(1+r) * (r*(A+C)+Z+f (0,1)) + 1/(1+r)*(A-Z+C-f (0,1)) = A+C
  field_simp
  <;> ring

end InfoTheory.PaperProofs.BscFeedbackSingleton
