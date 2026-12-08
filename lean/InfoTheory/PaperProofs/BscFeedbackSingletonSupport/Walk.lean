import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace InfoTheory.PaperProofs.BscFeedbackSingleton

open Filter Topology

variable {X : Type*}

noncomputable def walkStep (u : ℝ) (down up : X → X) (f : X → ℝ) (x : X) : ℝ :=
  u * f (down x) + (1 - u) * f (up x)

noncomputable def walk (u : ℝ) (down up : X → X) (f : X → ℝ) : ℕ → X → ℝ
  | 0 => f
  | n + 1 => walkStep u down up (walk u down up f n)

theorem walk_bound {u K : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) {down up : X → X}
    {f : X → ℝ} (hf : ∀ x, |f x| ≤ K) (n : ℕ) (x : X) :
    |walk u down up f n x| ≤ K := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih =>
    dsimp only [walk, walkStep]
    calc
      _ ≤ |u * walk u down up f n (down x)| +
          |(1 - u) * walk u down up f n (up x)| := abs_add_le ..
      _ ≤ u * K + (1 - u) * K := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg (sub_nonneg.mpr hu')]
        gcongr <;> exact ih _
      _ = K := by ring

/-- Invariance of a discrete probability weight, expressed against bounded test functions. -/
def WalkInvariant (u : ℝ) (down up : X → X) (π : X → ℝ) : Prop :=
  ∀ (f : X → ℝ) (K : ℝ), (∀ x, |f x| ≤ K) →
    (∑' x, π x * walkStep u down up f x) = ∑' x, π x * f x

theorem summable_weight_mul {π f : X → ℝ} {K : ℝ} (hπ : Summable π)
    (hπ' : ∀ x, 0 ≤ π x) (hf : ∀ x, |f x| ≤ K) :
    Summable (fun x => π x * f x) :=
  Summable.of_norm_bounded (hπ.mul_right K) fun x => by
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hπ' x)] using
      mul_le_mul_of_nonneg_left (hf x) (hπ' x)

inductive WalkPath (down up : X → X) : ℕ → X → X → Prop
  | nil (x : X) : WalkPath down up 0 x x
  | lower {n : ℕ} {x y : X} (p : WalkPath down up n (down x) y) :
      WalkPath down up (n+1) x y
  | upper {n : ℕ} {x y : X} (p : WalkPath down up n (up x) y) :
      WalkPath down up (n+1) x y

theorem WalkPath.append {down up : X → X} {m n : ℕ} {x y z : X}
    (p : WalkPath down up m x y) (q : WalkPath down up n y z) :
    WalkPath down up (n + m) x z := by
  induction p with
  | nil => exact q
  | lower _ ih => exact .lower (ih q)
  | upper _ ih => exact .upper (ih q)

private theorem walk_edge_difference {u K : ℝ} (hu : 0 < u) (hv : u < 1) {down up : X → X}
    {π f : X → ℝ} (hπ : Summable π) (hπ' : ∀ x, 0 < π x)
    (hInv : WalkInvariant u down up π) (hf : ∀ x, |f x| ≤ K) (x : X) :
    Tendsto (fun n => walk u down up f n (down x) - walk u down up f n (up x)) atTop (𝓝 0) := by
  let F := walk u down up f
  let E (n : ℕ) := ∑' y, π y * F n y ^ 2
  have hK : 0 ≤ K := (abs_nonneg (f x)).trans (hf x)
  have hF n := walk_bound (down := down) (up := up) hu.le hv.le hf n
  have hsqBound n y : |F n y ^ 2| ≤ K ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    gcongr
    exact hF n y
  let D (n : ℕ) (y : X) := u * (1-u) * (F n (down y) - F n (up y)) ^ 2
  have hD n y : 0 ≤ D n y := by dsimp [D]; positivity
  have hDb n y : |D n y| ≤ u * (1-u) * (K+K)^2 := by
    rw [abs_of_nonneg (hD n y)]
    unfold D
    rw [← sq_abs (F n (down y) - F n (up y))]
    gcongr
    exact (abs_sub _ _).trans (add_le_add (hF n _) (hF n _))
  have hE n : E (n+1) + ∑' y, π y * D n y = E n := by
    unfold E
    rw [← (summable_weight_mul hπ (fun y => (hπ' y).le) (hsqBound (n+1))).tsum_add
      (summable_weight_mul hπ (fun y => (hπ' y).le) (hDb n))]
    rw [← hInv (fun y => F n y ^ 2) _ (hsqBound n)]
    apply tsum_congr
    intro y
    change π y * (u * F n (down y) + (1-u) * F n (up y))^2 +
      π y * D n y = _
    simp only [walkStep, D]
    ring
  have hpos n : 0 ≤ ∑' y, π y * D n y :=
    tsum_nonneg (fun y => mul_nonneg (hπ' y).le (hD n y))
  have hanti : Antitone E := antitone_nat_of_succ_le fun n => by
    linarith [hE n, hpos n]
  have hbelow : BddBelow (Set.range E) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact tsum_nonneg fun y => mul_nonneg (hπ' y).le (sq_nonneg _)⟩
  have hlim := tendsto_atTop_ciInf hanti hbelow
  have hgap : Tendsto (fun n => E n - E (n+1)) atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_def] using hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
  have hpoint n : π x * D n x ≤ E n - E (n+1) := by
    have h := (summable_weight_mul hπ (fun y => (hπ' y).le) (hDb n)).le_tsum x
      (fun y _ => mul_nonneg (hπ' y).le (hD n y))
    linarith [hE n]
  have hnorm : Tendsto (fun n => π x * D n x) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgap
      (fun n => mul_nonneg (hπ' x).le (hD n x)) hpoint
  have hsq : Tendsto (fun n => (F n (down x) - F n (up x)) ^ 2) atTop (𝓝 0) := by
    have hne := ne_of_gt (mul_pos (hπ' x) (mul_pos hu (sub_pos.mpr hv)))
    have heq n : π x * D n x / (π x * (u * (1-u))) =
        (F n (down x) - F n (up x)) ^ 2 := by rw [show π x * D n x = (F n (down x) - F n (up x)) ^ 2 *
          (π x * (u * (1-u))) by dsimp [D]; ring, mul_div_cancel_right₀ _ hne]
    simpa only [heq, zero_div] using hnorm.div_const (π x * (u * (1-u)))
  have habs : Tendsto (fun n => |F n (down x) - F n (up x)|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hsq
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)

/-- A path of length `k` transports the sequence of expected rewards by `k)
time steps, up to a difference tending to zero. -/
theorem walk_path_difference {u K : ℝ} (hu : 0 < u) (hv : u < 1) {down up : X → X}
    {π f : X → ℝ} (hπ : Summable π) (hπ' : ∀ x, 0 < π x)
    (hInv : WalkInvariant u down up π) (hf : ∀ x, |f x| ≤ K)
    {k : ℕ} {x y : X} (path : WalkPath down up k x y) :
    Tendsto (fun n => walk u down up f (n+k) x - walk u down up f n y) atTop (𝓝 0) := by
  let F := walk u down up f
  have hedge (x : X) := walk_edge_difference hu hv hπ hπ' hInv hf x
  have hdown (x : X) (n : ℕ) :
      F (n+1) x - F n (down x) = -(1-u) * (F n (down x) - F n (up x)) := by
    change walkStep u down up (F n) x - _ = _
    unfold walkStep
    ring
  have hup (x : X) (n : ℕ) :
      F (n+1) x - F n (up x) = u * (F n (down x) - F n (up x)) := by
    change walkStep u down up (F n) x - _ = _
    unfold walkStep
    ring
  have hstep {k : ℕ} {x w y : X}
      (h : Tendsto (fun n => F (n+1) x - F n w) atTop (𝓝 0))
      (ih : Tendsto (fun n => F (n+k) w - F n y) atTop (𝓝 0)) :
      Tendsto (fun n => F (n+(k+1)) x - F n y) atTop (𝓝 0) := by
    have h' := (h.comp (tendsto_add_atTop_nat k)).add ih
    simpa only [Function.comp_apply, zero_add, sub_add_sub_cancel, Nat.add_assoc] using h'
  induction path with
  | nil x => simpa only [Nat.add_zero, sub_self] using tendsto_const_nhds
  | lower p ih =>
    apply hstep ?_ ih
    simpa only [hdown, mul_zero] using (hedge _).const_mul (-(1-u))
  | upper p ih =>
    apply hstep ?_ ih
    simpa only [hup, mul_zero] using (hedge _).const_mul u

/-- A bounded observable becomes asymptotically constant on states sharing
equal-length paths from a common predecessor with the anchor. The theorem
compares its anchor value with its weighted sum even when the latter oscillates. -/
theorem walk_anchor_difference {u K : ℝ} (hu : 0 < u) (hv : u < 1)
    {down up : X → X} {π f : X → ℝ} (hπ : Summable π) (hπ' : ∀ x, 0 < π x)
    (hInv : WalkInvariant u down up π) (hf : ∀ x, |f x| ≤ K) (o : X)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ π x)
    (hpath : ∀ x, w x ≠ 0 → ∃ (k : ℕ) (y : X),
      WalkPath down up k y x ∧ WalkPath down up k y o) :
    Tendsto (fun n => (∑' x, w x * walk u down up f n x) -
      (∑' x, w x) * walk u down up f n o) atTop (𝓝 0) := by
  let F := walk u down up f
  have hsum : Summable w := hπ.of_nonneg_of_le (fun x => (hw x).1) (fun x => (hw x).2)
  have hbound (n : ℕ) := walk_bound (down := down) (up := up) hu.le hv.le hf n
  have hlim (x : X) :
      Tendsto (fun n => w x * (F n x - F n o)) atTop (𝓝 0) := by
    by_cases hwx : w x = 0
    · simpa [hwx] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · obtain ⟨k, y, px, po⟩ := hpath x hwx
      have hx := walk_path_difference hu hv hπ hπ' hInv hf px
      have ho := walk_path_difference hu hv hπ hπ' hInv hf po
      simpa only [sub_sub_sub_cancel_left, sub_self, mul_zero] using (ho.sub hx).const_mul (w x)
  have hdom (n : ℕ) (x : X) : ‖w x * (F n x - F n o)‖ ≤ w x * (K+K) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x).1]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hbound n x) (hbound n o)))
      (hw x).1
  have ht := tendsto_tsum_of_dominated_convergence (hsum.mul_right (K+K)) hlim
    (Eventually.of_forall hdom)
  have he (n : ℕ) : (∑' x, w x * (F n x - F n o)) =
      (∑' x, w x * F n x) - (∑' x, w x) * F n o := by
    simp only [mul_sub]
    rw [(summable_weight_mul hsum (fun x => (hw x).1) (hbound n)).tsum_sub
      (hsum.mul_right _), tsum_mul_right]
  simpa only [he, tsum_zero] using ht

end InfoTheory.PaperProofs.BscFeedbackSingleton
