module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

/-- A first crossing of the Phase A target cannot occur at entry. On the
bounded fluctuation event it occurs by the cap and its overshoot is
bounded by the drift plus twice the fluctuation bound. The policy may
report the cap if no crossing has yet been observed. -/
theorem phaseA_epoch_landing {x g d : ℝ} (W : ℕ → ℝ) {N t : ℕ}
    (hzero : W 0 = 0) (hstart : g < x) (hcap : x - (N : ℝ) + d ≤ g)
    (hgood : ∀ s ≤ N, |W s| ≤ d) (ht : t ≤ N)
    (hhalt : t = N ∨ x - (t : ℝ) + W t ≤ g)
    (hfirst : ∀ s, 0 < s → s < t → g < x - (s : ℝ) + W s) :
    0 < t ∧ g - 1 - 2 * d < x - (t : ℝ) + W t ∧ x - (t : ℝ) + W t ≤ g := by
  have hcross : x - (t : ℝ) + W t ≤ g := by
    rcases hhalt with heq | h
    · rw [heq]
      linarith [(abs_le.mp (hgood N le_rfl)).2]
    · exact h
  have htpos : 0 < t := by
    by_contra! h
    have heq : t = 0 := by omega
    simp [heq, hzero] at hcross
    exact (not_lt_of_ge hcross) hstart
  have hprevNat : t - 1 + 1 = t := Nat.sub_add_cancel htpos
  have hprev : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by exact_mod_cast hprevNat
  have htprev : t - 1 < t := by omega
  have hbefore : g < x - ((t - 1 : ℕ) : ℝ) + W (t - 1) := by
    by_cases h0 : t - 1 = 0
    · simpa [h0, hzero] using hstart
    · exact hfirst _ (Nat.pos_of_ne_zero h0) htprev
  refine ⟨htpos, ?_, hcross⟩
  linarith [hbefore, (abs_le.mp (hgood t ht)).1,
    (abs_le.mp (hgood (t - 1) (htprev.le.trans ht))).2]

private theorem phaseA_inactive_displacement (f : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n)
    {d : ℝ} (hstep : ∀ j, m ≤ j → j < n → |f (j + 1) - f j| ≤ d) :
    |f n - f m| ≤ ((n - m : ℕ) : ℝ) * d := by
  have h := dist_le_Ico_sum_of_dist_le (f := f) hmn (d := fun _ => d)
    (fun {j} hj hjn => by simpa only [Real.dist_eq, abs_sub_comm] using hstep j hj hjn)
  simpa only [Real.dist_eq, abs_sub_comm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] using h

/-- The deterministic good-event conclusion for one Phase A stage.
The coordinates enter in `[l,u]`, and each action is held once in
a permutation order. A stage stops an epoch at its first crossing or
at the common cap. Each actual crossing takes a positive number of
samples, and all coordinates at stage exit belong to `[g/2,2g]`.
Taking `l=u/4` gives the induction step at the next scale `2g`. -/
theorem phaseA_stage_landing {r N : ℕ} (hr : 2 ≤ r) (order : Equiv.Perm (Fin r))
    (θ : ℕ → Fin r → ℝ) (W : Fin r → Fin r → ℕ → ℝ) (t : Fin r → ℕ)
    {l u g : ℝ} (hg : 4 ≤ g) (hmargin : g ≤ l / 4) (hcap : 2 * u ≤ (N : ℝ))
    (hinit : ∀ a, l ≤ θ 0 a ∧ θ 0 a ≤ u)
    (hzero : ∀ e a, W e a 0 = 0)
    (hgood : ∀ e a s, s ≤ N → |W e a s| ≤ g / (16 * (r : ℝ)))
    (ht : ∀ e, t e ≤ N)
    (hhalt : ∀ e, t e = N ∨ θ (e : ℕ) (order e) - (t e : ℝ) + W e (order e) (t e) ≤ g)
    (hfirst : ∀ e s, 0 < s → s < t e → g < θ (e : ℕ) (order e) - (s : ℝ) + W e (order e) s)
    (hupdate : ∀ e a : Fin r, θ ((e : ℕ) + 1) a =
      θ (e : ℕ) a - (if a = order e then (t e : ℝ) else 0) + W e a (t e)) :
    (∀ e, 0 < t e ∧ g - 1 - 2 * (g / (16 * (r : ℝ))) < θ ((e : ℕ) + 1) (order e) ∧
      θ ((e : ℕ) + 1) (order e) ≤ g) ∧
    ∀ a, g / 2 ≤ θ r a ∧ θ r a ≤ 2 * g := by
  let d := g / (16 * (r : ℝ))
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hone : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hd : 0 ≤ d := div_nonneg (by linarith) (by positivity)
  have hrd : (r : ℝ) * d = g / 16 := by
    dsimp only [d]
    field_simp [hrpos.ne']
  have hdsmall : d ≤ g / 16 := by
    calc
      d = 1 * d := (one_mul d).symm
      _ ≤ (r : ℝ) * d := mul_le_mul_of_nonneg_right hone hd
      _ = _ := hrd
  have hcount {n : ℕ} (hn : n ≤ r) : (n : ℝ) * d ≤ g / 16 := by
    rw [← hrd]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hd
  have hinactive (e : Fin r) (a : Fin r) (ha : a ≠ order e) :
      |θ ((e : ℕ) + 1) a - θ (e : ℕ) a| ≤ d := by
    rw [hupdate e a, ite_eq_right ha, sub_zero, add_sub_cancel_left]
    exact hgood e a _ (ht e)
  have hland (e : Fin r) : 0 < t e ∧
      g - 1 - 2 * d < θ ((e : ℕ) + 1) (order e) ∧ θ ((e : ℕ) + 1) (order e) ≤ g := by
    have hbefore : |θ (e : ℕ) (order e) - θ 0 (order e)| ≤ ((e : ℕ) : ℝ) * d := by
      simpa only [Nat.sub_zero] using
        phaseA_inactive_displacement (fun j => θ j (order e)) (Nat.zero_le (e : ℕ))
          (fun j _ hj => by
            have hjr : j < r := hj.trans e.isLt
            refine hinactive ⟨j, hjr⟩ (order e) fun heq => ?_
            exact (Nat.ne_of_lt hj) (congrArg Fin.val (order.injective heq).symm))
    have hpre := abs_le.mp (hbefore.trans (hcount e.isLt.le))
    have hentry := hinit (order e)
    have hstart : g < θ (e : ℕ) (order e) := by linarith [hentry.1, hpre.1]
    have hcrossCap : θ (e : ℕ) (order e) - (N : ℝ) + d ≤ g := by
      linarith [hentry.1, hentry.2, hpre.2]
    have he := phaseA_epoch_landing (W e (order e)) (hzero e (order e))
      hstart hcrossCap (hgood e (order e)) (ht e) (hhalt e) (hfirst e)
    rw [hupdate e (order e), ite_eq_left rfl]
    exact he
  refine ⟨hland, ?_⟩
  intro a
  let e := order.symm a
  have hea : order e = a := order.apply_symm_apply a
  have hafter : |θ r a - θ ((e : ℕ) + 1) a| ≤ ((r - ((e : ℕ) + 1) : ℕ) : ℝ) * d := by
    apply phaseA_inactive_displacement (fun j => θ j a) (Nat.succ_le_of_lt e.isLt)
    intro j hej hjr
    refine hinactive ⟨j, hjr⟩ a fun heq => ?_
    have hv := congrArg Fin.val (order.injective (hea.trans heq))
    exact (Nat.ne_of_lt (by omega : (e : ℕ) < j)) hv
  have hpost := abs_le.mp (hafter.trans (hcount (Nat.sub_le _ _)))
  have he := hland e
  rw [hea] at he
  constructor <;> linarith [he.2.1, he.2.2, hpost.1, hpost.2]

/-- The logarithmic scale change for the deterministic-stage schedule
contracts after subtracting its logarithmic correction. -/
theorem phaseA_log_scale_contract {C y : ℝ} (hC : 0 < C) (hy : 0 < y)
    (hnext : y / 2 ≤ y / 2 + Real.log y / 2 + Real.log (2 * C)) :
    let next := y / 2 + Real.log y / 2 + Real.log (2 * C)
    let z (v : ℝ) := v - Real.log v - 2 * Real.log (4 * C)
    z next ≤ z y / 2 := by
  have hlog := Real.log_le_log (half_pos hy) hnext
  rw [Real.log_div hy.ne' two_ne_zero] at hlog
  have hsplit : Real.log (4 * C) = Real.log 2 + Real.log (2 * C) := by
    rw [show 4 * C = 2 * (2 * C) by ring,
      Real.log_mul two_ne_zero (by positivity : 2 * C ≠ 0)]
  dsimp only
  rw [hsplit]
  linarith only [hlog]

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
