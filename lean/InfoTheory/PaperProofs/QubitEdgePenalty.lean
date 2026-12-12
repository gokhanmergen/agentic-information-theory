import InfoTheory.PaperProofs.QubitUniformHorizon
import InfoTheory.PaperProofs.QubitMixingPenalty
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Ordered edge estimate for the qubit short-block converse

The quadratic term is indexed by ordered edges of the binary cube. The
entropy penalty pays for the no-flip overlap deficit on edges whose endpoints
have small posterior flip probability. Jensen's inequality handles the
remaining terms without any lower bound on the output probabilities.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QubitEdgePenalty

/-- The scalar weight in the integrated quadratic difference. -/
noncomputable def edgeWeight (a b : ℝ) : ℝ :=
  if a = b then a else a * b * (Real.log b - Real.log a) / (b - a)

theorem edgeWeight_comm (a b : ℝ) : edgeWeight a b = edgeWeight b a := by
  by_cases h : a = b
  · subst b
    rfl
  simp only [edgeWeight, ite_eq_right h, ite_eq_right (Ne.symm h)]
  field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr (Ne.symm h)]
  ring

private theorem edgeWeight_ratio {a b : ℝ} (ha : 0 < a) (h : a < b) :
    edgeWeight a b = a * ((b / a) * Real.log (b / a) / (b / a - 1)) := by
  have hb : 0 < b := ha.trans h
  have hd : b - a ≠ 0 := sub_ne_zero.mpr h.ne'
  have hratio : b / a - 1 ≠ 0 := by
    exact sub_ne_zero.mpr ((one_lt_div ha).2 h).ne'
  rw [edgeWeight, ite_eq_right h.ne, Real.log_div hb.ne' ha.ne']
  field_simp [ha.ne', hd, hratio]

theorem edgeWeight_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ edgeWeight a b := by
  wlog h : a ≤ b generalizing a b
  · rw [edgeWeight_comm]
    exact this hb ha (le_of_not_ge h)
  rcases h.eq_or_lt with rfl | hlt
  · simp [edgeWeight, ha.le]
  rw [edgeWeight_ratio ha hlt]
  have ht : 1 < b / a := (one_lt_div ha).2 hlt
  exact mul_nonneg ha.le (div_nonneg (mul_nonneg (by positivity)
    (Real.log_nonneg ht.le)) (sub_nonneg.mpr ht.le))

private theorem log_le_half_sub_inv {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ (t - t⁻¹) / 2 := by
  let f : ℝ → ℝ := fun x => (x - x⁻¹) / 2 - Real.log x
  have hderiv (x : ℝ) (hx : 0 < x) :
      HasDerivAt f ((1 - x⁻¹)^2 / 2) x := by
    have h := (((hasDerivAt_id x).sub ((hasDerivAt_id x).inv hx.ne')).div_const 2).sub
      (Real.hasDerivAt_log hx.ne')
    have h' : HasDerivAt f ((1 - -1 / x ^ 2) / 2 - x⁻¹) x := by
      simpa [f, Pi.sub_def] using h
    convert h' using 1
    field_simp [hx.ne']
    ring
  have hmono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
    · intro x hx
      exact (hderiv x (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
    · intro x hx
      exact (hderiv x (zero_lt_one.trans_le (interior_subset hx))).hasDerivWithinAt
    · intro x _
      positivity
  have h := hmono (le_refl (1 : ℝ)) ht ht
  norm_num [f] at h
  linarith

theorem edgeWeight_le_mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    edgeWeight a b ≤ (a + b) / 2 := by
  wlog h : a ≤ b generalizing a b
  · rw [edgeWeight_comm, add_comm]
    exact this hb ha (le_of_not_ge h)
  rcases h.eq_or_lt with rfl | hlt
  · simp [edgeWeight]
  let t := b / a
  have ht : 1 < t := (one_lt_div ha).2 hlt
  have ht0 : 0 < t := zero_lt_one.trans ht
  have heq : (a + b) / 2 = a * ((t + 1) / 2) := by
    dsimp [t]
    field_simp [ha.ne']
    ring
  rw [edgeWeight_ratio ha hlt, heq]
  change a * (t * Real.log t / (t - 1)) ≤ a * ((t + 1) / 2)
  apply mul_le_mul_of_nonneg_left _ ha.le
  apply (div_le_iff₀ (sub_pos.mpr ht)).2
  calc
    t * Real.log t ≤ t * ((t - t⁻¹) / 2) :=
      mul_le_mul_of_nonneg_left (log_le_half_sub_inv ht.le) ht0.le
    _ = (t + 1) / 2 * (t - 1) := by
      field_simp [ht0.ne']
      ring

theorem edgeWeight_le_log_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    edgeWeight a b ≤ a * (1 + Real.log (1 + b / a)) := by
  by_cases h : b ≤ a
  · have hlog := Real.log_nonneg (le_add_of_nonneg_right (div_nonneg hb.le ha.le))
    calc
      edgeWeight a b ≤ (a + b) / 2 := edgeWeight_le_mean ha hb
      _ ≤ a := by linarith
      _ ≤ a * (1 + Real.log (1 + b / a)) := by nlinarith
  · have hlt := lt_of_not_ge h
    let t := b / a
    have ht : 1 < t := (one_lt_div ha).2 hlt
    rw [edgeWeight_ratio ha hlt]
    change a * (t * Real.log t / (t - 1)) ≤ a * (1 + Real.log (1 + t))
    apply mul_le_mul_of_nonneg_left _ ha.le
    calc
      t * Real.log t / (t - 1) = Real.log t + Real.log t / (t - 1) := by
        field_simp [sub_ne_zero.mpr ht.ne']
        ring
      _ ≤ Real.log t + 1 := by
        have hlog : Real.log t / (t - 1) ≤ 1 := by
          apply (div_le_iff₀ (sub_pos.mpr ht)).2
          simpa using Real.log_le_sub_one_of_pos (zero_lt_one.trans ht)
        linarith
      _ ≤ 1 + Real.log (1 + t) := by
        have hlog := Real.log_le_log (zero_lt_one.trans ht) (show t ≤ 1 + t by linarith)
        linarith

private theorem lossPenalty_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x * (1 + Real.log (1 + 1 / x)) ≤ y * (1 + Real.log (1 + 1 / y)) := by
  let f : ℝ → ℝ := fun t => t * (1 + Real.log (1 + 1 / t))
  have hderiv (t : ℝ) (ht : 0 < t) :
      HasDerivAt f (1 + Real.log (1 + 1 / t) - 1 / (1 + t)) t := by
    have hinv := ((hasDerivAt_id t).inv ht.ne').const_add 1
    have hti : 1 + t⁻¹ ≠ 0 := by positivity
    have h := (hasDerivAt_id t).mul ((hinv.log (by simpa using hti)).const_add 1)
    have h' : HasDerivAt f
        (1 * (1 + Real.log (1 + t⁻¹)) + t * (-1 / t ^ 2 / (1 + t⁻¹))) t := by
      simpa [f, one_div, Pi.mul_def] using h
    convert h' using 1
    have ht1 : 1 + t ≠ 0 := by positivity
    simp only [one_div]
    field_simp [ht.ne', ht1, hti]
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (D := Set.Ioi 0) (convex_Ioi 0)
    (f := f) (f' := fun t => 1 + Real.log (1 + 1 / t) - 1 / (1 + t)) _ _ _ hx
    (hx.trans_le hxy) hxy
  · intro t ht
    exact (hderiv t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hderiv t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    have ht0 : 0 < t := interior_subset ht
    have hlog := Real.log_nonneg (le_add_of_nonneg_right (div_nonneg zero_le_one ht0.le))
    have hinv : 1 / (1 + t) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < 1 + t)).2
      linarith
    linarith

section Edges

variable {V : Type*} [Fintype V] {k : ℕ}

/-- Sum over ordered edges, represented by a vertex and a coordinate to flip. -/
def edgeSum (step : Fin k → V → V) (f : V → V → ℝ) : ℝ :=
  ∑ e : V × Fin k, f e.1 (step e.2 e.1)

theorem edgeSum_swap (step : Fin k → V → V) (hstep : ∀ i, Function.Involutive (step i))
    (f : V → V → ℝ) : edgeSum step (fun x y => f y x) = edgeSum step f := by
  let reverse : V × Fin k ≃ V × Fin k :=
    { toFun := fun e => (step e.2 e.1, e.2)
      invFun := fun e => (step e.2 e.1, e.2)
      left_inv := fun e => Prod.ext (hstep e.2 e.1) rfl
      right_inv := fun e => Prod.ext (hstep e.2 e.1) rfl }
  unfold edgeSum
  apply Fintype.sum_equiv reverse
  intro e
  change f (step e.2 e.1) e.1 = f (step e.2 e.1) (step e.2 (step e.2 e.1))
  rw [hstep]

theorem edgeSum_source (step : Fin k → V → V) (f : V → ℝ) :
    edgeSum step (fun x _ => f x) = (k : ℝ) * ∑ x, f x := by
  simp [edgeSum, Fintype.sum_prod_type, ← Finset.mul_sum]

private theorem edgeSum_target (step : Fin k → V → V)
    (hstep : ∀ i, Function.Involutive (step i)) (f : V → ℝ) :
    edgeSum step (fun _ y => f y) = (k : ℝ) * ∑ x, f x := by
  rw [← edgeSum_swap step hstep (fun _ y => f y), edgeSum_source]

/-- The weighted edge cost is governed by the mean posterior flip mass. -/
theorem weighted_edge_sum_le (step : Fin k → V → V)
    (hstep : ∀ i, Function.Involutive (step i)) (hk : 0 < k)
    (d b : V → ℝ) (hd : ∀ x, 0 < d x) (hd1 : ∑ x, d x = 1)
    (hb0 : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1)
    {m : ℝ} (hm : 0 < m) (hbm : ∑ x, d x * b x ≤ m) :
    edgeSum step (fun x y => edgeWeight (d x) (d y) * b x) ≤
      (k : ℝ) * m * (1 + Real.log (1 + 1 / m)) := by
  let m' := ∑ x, d x * b x
  have hmp : 0 ≤ m' := Finset.sum_nonneg (fun x _ => mul_nonneg (hd x).le (hb0 x))
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  by_cases hm' : m' = 0
  · have hbzero (x : V) : b x = 0 := by
      have h := Finset.single_le_sum
        (f := fun y => d y * b y) (fun y _ => mul_nonneg (hd y).le (hb0 y))
        (Finset.mem_univ x)
      change d x * b x ≤ m' at h
      rw [hm'] at h
      exact le_antisymm (nonpos_of_mul_nonpos_right h (hd x)) (hb0 x)
    simp only [edgeSum, hbzero, mul_zero, Finset.sum_const_zero]
    have hlog := Real.log_nonneg (le_add_of_nonneg_right (div_nonneg zero_le_one hm.le))
    positivity
  have hm'pos : 0 < m' := lt_of_le_of_ne hmp (Ne.symm hm')
  let mass := (k : ℝ) * m'
  have hmass : 0 < mass := mul_pos hk' hm'pos
  let w : V × Fin k → ℝ := fun e => d e.1 * b e.1 / mass
  let t : V × Fin k → ℝ := fun e => 1 + d (step e.2 e.1) / d e.1
  have hw (e : V × Fin k) : 0 ≤ w e :=
    div_nonneg (mul_nonneg (hd _).le (hb0 _)) hmass.le
  have ht (e : V × Fin k) : 0 < t e :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hd _).le (hd _).le)
  have hwone : ∑ e, w e = 1 := by
    rw [show (∑ e, w e) = edgeSum step (fun x _ => d x * b x) / mass by
      simp only [w, edgeSum, Finset.sum_div], edgeSum_source]
    exact div_self hmass.ne'
  have hmarg : ∑ e, w e * t e ≤ 1 + 1 / m' := by
    have hsum :
        ∑ e, w e * t e = 1 + edgeSum step (fun x y => b x * d y) / mass := by
      rw [← hwone, edgeSum, Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      dsimp [w, t]
      field_simp [(hd e.1).ne', hmass.ne']
    have hbdy : edgeSum step (fun x y => b x * d y) ≤ (k : ℝ) := by
      calc
        edgeSum step (fun x y => b x * d y) ≤ edgeSum step (fun _ y => d y) := by
          apply Finset.sum_le_sum
          intro e _
          exact mul_le_of_le_one_left (hd (step e.2 e.1)).le (hb1 e.1)
        _ = (k : ℝ) := by rw [edgeSum_target step hstep, hd1, mul_one]
    rw [hsum]
    apply add_le_add_right
    calc
      _ ≤ (k : ℝ) / mass := div_le_div_of_nonneg_right hbdy hmass.le
      _ = 1 / m' := by dsimp [mass]; field_simp [hk'.ne', hm']
  have hjensen : ∑ e, w e * Real.log (t e) ≤ Real.log (1 + 1 / m') := by
    have h := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum
      (t := (Finset.univ : Finset (V × Fin k))) (w := w) (p := t)
      (fun e _ => hw e) hwone (fun e _ => ht e)
    simp only [smul_eq_mul] at h
    have hpos : 0 < ∑ e, w e * t e := by
      have hlow : 1 ≤ ∑ e, w e * t e := by
        rw [← hwone]
        exact Finset.sum_le_sum fun e _ =>
          le_mul_of_one_le_right (hw e) (le_add_of_nonneg_right (div_nonneg (hd _).le (hd _).le))
      linarith
    exact h.trans (Real.log_le_log hpos hmarg)
  calc
    edgeSum step (fun x y => edgeWeight (d x) (d y) * b x) ≤
        ∑ e, mass * (w e * (1 + Real.log (t e))) := by
      apply Finset.sum_le_sum
      intro e _
      calc
        _ ≤ (d e.1 * (1 + Real.log (t e))) * b e.1 :=
          mul_le_mul_of_nonneg_right (edgeWeight_le_log_ratio (hd _) (hd _)) (hb0 _)
        _ = mass * (w e * (1 + Real.log (t e))) := by
          dsimp [w]
          field_simp [hmass.ne']
    _ = mass * (1 + ∑ e, w e * Real.log (t e)) := by
      simp only [← Finset.mul_sum, mul_add, mul_one, Finset.sum_add_distrib, hwone]
    _ ≤ mass * (1 + Real.log (1 + 1 / m')) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hjensen 1) hmass.le
    _ ≤ (k : ℝ) * m * (1 + Real.log (1 + 1 / m)) := by
      dsimp [mass]
      simp only [mul_assoc]
      exact mul_le_mul_of_nonneg_left (lossPenalty_mono hm'pos hbm) hk'.le

end Edges

/-- The error-corrected overlap deficit is controlled by the no-error overlap
and the posterior flip probabilities of its endpoints. -/
theorem overlap_deficit_le {b₁ b₂ r c : ℝ}
    (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1) (hb₂ : b₂ ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c)
    (hover : Real.sqrt ((1 - b₁) * (1 - b₂)) * r - Real.sqrt (b₁ * b₂) ≤ c) :
    1 - c^2 ≤ 1 - r^2 + 2 * (b₁ + b₂) := by
  obtain ⟨hb₁0, hb₁1⟩ := hb₁
  obtain ⟨hb₂0, hb₂1⟩ := hb₂
  obtain ⟨hr0, hr1⟩ := hr
  let t := Real.sqrt ((1 - b₁) * (1 - b₂)) * r
  let h := Real.sqrt (b₁ * b₂)
  have hprod : 0 ≤ (1 - b₁) * (1 - b₂) :=
    mul_nonneg (sub_nonneg.mpr hb₁1) (sub_nonneg.mpr hb₂1)
  have hprod1 : (1 - b₁) * (1 - b₂) ≤ 1 :=
    (mul_le_of_le_one_right (sub_nonneg.mpr hb₁1) (by linarith)).trans (by linarith)
  have ht0 : 0 ≤ t := mul_nonneg (Real.sqrt_nonneg _) hr0
  have ht1 : t ≤ 1 :=
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) hr1).trans (Real.sqrt_le_one.mpr hprod1)
  have hh0 : 0 ≤ h := Real.sqrt_nonneg _
  have htc : t^2 - c^2 ≤ 2 * h := by
    by_cases hle : t ≤ c
    · have hsq := pow_le_pow_left₀ ht0 hle 2
      linarith
    · have htc' : t - c ≤ h := by linarith only [hover]
      have hsum : t + c ≤ 2 := by linarith [lt_of_not_ge hle]
      have hmul := mul_le_mul htc' hsum (by linarith) hh0
      nlinarith only [hmul]
  have hh : 2 * h ≤ b₁ + b₂ := by
    have hs₁ := Real.sq_sqrt hb₁0
    have hs₂ := Real.sq_sqrt hb₂0
    rw [show h = Real.sqrt b₁ * Real.sqrt b₂ from Real.sqrt_mul hb₁0 b₂]
    nlinarith only [hs₁, hs₂, sq_nonneg (Real.sqrt b₁ - Real.sqrt b₂)]
  have ht : t^2 = (1 - b₁) * (1 - b₂) * r^2 := by
    dsimp [t]
    rw [mul_pow, Real.sq_sqrt hprod]
  have hr2 : r^2 ≤ 1 := by simpa using pow_le_pow_left₀ hr0 hr1 2
  have hloss := mul_le_mul
    (show 1 - (1 - b₁) * (1 - b₂) ≤ b₁ + b₂ by nlinarith [mul_nonneg hb₁0 hb₂0])
    hr2 (sq_nonneg r) (add_nonneg hb₁0 hb₂0)
  nlinarith only [htc, hh, ht, hloss]

/-- The cutoff in the good-vertex entropy estimate. -/
noncomputable def posteriorCutoff : ℝ := Real.exp (-46)

theorem posteriorCutoff_pos : 0 < posteriorCutoff := Real.exp_pos _

theorem posteriorCutoff_le : posteriorCutoff ≤ (1 : ℝ) / 47 := by
  rw [posteriorCutoff, Real.exp_neg, one_div]
  apply (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).2
  linarith [Real.add_one_le_exp 46]

section Absorption

variable {V : Type*} [Fintype V] {k : ℕ}

/-- An edge is eligible for the no-error deficit penalty only when both
endpoints have small posterior flip probability. -/
noncomputable def goodDeficit (b : V → ℝ) (r : V → V → ℝ) (x y : V) : ℝ :=
  if b x ≤ posteriorCutoff ∧ b y ≤ posteriorCutoff then 1 - r x y ^ 2 else 0

omit [Fintype V] in
private theorem goodDeficit_nonneg (b : V → ℝ) (r : V → V → ℝ)
    (hr : ∀ x y, r x y ∈ Set.Icc (0 : ℝ) 1) (x y : V) :
    0 ≤ goodDeficit b r x y := by
  unfold goodDeficit
  split
  · have h : r x y ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (hr x y).1 (hr x y).2 2
    linarith
  · exact le_rfl

omit [Fintype V] in
private theorem goodDeficit_comm (b : V → ℝ) (r : V → V → ℝ)
    (hr : ∀ x y, r x y = r y x) (x y : V) :
    goodDeficit b r x y = goodDeficit b r y x := by
  simp only [goodDeficit, @and_comm (b x ≤ posteriorCutoff) (b y ≤ posteriorCutoff), hr x y]

omit [Fintype V] in
private theorem goodDeficit_bound (b : V → ℝ) (r c : V → V → ℝ)
    (hb : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1) (hr : ∀ x y, r x y ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ x y, 0 ≤ c x y)
    (hover : ∀ x y, Real.sqrt ((1 - b x) * (1 - b y)) * r x y -
      Real.sqrt (b x * b y) ≤ c x y) (x y : V) :
    1 - c x y ^ 2 ≤ goodDeficit b r x y + (2 + 1 / posteriorCutoff) * (b x + b y) := by
  have hn := add_nonneg (hb x).1 (hb y).1
  have hu := posteriorCutoff_pos
  unfold goodDeficit
  split
  · have h := overlap_deficit_le (hb x) (hb y) (hr x y) (hc x y) (hover x y)
    have h' := mul_nonneg (div_nonneg zero_le_one hu.le) hn
    nlinarith only [h, h']
  · rename_i hbad
    have hbad' : posteriorCutoff ≤ b x + b y := by
      rcases not_and_or.mp hbad with hx | hy
      · linarith [(hb y).1, lt_of_not_ge hx]
      · linarith [(hb x).1, lt_of_not_ge hy]
    have hmul : 1 ≤ (b x + b y) / posteriorCutoff :=
      (one_le_div hu).2 hbad'
    rw [div_eq_mul_inv, mul_comm, ← one_div] at hmul
    nlinarith only [hmul, hn, sq_nonneg (c x y)]

/-- The good-vertex entropy penalty absorbs the edge deficit of the no-error
components. Each `loss x` is the contribution to the entropy penalty in nats. -/
theorem good_edge_absorption (step : Fin k → V → V)
    (hstep : ∀ i, Function.Involutive (step i))
    (d b P loss : V → ℝ) (r : V → V → ℝ)
    (hd : ∀ x, 0 < d x) (hP : ∀ x, 0 ≤ P x) (hloss : ∀ x, 0 ≤ loss x)
    (hr : ∀ x y, r x y ∈ Set.Icc (0 : ℝ) 1) (hrsym : ∀ x y, r x y = r y x)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hm : (k : ℝ) * q ≤ 1 / 160)
    (hposterior : ∀ x, d x * (1 - b x) = (1 - q)^k * P x)
    (hlocal : ∀ x, b x ≤ posteriorCutoff →
      46 * q * (1 - q)^(k - 1) * (∑ i, P (step i x) * (1 - r x (step i x)^2)) ≤ loss x) :
    40 * q * edgeSum step (fun x y => edgeWeight (d x) (d y) * goodDeficit b r x y) ≤
      ∑ x, loss x := by
  let u := posteriorCutoff
  let a := 46 * q * (1 - q)^(k - 1)
  let g := goodDeficit b r
  have ha : 0 ≤ a := mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have hg (x y : V) : 0 ≤ g x y := goodDeficit_nonneg b r hr x y
  have hgsym (x y : V) : g x y = g y x := goodDeficit_comm b r hrsym x y
  have hL : a * edgeSum step (fun x y => P y * g x y) ≤ ∑ x, loss x := by
    rw [edgeSum, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : b x ≤ posteriorCutoff
    · refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) ha).trans (hlocal x hx)
      apply mul_le_mul_of_nonneg_left _ (hP _)
      simp only [g, goodDeficit, hx, true_and]
      split
      · exact le_rfl
      · have h : r x (step i x)^2 ≤ 1 := by
          simpa using pow_le_pow_left₀ (hr x (step i x)).1 (hr x (step i x)).2 2
        linarith
    · simpa [g, goodDeficit, hx] using hloss x
  have hPgood (y : V) (hy : b y ≤ u) : (1 - u) * d y ≤ P y := by
    have hpow : (1 - q)^k ≤ 1 :=
      pow_le_one₀ (by linarith : 0 ≤ 1 - q) (by linarith)
    calc
      (1 - u) * d y ≤ d y * (1 - b y) := by
        rw [mul_comm (1 - u)]
        exact mul_le_mul_of_nonneg_left (by linarith) (hd y).le
      _ = (1 - q)^k * P y := hposterior y
      _ ≤ P y := mul_le_of_le_one_left (hP y) hpow
  have hPsum : (1 - u) * edgeSum step (fun x y => d y * g x y) ≤
      edgeSum step (fun x y => P y * g x y) := by
    unfold edgeSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    let x := e.1
    let y := step e.2 e.1
    change (1 - u) * (d y * g x y) ≤ P y * g x y
    by_cases hy : b y ≤ u
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hPgood y hy) (hg x y)
    · change ¬ b y ≤ posteriorCutoff at hy
      simp [g, goodDeficit, hy]
  have hsym : edgeSum step (fun x y => d x * g x y) =
      edgeSum step (fun x y => d y * g x y) := by
    calc
      _ = edgeSum step (fun x y => d y * g y x) :=
        edgeSum_swap step hstep (fun x y => d y * g y x)
      _ = _ := by congr 1; funext x y; rw [hgsym y x]
  have hmean : edgeSum step (fun x y => ((d x + d y) / 2) * g x y) =
      edgeSum step (fun x y => d y * g x y) := by
    have hsplit (x y : V) : ((d x + d y) / 2) * g x y =
        (d x * g x y + d y * g x y) / 2 := by ring
    simp only [hsplit, edgeSum, ← Finset.sum_div, Finset.sum_add_distrib]
    unfold edgeSum at hsym
    rw [hsym]
    ring
  have hW : edgeSum step (fun x y => edgeWeight (d x) (d y) * g x y) ≤
      edgeSum step (fun x y => d y * g x y) := by
    rw [← hmean]
    apply Finset.sum_le_sum
    intro e _
    exact mul_le_mul_of_nonneg_right (edgeWeight_le_mean (hd _) (hd _)) (hg _ _)
  have hpow : (159 : ℝ) / 160 ≤ (1 - q)^(k - 1) := by
    have hbern := one_add_mul_le_pow (a := -q) (by linarith : (-2 : ℝ) ≤ -q) (k - 1)
    rw [← sub_eq_add_neg] at hbern
    have hkn : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hmass := mul_le_mul_of_nonneg_right hkn hq
    nlinarith only [hbern, hmass, hm]
  have hcoeff : 40 * q ≤ a * (1 - u) := by
    have hcut : (46 : ℝ) / 47 ≤ 1 - u := by linarith [posteriorCutoff_le]
    have hs := mul_le_mul hpow hcut (by norm_num) (pow_nonneg (by linarith : 0 ≤ 1 - q) _)
    have hbase : (40 : ℝ) ≤ 46 * ((1 - q)^(k - 1) * (1 - u)) := by linarith
    have hscaled := mul_le_mul_of_nonneg_right hbase hq
    dsimp [a]
    nlinarith only [hscaled]
  calc
    _ ≤ 40 * q * edgeSum step (fun x y => d y * g x y) :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    _ ≤ a * (1 - u) * edgeSum step (fun x y => d y * g x y) :=
      mul_le_mul_of_nonneg_right hcoeff
        (Finset.sum_nonneg fun e _ => mul_nonneg (hd _).le (hg _ _))
    _ ≤ a * edgeSum step (fun x y => P y * g x y) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hPsum ha
    _ ≤ _ := hL

private theorem residual_coefficient_le :
    2 + 1 / posteriorCutoff ≤ (3 + Real.exp 48) / 2 := by
  rw [posteriorCutoff, Real.exp_neg, one_div, inv_inv]
  have htwo : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  have hprod := mul_le_mul_of_nonneg_left htwo (Real.exp_pos 46).le
  rw [← Real.exp_add] at hprod
  norm_num at hprod
  linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 46)]

/-- Absorb the edge correction in the short-block converse. The premise
on `info` is the pre-edge estimate in nats. The local entropy premise
only involves the posterior no-error component and the one-flip terms. -/
theorem le_converseBound (step : Fin k → V → V)
    (hstep : ∀ i, Function.Involutive (step i)) (hk : 0 < k)
    (d b P loss : V → ℝ) (r c : V → V → ℝ)
    (hd : ∀ x, 0 < d x) (hd1 : ∑ x, d x = 1)
    (hb : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1)
    (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (hloss : ∀ x, 0 ≤ loss x)
    (hr : ∀ x y, r x y ∈ Set.Icc (0 : ℝ) 1) (hrsym : ∀ x y, r x y = r y x)
    (hc : ∀ x y, 0 ≤ c x y)
    (hover : ∀ x y, Real.sqrt ((1 - b x) * (1 - b y)) * r x y -
      Real.sqrt (b x * b y) ≤ c x y)
    {q z info : ℝ} (hqz : 80 * (k : ℝ) * q = z) (hz : 0 < z) (hzsmall : z ≤ 1 / 2)
    (hposterior : ∀ x, d x * (1 - b x) = (1 - q)^k * P x)
    (hlocal : ∀ x, b x ≤ posteriorCutoff →
      46 * q * (1 - q)^(k - 1) * (∑ i, P (step i x) * (1 - r x (step i x)^2)) ≤ loss x)
    (hinfo : info ≤ 10^6 * z^2 - (∑ x, loss x) +
      40 * q * edgeSum step (fun x y => edgeWeight (d x) (d y) * (1 - c x y ^ 2))) :
    info ≤ QubitUniformHorizon.converseBound z := by
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hmass_eq : (k : ℝ) * q = z / 80 := by linarith only [hqz]
  have hq : 0 ≤ q := by
    exact nonneg_of_mul_nonneg_right (show 0 ≤ (k : ℝ) * q by linarith) hk0
  have hmass_le : (k : ℝ) * q ≤ 1 / 160 := by linarith
  have hq1 : q ≤ 1 := by nlinarith only [hmass_le, mul_le_mul_of_nonneg_right hk1 hq]
  have hmass : ∑ x, d x * b x ≤ z / 80 := by
    have heq : (∑ x, d x * b x) = 1 - (1 - q)^k := by
      have hsum : ∑ x, d x * (1 - b x) = (1 - q)^k := by
        simp only [hposterior, ← Finset.mul_sum, hP1, mul_one]
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hd1] at hsum
      linarith
    rw [heq, ← hmass_eq]
    have hbern := one_add_mul_le_pow (a := -q) (by linarith : (-2 : ℝ) ≤ -q) k
    rw [← sub_eq_add_neg] at hbern
    linarith only [hbern]
  let W : V → V → ℝ := fun x y => edgeWeight (d x) (d y)
  let G := goodDeficit b r
  let R := 2 + 1 / posteriorCutoff
  let S := edgeSum step (fun x y => W x y * b x)
  have hW (x y : V) : 0 ≤ W x y := edgeWeight_nonneg (hd x) (hd y)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun e _ => mul_nonneg (hW _ _) (hb _).1
  have hS := weighted_edge_sum_le step hstep hk d b hd hd1 (fun x => (hb x).1) (fun x => (hb x).2)
    (show 0 < z / 80 by positivity) hmass
  have hG := good_edge_absorption step hstep d b P loss r hd hP hloss hr hrsym hq hq1
    hmass_le hposterior hlocal
  have hswap : edgeSum step (fun x y => W x y * b y) = S := by
    calc
      _ = edgeSum step (fun x y => W y x * b x) :=
        (edgeSum_swap step hstep (fun x y => W x y * b y)).symm
      _ = S := by simp only [W, S, edgeWeight_comm (d _) (d _)]
  have hedge : edgeSum step (fun x y => W x y * (1 - c x y ^ 2)) ≤
      edgeSum step (fun x y => W x y * G x y) + 2 * R * S := by
    calc
      _ ≤ edgeSum step (fun x y => W x y * (G x y + R * (b x + b y))) := by
        apply Finset.sum_le_sum
        intro e _
        exact mul_le_mul_of_nonneg_left (goodDeficit_bound b r c hb hr hc hover _ _) (hW _ _)
      _ = _ := by
        have hsplit (x y : V) : W x y * (G x y + R * (b x + b y)) =
            W x y * G x y + (R * (W x y * b x) + R * (W x y * b y)) := by ring
        unfold S at hswap
        unfold edgeSum at hswap
        unfold S edgeSum
        simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hswap]
        ring
  have habsorption : info ≤ 10^6 * z^2 + 80 * q * R * S := by
    have h := mul_le_mul_of_nonneg_left hedge (show 0 ≤ 40 * q by positivity)
    change 40 * q * edgeSum step (fun x y => W x y * G x y) ≤ ∑ x, loss x at hG
    change info ≤ 10^6 * z^2 - (∑ x, loss x) +
      40 * q * edgeSum step (fun x y => W x y * (1 - c x y ^ 2)) at hinfo
    linarith only [h, hG, hinfo, show
      40 * q * (edgeSum step (fun x y => W x y * G x y) + 2 * R * S) =
        40 * q * edgeSum step (fun x y => W x y * G x y) + 80 * q * R * S by ring]
  have hcoef : R ≤ (3 + Real.exp 48) / 2 := residual_coefficient_le
  let logFactor := 1 + Real.log (1 + 1 / (z / 80))
  have hfinal := mul_le_mul hcoef hS hS0
    (show 0 ≤ (3 + Real.exp 48) / 2 by positivity)
  have hresult := mul_le_mul_of_nonneg_left hfinal (show 0 ≤ 80 * q by positivity)
  apply habsorption.trans
  unfold QubitUniformHorizon.converseBound
  have hzrewrite : 1 / (z / 80) = 80 / z := by field_simp [hz.ne']
  calc
    10^6 * z^2 + 80 * q * R * S ≤
      10^6 * z^2 + 80 * q * ((3 + Real.exp 48) / 2 * ((k : ℝ) * (z / 80) * logFactor)) := by
        exact add_le_add_right (by simpa only [mul_assoc] using hresult) _
    _ = _ := by
      dsimp [logFactor]
      rw [hzrewrite, ← hqz]
      ring

end Absorption

/-- The binary-cube step flips one coordinate. -/
def flipBit {k : ℕ} (i : Fin k) (x : Fin k → Bool) : Fin k → Bool :=
  Function.update x i (!(x i))

theorem flipBit_involutive {k : ℕ} (i : Fin k) :
    Function.Involutive (flipBit i) := by
  intro x
  funext j
  by_cases h : j = i
  · subst j
    simp [flipBit]
  · simp [flipBit, Function.update_of_ne h]

private theorem flipBit_ne_iff {k : ℕ} (x : Fin k → Bool) (i j : Fin k) :
    x j ≠ flipBit i x j ↔ j = i := by
  by_cases h : j = i
  · subst j
    cases hx : x i <;> simp [flipBit, hx]
  · simp [flipBit, h]

/-- Changing a given coordinate gives the Hamming-distance-one star of a
binary string, each neighbor appearing exactly once. -/
theorem cube_edgeSum_eq_hamming_filter {k : ℕ} (f : (Fin k → Bool) → (Fin k → Bool) → ℝ) :
    edgeSum flipBit f =
      ∑ x, ∑ y ∈ Finset.univ.filter (fun y => hammingDist x y = 1), f x y := by
  rw [edgeSum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  let forward : Fin k ↪ (Fin k → Bool) :=
    ⟨fun i => flipBit i x, by
      intro i j hij
      have h := (flipBit_ne_iff x i i).2 rfl
      change flipBit i x = flipBit j x at hij
      rw [hij] at h
      exact (flipBit_ne_iff x j i).1 h⟩
  have hstars : Finset.univ.map forward =
      Finset.univ.filter (fun y => hammingDist x y = 1) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      unfold hammingDist
      have h : Finset.univ.filter (fun j => x j ≠ (forward i) j) = {i} := by
        ext j
        change j ∈ Finset.univ.filter (fun z => x z ≠ flipBit i x z) ↔ j ∈ {i}
        simp [flipBit_ne_iff]
      rw [h, Finset.card_singleton]
    · intro hy
      unfold hammingDist at hy
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hy
      refine ⟨i, ?_⟩
      funext j
      by_cases hj : j = i
      · subst j
        have hmem : i ∈ Finset.univ.filter (fun j => x j ≠ y j) := by rw [hi]; simp
        have hne := (Finset.mem_filter.mp hmem).2
        cases hx : x i <;> cases hyi : y i <;> simp [forward, flipBit, hx, hyi] at hne ⊢
      · have heq : x j = y j := by
          by_contra hne
          have hmem : j ∈ Finset.univ.filter (fun j => x j ≠ y j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
          rw [hi, Finset.mem_singleton] at hmem
          exact hj hmem
        simpa [forward, flipBit, Function.update_of_ne hj] using heq
  rw [← hstars, Finset.sum_map]
  rfl

/-- The squared-overlap calculation uses the no-error coefficient plus an
error inner product. Cauchy–Schwarz controls the latter by its posterior masses. -/
theorem overlap_lower_of_components {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] (e₁ e₂ : E) (base C : ℂ) {b₁ b₂ : ℝ}
    (hb₁ : 0 ≤ b₁)
    (he₁ : ‖e₁‖ = Real.sqrt b₁) (he₂ : ‖e₂‖ = Real.sqrt b₂)
    (hC : C = (Real.sqrt ((1 - b₁) * (1 - b₂)) : ℂ) * base + inner ℂ e₁ e₂) :
    Real.sqrt ((1 - b₁) * (1 - b₂)) * ‖base‖ - Real.sqrt (b₁ * b₂) ≤ ‖C‖ := by
  let a := Real.sqrt ((1 - b₁) * (1 - b₂))
  have herror := norm_inner_le_norm (𝕜 := ℂ) e₁ e₂
  rw [he₁, he₂, ← Real.sqrt_mul hb₁] at herror
  have hbase : ‖(a : ℂ) * base‖ = a * ‖base‖ := by
    simp [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), a]
  have hrearrange : (a : ℂ) * base = C - inner ℂ e₁ e₂ := by
    rw [hC, add_sub_cancel_right]
  have hrev := norm_sub_le C (inner ℂ e₁ e₂)
  rw [← hrearrange, hbase] at hrev
  linarith only [hrev, herror]

/-- The dominant-component entropy estimate gives the local penalty once the
weighted one-flip terms are retained in the pure-state overlap deficit. -/
theorem nats_entropy_penalty_of_retained_overlap {n : ℕ} (τ ω : DensityMatrix n)
    (ψ : Fin n → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1)
    {a d retained : ℝ} (ha : 1 - posteriorCutoff ≤ a) (ha1 : a ≤ 1) (hd : 0 ≤ d)
    (hmix : τ.mat = (a : ℂ) • (pureState ψ hψ).mat + ((1 - a : ℝ) : ℂ) • ω.mat)
    (hretain : retained ≤ d * (1 - ((pureState ψ hψ).mat * τ.mat).trace.re)) :
    46 * retained ≤ d * (Real.log 2 * vonNeumannEntropy τ) := by
  have hsmall : posteriorCutoff ≤ 1 / 4 := posteriorCutoff_le.trans (by norm_num)
  have h := QubitMixingPenalty.vonNeumannEntropy_ge_overlap_deficit τ ω ψ hψ
    posteriorCutoff_pos hsmall ha ha1 hmix
  have hlog : Real.log (1 / posteriorCutoff) = 46 := by
    rw [posteriorCutoff, one_div, ← Real.exp_neg, Real.log_exp]
    norm_num
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [log2, hlog, ← mul_div_assoc] at h
  have hnat := (div_le_iff₀ hln).1 h
  calc
    _ ≤ 46 * (d * (1 - ((pureState ψ hψ).mat * τ.mat).trace.re)) :=
      mul_le_mul_of_nonneg_left hretain (by norm_num)
    _ ≤ _ := by
      rw [mul_comm (Real.log 2)]
      nlinarith only [mul_le_mul_of_nonneg_left hnat hd]

theorem trace_pureStates_overlap {n : ℕ} (ψ φ : Fin n → ℂ)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) :
    ((pureState ψ hψ).mat * (pureState φ hφ).mat).trace.re =
      ‖∑ i, star (ψ i) * φ i‖ ^ 2 := by
  let z := ∑ i, star (ψ i) * φ i
  have htr : ((pureState ψ hψ).mat * (pureState φ hφ).mat).trace = star z * z := by
    simp only [pureState, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, z,
      star_sum, star_mul', star_star]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [htr, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rfl

theorem unit_overlap_sq_le_one {n : ℕ} (ψ φ : Fin n → ℂ)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) :
    ‖∑ i, star (ψ i) * φ i‖ ^ 2 ≤ 1 := by
  have h := norm_sum_le Finset.univ (fun i => star (ψ i) * φ i)
  simp only [norm_mul, norm_star] at h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖ψ i‖) (fun i => ‖φ i‖)
  rw [hψ, hφ, one_mul] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hcs

/-- The overlap deficit of a posterior pure-state mixture bounds the sum of any
selected components' weighted squared-overlap deficits. -/
theorem posterior_overlap_retain {n : ℕ} {E : Type*} [Fintype E]
    (τ : DensityMatrix n) (ψ : Fin n → ℂ) (φ : E → Fin n → ℂ)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (hφ : ∀ e, ∑ i, ‖φ e i‖ ^ 2 = 1)
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e)
    (hτ : τ.mat = ∑ e, (p e : ℂ) • (pureState (φ e) (hφ e)).mat)
    (s : Finset E) :
    (∑ e ∈ s, p e * (1 - ‖∑ i, star (ψ i) * φ e i‖ ^ 2)) ≤
      1 - ((pureState ψ hψ).mat * τ.mat).trace.re := by
  let U := pureState ψ hψ
  let F : E → ℝ := fun e => ‖∑ i, star (ψ i) * φ e i‖ ^ 2
  have hp1 : ∑ e, p e = 1 := by
    have htr := τ.trace_one
    rw [hτ, Matrix.trace_sum] at htr
    apply_fun Complex.re at htr
    simpa [Matrix.trace_smul, (fun e => (pureState (φ e) (hφ e)).trace_one), Complex.re_sum] using htr
  have htrace : (U.mat * τ.mat).trace.re = ∑ e, p e * F e := by
    rw [hτ, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [trace_pureStates_overlap]
  change (∑ e ∈ s, p e * (1 - F e)) ≤ 1 - (U.mat * τ.mat).trace.re
  calc
    _ ≤ ∑ e, p e * (1 - F e) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun e _ _ =>
        mul_nonneg (hp e) (sub_nonneg.mpr (unit_overlap_sq_le_one ψ (φ e) hψ (hφ e)))
    _ = _ := by simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hp1, htrace]

/-- For a specified subset of single-flip labels, only the posterior mixture
and its selected component masses are needed to derive the local penalty. -/
theorem nats_entropy_penalty_of_selected_flips {n k : ℕ} {E : Type*} [Fintype E]
    (τ ω : DensityMatrix n) (ψ : Fin n → ℂ) (φ : E → Fin n → ℂ)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (hφ : ∀ e, ∑ i, ‖φ e i‖ ^ 2 = 1)
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e)
    (hτ : τ.mat = ∑ e, (p e : ℂ) • (pureState (φ e) (hφ e)).mat)
    (single : Fin k ↪ E) (P : Fin k → ℝ)
    {a d q : ℝ} (ha : 1 - posteriorCutoff ≤ a) (ha1 : a ≤ 1) (hd : 0 ≤ d)
    (hmix : τ.mat = (a : ℂ) • (pureState ψ hψ).mat + ((1 - a : ℝ) : ℂ) • ω.mat)
    (hmass : ∀ i, d * p (single i) = q * (1 - q)^(k - 1) * P i) :
    46 * q * (1 - q)^(k - 1) *
      (∑ i, P i * (1 - ‖∑ j, star (ψ j) * φ (single i) j‖ ^ 2)) ≤
      d * (Real.log 2 * vonNeumannEntropy τ) := by
  have h := posterior_overlap_retain τ ψ φ hψ hφ p hp hτ (Finset.univ.map single)
  rw [Finset.sum_map] at h
  have h' := mul_le_mul_of_nonneg_left h hd
  have hrearrange : d * (∑ i, p (single i) * (1 - ‖∑ j, star (ψ j) * φ (single i) j‖ ^ 2)) =
      q * (1 - q)^(k - 1) * (∑ i, P i * (1 - ‖∑ j, star (ψ j) * φ (single i) j‖ ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, hmass, mul_assoc (q * (1 - q)^(k - 1))]
  rw [hrearrange] at h'
  have hpen := nats_entropy_penalty_of_retained_overlap τ ω ψ hψ ha ha1 hd hmix h'
  convert hpen using 1
  ring

/-- A uniform pointwise converse in nats passes to the optimized quantity
in the frozen statement, which is in bits per use. -/
theorem optimized_le_converseBound (N : QuantumChannel 2 2) {k : ℕ} (hk : 0 < k) (z : ℝ)
    (hpoint : ∀ ρ, Real.log 2 * coherentInfoN N k ρ ≤ QubitUniformHorizon.converseBound z) :
    Real.log 2 * (k : ℝ) * coherentInfoRegN N k ≤ QubitUniformHorizon.converseBound z := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoef : 0 < Real.log 2 * (k : ℝ) := mul_pos hln hkR
  rw [mul_comm, ← le_div_iff₀ hcoef, coherentInfoRegN]
  apply csSup_le
  · let ρ := maxMixedState (2 ^ k) (by positivity)
    exact ⟨coherentInfoN N k ρ / (k : ℝ), ρ, rfl⟩
  · rintro _ ⟨ρ, rfl⟩
    apply (le_div_iff₀ hcoef).2
    convert hpoint ρ using 1
    field_simp [hkR.ne']

end InfoTheory.PaperProofs.QubitEdgePenalty

run_cmd do
  for result in #[``InfoTheory.PaperProofs.QubitEdgePenalty.edgeWeight_comm,
      ``InfoTheory.PaperProofs.QubitEdgePenalty.edgeWeight_nonneg,
      ``InfoTheory.PaperProofs.QubitEdgePenalty.edgeWeight_le_mean,
      ``InfoTheory.PaperProofs.QubitEdgePenalty.edgeWeight_le_log_ratio,
      ``InfoTheory.PaperProofs.QubitEdgePenalty.edgeSum_swap,
      ``InfoTheory.PaperProofs.QubitEdgePenalty.edgeSum_source,
      ``InfoTheory.PaperProofs.QubitEdgePenalty.weighted_edge_sum_le,
      ``InfoTheory.PaperProofs.QubitEdgePenalty.overlap_deficit_le,
      ``InfoTheory.PaperProofs.QubitEdgePenalty.posteriorCutoff_pos,
      ``InfoTheory.PaperProofs.QubitEdgePenalty.posteriorCutoff_le,
      ``InfoTheory.PaperProofs.QubitEdgePenalty.good_edge_absorption,
      ``InfoTheory.PaperProofs.QubitEdgePenalty.le_converseBound,
      ``InfoTheory.PaperProofs.QubitEdgePenalty.flipBit_involutive,
      ``InfoTheory.PaperProofs.QubitEdgePenalty.cube_edgeSum_eq_hamming_filter,
      ``InfoTheory.PaperProofs.QubitEdgePenalty.overlap_lower_of_components,
      ``InfoTheory.PaperProofs.QubitEdgePenalty.nats_entropy_penalty_of_retained_overlap,
      ``InfoTheory.PaperProofs.QubitEdgePenalty.trace_pureStates_overlap,
      ``InfoTheory.PaperProofs.QubitEdgePenalty.unit_overlap_sq_le_one,
      ``InfoTheory.PaperProofs.QubitEdgePenalty.posterior_overlap_retain,
      ``InfoTheory.PaperProofs.QubitEdgePenalty.nats_entropy_penalty_of_selected_flips,
      ``InfoTheory.PaperProofs.QubitEdgePenalty.optimized_le_converseBound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
