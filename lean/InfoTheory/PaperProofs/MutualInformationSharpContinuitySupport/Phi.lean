import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.General

/-!
# The Zhang–Audenaert–Alhejji–Smith modulus `φ_d`

`fanoFn d ε = h(ε) + ε log₂(d - 1)` and
`phi d ε = h(ε) + ε log₂(d - 1)` for `ε ≤ 1 - 1/d`, `= log₂ d` otherwise (paper, Section 2).

For `d ≥ 2`: `fanoFn d ≤ log₂ d` on `[0,1]` with equality at `1 - 1/d`, `fanoFn d` is concave,
`phi d` is concave and nondecreasing on `[0, 1]`, and `fanoFn d ≤ phi d` there.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

/-- Fano function `h(ε) + ε log₂(d - 1)`. -/
noncomputable def fanoFn (d : ℕ) (ε : ℝ) : ℝ := binaryEntropy ε + ε * log2 ((d : ℝ) - 1)

/-- The modulus `φ_d(ε)` of the paper. -/
noncomputable def phi (d : ℕ) (ε : ℝ) : ℝ :=
  if ε ≤ 1 - 1 / (d : ℝ) then fanoFn d ε else log2 (d : ℝ)

section

variable {d : ℕ}

lemma log2_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

/-- `a log x - a log a ≤ x - a` for `a ≥ 0`, `x > 0`. -/
lemma mul_log_sub_le {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    a * Real.log x + Real.negMulLog a ≤ x - a := by
  rcases eq_or_lt_of_le ha with h0 | hpos
  · subst h0; simp; linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hx hpos)
    rw [Real.log_div hx.ne' hpos.ne'] at h
    have := mul_le_mul_of_nonneg_left h hpos.le
    unfold Real.negMulLog
    have e : a * (x / a - 1) = x - a := by field_simp
    nlinarith

lemma fanoFn_le_log (hd : 2 ≤ d) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    fanoFn d t ≤ log2 (d : ℝ) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have h1 := mul_log_sub_le ht0 (show (0 : ℝ) < ((d : ℝ) - 1) / d by
    apply div_pos <;> linarith)
  have h2 := mul_log_sub_le (show (0 : ℝ) ≤ 1 - t by linarith)
    (show (0 : ℝ) < 1 / d by positivity)
  rw [Real.log_div (by linarith) hdpos.ne'] at h1
  rw [one_div, Real.log_inv] at h2
  have hsum : ((d : ℝ) - 1) / d - t + ((d : ℝ)⁻¹ - (1 - t)) = 0 := by field_simp; ring
  rw [mul_sub] at h1
  rw [mul_neg, sub_mul, one_mul] at h2
  unfold fanoFn binaryEntropy log2
  rw [Known.negPLogP_eq_negMulLog ht0, Known.negPLogP_eq_negMulLog (by linarith)]
  rw [← sub_nonneg]
  have key : Real.negMulLog t + Real.negMulLog (1 - t) + t * Real.log ((d : ℝ) - 1) ≤
      Real.log d := by linarith
  have : Real.log d / Real.log 2 -
      (Real.negMulLog t / Real.log 2 + Real.negMulLog (1 - t) / Real.log 2 +
        t * (Real.log ((d : ℝ) - 1) / Real.log 2)) =
      (Real.log d - (Real.negMulLog t + Real.negMulLog (1 - t) +
        t * Real.log ((d : ℝ) - 1))) / Real.log 2 := by ring
  rw [this]
  exact div_nonneg (by linarith) log2_two_pos.le

lemma fanoFn_at_max (hd : 2 ≤ d) : fanoFn d (1 - 1 / (d : ℝ)) = log2 (d : ℝ) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have ht : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / d := by field_simp
  have ht' : 1 - (1 - 1 / (d : ℝ)) = 1 / d := by ring
  unfold fanoFn binaryEntropy
  rw [ht', ht]
  unfold negPLogP log2
  have p1 : ¬ (((d : ℝ) - 1) / d ≤ 0) := not_le.mpr (div_pos hd1 hdpos)
  have p2 : ¬ ((1 : ℝ) / d ≤ 0) := not_le.mpr (by positivity)
  rw [if_neg p1, if_neg p2, Real.log_div hd1.ne' hdpos.ne', one_div, Real.log_inv]
  field_simp
  ring

lemma fanoFn_concaveOn (d : ℕ) : ConcaveOn ℝ (Set.Icc 0 1) (fanoFn d) := by
  have h2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => x * log2 ((d : ℝ) - 1)) := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ _ => ?_⟩
    simp only [smul_eq_mul]; ring_nf; exact le_refl _
  exact binaryEntropy_concaveOn.add h2

lemma tstar_mem (hd : 2 ≤ d) : 0 ≤ 1 - 1 / (d : ℝ) ∧ 1 - 1 / (d : ℝ) ≤ 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  constructor
  · rw [sub_nonneg, div_le_one (by linarith)]; linarith
  · have : 0 ≤ 1 / (d : ℝ) := by positivity
    linarith

lemma fanoFn_monotoneOn (hd : 2 ≤ d) :
    MonotoneOn (fanoFn d) (Set.Icc 0 (1 - 1 / (d : ℝ))) := by
  intro a ha b hb hab
  obtain ⟨t0, t1⟩ := tstar_mem hd
  have hc := (fanoFn_concaveOn d).min_le_of_mem_Icc (x := a) (y := 1 - 1 / (d : ℝ)) (z := b)
    ⟨ha.1, ha.2.trans t1⟩ ⟨t0, t1⟩ ⟨hab, hb.2⟩
  rw [fanoFn_at_max hd] at hc
  have := fanoFn_le_log hd ha.1 (ha.2.trans t1)
  rw [min_eq_left this] at hc
  exact hc

lemma phi_eq_fanoFn_min (hd : 2 ≤ d) (ε : ℝ) :
    phi d ε = fanoFn d (min ε (1 - 1 / (d : ℝ))) := by
  unfold phi
  split_ifs with h
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_lt (not_le.mp h)), fanoFn_at_max hd]

lemma phi_concaveOn (hd : 2 ≤ d) : ConcaveOn ℝ (Set.Icc 0 1) (phi d) := by
  obtain ⟨t0, t1⟩ := tstar_mem hd
  set ts := 1 - 1 / (d : ℝ)
  have himg : (fun x : ℝ => min x ts) '' Set.Icc 0 1 = Set.Icc 0 ts := by
    ext y
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      exact ⟨le_min hx0 t0, min_le_right _ _⟩
    · rintro ⟨hy0, hy1⟩
      exact ⟨y, ⟨hy0, hy1.trans t1⟩, min_eq_left hy1⟩
  have hf : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ => min x ts) := by
    have h1 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ => x) := concaveOn_id (convex_Icc 0 1)
    have h2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun _ : ℝ => ts) := concaveOn_const _ (convex_Icc 0 1)
    exact h1.inf h2
  have hg : ConcaveOn ℝ ((fun x : ℝ => min x ts) '' Set.Icc 0 1) (fanoFn d) := by
    rw [himg]
    exact (fanoFn_concaveOn d).subset (Set.Icc_subset_Icc le_rfl t1) (convex_Icc 0 ts)
  have hm : MonotoneOn (fanoFn d) ((fun x : ℝ => min x ts) '' Set.Icc 0 1) := by
    rw [himg]; exact fanoFn_monotoneOn hd
  have := hg.comp hf hm
  refine this.congr fun x _ => ?_
  simp only [Function.comp_apply]
  rw [phi_eq_fanoFn_min hd]

lemma phi_mono (hd : 2 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : phi d a ≤ phi d b := by
  obtain ⟨t0, _⟩ := tstar_mem hd
  rw [phi_eq_fanoFn_min hd, phi_eq_fanoFn_min hd]
  exact fanoFn_monotoneOn hd ⟨le_min ha t0, min_le_right _ _⟩
    ⟨le_min (ha.trans hab) t0, min_le_right _ _⟩ (min_le_min_right _ hab)

lemma fanoFn_le_phi (hd : 2 ≤ d) {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) : fanoFn d e ≤ phi d e := by
  unfold phi
  split_ifs with h
  · exact le_rfl
  · exact fanoFn_le_log hd he0 he1

lemma phi_le_log (hd : 2 ≤ d) {e : ℝ} (he0 : 0 ≤ e) : phi d e ≤ log2 (d : ℝ) := by
  obtain ⟨t0, t1⟩ := tstar_mem hd
  rw [phi_eq_fanoFn_min hd]
  exact fanoFn_le_log hd (le_min he0 t0) ((min_le_right _ _).trans t1)

lemma phi_nonneg (hd : 2 ≤ d) {e : ℝ} (he0 : 0 ≤ e) : 0 ≤ phi d e := by
  obtain ⟨t0, t1⟩ := tstar_mem hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  rw [phi_eq_fanoFn_min hd]
  have hm0 : 0 ≤ min e (1 - 1 / (d : ℝ)) := le_min he0 t0
  have hm1 : min e (1 - 1 / (d : ℝ)) ≤ 1 := (min_le_right _ _).trans t1
  unfold fanoFn
  have : 0 ≤ log2 ((d : ℝ) - 1) := by
    unfold log2; exact div_nonneg (Real.log_nonneg hd1) log2_two_pos.le
  exact add_nonneg (binaryEntropy_nonneg' hm0 hm1) (mul_nonneg hm0 this)

lemma phi_one (hd : 2 ≤ d) : phi d 1 = log2 (d : ℝ) := by
  unfold phi
  have : ¬ ((1 : ℝ) ≤ 1 - 1 / (d : ℝ)) := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : 0 < 1 / (d : ℝ) := by positivity
    linarith
  rw [if_neg this]

end

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
