import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.EqualMarginal

/-!
# Binary classical mutual information (paper, Theorem 3, eq. (binary-mi-upper))

For `min(|X|, |Y|) = 2` and `TV(P, Q) ≤ ε ≤ 1`: `|I(X;Y)_P - I(X;Y)_Q| ≤ min(1, h(ε) + ε)`.

The proof follows the paper: decompose `P = M + A`, `Q = M + B`, label `X` so that
`p = P_X(1) ≤ 1/2`, and split on `m₁ > 1/2 - ε` (Case 1: Alhejji–Smith with `d = 2` plus
`1 - h(1/2 - ε) ≤ ε`) versus `m₁ ≤ 1/2 - ε` (Case 2: telescoping of the two-point entropy
`H₂ = G2`, using (i) monotonicity, (ii)/(iii) subadditivity in each argument and (iv) Jensen).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

/-! ### Two-point entropy `G2(u, v) = n(u) + n(v) - n(u+v)` -/

lemma G2_comm (u v : ℝ) : G2 u v = G2 v u := by unfold G2; rw [add_comm u v]; ring

lemma G2_zero_right (u : ℝ) : G2 u 0 = 0 := by rw [G2_comm, G2_zero_left]

lemma G2_self_one_sub (t : ℝ) : G2 t (1 - t) = binaryEntropy t := by
  unfold G2 binaryEntropy; rw [show t + (1 - t) = 1 by ring, nplp_one]; ring

lemma G2_eq_mul_bE {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : 0 < a + c) :
    G2 a c = (a + c) * binaryEntropy (a / (a + c)) := by
  have h := G2_smul hs.le (div_nonneg ha hs.le) (div_nonneg hc hs.le)
  rw [mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne'] at h
  rw [h, ← G2_self_one_sub]
  congr 2
  field_simp
  ring

lemma G2_nonneg {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) : 0 ≤ G2 a c := by
  rcases eq_or_lt_of_le (add_nonneg ha hc) with h | h
  · have ha0 : a = 0 := by linarith
    rw [ha0, G2_zero_left]
  · rw [G2_eq_mul_bE ha hc h]
    exact mul_nonneg h.le (binaryEntropy_nonneg' (div_nonneg ha h.le)
      ((div_le_one h).mpr (by linarith)))

lemma G2_le_add {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) : G2 a c ≤ a + c := by
  rcases eq_or_lt_of_le (add_nonneg ha hc) with h | h
  · have ha0 : a = 0 := by linarith
    rw [ha0, G2_zero_left]; linarith
  · rw [G2_eq_mul_bE ha hc h]
    have := Known.binaryEntropy_le_one (div_nonneg ha h.le) ((div_le_one h).mpr (by linarith))
    nlinarith

/-- (ii) Subadditivity in the first argument: `G₂(a + c, v) ≤ G₂(a, v) + G₂(c, v)`. -/
lemma G2_subadd_left {a c v : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hv : 0 ≤ v) :
    G2 (a + c) v ≤ G2 a v + G2 c v := by
  rcases eq_or_lt_of_le (add_nonneg ha hc) with h | h
  · have ha0 : a = 0 := by linarith
    have hc0 : c = 0 := by linarith
    rw [ha0, hc0, add_zero, G2_zero_left]; linarith
  · have h1 := G2_chord ha (le_add_of_nonneg_right hc) hv
    have h2 := G2_chord hc (le_add_of_nonneg_left ha) hv
    have : (a + c) * G2 (a + c) v ≤ (a + c) * (G2 a v + G2 c v) := by nlinarith
    exact le_of_mul_le_mul_left this h

/-- (iii) Subadditivity in the second argument. -/
lemma G2_subadd_right {u a c : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    G2 u (a + c) ≤ G2 u a + G2 u c := by
  rw [G2_comm, G2_comm u a, G2_comm u c]; exact G2_subadd_left ha hc hu

/-- (i) Monotonicity in both arguments. -/
lemma G2_mono_both {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    G2 u v ≤ G2 (u + a) (v + b) := by
  have h1 := G2_mono_right hu hv (show v ≤ v + b by linarith)
  have h2 := G2_mono_right (add_nonneg hv hb) hu (show u ≤ u + a by linarith)
  rw [G2_comm (u + a), G2_comm u (v + b)] at *
  linarith

/-- (iv) Jensen: `∑_y G₂(x_y, z_y) ≤ G₂(∑ x, ∑ z)`. -/
lemma G2_sum_le {β : Type*} [Fintype β] (x z : β → ℝ) (hx : ∀ y, 0 ≤ x y) (hz : ∀ y, 0 ≤ z y) :
    ∑ y, G2 (x y) (z y) ≤ G2 (∑ y, x y) (∑ y, z y) := by
  set s : β → ℝ := fun y => x y + z y
  set S := ∑ y, s y with hS
  have hs0 : ∀ y, 0 ≤ s y := fun y => add_nonneg (hx y) (hz y)
  have hSxz : S = ∑ y, x y + ∑ y, z y := Finset.sum_add_distrib
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun y _ => hs0 y : 0 ≤ S) with h0 | hpos
  · have hsy : ∀ y, s y = 0 := fun y =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hs0 y)).mp h0.symm y (Finset.mem_univ y)
    have hxy : ∀ y, x y = 0 := fun y => by linarith [hsy y, hx y, hz y, show s y = x y + z y from rfl]
    have hx0 : ∑ y, x y = 0 := Finset.sum_eq_zero fun y _ => hxy y
    have hzy : ∀ y, z y = 0 := fun y => by linarith [hsy y, hx y, hz y, show s y = x y + z y from rfl]
    simp [hxy, hzy, G2_zero_left]
  · set t : β → ℝ := fun y => x y / s y
    have hterm : ∀ y, G2 (x y) (z y) = S * ((s y / S) * binaryEntropy (t y)) := by
      intro y
      rcases eq_or_lt_of_le (hs0 y) with h | h
      · have hx0 : x y = 0 := by linarith [hx y, hz y, show s y = x y + z y from rfl]
        have hz0 : z y = 0 := by linarith [hx y, hz y, show s y = x y + z y from rfl]
        rw [hx0, hz0, G2_zero_left, ← h]; simp
      · rw [G2_eq_mul_bE (hx y) (hz y) h]
        have hS0 : S ≠ 0 := hpos.ne'
        simp only [t, s]
        field_simp
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    have hw : ∑ y, s y / S = 1 := by rw [← Finset.sum_div, ← hS, div_self hpos.ne']
    have hmem : ∀ y ∈ Finset.univ, t y ∈ Set.Icc (0 : ℝ) 1 := by
      intro y _
      rcases eq_or_lt_of_le (hs0 y) with h | h
      · simp only [t, ← h, div_zero]; exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨div_nonneg (hx y) h.le, (div_le_one h).mpr (by linarith [hz y])⟩
    have hJ := binaryEntropy_concaveOn.le_map_sum (t := Finset.univ) (w := fun y => s y / S)
      (p := t) (fun y _ => div_nonneg (hs0 y) hpos.le) hw hmem
    have hmean : ∑ y, (s y / S) • t y = (∑ y, x y) / S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      rcases eq_or_lt_of_le (hs0 y) with h | h
      · have hx0 : x y = 0 := by linarith [hx y, hz y, show s y = x y + z y from rfl]
        simp [t, ← h, hx0]
      · simp only [t, smul_eq_mul]; field_simp
    rw [hmean] at hJ
    simp only [smul_eq_mul] at hJ
    rw [G2_eq_mul_bE (Finset.sum_nonneg fun y _ => hx y) (Finset.sum_nonneg fun y _ => hz y)
      (by rw [← hSxz]; exact hpos), ← hSxz]
    exact mul_le_mul_of_nonneg_left hJ hpos.le

/-! ### Binary-entropy facts -/

lemma binaryEntropy_quarter_ge : 3 / 4 ≤ binaryEntropy (1 / 4) := by
  have hl2 := log2_two_pos
  have hlog : 3 * Real.log 3 ≤ 5 * Real.log 2 := by
    have h1 : Real.log 27 ≤ Real.log 32 := Real.log_le_log (by norm_num) (by norm_num)
    have e1 : Real.log 27 = 3 * Real.log 3 := by
      rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; norm_num
    have e2 : Real.log 32 = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
    linarith
  unfold binaryEntropy negPLogP log2
  rw [if_neg (by norm_num), if_neg (by norm_num)]
  have e3 : Real.log (1 / 4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have e4 : Real.log (1 - 1 / 4) = Real.log 3 - 2 * Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 4 = 3 / 2 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  rw [e3, e4]
  have : -(1 / 4) * (-(2 * Real.log 2) / Real.log 2) +
      -(1 - 1 / 4) * ((Real.log 3 - 2 * Real.log 2) / Real.log 2) =
      (2 * Real.log 2 - (3 / 4) * Real.log 3) / Real.log 2 := by field_simp; ring
  rw [this, le_div_iff₀ hl2]
  linarith

lemma binaryEntropy_mono_half {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    binaryEntropy a ≤ binaryEntropy b := by
  have hc := binaryEntropy_concaveOn.min_le_of_mem_Icc (x := a) (y := 1 / 2) (z := b)
    ⟨ha, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨hab, hb⟩
  rw [Known.binaryEntropy_half, min_eq_left (Known.binaryEntropy_le_one ha (by linarith))] at hc
  exact hc

/-- `ψ(δ) = h(δ) + δ` is concave on `[0, 1]`. -/
lemma psi_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) (fun x => binaryEntropy x + x) := by
  have h2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => x) := concaveOn_id (convex_Icc 0 1)
  exact binaryEntropy_concaveOn.add h2

lemma psi_ge_one {δ : ℝ} (h1 : 1 / 4 ≤ δ) (h2 : δ ≤ 1) : 1 ≤ binaryEntropy δ + δ := by
  have hc := psi_concaveOn.min_le_of_mem_Icc (x := 1 / 4) (y := 1) (z := δ)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ ⟨h1, h2⟩
  simp only [binaryEntropy_one', zero_add] at hc
  have := binaryEntropy_quarter_ge
  rw [min_eq_right (by linarith)] at hc
  exact hc

lemma min_psi_mono {δ ε : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ 1) :
    min 1 (binaryEntropy δ + δ) ≤ min 1 (binaryEntropy ε + ε) := by
  have hc := psi_concaveOn.min_le_of_mem_Icc (x := δ) (y := 1) (z := ε)
    ⟨hδ, hδε.trans hε⟩ ⟨by norm_num, le_rfl⟩ ⟨hδε, hε⟩
  simp only [binaryEntropy_one', zero_add] at hc
  refine le_min (min_le_left _ _) ?_
  calc min 1 (binaryEntropy δ + δ) = min (binaryEntropy δ + δ) 1 := min_comm _ _
    _ ≤ _ := hc

/-- `1 - h(1/2 - δ) ≤ δ` on `[0, 1/4]`. -/
lemma one_sub_h_half_sub_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 4) :
    1 - binaryEntropy (1 / 2 - δ) ≤ δ := by
  have hq := binaryEntropy_quarter_ge
  have hc := binaryEntropy_concaveOn.2 (show (1 / 4 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show (0 : ℝ) ≤ 4 * δ by linarith) (show (0 : ℝ) ≤ 1 - 4 * δ by linarith)
    (show 4 * δ + (1 - 4 * δ) = 1 by ring)
  simp only [smul_eq_mul] at hc
  rw [Known.binaryEntropy_half, show 4 * δ * (1 / 4) + (1 - 4 * δ) * (1 / 2) = 1 / 2 - δ by ring]
    at hc
  nlinarith

lemma phi_two (δ : ℝ) (h : δ ≤ 1 / 2) : phi 2 δ = binaryEntropy δ := by
  unfold phi fanoFn
  rw [if_pos (by norm_num; linarith)]
  norm_num [log2]

/-! ### The core estimate -/

section Core

variable {α β : Type*} [Fintype α] [Fintype β]

lemma binary_core (P Q : ProbDist (α × β)) (x0 x1 : α) (hne : x0 ≠ x1)
    (huniv : ∀ x, x = x0 ∨ x = x1) (hp : P.fst.pmf x1 ≤ 1 / 2) (hδ : tvDistance P Q < 1 / 4) :
    mutualInfo P - mutualInfo Q ≤ binaryEntropy (tvDistance P Q) + tvDistance P Q := by
  classical
  have hsum : ∀ f : α → ℝ, ∑ x, f x = f x0 + f x1 := by
    intro f
    have : (Finset.univ : Finset α) = {x0, x1} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact huniv x
    rw [this, Finset.sum_pair hne]
  have hcard : Fintype.card α = 2 := by
    rw [← Finset.card_univ, show (Finset.univ : Finset α) = {x0, x1} by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact huniv x]
    exact Finset.card_pair hne
  set δ := tvDistance P Q with hδdef
  have hδ0 : 0 ≤ δ := tvDistance_nonneg P Q
  have hHX : ∀ R : ProbDist (α × β), shannonEntropy R.fst = binaryEntropy (R.fst.pmf x1) := by
    intro R
    unfold shannonEntropy binaryEntropy
    rw [hsum]
    have h1 := R.fst.sum_one
    rw [hsum] at h1
    rw [show R.fst.pmf x0 = 1 - R.fst.pmf x1 by linarith]
    ring
  have hCE : ∀ R : ProbDist (α × β),
      condEntropy R = ∑ y, G2 (R.pmf (x0, y)) (R.pmf (x1, y)) := by
    intro R
    rw [condEntropy_eq_sum_Gu]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold Gu G2
    rw [hsum, hsum]
  have hMI : ∀ R : ProbDist (α × β), mutualInfo R = shannonEntropy R.fst - condEntropy R := by
    intro R; unfold mutualInfo condEntropy; ring
  -- splitting
  set M0 : β → ℝ := fun y => min (P.pmf (x0, y)) (Q.pmf (x0, y))
  set M1 : β → ℝ := fun y => min (P.pmf (x1, y)) (Q.pmf (x1, y))
  set A0 : β → ℝ := fun y => max (P.pmf (x0, y) - Q.pmf (x0, y)) 0
  set A1 : β → ℝ := fun y => max (P.pmf (x1, y) - Q.pmf (x1, y)) 0
  set B0 : β → ℝ := fun y => max (Q.pmf (x0, y) - P.pmf (x0, y)) 0
  set B1 : β → ℝ := fun y => max (Q.pmf (x1, y) - P.pmf (x1, y)) 0
  have splitP : ∀ x y, P.pmf (x, y) = min (P.pmf (x, y)) (Q.pmf (x, y)) +
      max (P.pmf (x, y) - Q.pmf (x, y)) 0 := fun x y => by
    rcases le_total (P.pmf (x, y)) (Q.pmf (x, y)) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  have splitQ : ∀ x y, Q.pmf (x, y) = min (P.pmf (x, y)) (Q.pmf (x, y)) +
      max (Q.pmf (x, y) - P.pmf (x, y)) 0 := fun x y => by
    rcases le_total (P.pmf (x, y)) (Q.pmf (x, y)) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have nM0 : ∀ y, 0 ≤ M0 y := fun y => le_min (P.nonneg _) (Q.nonneg _)
  have nM1 : ∀ y, 0 ≤ M1 y := fun y => le_min (P.nonneg _) (Q.nonneg _)
  have nA0 : ∀ y, 0 ≤ A0 y := fun y => le_max_right _ _
  have nA1 : ∀ y, 0 ≤ A1 y := fun y => le_max_right _ _
  have nB0 : ∀ y, 0 ≤ B0 y := fun y => le_max_right _ _
  have nB1 : ∀ y, 0 ≤ B1 y := fun y => le_max_right _ _
  set m0 := ∑ y, M0 y
  set m1 := ∑ y, M1 y
  set a0 := ∑ y, A0 y
  set a1 := ∑ y, A1 y
  set b0 := ∑ y, B0 y
  set b1 := ∑ y, B1 y
  have hm0 : 0 ≤ m0 := Finset.sum_nonneg fun y _ => nM0 y
  have hm1 : 0 ≤ m1 := Finset.sum_nonneg fun y _ => nM1 y
  have ha0 : 0 ≤ a0 := Finset.sum_nonneg fun y _ => nA0 y
  have ha1 : 0 ≤ a1 := Finset.sum_nonneg fun y _ => nA1 y
  have hb0 : 0 ≤ b0 := Finset.sum_nonneg fun y _ => nB0 y
  have hb1 : 0 ≤ b1 := Finset.sum_nonneg fun y _ => nB1 y
  have hpx : P.fst.pmf x1 = m1 + a1 := by
    change ∑ y, P.pmf (x1, y) = _
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ => splitP x1 y
  have hqx : Q.fst.pmf x1 = m1 + b1 := by
    change ∑ y, Q.pmf (x1, y) = _
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ => splitQ x1 y
  have hda : δ = a0 + a1 := by
    rw [hδdef, tvDistance_eq_sum_pos, Fintype.sum_prod_type, hsum]
  have hdb : δ = b0 + b1 := by
    rw [hδdef, tvDistance_eq_sum_neg, Fintype.sum_prod_type, hsum]
  have htot : m0 + m1 + a0 + a1 = 1 := by
    have h := P.sum_one
    rw [Fintype.sum_prod_type, hsum] at h
    have e0 : ∑ y, P.pmf (x0, y) = m0 + a0 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ => splitP x0 y
    have e1 : ∑ y, P.pmf (x1, y) = m1 + a1 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ => splitP x1 y
    rw [e0, e1] at h; linarith
  rw [hMI, hMI, hHX, hHX, hpx, hqx]
  by_cases hcase : m1 ≤ 1 / 2 - δ
  · -- Case 2: telescoping
    have hCEd : condEntropy Q - condEntropy P ≤ G2 b0 m1 + G2 (m0 + b0) b1 := by
      rw [hCE, hCE, ← Finset.sum_sub_distrib]
      have hy : ∀ y, G2 (Q.pmf (x0, y)) (Q.pmf (x1, y)) - G2 (P.pmf (x0, y)) (P.pmf (x1, y)) ≤
          G2 (B0 y) (M1 y) + G2 (M0 y + B0 y) (B1 y) := by
        intro y
        have eQ0 : Q.pmf (x0, y) = M0 y + B0 y := splitQ x0 y
        have eQ1 : Q.pmf (x1, y) = M1 y + B1 y := splitQ x1 y
        have eP0 : P.pmf (x0, y) = M0 y + A0 y := splitP x0 y
        have eP1 : P.pmf (x1, y) = M1 y + A1 y := splitP x1 y
        rw [eQ0, eQ1, eP0, eP1]
        have i1 := G2_mono_both (nM0 y) (nM1 y) (nA0 y) (nA1 y)
        have i2 := G2_subadd_right (add_nonneg (nM0 y) (nB0 y)) (nM1 y) (nB1 y)
        have i3 := G2_subadd_left (nM0 y) (nB0 y) (nM1 y)
        have i4 := G2_nonneg (nM0 y) (nM1 y)
        linarith
      have hs := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hy y
      rw [Finset.sum_add_distrib] at hs
      have j1 := G2_sum_le B0 M1 nB0 nM1
      have j2 := G2_sum_le (fun y => M0 y + B0 y) B1 (fun y => add_nonneg (nM0 y) (nB0 y)) nB1
      rw [Finset.sum_add_distrib] at j2
      linarith
    have hHXd : binaryEntropy (m1 + a1) ≤ binaryEntropy (m1 + δ) :=
      binaryEntropy_mono_half (by linarith) (by linarith) (by linarith)
    -- algebra
    have e1 : 1 - (m1 + δ) = m0 := by linarith
    have e2 : 1 - (m1 + b1) = m0 + b0 := by linarith
    have hS : binaryEntropy (m1 + δ) - binaryEntropy (m1 + b1) + G2 b0 m1 + G2 (m0 + b0) b1 =
        (negPLogP b0 + negPLogP b1) + (negPLogP m0 - negPLogP (m0 + δ)) +
          (negPLogP (m1 + δ) + negPLogP m1 - negPLogP (m1 + b1) - negPLogP (m1 + b0)) := by
      unfold binaryEntropy G2
      rw [e1, e2, show m0 + b0 + b1 = m0 + δ by linarith, show b0 + m1 = m1 + b0 by ring]
      ring
    have R1 := nplp_incr hm1 (show m1 ≤ m1 + b1 by linarith) hb0
    rw [show m1 + b1 + b0 = m1 + δ by linarith] at R1
    have R2 := nplp_incr hm0 (show m0 ≤ 1 - δ by linarith) (show 0 ≤ δ from hδ0)
    rw [show 1 - δ + δ = 1 by ring, nplp_one] at R2
    have R3 := G2_le_add hb0 hb1
    unfold G2 at R3
    rw [← hdb] at R3
    have hbE : binaryEntropy δ = negPLogP δ + negPLogP (1 - δ) := rfl
    linarith
  · -- Case 1: Alhejji–Smith with d = 2
    push_neg at hcase
    have hAS := condEntropy_sub_le_phi (show 2 ≤ Fintype.card α by omega) P Q
    rw [hcard, phi_two δ (by linarith)] at hAS
    have hq0 : 1 / 2 - δ ≤ m1 + b1 := by linarith
    have hq1 : m1 + b1 ≤ 1 / 2 + δ := by linarith
    have hhq : binaryEntropy (1 / 2 - δ) ≤ binaryEntropy (m1 + b1) := by
      have hc := binaryEntropy_concaveOn.min_le_of_mem_Icc (x := 1 / 2 - δ) (y := 1 / 2 + δ)
        (z := m1 + b1) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨hq0, hq1⟩
      rw [show (1 : ℝ) / 2 + δ = 1 - (1 / 2 - δ) by ring, ← Known.binaryEntropy_symm,
        min_self] at hc
      exact hc
    have hp1 := Known.binaryEntropy_le_one (show 0 ≤ m1 + a1 by linarith) (by linarith)
    have hk := one_sub_h_half_sub_le hδ0 hδ.le
    linarith

end Core

section Theorem3

variable {α β : Type*} [Fintype α] [Fintype β]

lemma binary_one_sided (P Q : ProbDist (α × β)) (hα : Fintype.card α = 2)
    (hδ : tvDistance P Q < 1 / 4) :
    mutualInfo P - mutualInfo Q ≤ binaryEntropy (tvDistance P Q) + tvDistance P Q := by
  classical
  obtain ⟨x0, x1, hne, huniv⟩ := Finset.card_eq_two.mp
    (show (Finset.univ : Finset α).card = 2 by rw [Finset.card_univ]; exact hα)
  have hu : ∀ x, x = x0 ∨ x = x1 := fun x => by
    have : x ∈ ({x0, x1} : Finset α) := by rw [← huniv]; exact Finset.mem_univ x
    simpa using this
  by_cases hp : P.fst.pmf x1 ≤ 1 / 2
  · exact binary_core P Q x0 x1 hne hu hp hδ
  · have hs : P.fst.pmf x0 + P.fst.pmf x1 = 1 := by
      have := P.fst.sum_one
      rwa [huniv, Finset.sum_pair hne] at this
    exact binary_core P Q x1 x0 hne.symm (fun x => (hu x).symm) (by linarith) hδ

lemma mutualInfo_le_one_of_card (P : ProbDist (α × β)) (hα : Fintype.card α = 2) :
    0 ≤ mutualInfo P ∧ mutualInfo P ≤ 1 := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  refine ⟨mutualInfo_nonneg P, ?_⟩
  have h1 := Known.mutualInfo_le_entropy_fst P
  have h2 := shannonEntropy_le_log2_card P.fst
  rw [hα] at h2
  have : log2 ((2 : ℕ) : ℝ) = 1 := by
    unfold log2; push_cast; exact div_self log2_two_pos.ne'
  linarith

lemma binary_exact (P Q : ProbDist (α × β)) (hα : Fintype.card α = 2) :
    |mutualInfo P - mutualInfo Q| ≤ min 1 (binaryEntropy (tvDistance P Q) + tvDistance P Q) := by
  have hP := mutualInfo_le_one_of_card P hα
  have hQ := mutualInfo_le_one_of_card Q hα
  have h1 : |mutualInfo P - mutualInfo Q| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hP.1, hP.2, hQ.1, hQ.2]
  refine le_min h1 ?_
  by_cases hδ : tvDistance P Q < 1 / 4
  · rw [abs_le]
    constructor
    · have := binary_one_sided Q P hα (by rwa [tvDistance_comm])
      rw [tvDistance_comm] at this; linarith
    · exact binary_one_sided P Q hα hδ
  · push_neg at hδ
    exact h1.trans (psi_ge_one hδ (tvDistance_le_one P Q))

/-- **Theorem 3, eq. (binary-mi-upper)**: if `min(|X|,|Y|) = 2` and `TV(P, Q) ≤ ε ≤ 1`, then
`|I(X;Y)_P - I(X;Y)_Q| ≤ min(1, h(ε) + ε)`. -/
theorem binary_mi (P Q : ProbDist (α × β)) (hd : min (Fintype.card α) (Fintype.card β) = 2)
    {ε : ℝ} (hε : tvDistance P Q ≤ ε) (hε1 : ε ≤ 1) :
    |mutualInfo P - mutualInfo Q| ≤ min 1 (binaryEntropy ε + ε) := by
  rcases le_total (Fintype.card α) (Fintype.card β) with h | h
  · rw [min_eq_left h] at hd
    exact (binary_exact P Q hd).trans (min_psi_mono (tvDistance_nonneg P Q) hε hε1)
  · rw [min_eq_right h] at hd
    have hsw := binary_exact (P.map Prod.swap) (Q.map Prod.swap) hd
    rw [mutualInfo_swap, mutualInfo_swap] at hsw
    exact hsw.trans (min_psi_mono (tvDistance_nonneg _ _)
      ((tvDistance_map_le Prod.swap P Q).trans hε) hε1)

end Theorem3

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
