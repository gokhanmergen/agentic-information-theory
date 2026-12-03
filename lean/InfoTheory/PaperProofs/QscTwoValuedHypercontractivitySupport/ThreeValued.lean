import InfoTheory.PaperProofs.QscTwoValuedHypercontractivitySupport.Spectral
import InfoTheory.PaperProofs.QscTwoValuedHypercontractivitySupport.OpNorm

/-!
# Theorem 3(a) of the paper: three-valued structure of maximizers for `λ < 0`, `1 < p < 2 < q`

* every coordinate of a maximizer solves `h(x) = c₂` (Euler–Lagrange), and the root count of
  `h` on `(0, (1-λ)/(-λ))` is at most three, with the sign pattern `h' > 0, h' < 0, h' > 0`;
* a second-order variation along `e_i - e_j` shows `h'(x) ≥ 0` at every value `x` taken at
  two coordinates, so the middle value is taken at most once.
-/

open scoped BigOperators Topology
open Filter Set
open InfoTheory InfoTheory.Problems.HypercontractivityRibbonDiscrete
open InfoTheory.Solutions.HypercontractivityRibbonDiscrete

namespace InfoTheory.PaperProofs.QscTwoValuedHypercontractivity

noncomputable section

/-! ### Root counting -/

/-- Sign of `h'` through `ψ`: for `x > 0` with `λ x + 1 - λ > 0`,
`h'(x) > 0 ↔ ψ(x) < K` and `h'(x) < 0 ↔ K < ψ(x)`. -/
lemma elH'_sign {lam p q c1 x : ℝ} (hne : lam ≠ 0) (hp : 1 < p) (hq : 1 < q) (hc1 : 0 < c1)
    (hx : 0 < x) (hu : 0 < lam * x + (1 - lam)) :
    (0 < elH' lam p q c1 x ↔ psiFun lam p q x < Real.log (c1 * (p - 1) / (lam ^ 2 * (q - 1)))) ∧
    (elH' lam p q c1 x < 0 ↔ Real.log (c1 * (p - 1) / (lam ^ 2 * (q - 1))) < psiFun lam p q x) ∧
    (elH' lam p q c1 x = 0 ↔ psiFun lam p q x = Real.log (c1 * (p - 1) / (lam ^ 2 * (q - 1)))) := by
  rw [elH'_eq_exp_sub hne hp hq hc1 hx hu]
  have hpos : 0 < lam ^ 2 * (q - 1) * x ^ (p - 2) :=
    mul_pos (mul_pos (by positivity) (by linarith)) (Real.rpow_pos_of_pos hx _)
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_pos_iff_of_pos_left hpos, sub_pos, Real.exp_lt_exp]
  · rw [show ∀ b : ℝ, lam ^ 2 * (q - 1) * x ^ (p - 2) * b < 0 ↔ b < 0 from fun b =>
      ⟨fun h => neg_of_mul_neg_right h hpos.le, fun h => mul_neg_of_pos_of_neg hpos h⟩,
      sub_neg, Real.exp_lt_exp]
  · rw [mul_eq_zero, sub_eq_zero, Real.exp_eq_exp]
    constructor
    · rintro (h | h)
      · exact absurd h (ne_of_gt hpos)
      · exact h.symm
    · intro h; exact Or.inr h.symm

/-- The numerator of `ψ'` is strictly decreasing for `λ < 0`, `p < q`. -/
lemma psi_num_anti {lam p q : ℝ} (hneg : lam < 0) (hpq : p < q) {a b : ℝ} (hab : a < b) :
    (q - p) * lam * b - (p - 2) * (1 - lam) < (q - p) * lam * a - (p - 2) * (1 - lam) := by
  have : (q - p) * lam < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
  nlinarith

/-- Rolle for `h`: between two roots of `h = c₂` there is a zero of `h'`. -/
lemma elH'_zero_between {lam p q c1 c2 a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hub : 0 < lam * b + (1 - lam)) (hua : 0 < lam * a + (1 - lam))
    (hra : elH lam p q c1 a = c2) (hrb : elH lam p q c1 b = c2) :
    ∃ u ∈ Ioo a b, elH' lam p q c1 u = 0 := by
  have hin : ∀ t ∈ Icc a b, 0 < t ∧ 0 < lam * t + (1 - lam) := by
    intro t ht
    refine ⟨lt_of_lt_of_le ha ht.1, ?_⟩
    rcases le_or_gt lam 0 with hl | hl
    · nlinarith [ht.2]
    · nlinarith [ht.1]
  have hd : ∀ t ∈ Icc a b, HasDerivAt (elH lam p q c1) (elH' lam p q c1 t) t := fun t ht =>
    hasDerivAt_elH (hin t ht).1 (hin t ht).2
  obtain ⟨u, hu, hu0⟩ := exists_hasDerivAt_eq_zero hab
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (by rw [hra, hrb])
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  exact ⟨u, hu, hu0⟩

/-- Rolle for `ψ`: between two points with equal `ψ` the numerator of `ψ'` vanishes. -/
lemma psi_num_zero_between {lam p q a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hua : 0 < lam * a + (1 - lam)) (hub : 0 < lam * b + (1 - lam))
    (heq : psiFun lam p q a = psiFun lam p q b) :
    ∃ v ∈ Ioo a b, (q - p) * lam * v - (p - 2) * (1 - lam) = 0 := by
  have hin : ∀ t ∈ Icc a b, 0 < t ∧ 0 < lam * t + (1 - lam) := by
    intro t ht
    refine ⟨lt_of_lt_of_le ha ht.1, ?_⟩
    rcases le_or_gt lam 0 with hl | hl
    · nlinarith [ht.2]
    · nlinarith [ht.1]
  have hd : ∀ t ∈ Icc a b, HasDerivAt (psiFun lam p q)
      (((q - p) * lam * t - (p - 2) * (1 - lam)) / (t * (lam * t + (1 - lam)))) t := fun t ht =>
    hasDerivAt_psiFun (hin t ht).1 (hin t ht).2
  obtain ⟨v, hv, hv0⟩ := exists_hasDerivAt_eq_zero hab
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) heq
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hvin := hin v (Ioo_subset_Icc_self hv)
  refine ⟨v, hv, ?_⟩
  rcases div_eq_zero_iff.mp hv0 with h | h
  · exact h
  · exact absurd h (ne_of_gt (mul_pos hvin.1 hvin.2))

/-- No four roots of `h = c₂` in `(0, (1-λ)/(-λ))` when `λ < 0` and `p < q`. -/
lemma no_four_roots {lam p q c1 c2 : ℝ} (hneg : lam < 0) (hp : 1 < p) (hpq : p < q)
    (hc1 : 0 < c1) {x₁ x₂ x₃ x₄ : ℝ} (hx₁ : 0 < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (h34 : x₃ < x₄) (hu₄ : 0 < lam * x₄ + (1 - lam))
    (hr1 : elH lam p q c1 x₁ = c2) (hr2 : elH lam p q c1 x₂ = c2)
    (hr3 : elH lam p q c1 x₃ = c2) (hr4 : elH lam p q c1 x₄ = c2) : False := by
  have hq : 1 < q := by linarith
  have hu : ∀ t, t ≤ x₄ → 0 < lam * t + (1 - lam) := fun t ht => by nlinarith
  have hne : lam ≠ 0 := ne_of_lt hneg
  obtain ⟨u₁, hu₁, hz₁⟩ := elH'_zero_between hx₁ h12 (hu _ (by linarith)) (hu _ (by linarith)) hr1 hr2
  obtain ⟨u₂, hu₂, hz₂⟩ := elH'_zero_between (by linarith) h23 (hu _ (by linarith))
    (hu _ (by linarith)) hr2 hr3
  obtain ⟨u₃, hu₃, hz₃⟩ := elH'_zero_between (by linarith) h34 (hu _ le_rfl)
    (hu _ (by linarith)) hr3 hr4
  have hψ : ∀ u, 0 < u → u ≤ x₄ → elH' lam p q c1 u = 0 →
      psiFun lam p q u = Real.log (c1 * (p - 1) / (lam ^ 2 * (q - 1))) := fun u h0 h4 hz =>
    ((elH'_sign hne hp hq hc1 h0 (hu u h4)).2.2).mp hz
  have e1 := hψ u₁ (by linarith [hu₁.1]) (by linarith [hu₁.2]) hz₁
  have e2 := hψ u₂ (by linarith [hu₂.1]) (by linarith [hu₂.2]) hz₂
  have e3 := hψ u₃ (by linarith [hu₃.1]) (by linarith [hu₃.2]) hz₃
  obtain ⟨v₁, hv₁, hn₁⟩ := psi_num_zero_between (by linarith [hu₁.1]) (lt_trans hu₁.2 hu₂.1)
    (hu _ (by linarith [hu₁.2])) (hu _ (by linarith [hu₂.2])) (e1.trans e2.symm)
  obtain ⟨v₂, hv₂, hn₂⟩ := psi_num_zero_between (by linarith [hu₂.1]) (lt_trans hu₂.2 hu₃.1)
    (hu _ (by linarith [hu₂.2])) (hu _ (by linarith [hu₃.2])) (e2.trans e3.symm)
  have := psi_num_anti hneg hpq (lt_trans hv₁.2 hv₂.1)
  linarith

/-- Sign pattern of `h'` at three roots of `h = c₂` for `λ < 0`, `p < q`. -/
lemma three_roots_signs {lam p q c1 c2 : ℝ} (hneg : lam < 0) (hp : 1 < p) (hpq : p < q)
    (hc1 : 0 < c1) {x₁ x₂ x₃ : ℝ} (hx₁ : 0 < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hu₃ : 0 < lam * x₃ + (1 - lam))
    (hr1 : elH lam p q c1 x₁ = c2) (hr2 : elH lam p q c1 x₂ = c2)
    (hr3 : elH lam p q c1 x₃ = c2) :
    0 < elH' lam p q c1 x₁ ∧ elH' lam p q c1 x₂ < 0 ∧ 0 < elH' lam p q c1 x₃ := by
  have hq : 1 < q := by linarith
  have hne : lam ≠ 0 := ne_of_lt hneg
  have hu : ∀ t, t ≤ x₃ → 0 < lam * t + (1 - lam) := fun t ht => by nlinarith
  set K := Real.log (c1 * (p - 1) / (lam ^ 2 * (q - 1)))
  obtain ⟨u₁, hu₁, hz₁⟩ := elH'_zero_between hx₁ h12 (hu _ (by linarith)) (hu _ (by linarith)) hr1 hr2
  obtain ⟨u₂, hu₂, hz₂⟩ := elH'_zero_between (by linarith) h23 (hu _ le_rfl)
    (hu _ (by linarith)) hr2 hr3
  have e1 : psiFun lam p q u₁ = K :=
    ((elH'_sign hne hp hq hc1 (by linarith [hu₁.1]) (hu _ (by linarith [hu₁.2]))).2.2).mp hz₁
  have e2 : psiFun lam p q u₂ = K :=
    ((elH'_sign hne hp hq hc1 (by linarith [hu₂.1]) (hu _ (by linarith [hu₂.2]))).2.2).mp hz₂
  obtain ⟨v, hv, hnv⟩ := psi_num_zero_between (by linarith [hu₁.1]) (lt_trans hu₁.2 hu₂.1)
    (hu _ (by linarith [hu₁.2])) (hu _ (by linarith [hu₂.2])) (e1.trans e2.symm)
  -- `ψ` is strictly increasing on `(0, v]` and strictly decreasing on `[v, x₃]`
  have hdψ : ∀ t, 0 < t → t ≤ x₃ → HasDerivAt (psiFun lam p q)
      (((q - p) * lam * t - (p - 2) * (1 - lam)) / (t * (lam * t + (1 - lam)))) t :=
    fun t h0 h3 => hasDerivAt_psiFun h0 (hu t h3)
  have hv0 : 0 < v := by linarith [hu₁.1, hv.1]
  have hv3 : v ≤ x₃ := by linarith [hv.2, hu₂.2]
  have hinc : StrictMonoOn (psiFun lam p q) (Ioc 0 v) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 v)
      (fun t ht => (hdψ t ht.1 (ht.2.trans hv3)).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Ioc] at ht
    rw [(hdψ t ht.1 (by linarith [ht.2])).deriv]
    apply div_pos
    · have := psi_num_anti hneg hpq ht.2; linarith
    · exact mul_pos ht.1 (hu t (by linarith [ht.2]))
  have hdec : StrictAntiOn (psiFun lam p q) (Icc v x₃) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc v x₃)
      (fun t ht => (hdψ t (by linarith [ht.1]) ht.2).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hdψ t (by linarith [ht.1]) ht.2.le).deriv]
    apply div_neg_of_neg_of_pos
    · have := psi_num_anti hneg hpq ht.1; linarith
    · exact mul_pos (by linarith [ht.1]) (hu t ht.2.le)
  refine ⟨?_, ?_, ?_⟩
  · -- `x₁ < u₁ ≤ v`
    apply ((elH'_sign hne hp hq hc1 hx₁ (hu _ (by linarith))).1).mpr
    show psiFun lam p q x₁ < K
    rw [← e1]
    exact hinc ⟨hx₁, by linarith [hu₁.1, hv.1]⟩ ⟨by linarith [hu₁.1], hv.1.le⟩ hu₁.1
  · apply ((elH'_sign hne hp hq hc1 (by linarith) (hu _ (by linarith))).2.1).mpr
    show K < psiFun lam p q x₂
    rcases le_or_gt x₂ v with h | h
    · rw [← e1]
      exact hinc ⟨by linarith [hu₁.1], hv.1.le⟩ ⟨by linarith, h⟩ hu₁.2
    · rw [← e2]
      exact hdec ⟨h.le, by linarith⟩ ⟨by linarith [hv.2, hu₂.1], by linarith [hu₂.2]⟩ hu₂.1
  · apply ((elH'_sign hne hp hq hc1 (by linarith) hu₃).1).mpr
    show psiFun lam p q x₃ < K
    rw [← e2]
    exact hdec ⟨by linarith [hv.2, hu₂.1], by linarith [hu₂.2]⟩ ⟨by linarith [hv.2, hu₂.2], le_rfl⟩
      hu₂.2

/-- A finite set of reals with no four increasing elements has at most three elements. -/
lemma card_le_three_of_no_four (s : Finset ℝ)
    (h : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s, a < b → b < c → c < d → False) : s.card ≤ 3 := by
  by_contra hgt
  push Not at hgt
  let e := s.orderEmbOfFin rfl
  have hk : ∀ k : ℕ, k < 4 → k < s.card := fun k hk => by omega
  let x : ℕ → ℝ := fun k => if hk' : k < s.card then e ⟨k, hk'⟩ else 0
  have hmem : ∀ k (hk' : k < 4), x k ∈ s := fun k hk' => by
    simp only [x, dif_pos (hk k hk')]; exact Finset.orderEmbOfFin_mem s rfl _
  have hlt : ∀ k (hk' : k < 3), x k < x (k + 1) := fun k hk' => by
    simp only [x, dif_pos (hk k (by omega)), dif_pos (hk (k + 1) (by omega))]
    exact e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
  exact h _ (hmem 0 (by norm_num)) _ (hmem 1 (by norm_num)) _ (hmem 2 (by norm_num))
    _ (hmem 3 (by norm_num)) (hlt 0 (by norm_num)) (hlt 1 (by norm_num)) (hlt 2 (by norm_num))

/-! ### Second-order variation along `e_i - e_j` -/

/-- The direction `e_i - e_j`. -/
def pert {m : ℕ} (i j : Fin m) (k : Fin m) : ℝ := if k = i then 1 else if k = j then -1 else 0

lemma sum_pert {m : ℕ} {i j : Fin m} (hij : i ≠ j) (G : ℝ → ℝ) (g : Fin m → ℝ) (s : ℝ) :
    ∑ k : Fin m, G (g k + s * pert i j k) =
      ∑ k : Fin m, G (g k) + (G (g i + s) - G (g i)) + (G (g j - s) - G (g j)) := by
  have hdiff : ∑ k : Fin m, (G (g k + s * pert i j k) - G (g k)) =
      (G (g i + s) - G (g i)) + (G (g j - s) - G (g j)) := by
    rw [Fintype.sum_eq_add i j hij]
    · simp [pert, Ne.symm hij, sub_eq_add_neg]
    · intro k hk
      simp [pert, hk.1, hk.2]
  rw [Finset.sum_sub_distrib] at hdiff
  linarith

lemma avg_pert {m : ℕ} {i j : Fin m} (hij : i ≠ j) (g : Fin m → ℝ) (s : ℝ) :
    avg (fun k => g k + s * pert i j k) = avg g := by
  unfold avg
  have h := sum_pert hij (fun x : ℝ => x) g s
  rw [h]; ring

lemma Tlam_pert {m : ℕ} {i j : Fin m} (hij : i ≠ j) (lam : ℝ) (g : Fin m → ℝ) (s : ℝ) :
    Tlam lam (fun k => g k + s * pert i j k) = fun k => Tlam lam g k + (lam * s) * pert i j k := by
  funext k
  unfold Tlam
  rw [avg_pert hij]
  ring

lemma meanPow_pert {m : ℕ} {i j : Fin m} (hij : i ≠ j) (r : ℝ) (g : Fin m → ℝ) (s : ℝ) :
    meanPow r (fun k => g k + s * pert i j k) =
      meanPow r g + (1 / (m : ℝ)) * ((g i + s) ^ r + (g j - s) ^ r - (g i) ^ r - (g j) ^ r) := by
  unfold meanPow
  have h := sum_pert hij (fun x : ℝ => x ^ r) g s
  rw [h]; ring

/-- **Second-order condition.** At a maximizer `f ∈ S` (with `λ ≠ 0`, `λ < 1`, `1 < p < q`),
every value `x` taken at two distinct coordinates satisfies `h'(x) ≥ 0`. -/
theorem elH'_nonneg_of_repeated {m : ℕ} (hm : 3 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam < 1) (hne : lam ≠ 0)
    (hp : 1 < p) (hpq : p < q)
    {f : Fin m → ℝ} (hf : f ∈ simplex m) (hmax : IsMaxOn (Phi lam p q) (simplex m) f)
    {i j : Fin m} (hij : i ≠ j) (heq : f i = f j) :
    0 ≤ elH' lam p q (meanPow q (Tlam lam f) / meanPow p f) (f i) := by
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hq : 1 < q := lt_trans hp hpq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨hA_pos, hB_ge1, hC_ge1, hf_pos, hTf_pos, -⟩ :=
    euler_lagrange_of_maximizer hm hlo hhi hne hp hpq hf hmax
  set B := meanPow q (Tlam lam f)
  set C := meanPow p f
  set x := f i
  have hx : 0 < x := hf_pos i
  set u := lam * x + (1 - lam)
  have hu : 0 < u := by
    have h := hTf_pos i; unfold Tlam at h; rwa [hf.2, mul_one] at h
  have hTi : Tlam lam f i = u := by unfold Tlam; rw [hf.2, mul_one]
  have hTj : Tlam lam f j = u := by unfold Tlam; rw [hf.2, mul_one, ← heq]
  have hB0 : 0 < B := by linarith
  have hC0 : 0 < C := by linarith
  -- explicit one-variable moments along the direction
  let Cε : ℝ → ℝ := fun ε => C + (1 / (m : ℝ)) * ((x + ε) ^ p + (x - ε) ^ p - x ^ p - x ^ p)
  let Bε : ℝ → ℝ := fun ε =>
    B + (1 / (m : ℝ)) * ((u + lam * ε) ^ q + (u - lam * ε) ^ q - u ^ q - u ^ q)
  let D : ℝ → ℝ := fun ε => B * (Cε ε / C) ^ (q / p) - Bε ε
  -- maximality gives `D ≥ 0` on `(0, x)`
  have hDnn : ∀ ε ∈ Ioo (0 : ℝ) x, D 0 ≤ D ε := by
    intro ε hε
    let fε : Fin m → ℝ := fun k => f k + ε * pert i j k
    have hfε_nn : ∀ k, 0 ≤ fε k := by
      intro k
      simp only [fε, pert]
      split_ifs with h1 h2
      · linarith [hf.1 k, hε.1]
      · rw [h2, ← heq]; linarith [hε.2]
      · linarith [hf.1 k]
    have hfε_mem : fε ∈ simplex m := ⟨hfε_nn, by rw [avg_pert hij]; exact hf.2⟩
    have hle : Phi lam p q fε ≤ Phi lam p q f := hmax hfε_mem
    have hCε : meanPow p fε = Cε ε := by
      simp only [fε, Cε]; rw [meanPow_pert hij, ← heq]
    have hBε : meanPow q (Tlam lam fε) = Bε ε := by
      simp only [fε, Bε]
      rw [Tlam_pert hij, meanPow_pert hij, hTi, hTj]
    have hCε_pos : 0 < Cε ε := by
      rw [← hCε]
      have h1 : 1 ≤ meanPow p fε := by
        have := avg_rpow_le_meanPow hm0 hp.le hfε_nn
        rwa [hfε_mem.2, Real.one_rpow] at this
      linarith
    have hBε_nn : 0 ≤ Bε ε := by
      rw [← hBε]; exact meanPow_nonneg (Tlam_nonneg hm2 hlo hhi.le hfε_nn)
    unfold Phi normR at hle
    rw [hCε, hBε] at hle
    -- `Bε^{1/q} / Cε^{1/p} ≤ B^{1/q} / C^{1/p}` gives `Bε ≤ B (Cε / C)^{q/p}`
    have hCp : 0 < Cε ε ^ (1 / p) := Real.rpow_pos_of_pos hCε_pos _
    have hC1p : 0 < C ^ (1 / p) := Real.rpow_pos_of_pos hC0 _
    rw [div_le_div_iff₀ hCp hC1p] at hle
    have hle' : Bε ε ^ (1 / q) ≤ B ^ (1 / q) * (Cε ε / C) ^ (1 / p) := by
      rw [Real.div_rpow hCε_pos.le hC0.le, mul_div_assoc', le_div_iff₀ hC1p]
      exact hle
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hBε_nn _) hle' hq0.le
    rw [← Real.rpow_mul hBε_nn, one_div_mul_cancel (ne_of_gt hq0), Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg hB0.le _) (Real.rpow_nonneg (div_pos hCε_pos hC0).le _),
      ← Real.rpow_mul hB0.le, one_div_mul_cancel (ne_of_gt hq0), Real.rpow_one,
      ← Real.rpow_mul (div_pos hCε_pos hC0).le, show 1 / p * q = q / p by ring] at hpow
    have hD0 : D 0 = 0 := by
      simp only [D, Cε, Bε]
      simp only [add_zero, sub_zero, mul_zero]
      rw [show C + 1 / (m : ℝ) * (x ^ p + x ^ p - x ^ p - x ^ p) = C by ring,
        show B + 1 / (m : ℝ) * (u ^ q + u ^ q - u ^ q - u ^ q) = B by ring,
        div_self (ne_of_gt hC0), Real.one_rpow, mul_one, sub_self]
    rw [hD0]
    simp only [D]
    linarith
  -- derivatives
  have hqp : 1 ≤ q / p := (one_le_div hp0).mpr hpq.le
  let Cε' : ℝ → ℝ := fun ε => (1 / (m : ℝ)) * (p * (x + ε) ^ (p - 1) - p * (x - ε) ^ (p - 1))
  let Bε' : ℝ → ℝ := fun ε =>
    (1 / (m : ℝ)) * (lam * q * (u + lam * ε) ^ (q - 1) - lam * q * (u - lam * ε) ^ (q - 1))
  have hCε_d : ∀ ε, HasDerivAt Cε (Cε' ε) ε := by
    intro ε
    have h1 := ((hasDerivAt_id ε).const_add x).rpow_const (p := p) (Or.inr hp.le)
    have h2 := ((hasDerivAt_id ε).const_sub x).rpow_const (p := p) (Or.inr hp.le)
    have h := (((h1.add h2).sub_const (x ^ p)).sub_const (x ^ p)).const_mul (1 / (m : ℝ))
    have h' := h.const_add C
    refine h'.congr_deriv ?_
    simp only [Cε', id_eq]; ring
  have hBε_d : ∀ ε, HasDerivAt Bε (Bε' ε) ε := by
    intro ε
    have hl1 : HasDerivAt (fun t : ℝ => u + lam * t) lam ε := by
      simpa using ((hasDerivAt_id ε).const_mul lam).const_add u
    have hl2 : HasDerivAt (fun t : ℝ => u - lam * t) (-lam) ε := by
      simpa using ((hasDerivAt_id ε).const_mul lam).const_sub u
    have h1 := hl1.rpow_const (p := q) (Or.inr hq.le)
    have h2 := hl2.rpow_const (p := q) (Or.inr hq.le)
    have h := (((h1.add h2).sub_const (u ^ q)).sub_const (u ^ q)).const_mul (1 / (m : ℝ))
    have h' := h.const_add B
    refine h'.congr_deriv ?_
    simp only [Bε']; ring
  let g : ℝ → ℝ := fun ε => B * ((Cε' ε / C) * (q / p) * (Cε ε / C) ^ (q / p - 1)) - Bε' ε
  have hD_d : ∀ ε, HasDerivAt D (g ε) ε := by
    intro ε
    have hc := ((hCε_d ε).div_const C).rpow_const (p := q / p) (Or.inr hqp)
    exact (hc.const_mul B).sub (hBε_d ε)
  have hCε0 : Cε 0 = C := by simp only [Cε]; ring_nf
  have hg0 : g 0 = 0 := by
    simp only [g, Cε', Bε', add_zero, sub_zero, mul_zero]
    ring
  -- second derivative at `0`
  have hCε'_d : HasDerivAt Cε' ((1 / (m : ℝ)) * (p * (p - 1) * x ^ (p - 2) + p * (p - 1) * x ^ (p - 2))) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_add x).rpow_const (p := p - 1) (Or.inl (by simp [hx.ne']))
    have h2 := ((hasDerivAt_id (0 : ℝ)).const_sub x).rpow_const (p := p - 1) (Or.inl (by simp [hx.ne']))
    have h := ((h1.const_mul p).sub (h2.const_mul p)).const_mul (1 / (m : ℝ))
    refine h.congr_deriv ?_
    simp only [id_eq, add_zero, sub_zero]; rw [show p - 1 - 1 = p - 2 by ring]; ring
  have hBε'_d : HasDerivAt Bε'
      ((1 / (m : ℝ)) * (lam * q * ((q - 1) * lam * u ^ (q - 2)) +
        lam * q * ((q - 1) * lam * u ^ (q - 2)))) 0 := by
    have hl1 : HasDerivAt (fun t : ℝ => u + lam * t) lam 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul lam).const_add u
    have hl2 : HasDerivAt (fun t : ℝ => u - lam * t) (-lam) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul lam).const_sub u
    have h1 := hl1.rpow_const (p := q - 1) (Or.inl (by simp [hu.ne']))
    have h2 := hl2.rpow_const (p := q - 1) (Or.inl (by simp [hu.ne']))
    have h := ((h1.const_mul (lam * q)).sub (h2.const_mul (lam * q))).const_mul (1 / (m : ℝ))
    refine h.congr_deriv ?_
    simp only [mul_zero, add_zero, sub_zero]; rw [show q - 1 - 1 = q - 2 by ring]; ring
  have hpow_d : HasDerivAt (fun ε => (Cε ε / C) ^ (q / p - 1))
      ((Cε' 0 / C) * (q / p - 1) * (Cε 0 / C) ^ (q / p - 1 - 1)) 0 :=
    ((hCε_d 0).div_const C).rpow_const (p := q / p - 1)
      (Or.inl (by rw [hCε0, div_self (ne_of_gt hC0)]; exact one_ne_zero))
  have hCε'0 : Cε' 0 = 0 := by simp only [Cε', add_zero, sub_zero]; ring
  have hg_d : HasDerivAt g (B * ((q / p) / C) * ((1 / (m : ℝ)) *
      (p * (p - 1) * x ^ (p - 2) + p * (p - 1) * x ^ (p - 2))) -
      (1 / (m : ℝ)) * (lam * q * ((q - 1) * lam * u ^ (q - 2)) +
        lam * q * ((q - 1) * lam * u ^ (q - 2)))) 0 := by
    have hprod := ((hCε'_d.div_const C).mul_const (q / p)).mul hpow_d
    have h := (hprod.const_mul B).sub hBε'_d
    refine h.congr_deriv ?_
    rw [hCε'0, hCε0, div_self (ne_of_gt hC0), Real.one_rpow]
    ring
  have hmin : ∀ᶠ t in 𝓝[>] (0 : ℝ), D 0 ≤ D t := by
    filter_upwards [Ioo_mem_nhdsGT hx] with t ht
    exact hDnn t ht
  have hd := secondDeriv_nonneg_of_rightMin hD_d hg_d hg0 hmin
  -- identify the second derivative with `(2 q / m) h'(x)`
  have hid : B * ((q / p) / C) * ((1 / (m : ℝ)) *
      (p * (p - 1) * x ^ (p - 2) + p * (p - 1) * x ^ (p - 2))) -
      (1 / (m : ℝ)) * (lam * q * ((q - 1) * lam * u ^ (q - 2)) +
        lam * q * ((q - 1) * lam * u ^ (q - 2))) =
      (2 * q / (m : ℝ)) * elH' lam p q (B / C) x := by
    unfold elH'
    field_simp
    ring
  rw [hid] at hd
  have hpos : 0 < 2 * q / (m : ℝ) := by positivity
  exact (mul_nonneg_iff_of_pos_left hpos).mp hd

/-- **Theorem 3(a).** For `λ = -μ ∈ [-1/(m-1), 0)` and `1 < p < 2 < q`, every maximizer
`f ∈ S` of `Φ` is strictly positive with values in `(0, (1-λ)/(-λ))`, takes at most three
distinct values; at three values `x₁ < x₂ < x₃` the Euler–Lagrange function satisfies
`h'(x₁) > 0`, `h'(x₂) < 0`, `h'(x₃) > 0`; every repeated value has `h' ≥ 0`; and the middle
value is taken at exactly one coordinate. -/
theorem thm3a_threeValued {m : ℕ} (hm : 3 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hneg : lam < 0) (hp : 1 < p) (hp2 : p < 2) (hq2 : 2 < q)
    {f : Fin m → ℝ} (hf : f ∈ simplex m) (hmax : IsMaxOn (Phi lam p q) (simplex m) f) :
    (∀ i, 0 < f i ∧ f i < (1 - lam) / (-lam)) ∧
    (Finset.univ.image f).card ≤ 3 ∧
    (∀ i j k, f i < f j → f j < f k →
      0 < elH' lam p q (meanPow q (Tlam lam f) / meanPow p f) (f i) ∧
      elH' lam p q (meanPow q (Tlam lam f) / meanPow p f) (f j) < 0 ∧
      0 < elH' lam p q (meanPow q (Tlam lam f) / meanPow p f) (f k)) ∧
    (∀ i j, i ≠ j → f i = f j → 0 ≤ elH' lam p q (meanPow q (Tlam lam f) / meanPow p f) (f i)) ∧
    (∀ i j k j', f i < f j → f j < f k → f j' = f j → j' = j) := by
  have hpq : p < q := by linarith
  have hne : lam ≠ 0 := ne_of_lt hneg
  have hhi : lam < 1 := by linarith
  obtain ⟨hA_pos, hB_ge1, hC_ge1, hf_pos, hTf_pos, hEL⟩ :=
    euler_lagrange_of_maximizer hm hlo hhi hne hp hpq hf hmax
  set c1 := meanPow q (Tlam lam f) / meanPow p f
  have hc1 : 0 < c1 := div_pos (by linarith) (by linarith)
  have hu : ∀ i, 0 < lam * f i + (1 - lam) := fun i => by
    have h := hTf_pos i; unfold Tlam at h; rwa [hf.2, mul_one] at h
  have hrange : ∀ i, 0 < f i ∧ f i < (1 - lam) / (-lam) := by
    intro i
    refine ⟨hf_pos i, ?_⟩
    rw [lt_div_iff₀ (by linarith)]
    linarith [hu i]
  have hsigns : ∀ i j k, f i < f j → f j < f k →
      0 < elH' lam p q c1 (f i) ∧ elH' lam p q c1 (f j) < 0 ∧ 0 < elH' lam p q c1 (f k) :=
    fun i j k hij hjk => three_roots_signs hneg hp hpq hc1 (hf_pos i) hij hjk (hu k)
      (hEL i) (hEL j) (hEL k)
  have hrep : ∀ i j, i ≠ j → f i = f j → 0 ≤ elH' lam p q c1 (f i) :=
    fun i j hij heq => elH'_nonneg_of_repeated hm hlo hhi hne hp hpq hf hmax hij heq
  refine ⟨hrange, ?_, hsigns, hrep, ?_⟩
  · apply card_le_three_of_no_four
    intro a ha b hb c hc d hd hab hbc hcd
    obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨i₃, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨i₄, -, rfl⟩ := Finset.mem_image.mp hd
    exact no_four_roots hneg hp hpq hc1 (hf_pos i₁) hab hbc hcd (hu i₄)
      (hEL i₁) (hEL i₂) (hEL i₃) (hEL i₄)
  · intro i j k j' hij hjk hj'
    by_contra hne'
    have h1 := hrep j' j hne' hj'
    rw [hj'] at h1
    have h2 := (hsigns i j k hij hjk).2.1
    linarith

end

end InfoTheory.PaperProofs.QscTwoValuedHypercontractivity
