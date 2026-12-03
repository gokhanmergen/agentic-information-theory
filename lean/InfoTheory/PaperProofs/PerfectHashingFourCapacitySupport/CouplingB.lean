import InfoTheory.PaperProofs.PerfectHashingFourCapacitySupport.HanselB
import InfoTheory.PaperProofs.PerfectHashingFourCapacitySupport.Tensorization

/-!
# Lemmas 2 and 3 for every `b ≥ 4`

The posterior-resampling coupling through `W_{1/b}^{⊗ m}` (`wSym b`, from the tensorization
module) on the prefix `S = {0, …, m-1}` of a code `C ⊆ [b]^n`:

* `lemma2B_symm`, `lemma2B_marginal`, `lemma2B_collision` — Lemma 2: symmetry, uniform marginals,
  and `Pr[X = Y] ≤ (b-1)/(b² η² m) + (b-1)^{((b-2)/b + 2η) m}/M` for every `η ∈ (0, 1/b)`.
* `lemma3B_identity`, `lemma3B_ind`, `lemma3B_sep` — Lemma 3 (diagonal identity; `Ψ_ind` bound on
  every coordinate; `Ψ_{sep,b}` bound on prefix coordinates, via conditional Cauchy–Schwarz on the
  fibres `U_i = v` and Engel's inequality over the `b - 1` symbols `v ≠ a`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.PerfectHashingFourCapacity
open InfoTheory.Solutions.PerfectHashingFourCapacity (engel_sum_div_le weighted_sq_sum_le)

namespace InfoTheory.PaperProofs.PerfectHashingFourCapacity

namespace GenB

/-! ### The product channel `W_{1/b}^{⊗ m}` -/

/-- `W_{1/b}^{⊗ m}(u | x)`. -/
noncomputable def Wm (b m : ℕ) (x u : Fin m → Fin b) : ℝ := ∏ i : Fin m, wSym b (x i) (u i)

lemma Wm_pos {b : ℕ} (hb : 2 ≤ b) (m : ℕ) (x u : Fin m → Fin b) : 0 < Wm b m x u :=
  Finset.prod_pos fun i _ => wSym_pos hb (x i) (u i)

lemma sum_Wm {b : ℕ} (hb : 2 ≤ b) (m : ℕ) (x : Fin m → Fin b) :
    ∑ u : Fin m → Fin b, Wm b m x u = 1 := sum_prod_wSym hb x

/-- Hamming distance on `[b]^m`. -/
def hdist {b : ℕ} (m : ℕ) (x u : Fin m → Fin b) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => x i ≠ u i)).card

/-- eq. (W_1b_product): `W_{1/b}^{⊗ m}(u|x) = ((b-1)/b)^m ((b-1)²)^{-d}`. -/
lemma Wm_eq_pow_hdist {b : ℕ} (hb : 2 ≤ b) (m : ℕ) (x u : Fin m → Fin b) :
    Wm b m x u = (((b : ℝ) - 1) / b) ^ m * ((((b : ℝ) - 1) ^ 2) ^ (hdist m x u))⁻¹ := by
  have hB : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : ∀ i : Fin m, wSym b (x i) (u i) =
      (((b : ℝ) - 1) / b) * (if x i ≠ u i then ((((b : ℝ) - 1) ^ 2))⁻¹ else 1) := by
    intro i; unfold wSym
    by_cases h : x i = u i
    · simp [h]
    · simp only [h, if_false, ne_eq, not_false_eq_true, if_true]
      have : (b : ℝ) - 1 ≠ 0 := by linarith
      have : (b : ℝ) ≠ 0 := by linarith
      field_simp
  unfold Wm
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← Finset.prod_filter, Finset.prod_const, inv_pow]
  rfl

lemma sum_w_neq {b : ℕ} (hb : 2 ≤ b) (a : Fin b) :
    ∑ u : Fin b, wSym b a u * (if a ≠ u then (1 : ℝ) else 0) = 1 / b := by
  have hB : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have : ∀ u, wSym b a u * (if a ≠ u then (1 : ℝ) else 0) =
      if a = u then 0 else 1 / ((b : ℝ) * ((b : ℝ) - 1)) := by
    intro u; unfold wSym; split_ifs <;> simp_all
  rw [Finset.sum_congr rfl fun u _ => this u, sum_ite_eq_const]
  have : (b : ℝ) - 1 ≠ 0 := by linarith
  have : (b : ℝ) ≠ 0 := by linarith
  field_simp
  ring

lemma sum_w_sq_diff {b : ℕ} (hb : 2 ≤ b) (a : Fin b) :
    ∑ u : Fin b, wSym b a u * ((if a ≠ u then (1 : ℝ) else 0) - 1 / b) ^ 2 =
      ((b : ℝ) - 1) / (b : ℝ) ^ 2 := by
  have hB : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have : ∀ u, wSym b a u * ((if a ≠ u then (1 : ℝ) else 0) - 1 / b) ^ 2 =
      if a = u then ((b : ℝ) - 1) / b * (1 / b) ^ 2 else
        1 / ((b : ℝ) * ((b : ℝ) - 1)) * (1 - 1 / b) ^ 2 := by
    intro u; unfold wSym; split_ifs <;> simp_all
  rw [Finset.sum_congr rfl fun u _ => this u, sum_ite_eq_const]
  have : (b : ℝ) - 1 ≠ 0 := by linarith
  have : (b : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- Mean `m/b` and variance `(b-1)m/b²` of `d(x, U)` under `U ~ W_{1/b}^{⊗ m}(· | x)`. -/
lemma mean_var_hdist {b : ℕ} (hb : 2 ≤ b) : ∀ (m : ℕ) (x : Fin m → Fin b),
    (∑ u : Fin m → Fin b, Wm b m x u * (hdist m x u : ℝ) = (m : ℝ) / b) ∧
    (∑ u : Fin m → Fin b, Wm b m x u * ((hdist m x u : ℝ) - (m : ℝ) / b) ^ 2 =
      ((b : ℝ) - 1) * m / (b : ℝ) ^ 2)
  | 0, x => by
    constructor
    · simp [Wm, hdist]
    · simp [Wm, hdist]
  | m + 1, x => by
    let x' : Fin m → Fin b := fun i => x i.succ
    obtain ⟨hmean, hvar⟩ := mean_var_hdist hb m x'
    let e : (Fin (m + 1) → Fin b) ≃ Fin b × (Fin m → Fin b) :=
      Fin.consEquiv (fun _ => Fin b) |>.symm
    have hWm_cons : ∀ (a : Fin b) (u' : Fin m → Fin b),
        Wm b (m + 1) x (Fin.cons a u') = wSym b (x 0) a * Wm b m x' u' := by
      intro a u'
      simp [Wm, Fin.prod_univ_succ, x']
    have hdist_cons : ∀ (a : Fin b) (u' : Fin m → Fin b),
        (hdist (m + 1) x (Fin.cons a u') : ℝ) =
          (if x 0 ≠ a then (1 : ℝ) else 0) + (hdist m x' u' : ℝ) := by
      intro a u'
      have hnat : hdist (m + 1) x (Fin.cons a u') =
          (if x 0 ≠ a then 1 else 0) + hdist m x' u' := by
        simp only [hdist, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Fin.sum_univ_succ]
        simp [x']
      exact_mod_cast hnat
    have hsum_equiv : ∀ f : (Fin (m + 1) → Fin b) → ℝ,
        ∑ u : Fin (m + 1) → Fin b, f u =
          ∑ a : Fin b, ∑ u' : Fin m → Fin b, f (Fin.cons a u') := by
      intro f
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e f (fun p => f (Fin.cons p.1 p.2)) fun u => ?_
      congr 1
      have hinv := (Fin.consEquiv (fun _ : Fin (m + 1) => Fin b)).apply_symm_apply u
      exact hinv.symm
    constructor
    · rw [hsum_equiv]
      simp_rw [hWm_cons, hdist_cons]
      calc ∑ a : Fin b, ∑ u' : Fin m → Fin b,
              wSym b (x 0) a * Wm b m x' u' *
                ((if x 0 ≠ a then (1 : ℝ) else 0) + (hdist m x' u' : ℝ))
          = (∑ a : Fin b, wSym b (x 0) a * (if x 0 ≠ a then (1 : ℝ) else 0)) *
              (∑ u' : Fin m → Fin b, Wm b m x' u') +
            (∑ a : Fin b, wSym b (x 0) a) *
              (∑ u' : Fin m → Fin b, Wm b m x' u' * (hdist m x' u' : ℝ)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun u' _ => by ring
        _ = 1 / b * 1 + 1 * ((m : ℝ) / b) := by
            rw [sum_w_neq hb, sum_Wm hb, sum_wSym hb, hmean]
        _ = ((m + 1 : ℕ) : ℝ) / b := by push_cast; ring
    · rw [hsum_equiv]
      simp_rw [hWm_cons, hdist_cons]
      have hshift : ∀ (a : Fin b) (u' : Fin m → Fin b),
          ((if x 0 ≠ a then (1 : ℝ) else 0) + (hdist m x' u' : ℝ) - ((m + 1 : ℕ) : ℝ) / b) ^ 2 =
            ((if x 0 ≠ a then (1 : ℝ) else 0) - 1 / b) ^ 2 +
            2 * ((if x 0 ≠ a then (1 : ℝ) else 0) - 1 / b) *
              ((hdist m x' u' : ℝ) - (m : ℝ) / b) +
            ((hdist m x' u' : ℝ) - (m : ℝ) / b) ^ 2 := by
        intro a u'; push_cast; ring
      simp_rw [hshift]
      have hzero_a : ∑ a : Fin b, wSym b (x 0) a * ((if x 0 ≠ a then (1 : ℝ) else 0) - 1 / b) =
          0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [sum_w_neq hb, sum_wSym hb]; ring
      have hsplit3 : ∑ a : Fin b, ∑ u' : Fin m → Fin b,
              wSym b (x 0) a * Wm b m x' u' *
                (((if x 0 ≠ a then (1 : ℝ) else 0) - 1 / b) ^ 2 +
                 2 * ((if x 0 ≠ a then (1 : ℝ) else 0) - 1 / b) *
                   ((hdist m x' u' : ℝ) - (m : ℝ) / b) +
                 ((hdist m x' u' : ℝ) - (m : ℝ) / b) ^ 2)
          = (∑ a : Fin b, wSym b (x 0) a * ((if x 0 ≠ a then (1 : ℝ) else 0) - 1 / b) ^ 2) *
              (∑ u' : Fin m → Fin b, Wm b m x' u') +
            2 * (∑ a : Fin b, wSym b (x 0) a * ((if x 0 ≠ a then (1 : ℝ) else 0) - 1 / b)) *
              (∑ u' : Fin m → Fin b, Wm b m x' u' * ((hdist m x' u' : ℝ) - (m : ℝ) / b)) +
            (∑ a : Fin b, wSym b (x 0) a) *
              (∑ u' : Fin m → Fin b, Wm b m x' u' * ((hdist m x' u' : ℝ) - (m : ℝ) / b) ^ 2) := by
        simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u' _ => by ring
      rw [hsplit3, sum_w_sq_diff hb, sum_Wm hb, hzero_a, sum_wSym hb, hvar]
      push_cast
      ring

/-- Chebyshev: `Pr[d(x, U) < (1/b - η) m] ≤ (b-1)/(b² η² m)`. -/
lemma chebyshev_eta {b : ℕ} (hb : 2 ≤ b) {m : ℕ} (hm : 0 < m) (x : Fin m → Fin b) {η : ℝ}
    (hη : 0 < η) :
    (∑ u : Fin m → Fin b,
        if (hdist m x u : ℝ) < (1 / b - η) * m then Wm b m x u else 0) ≤
      ((b : ℝ) - 1) / ((b : ℝ) ^ 2 * η ^ 2 * m) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hB : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hvar := (mean_var_hdist hb m x).2
  have hpt : ∀ u : Fin m → Fin b,
      (if (hdist m x u : ℝ) < (1 / b - η) * m then Wm b m x u else 0) * (η * m) ^ 2 ≤
      Wm b m x u * ((hdist m x u : ℝ) - (m : ℝ) / b) ^ 2 := by
    intro u
    have hW := (Wm_pos hb m x u).le
    split_ifs with h
    · refine mul_le_mul_of_nonneg_left ?_ hW
      have hdiff : η * m ≤ (m : ℝ) / b - (hdist m x u : ℝ) := by
        have : (1 / b - η) * m = (m : ℝ) / b - η * m := by ring
        linarith
      have hηm : 0 ≤ η * m := by positivity
      nlinarith
    · rw [zero_mul]
      exact mul_nonneg hW (sq_nonneg _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun u _ => hpt u
  rw [← Finset.sum_mul, hvar] at hsum
  have hsqpos : (0 : ℝ) < (η * m) ^ 2 := by positivity
  calc (∑ u : Fin m → Fin b, if (hdist m x u : ℝ) < (1 / b - η) * m then Wm b m x u else 0)
      ≤ (((b : ℝ) - 1) * m / (b : ℝ) ^ 2) / (η * m) ^ 2 := (le_div_iff₀ hsqpos).2 hsum
    _ = ((b : ℝ) - 1) / ((b : ℝ) ^ 2 * η ^ 2 * m) := by
        have : (b : ℝ) ≠ 0 := by linarith
        field_simp

/-- Typical outputs: `d(x, u) ≥ (1/b - η) m` gives `W(u|x) ≤ b^{-m} (b-1)^{((b-2)/b + 2η) m}`. -/
lemma Wm_le_of_hdist {b : ℕ} (hb : 2 ≤ b) {m : ℕ} (x u : Fin m → Fin b) {η : ℝ}
    (hd : (1 / b - η) * m ≤ (hdist m x u : ℝ)) :
    Wm b m x u ≤ (((b : ℝ)) ^ m)⁻¹ * ((b : ℝ) - 1) ^ ((((b : ℝ) - 2) / b + 2 * η) * m) := by
  have hB : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hB1 : (1 : ℝ) ≤ (b : ℝ) - 1 := by linarith
  have hB1p : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have hB0 : (b : ℝ) ≠ 0 := by linarith
  rw [Wm_eq_pow_hdist hb]
  have h1 : (((b : ℝ) - 1) / b) ^ m * ((((b : ℝ) - 1) ^ 2) ^ (hdist m x u))⁻¹ =
      ((b : ℝ) ^ m)⁻¹ * ((b : ℝ) - 1) ^ ((m : ℝ) - 2 * (hdist m x u : ℝ)) := by
    rw [Real.rpow_sub hB1p]
    have h9 : (((b : ℝ) - 1) ^ 2) ^ (hdist m x u) =
        ((b : ℝ) - 1) ^ (2 * (hdist m x u : ℝ)) := by
      rw [show (2 * (hdist m x u : ℝ)) = ((2 * hdist m x u : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_mul]
    rw [h9, Real.rpow_natCast, div_pow]
    field_simp
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Real.rpow_le_rpow_of_exponent_le hB1 ?_
  have : (((b : ℝ) - 2) / b + 2 * η) * m = (m : ℝ) - 2 * ((1 / b - η) * m) := by
    field_simp; ring
  rw [this]; linarith

/-! ### The coupling -/

/-- Prefix projection. -/
def pref {b n m : ℕ} (hmn : m ≤ n) (x : Fin n → Fin b) : Fin m → Fin b :=
  fun i => x ⟨i.1, lt_of_lt_of_le i.2 hmn⟩

/-- `P(U = u)`. -/
noncomputable def pU {b n m : ℕ} (hmn : m ≤ n) (C : Finset (Fin n → Fin b))
    (u : Fin m → Fin b) : ℝ :=
  (∑ x ∈ C, Wm b m (pref hmn x) u) / (C.card : ℝ)

lemma pU_pos {b n m : ℕ} (hb : 2 ≤ b) (hmn : m ≤ n) {C : Finset (Fin n → Fin b)}
    (hne : C.Nonempty) (u : Fin m → Fin b) : 0 < pU hmn C u := by
  unfold pU
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  exact div_pos (Finset.sum_pos (fun x _ => Wm_pos hb m (pref hmn x) u) hne) hCpos

/-- `P(X = x | U = u)`. -/
noncomputable def post {b n m : ℕ} (hmn : m ≤ n) (C : Finset (Fin n → Fin b))
    (x : Fin n → Fin b) (u : Fin m → Fin b) : ℝ :=
  Wm b m (pref hmn x) u / ((C.card : ℝ) * pU hmn C u)

lemma post_pos {b n m : ℕ} (hb : 2 ≤ b) (hmn : m ≤ n) {C : Finset (Fin n → Fin b)}
    (hne : C.Nonempty) (x : Fin n → Fin b) (u : Fin m → Fin b) : 0 < post hmn C x u := by
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  exact div_pos (Wm_pos hb m (pref hmn x) u) (mul_pos hCpos (pU_pos hb hmn hne u))

lemma sum_post {b n m : ℕ} (hb : 2 ≤ b) (hmn : m ≤ n) {C : Finset (Fin n → Fin b)}
    (hne : C.Nonempty) (u : Fin m → Fin b) : ∑ x ∈ C, post hmn C x u = 1 := by
  unfold post pU
  have hCpos : (C.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have hSpos : (∑ x ∈ C, Wm b m (pref hmn x) u) ≠ 0 :=
    (Finset.sum_pos (fun x _ => Wm_pos hb m (pref hmn x) u) hne).ne'
  rw [← Finset.sum_div, mul_div_cancel₀ _ hCpos, div_self hSpos]

lemma post_le_one {b n m : ℕ} (hb : 2 ≤ b) (hmn : m ≤ n) {C : Finset (Fin n → Fin b)}
    (hne : C.Nonempty) {x : Fin n → Fin b} (hx : x ∈ C) (u : Fin m → Fin b) :
    post hmn C x u ≤ 1 := by
  rw [← sum_post hb hmn hne u]
  exact Finset.single_le_sum (fun y _ => (post_pos hb hmn hne y u).le) hx

/-- `P(X = x, Y = y) = ∑_u P(U = u) P(x | u) P(y | u)`. -/
noncomputable def pXY {b n m : ℕ} (hmn : m ≤ n) (C : Finset (Fin n → Fin b))
    (x y : Fin n → Fin b) : ℝ :=
  ∑ u : Fin m → Fin b, pU hmn C u * post hmn C x u * post hmn C y u

lemma pXY_nonneg {b n m : ℕ} (hb : 2 ≤ b) (hmn : m ≤ n) {C : Finset (Fin n → Fin b)}
    (hne : C.Nonempty) (x y : Fin n → Fin b) : 0 ≤ pXY hmn C x y :=
  Finset.sum_nonneg fun u _ =>
    mul_nonneg (mul_nonneg (pU_pos hb hmn hne u).le (post_pos hb hmn hne x u).le)
      (post_pos hb hmn hne y u).le

/-- **Lemma 2 (1), symmetry** (every `b`). -/
theorem lemma2B_symm {b n m : ℕ} (hmn : m ≤ n) (C : Finset (Fin n → Fin b))
    (x y : Fin n → Fin b) : pXY hmn C x y = pXY hmn C y x := by
  unfold pXY
  exact Finset.sum_congr rfl fun u _ => by ring

/-- **Lemma 2 (1), uniform marginals** (every `b ≥ 2`). -/
theorem lemma2B_marginal {b n m : ℕ} (hb : 2 ≤ b) (hmn : m ≤ n) {C : Finset (Fin n → Fin b)}
    (hne : C.Nonempty) (x : Fin n → Fin b) : ∑ y ∈ C, pXY hmn C x y = 1 / (C.card : ℝ) := by
  unfold pXY
  rw [Finset.sum_comm]
  have hinner : ∀ u : Fin m → Fin b,
      ∑ y ∈ C, pU hmn C u * post hmn C x u * post hmn C y u =
        Wm b m (pref hmn x) u / (C.card : ℝ) := by
    intro u
    rw [← Finset.mul_sum, sum_post hb hmn hne u, mul_one]
    unfold post
    have hpU : pU hmn C u ≠ 0 := (pU_pos hb hmn hne u).ne'
    have hCne : (C.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    field_simp
  rw [Finset.sum_congr rfl fun u _ => hinner u, ← Finset.sum_div, sum_Wm hb]

/-- **Lemma 2 (2) for every `b ≥ 4`.** For the prefix `S = {0, …, m-1}` (`m ≥ 1`) and every
`η ∈ (0, 1/b)`, `Pr[X = Y] ≤ (b-1)/(b² η² m) + (b-1)^{((b-2)/b + 2η) m}/M`. -/
theorem lemma2B_collision {b n m : ℕ} (hb : 4 ≤ b) (hmn : m ≤ n) (hm : 0 < m)
    {C : Finset (Fin n → Fin b)} (hne : C.Nonempty) {η : ℝ} (hη0 : 0 < η)
    (_hη1 : η < 1 / (b : ℝ)) :
    ∑ x ∈ C, pXY hmn C x x ≤
      ((b : ℝ) - 1) / ((b : ℝ) ^ 2 * η ^ 2 * m) +
        ((b : ℝ) - 1) ^ ((((b : ℝ) - 2) / b + 2 * η) * m) / C.card := by
  have hb2 : 2 ≤ b := by omega
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  set E := ((b : ℝ) - 1) ^ ((((b : ℝ) - 2) / b + 2 * η) * m) with hE
  set T := ((b : ℝ) - 1) / ((b : ℝ) ^ 2 * η ^ 2 * m) with hT
  have hdiag : ∀ x ∈ C, pXY hmn C x x =
      (∑ u : Fin m → Fin b, Wm b m (pref hmn x) u * post hmn C x u) / (C.card : ℝ) := by
    intro x _
    unfold pXY
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold post
    have hpU : pU hmn C u ≠ 0 := (pU_pos hb2 hmn hne u).ne'
    field_simp
  rw [Finset.sum_congr rfl hdiag, ← Finset.sum_div, div_le_iff₀ hCpos]
  have hterm : ∀ x ∈ C, ∀ u : Fin m → Fin b,
      Wm b m (pref hmn x) u * post hmn C x u ≤
        (if (hdist m (pref hmn x) u : ℝ) < (1 / b - η) * m then Wm b m (pref hmn x) u else 0) +
        (((b : ℝ)) ^ m)⁻¹ * E * post hmn C x u := by
    intro x hx u
    have hW := (Wm_pos hb2 m (pref hmn x) u).le
    have hP0 := (post_pos hb2 hmn hne x u).le
    have hP1 := post_le_one hb2 hmn hne hx u
    split_ifs with hd
    · have h1 : Wm b m (pref hmn x) u * post hmn C x u ≤ Wm b m (pref hmn x) u :=
        mul_le_of_le_one_right hW hP1
      have hB1 : (0 : ℝ) ≤ (b : ℝ) - 1 := by
        have : (4 : ℝ) ≤ b := by exact_mod_cast hb
        linarith
      have hE0 : 0 ≤ E := Real.rpow_nonneg hB1 _
      have h2 : 0 ≤ (((b : ℝ)) ^ m)⁻¹ * E * post hmn C x u := by positivity
      linarith
    · push Not at hd
      have := Wm_le_of_hdist hb2 (pref hmn x) u hd
      rw [zero_add]
      exact mul_le_mul_of_nonneg_right this hP0
  have hsum := Finset.sum_le_sum fun x hx =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m → Fin b))) fun u _ => hterm x hx u
  simp only [Finset.sum_add_distrib] at hsum
  have hS1 : (∑ x ∈ C, ∑ u : Fin m → Fin b,
      if (hdist m (pref hmn x) u : ℝ) < (1 / b - η) * m then Wm b m (pref hmn x) u else 0) ≤
      (C.card : ℝ) * T := by
    calc _ ≤ ∑ _x ∈ C, T := Finset.sum_le_sum fun x _ => chebyshev_eta hb2 hm (pref hmn x) hη0
      _ = (C.card : ℝ) * T := by simp [Finset.sum_const]
  have hS2 : (∑ x ∈ C, ∑ u : Fin m → Fin b, (((b : ℝ)) ^ m)⁻¹ * E * post hmn C x u) = E := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_post hb2 hmn hne, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, nsmul_eq_mul]
    have hbne : ((b : ℝ) ^ m) ≠ 0 := by
      have : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
      positivity
    push_cast
    field_simp
  have hEC : E = (C.card : ℝ) * (E / C.card) := by field_simp
  nlinarith

/-! ### Lemma 3 -/

/-- Column frequencies `p_{i,a}`. -/
noncomputable def colFreq {b n : ℕ} (C : Finset (Fin n → Fin b)) (i : Fin n) (a : Fin b) : ℝ :=
  ((C.filter (fun x => x i = a)).card : ℝ) / (C.card : ℝ)

lemma colFreq_nonneg {b n : ℕ} (C : Finset (Fin n → Fin b)) (i : Fin n) (a : Fin b) :
    0 ≤ colFreq C i a := by unfold colFreq; positivity

lemma sum_colFreq {b n : ℕ} {C : Finset (Fin n → Fin b)} (hne : C.Nonempty) (i : Fin n) :
    ∑ a : Fin b, colFreq C i a = 1 := by
  unfold colFreq
  rw [← Finset.sum_div]
  have hnat : ∑ a : Fin b, (C.filter (fun x => x i = a)).card = C.card :=
    (Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (x i))).symm
  have hCne : (C.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  rw [show (∑ a : Fin b, ((C.filter (fun x => x i = a)).card : ℝ)) = (C.card : ℝ) by
    exact_mod_cast hnat]
  exact div_self hCne

/-- `P_i(a, a') = Pr[X_i = a, Y_i = a']`. -/
noncomputable def coordJoint {b n m : ℕ} (hmn : m ≤ n) (C : Finset (Fin n → Fin b))
    (i : Fin n) (a a' : Fin b) : ℝ :=
  ∑ x ∈ C.filter (fun x => x i = a), ∑ y ∈ C.filter (fun y => y i = a'), pXY hmn C x y

/-- The coordinate-`i` Hansel probability `Pr[X_i ≠ Y_i ∧ Z_i ∉ {X_i, Y_i}]`. -/
noncomputable def hanselTerm {b n m : ℕ} (hmn : m ≤ n) (C : Finset (Fin n → Fin b))
    (i : Fin n) : ℝ :=
  ∑ x ∈ C, ∑ y ∈ C, pXY hmn C x y *
    (if x i ≠ y i then ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card else 0)

lemma coordJoint_symm {b n m : ℕ} (hmn : m ≤ n) (C : Finset (Fin n → Fin b)) (i : Fin n)
    (a a' : Fin b) : coordJoint hmn C i a a' = coordJoint hmn C i a' a := by
  unfold coordJoint
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => lemma2B_symm hmn C x y

lemma coordJoint_marg {b n m : ℕ} (hb : 2 ≤ b) (hmn : m ≤ n) {C : Finset (Fin n → Fin b)}
    (hne : C.Nonempty) (i : Fin n) (a : Fin b) :
    ∑ a' : Fin b, coordJoint hmn C i a a' = colFreq C i a := by
  unfold coordJoint
  rw [Finset.sum_comm]
  have hinner : ∀ x ∈ C.filter (fun x => x i = a),
      (∑ a' : Fin b, ∑ y ∈ C.filter (fun y => y i = a'), pXY hmn C x y) =
        1 / (C.card : ℝ) := by
    intro x _
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    exact lemma2B_marginal hb hmn hne x
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, colFreq]
  ring

lemma coordJoint_diag_le {b n m : ℕ} (hb : 2 ≤ b) (hmn : m ≤ n) {C : Finset (Fin n → Fin b)}
    (hne : C.Nonempty) (i : Fin n) (a : Fin b) : coordJoint hmn C i a a ≤ colFreq C i a := by
  rw [← coordJoint_marg hb hmn hne i a]
  exact Finset.single_le_sum (fun a' _ =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => pXY_nonneg hb hmn hne x y)
    (Finset.mem_univ a)

/-- The single-coordinate identity behind (diag_identity), for any alphabet. -/
lemma coord_identity {b : ℕ} (p : Fin b → ℝ) (P : Fin b → Fin b → ℝ)
    (hsym : ∀ a a', P a a' = P a' a) (hmarg : ∀ a, ∑ a' : Fin b, P a a' = p a) :
    (∑ a : Fin b, ∑ a' : Fin b, if a ≠ a' then P a a' * (1 - p a - p a') else 0) =
      ∑ a : Fin b, (p a - P a a) * (1 - 2 * p a) := by
  have hsum_off : ∀ a : Fin b, (∑ a' : Fin b, if a ≠ a' then P a a' else 0) = p a - P a a := by
    intro a
    have h1 := hmarg a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h1
    have h2 : (∑ a' : Fin b, if a ≠ a' then P a a' else 0) =
        ∑ a' ∈ Finset.univ.erase a, P a a' := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_neg (not_not.2 rfl), zero_add]
      exact Finset.sum_congr rfl fun a' ha' => if_pos (Ne.symm (Finset.mem_erase.1 ha').1)
    linarith
  have hsplit : ∀ a a' : Fin b,
      (if a ≠ a' then P a a' * (1 - p a - p a') else 0) =
        (if a ≠ a' then P a a' else 0) - p a * (if a ≠ a' then P a a' else 0) -
          p a' * (if a ≠ a' then P a a' else 0) := by
    intro a a'; split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hterm1 : (∑ a : Fin b, ∑ a' : Fin b, if a ≠ a' then P a a' else 0) =
      ∑ a : Fin b, (p a - P a a) := Finset.sum_congr rfl fun a _ => hsum_off a
  have hterm2 : (∑ a : Fin b, ∑ a' : Fin b, p a * (if a ≠ a' then P a a' else 0)) =
      ∑ a : Fin b, p a * (p a - P a a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, hsum_off a]
  have hterm3 : (∑ a : Fin b, ∑ a' : Fin b, p a' * (if a ≠ a' then P a a' else 0)) =
      ∑ a' : Fin b, p a' * (p a' - P a' a') := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have : (∑ a : Fin b, if a ≠ a' then P a a' else 0) =
        ∑ a : Fin b, if a' ≠ a then P a' a else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : a = a'
      · simp [h]
      · simp [h, Ne.symm h, hsym a a']
    rw [this, hsum_off a']
  rw [hterm1, hterm2, hterm3]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- **Lemma 3, identity (diag_identity), every `b ≥ 2`.** -/
theorem lemma3B_identity {b n m : ℕ} (hb : 2 ≤ b) (hmn : m ≤ n) {C : Finset (Fin n → Fin b)}
    (hne : C.Nonempty) (i : Fin n) :
    hanselTerm hmn C i =
      ∑ a : Fin b, (colFreq C i a - coordJoint hmn C i a a) * (1 - 2 * colFreq C i a) := by
  classical
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  have hfreq_comp : ∀ a a' : Fin b, a ≠ a' →
      ((C.filter (fun z => z i ≠ a ∧ z i ≠ a')).card : ℝ) / C.card =
        1 - colFreq C i a - colFreq C i a' := by
    intro a a' hab
    have hdisj : Disjoint (C.filter (fun z => z i = a)) (C.filter (fun z => z i = a')) := by
      refine Finset.disjoint_left.2 fun z hza hzb => hab ?_
      exact (Finset.mem_filter.1 hza).2.symm.trans (Finset.mem_filter.1 hzb).2
    have hcard_eq :
        (C.filter (fun z => z i ≠ a ∧ z i ≠ a')).card +
          (C.filter (fun z => z i = a)).card + (C.filter (fun z => z i = a')).card =
            C.card := by
      have hunion :
          (C.filter (fun z => z i ≠ a ∧ z i ≠ a')) ∪
            ((C.filter (fun z => z i = a)) ∪ (C.filter (fun z => z i = a'))) = C := by
        ext z; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hz
          by_cases h1 : z i = a
          · right; left; exact ⟨hz, h1⟩
          · by_cases h2 : z i = a'
            · right; right; exact ⟨hz, h2⟩
            · left; exact ⟨hz, h1, h2⟩
      have hdisj2 : Disjoint (C.filter (fun z => z i ≠ a ∧ z i ≠ a'))
          ((C.filter (fun z => z i = a)) ∪ (C.filter (fun z => z i = a'))) := by
        refine Finset.disjoint_left.2 fun z h1 h2 => ?_
        simp only [Finset.mem_filter, Finset.mem_union] at h1 h2
        rcases h2 with ⟨_, hza⟩ | ⟨_, hzb⟩
        · exact h1.2.1 hza
        · exact h1.2.2 hzb
      have := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj] at this
      omega
    have hR : ((C.filter (fun z => z i ≠ a ∧ z i ≠ a')).card : ℝ) +
        ((C.filter (fun z => z i = a)).card : ℝ) +
        ((C.filter (fun z => z i = a')).card : ℝ) = (C.card : ℝ) := by exact_mod_cast hcard_eq
    unfold colFreq
    field_simp
    linarith
  have hgroup_ab : hanselTerm hmn C i =
      ∑ a : Fin b, ∑ a' : Fin b,
        if a ≠ a' then coordJoint hmn C i a a' * (1 - colFreq C i a - colFreq C i a') else 0 := by
    unfold hanselTerm
    rw [← Finset.sum_fiberwise_of_maps_to (s := C) (t := (Finset.univ : Finset (Fin b)))
      (g := fun x => x i) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hy_fib : ∀ x ∈ C.filter (fun x => x i = a),
        (∑ y ∈ C, pXY hmn C x y *
            (if x i ≠ y i then
              ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card
             else 0)) =
          ∑ a' : Fin b, ∑ y ∈ C.filter (fun y => y i = a'),
            pXY hmn C x y *
              (if a ≠ a' then (1 - colFreq C i a - colFreq C i a') else 0) := by
      intro x hx
      have hxi : x i = a := (Finset.mem_filter.1 hx).2
      rw [← Finset.sum_fiberwise_of_maps_to (s := C) (t := (Finset.univ : Finset (Fin b)))
        (g := fun y => y i) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun y hy => ?_
      have hyi : y i = a' := (Finset.mem_filter.1 hy).2
      rw [hxi, hyi]
      by_cases hab : a ≠ a'
      · rw [if_pos hab, if_pos hab, hfreq_comp a a' hab]
      · rw [if_neg hab, if_neg hab]
    rw [Finset.sum_congr rfl hy_fib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    by_cases hab : a ≠ a'
    · rw [if_pos hab, if_pos hab]
      simp only [← Finset.sum_mul, coordJoint]
    · simp [hab]
  rw [hgroup_ab]
  exact coord_identity (colFreq C i) (coordJoint hmn C i) (coordJoint_symm hmn C i)
    (coordJoint_marg hb hmn hne i)

lemma coordJoint_diag_eq {b n m : ℕ} (hmn : m ≤ n) (C : Finset (Fin n → Fin b))
    (i : Fin n) (a : Fin b) :
    coordJoint hmn C i a a =
      ∑ u : Fin m → Fin b,
        pU hmn C u * (∑ x ∈ C.filter (fun x => x i = a), post hmn C x u) ^ 2 := by
  unfold coordJoint pXY
  rw [Finset.sum_comm]
  have h1 : ∀ x ∈ C.filter (fun x => x i = a),
      ∑ y ∈ C.filter (fun y => y i = a), ∑ u : Fin m → Fin b,
        pU hmn C u * post hmn C x u * post hmn C y u =
      ∑ u : Fin m → Fin b,
        pU hmn C u * post hmn C x u * (∑ y ∈ C.filter (fun y => y i = a), post hmn C y u) := by
    intro x _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sq, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

lemma pU_mul_sum_post {b n m : ℕ} (hb : 2 ≤ b) (hmn : m ≤ n) {C : Finset (Fin n → Fin b)}
    (hne : C.Nonempty) (s : Finset (Fin n → Fin b)) (u : Fin m → Fin b) :
    pU hmn C u * (∑ x ∈ s, post hmn C x u) =
      (∑ x ∈ s, Wm b m (pref hmn x) u) / (C.card : ℝ) := by
  have hCne : (C.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold post
  have hpU : pU hmn C u ≠ 0 := (pU_pos hb hmn hne u).ne'
  field_simp

lemma sum_pU {b n m : ℕ} (hb : 2 ≤ b) (hmn : m ≤ n) {C : Finset (Fin n → Fin b)}
    (hne : C.Nonempty) : ∑ u : Fin m → Fin b, pU hmn C u = 1 := by
  unfold pU
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [sum_Wm hb, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hCne : (C.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  exact div_self hCne

/-- `P_i(a, a) ≥ p_{i,a}²` on every coordinate. -/
lemma coordJoint_diag_ge_sq {b n m : ℕ} (hb : 2 ≤ b) (hmn : m ≤ n)
    {C : Finset (Fin n → Fin b)} (hne : C.Nonempty) (i : Fin n) (a : Fin b) :
    (colFreq C i a) ^ 2 ≤ coordJoint hmn C i a a := by
  rw [coordJoint_diag_eq]
  have hmean :
      ∑ u : Fin m → Fin b, pU hmn C u * (∑ x ∈ C.filter (fun x => x i = a), post hmn C x u) =
        colFreq C i a := by
    simp only [pU_mul_sum_post hb hmn hne]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [sum_Wm hb, Finset.sum_const, nsmul_eq_mul, mul_one, colFreq]
  have hcs := weighted_sq_sum_le Finset.univ (pU hmn C)
    (fun u => ∑ x ∈ C.filter (fun x => x i = a), post hmn C x u)
    (fun u _ => (pU_pos hb hmn hne u).le)
  rw [hmean, sum_pU hb hmn hne, one_mul] at hcs
  exact hcs

/-- `Q_{sep,b}(x) = x²/(b(b-1)) ((b-1)⁴/(1+b(b-2)x) + (b-1)²/((b²-b-1) - b(b-2)x))`. -/
noncomputable def QsepB (B x : ℝ) : ℝ :=
  x ^ 2 / (B * (B - 1)) *
    ((B - 1) ^ 4 / (1 + B * (B - 2) * x) + (B - 1) ^ 2 / ((B ^ 2 - B - 1) - B * (B - 2) * x))

/-- Prefix coordinates: `P_i(a, a) ≥ Q_{sep,b}(p_{i,a})`. -/
lemma coordJoint_diag_ge_QsepB {b n m : ℕ} (hb : 4 ≤ b) (hmn : m ≤ n)
    {C : Finset (Fin n → Fin b)} (hne : C.Nonempty) (i : Fin n) (him : i.1 < m) (a : Fin b) :
    QsepB b (colFreq C i a) ≤ coordJoint hmn C i a a := by
  classical
  have hb2 : 2 ≤ b := by omega
  have hB : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hB0 : (b : ℝ) ≠ 0 := by linarith
  have hB1 : (b : ℝ) - 1 ≠ 0 := by linarith
  let j : Fin m := ⟨i.1, him⟩
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  rw [coordJoint_diag_eq]
  have hgroup :
      (∑ u : Fin m → Fin b,
          pU hmn C u * (∑ x ∈ C.filter (fun x => x i = a), post hmn C x u) ^ 2) =
        ∑ v : Fin b, ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin b => u j = v),
          pU hmn C u * (∑ x ∈ C.filter (fun x => x i = a), post hmn C x u) ^ 2 :=
    (Finset.sum_fiberwise_of_maps_to (fun u _ => Finset.mem_univ (u j)) _).symm
  rw [hgroup]
  -- marginal of `U_j` given `X`
  have hWm_fiber : ∀ (x : Fin n → Fin b) (v : Fin b),
      (∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin b => u j = v), Wm b m (pref hmn x) u) =
        wSym b (x i) v := by
    intro x v
    rw [Finset.sum_filter]
    have h := sum_prod_kernel_mul (wSym b) (sum_wSym hb2) (pref hmn x) j
      (fun s => if s = v then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    unfold Wm
    rw [h]
    rfl
  have hqv : ∀ v : Fin b,
      (∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin b => u j = v), pU hmn C u) =
        (1 + (b : ℝ) * ((b : ℝ) - 2) * colFreq C i v) / ((b : ℝ) * ((b : ℝ) - 1)) := by
    intro v
    unfold pU
    rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_congr rfl fun x _ => hWm_fiber x v]
    have hsplit : ∀ x ∈ C, wSym b (x i) v = 1 / ((b : ℝ) * ((b : ℝ) - 1)) +
        (b : ℝ) * ((b : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1)) * (if x i = v then 1 else 0) := by
      intro x _; unfold wSym; split_ifs
      · field_simp; ring
      · ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_boole]
    unfold colFreq
    field_simp
  have hnum : ∀ v : Fin b,
      (∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin b => u j = v),
        pU hmn C u * (∑ x ∈ C.filter (fun x => x i = a), post hmn C x u)) =
      colFreq C i a * wSym b a v := by
    intro v
    simp only [pU_mul_sum_post hb2 hmn hne]
    rw [← Finset.sum_div, Finset.sum_comm]
    have hfilt : ∀ x ∈ C.filter (fun x => x i = a),
        (∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin b => u j = v), Wm b m (pref hmn x) u) =
          wSym b a v := by
      intro x hx
      rw [hWm_fiber x v, (Finset.mem_filter.1 hx).2]
    rw [Finset.sum_congr rfl hfilt, Finset.sum_const, nsmul_eq_mul, colFreq]
    ring
  set p := colFreq C i with hp
  have hp0 : ∀ v, 0 ≤ p v := colFreq_nonneg C i
  have hden_pos : ∀ v, 0 < 1 + (b : ℝ) * ((b : ℝ) - 2) * p v := by
    intro v; have := hp0 v; have : 0 ≤ (b : ℝ) * ((b : ℝ) - 2) * p v := by
      apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (hp0 v)
    linarith
  have hfiber_lb : ∀ v : Fin b,
      (p a * wSym b a v) ^ 2 /
          ((1 + (b : ℝ) * ((b : ℝ) - 2) * p v) / ((b : ℝ) * ((b : ℝ) - 1))) ≤
        ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin b => u j = v),
          pU hmn C u * (∑ x ∈ C.filter (fun x => x i = a), post hmn C x u) ^ 2 := by
    intro v
    have hqpos : 0 < (1 + (b : ℝ) * ((b : ℝ) - 2) * p v) / ((b : ℝ) * ((b : ℝ) - 1)) :=
      div_pos (hden_pos v) (mul_pos (by linarith) (by linarith))
    have hcs := weighted_sq_sum_le
      (Finset.univ.filter (fun u : Fin m → Fin b => u j = v))
      (pU hmn C)
      (fun u => ∑ x ∈ C.filter (fun x => x i = a), post hmn C x u)
      (fun u _ => (pU_pos hb2 hmn hne u).le)
    rw [hqv v, hnum v] at hcs
    exact (div_le_iff₀ hqpos).2 (hcs.trans_eq (mul_comm _ _))
  refine le_trans ?_ (Finset.sum_le_sum fun v _ => hfiber_lb v)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hdiag_term :
      (p a * wSym b a a) ^ 2 /
          ((1 + (b : ℝ) * ((b : ℝ) - 2) * p a) / ((b : ℝ) * ((b : ℝ) - 1))) =
        (p a ^ 2 / ((b : ℝ) * ((b : ℝ) - 1))) *
          (((b : ℝ) - 1) ^ 4 / (1 + (b : ℝ) * ((b : ℝ) - 2) * p a)) := by
    have hd := (hden_pos a).ne'
    unfold wSym
    simp only [if_true]
    field_simp
  have hoff_term : ∀ v ∈ Finset.univ.erase a,
      (p a * wSym b a v) ^ 2 /
          ((1 + (b : ℝ) * ((b : ℝ) - 2) * p v) / ((b : ℝ) * ((b : ℝ) - 1))) =
        (p a ^ 2 / ((b : ℝ) * ((b : ℝ) - 1))) *
          (1 ^ 2 / (1 + (b : ℝ) * ((b : ℝ) - 2) * p v)) := by
    intro v hv
    have hva : a ≠ v := Ne.symm (Finset.mem_erase.1 hv).1
    have hd := (hden_pos v).ne'
    unfold wSym
    rw [if_neg hva]
    field_simp
  rw [hdiag_term, Finset.sum_congr rfl hoff_term, ← Finset.mul_sum, ← mul_add]
  unfold QsepB
  refine mul_le_mul_of_nonneg_left (add_le_add (le_refl _) ?_) (by
    apply div_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith)))
  have hcard_erase : ((Finset.univ.erase a).card : ℝ) = (b : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega)]
    simp
  have hsum_b : ∑ v ∈ Finset.univ.erase a, (1 + (b : ℝ) * ((b : ℝ) - 2) * p v) =
      ((b : ℝ) ^ 2 - b - 1) - (b : ℝ) * ((b : ℝ) - 2) * p a := by
    have h1 := sum_colFreq hne i
    rw [← hp, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h1
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_erase, ← Finset.mul_sum]
    have : ∑ v ∈ Finset.univ.erase a, p v = 1 - p a := by linarith
    rw [this]; ring
  have hBpos : 0 < ∑ v ∈ Finset.univ.erase a, (1 + (b : ℝ) * ((b : ℝ) - 2) * p v) :=
    Finset.sum_pos (fun v _ => hden_pos v)
      (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem (Finset.mem_univ a)]; simp; omega))
  have heng := engel_sum_div_le (Finset.univ.erase a) (fun _ => (1 : ℝ))
    (fun v => 1 + (b : ℝ) * ((b : ℝ) - 2) * p v) (fun v _ => hden_pos v) hBpos
  have hnum3 : (∑ _v ∈ Finset.univ.erase a, (1 : ℝ)) ^ 2 = ((b : ℝ) - 1) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard_erase, mul_one]
  rw [hnum3, hsum_b] at heng
  exact heng

/-- `φ_ind(x) = x(1-x)(1-2x)`. -/
noncomputable def phiIndB (x : ℝ) : ℝ := x * (1 - x) * (1 - 2 * x)

/-- eq. (phi_sep_def): `φ_{sep,b}`. -/
noncomputable def phiSepB (B x : ℝ) : ℝ :=
  x * (1 - x) * ((B ^ 2 - B - 1) + B * (B - 2) ^ 2 * x) * (1 - 2 * x) /
    ((1 + B * (B - 2) * x) * ((B ^ 2 - B - 1) - B * (B - 2) * x))

/-- `Ψ_ind(p) = ∑_{a : p_a ≤ 1/2} φ_ind(p_a)` on `Δ_b`. -/
noncomputable def PsiIndB {b : ℕ} (p : Fin b → ℝ) : ℝ :=
  ∑ a : Fin b, if p a ≤ 1 / 2 then phiIndB (p a) else 0

/-- `Ψ_{sep,b}(p) = ∑_{a : p_a ≤ 1/2} φ_{sep,b}(p_a)` on `Δ_b`. -/
noncomputable def PsiSepB {b : ℕ} (p : Fin b → ℝ) : ℝ :=
  ∑ a : Fin b, if p a ≤ 1 / 2 then phiSepB b (p a) else 0

/-- The exact identity `b(b-1)(x - Q_{sep,b}(x)) D_b(x) = b(b-1) x(1-x)((b²-b-1) + b(b-2)² x)`,
in the form `(x - Q_{sep,b}(x))(1 - 2x) = φ_{sep,b}(x)`. -/
lemma QsepB_sub_identity {B x : ℝ} (hB : 4 ≤ B) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (x - QsepB B x) * (1 - 2 * x) = phiSepB B x := by
  have hd1 : (1 + B * (B - 2) * x : ℝ) ≠ 0 := by
    have : 0 ≤ B * (B - 2) * x := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hx0
    linarith
  have hd2 : ((B ^ 2 - B - 1) - B * (B - 2) * x : ℝ) ≠ 0 := by
    have : B * (B - 2) * x ≤ B * (B - 2) * 1 :=
      mul_le_mul_of_nonneg_left hx1 (mul_nonneg (by linarith) (by linarith))
    nlinarith
  have hB0 : B ≠ 0 := by linarith
  have hB1 : B - 1 ≠ 0 := by linarith
  unfold QsepB phiSepB
  set d1 := 1 + B * (B - 2) * x with hd1def
  set d2 := (B ^ 2 - B - 1) - B * (B - 2) * x with hd2def
  rw [eq_div_iff (mul_ne_zero hd1 hd2)]
  have h1 : ((B - 1) ^ 4 / d1 + (B - 1) ^ 2 / d2) * (d1 * d2) =
      (B - 1) ^ 4 * d2 + (B - 1) ^ 2 * d1 := by
    field_simp
  calc (x - x ^ 2 / (B * (B - 1)) * ((B - 1) ^ 4 / d1 + (B - 1) ^ 2 / d2)) * (1 - 2 * x) *
        (d1 * d2)
      = (x * (d1 * d2) - x ^ 2 / (B * (B - 1)) *
          (((B - 1) ^ 4 / d1 + (B - 1) ^ 2 / d2) * (d1 * d2))) * (1 - 2 * x) := by ring
    _ = (x * (d1 * d2) - x ^ 2 / (B * (B - 1)) * ((B - 1) ^ 4 * d2 + (B - 1) ^ 2 * d1)) *
          (1 - 2 * x) := by rw [h1]
    _ = _ := by rw [hd1def, hd2def]; field_simp; ring

/-- **Lemma 3 (1) for every `b ≥ 2`** (every coordinate). -/
theorem lemma3B_ind {b n m : ℕ} (hb : 2 ≤ b) (hmn : m ≤ n) {C : Finset (Fin n → Fin b)}
    (hne : C.Nonempty) (i : Fin n) : hanselTerm hmn C i ≤ PsiIndB (colFreq C i) := by
  rw [lemma3B_identity hb hmn hne i]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : colFreq C i a ≤ 1 / 2
  · rw [if_pos ha]
    have hq := coordJoint_diag_ge_sq hb hmn hne i a
    have : phiIndB (colFreq C i a) =
        (colFreq C i a - (colFreq C i a) ^ 2) * (1 - 2 * colFreq C i a) := by
      unfold phiIndB; ring
    rw [this]
    nlinarith
  · rw [if_neg ha]
    have hle := coordJoint_diag_le hb hmn hne i a
    nlinarith

/-- **Lemma 3 (2) for every `b ≥ 4`** (prefix coordinates `i ∈ S`). -/
theorem lemma3B_sep {b n m : ℕ} (hb : 4 ≤ b) (hmn : m ≤ n) {C : Finset (Fin n → Fin b)}
    (hne : C.Nonempty) (i : Fin n) (him : i.1 < m) :
    hanselTerm hmn C i ≤ PsiSepB (colFreq C i) := by
  have hb2 : 2 ≤ b := by omega
  have hB : (4 : ℝ) ≤ b := by exact_mod_cast hb
  rw [lemma3B_identity hb2 hmn hne i]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : colFreq C i a ≤ 1 / 2
  · rw [if_pos ha]
    have hq := coordJoint_diag_ge_QsepB hb hmn hne i him a
    have h0 := colFreq_nonneg C i a
    rw [← QsepB_sub_identity hB h0 (by linarith)]
    nlinarith
  · rw [if_neg ha]
    have hle := coordJoint_diag_le hb2 hmn hne i a
    nlinarith

end GenB

end InfoTheory.PaperProofs.PerfectHashingFourCapacity
