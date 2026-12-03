import InfoTheory.Solutions.PerfectHashingFourCapacity

/-!
# Perfect 4-hashing: Lemmas 1–4 at `b = 4` and the exact Theorem 1 bound

This file builds on the (public) machinery of `InfoTheory.Solutions.PerfectHashingFourCapacity`
(the posterior-resampling coupling through `W_{1/4}^{⊗ m}` on the prefix `{0, …, m-1}`):

* `lemma1_b4` — Lemma 1 (multipartite Hansel) at `b = 4`.
* `lemma2_symm`, `lemma2_marginal`, `lemma2_collision` — Lemma 2 at `b = 4`, for the prefix
  `S = {0, …, m-1}` and every `η ∈ (0, 1/4)`:
  `Pr[X = Y] ≤ 3/(16 η² m) + 3^{(1/2 + 2η) m}/M`.
* `lemma3_identity`, `lemma3_ind`, `lemma3_sep` — Lemma 3 at `b = 4`.
* `lemma4_ind`, `lemma4_sep` (+ equality at the uniform distribution) — Lemma 4 at `b = 4`.
* `hansel_coupling_psi` — the combination used in Theorems 1 and 3:
  `(1 - Pr[X = Y]) ((M-2)/M) log₂(M-2) ≤ ∑_{i<m} Ψ_sep(p_i) + ∑_{i≥m} Ψ_ind(p_i)`.
* `theorem1_b4` — `R₄ ≤ 9 log₂ 3 / (8 (3 log₂ 3 + 1))`, and `rcc4_lt` — this is `< 0.309838 < 6/19`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.PerfectHashingFourCapacity
open InfoTheory.Solutions.PerfectHashingFourCapacity

namespace InfoTheory.PaperProofs.PerfectHashingFourCapacity

/-! ### Lemma 1 at `b = 4` -/

/-- **Lemma 1 (`b = 4`).** For distinct codewords `x, y` of a 4-hash code with `M = |C| ≥ 3`,
`((M-2)/M) log₂(M-2) ≤ log₂(4-2) ∑_i Pr_Z[x_i ≠ y_i ∧ Z_i ∉ {x_i, y_i}]` (here `log₂ 2 = 1`). -/
theorem lemma1_b4 {n : ℕ} {C : Finset (Fin n → Fin 4)} (hC : IsFourHashCode n C)
    (hcard : 3 ≤ C.card) {x y : Fin n → Fin 4} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    ((C.card - 2 : ℝ) / C.card) * log2 (C.card - 2 : ℝ) ≤
      log2 (4 - 2 : ℝ) * ∑ i : Fin n,
        if x i ≠ y i then
          ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card
        else 0 := by
  have h2 : log2 (4 - 2 : ℝ) = 1 := by
    norm_num [log2, div_self (Real.log_pos one_lt_two).ne']
  rw [h2, one_mul]
  exact hansel_fourHash hC hcard hx hy hxy

/-! ### Lemma 2 at `b = 4` -/

/-- **Lemma 2 (1), symmetry.** -/
theorem lemma2_symm {n m : ℕ} (hmn : m ≤ n) (C : Finset (Fin n → Fin 4))
    (x y : Fin n → Fin 4) : pXY hmn C x y = pXY hmn C y x := pXY_symm hmn C x y

/-- **Lemma 2 (1), uniform marginals** (`∑_y P(x, y) = 1/M`; by symmetry also for `Y`). -/
theorem lemma2_marginal {n m : ℕ} (hmn : m ≤ n) {C : Finset (Fin n → Fin 4)}
    (hne : C.Nonempty) (x : Fin n → Fin 4) : ∑ y ∈ C, pXY hmn C x y = 1 / (C.card : ℝ) :=
  pXY_marginal hmn hne x

/-- Chebyshev: `Pr[d(x, U) < (1/4 - η) m] ≤ 3/(16 η² m)` under `U ~ W_{1/4}^{⊗ m}(· | x)`. -/
lemma chebyshev_eta {m : ℕ} (hm : 0 < m) (x : Fin m → Fin 4) {η : ℝ} (hη : 0 < η) :
    (∑ u : Fin m → Fin 4,
        if (hdist m x u : ℝ) < (1 / 4 - η) * m then Wm m x u else 0) ≤
      3 / (16 * η ^ 2 * m) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hvar := (mean_var_hdist m x).2
  have hpt : ∀ u : Fin m → Fin 4,
      (if (hdist m x u : ℝ) < (1 / 4 - η) * m then Wm m x u else 0) * (η * m) ^ 2 ≤
      Wm m x u * ((hdist m x u : ℝ) - (m : ℝ) / 4) ^ 2 := by
    intro u
    have hW := (Wm_pos m x u).le
    split_ifs with h
    · refine mul_le_mul_of_nonneg_left ?_ hW
      have hdiff : η * m ≤ (m : ℝ) / 4 - (hdist m x u : ℝ) := by linarith
      have hηm : 0 ≤ η * m := by positivity
      nlinarith
    · rw [zero_mul]
      exact mul_nonneg hW (sq_nonneg _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun u _ => hpt u
  rw [← Finset.sum_mul, hvar] at hsum
  have hsqpos : (0 : ℝ) < (η * m) ^ 2 := by positivity
  calc (∑ u : Fin m → Fin 4, if (hdist m x u : ℝ) < (1 / 4 - η) * m then Wm m x u else 0)
      ≤ (3 * (m : ℝ) / 16) / (η * m) ^ 2 := (le_div_iff₀ hsqpos).2 hsum
    _ = 3 / (16 * η ^ 2 * m) := by field_simp

/-- Typical outputs: if `d(x, u) ≥ (1/4 - η) m` then `W(u | x) ≤ 4^{-m} 3^{(1/2 + 2η) m}`. -/
lemma Wm_le_of_hdist {m : ℕ} (x u : Fin m → Fin 4) {η : ℝ}
    (hd : (1 / 4 - η) * m ≤ (hdist m x u : ℝ)) :
    Wm m x u ≤ ((4 : ℝ) ^ m)⁻¹ * (3 : ℝ) ^ ((1 / 2 + 2 * η) * m) := by
  rw [Wm_eq_pow_hdist]
  have h1 : ((3 : ℝ) / 4) ^ m * ((9 : ℝ) ^ (hdist m x u))⁻¹ =
      ((4 : ℝ) ^ m)⁻¹ * (3 : ℝ) ^ ((m : ℝ) - 2 * (hdist m x u : ℝ)) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3)]
    have h9 : (9 : ℝ) ^ (hdist m x u) = (3 : ℝ) ^ (2 * (hdist m x u : ℝ)) := by
      rw [show (2 * (hdist m x u : ℝ)) = ((2 * hdist m x u : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_mul]
      norm_num
    rw [h9, Real.rpow_natCast, div_pow]
    field_simp
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)

/-- **Lemma 2 (2) at `b = 4`.** For the coupling on the prefix `S = {0, …, m-1}` (`m ≥ 1`) and
every `η ∈ (0, 1/4)`, `Pr[X = Y] ≤ 3/(16 η² m) + 3^{(1/2 + 2η) m} / M`. -/
theorem lemma2_collision {n m : ℕ} (hmn : m ≤ n) (hm : 0 < m) {C : Finset (Fin n → Fin 4)}
    (hne : C.Nonempty) {η : ℝ} (hη0 : 0 < η) (_hη1 : η < 1 / 4) :
    ∑ x ∈ C, pXY hmn C x x ≤
      3 / (16 * η ^ 2 * m) + (3 : ℝ) ^ ((1 / 2 + 2 * η) * m) / C.card := by
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  set E := (3 : ℝ) ^ ((1 / 2 + 2 * η) * m) with hE
  have hdiag : ∀ x ∈ C, pXY hmn C x x =
      (∑ u : Fin m → Fin 4, Wm m (pref hmn x) u * post hmn C x u) / (C.card : ℝ) := by
    intro x _
    dsimp only [pXY]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [post]
    have hpU : pU hmn C u ≠ 0 := (pU_pos hmn hne u).ne'
    field_simp [hpU, hCpos.ne']
  rw [Finset.sum_congr rfl hdiag, ← Finset.sum_div, div_le_iff₀ hCpos]
  have hterm : ∀ x ∈ C, ∀ u : Fin m → Fin 4,
      Wm m (pref hmn x) u * post hmn C x u ≤
        (if (hdist m (pref hmn x) u : ℝ) < (1 / 4 - η) * m then Wm m (pref hmn x) u else 0) +
        ((4 : ℝ) ^ m)⁻¹ * E * post hmn C x u := by
    intro x hx u
    have hW := (Wm_pos m (pref hmn x) u).le
    have hP0 := (post_pos hmn hne x u).le
    have hP1 := post_le_one hmn hne hx u
    split_ifs with hd
    · have h1 : Wm m (pref hmn x) u * post hmn C x u ≤ Wm m (pref hmn x) u :=
        mul_le_of_le_one_right hW hP1
      have h2 : 0 ≤ ((4 : ℝ) ^ m)⁻¹ * E * post hmn C x u := by positivity
      linarith
    · push Not at hd
      have := Wm_le_of_hdist (pref hmn x) u hd
      rw [zero_add]
      exact mul_le_mul_of_nonneg_right this hP0
  have hsum := Finset.sum_le_sum fun x hx =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m → Fin 4))) fun u _ => hterm x hx u
  simp only [Finset.sum_add_distrib] at hsum
  have hS1 : (∑ x ∈ C, ∑ u : Fin m → Fin 4,
      if (hdist m (pref hmn x) u : ℝ) < (1 / 4 - η) * m then Wm m (pref hmn x) u else 0) ≤
      (C.card : ℝ) * (3 / (16 * η ^ 2 * m)) := by
    calc _ ≤ ∑ _x ∈ C, (3 / (16 * η ^ 2 * m)) :=
          Finset.sum_le_sum fun x _ => chebyshev_eta hm (pref hmn x) hη0
      _ = (C.card : ℝ) * (3 / (16 * η ^ 2 * m)) := by simp [Finset.sum_const]
  have hS2 : (∑ x ∈ C, ∑ u : Fin m → Fin 4, ((4 : ℝ) ^ m)⁻¹ * E * post hmn C x u) = E := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_post hmn hne, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Fintype.card_fin, Finset.prod_const, nsmul_eq_mul]
    have h4ne : ((4 : ℝ) ^ m) ≠ 0 := by positivity
    push_cast
    field_simp
  have hEC : E = (C.card : ℝ) * (E / C.card) := by field_simp
  nlinarith

/-! ### Lemma 3 at `b = 4` -/

/-- `φ_ind(x) = x(1-x)(1-2x)`. -/
noncomputable def phiInd (x : ℝ) : ℝ := x * (1 - x) * (1 - 2 * x)

/-- `φ_{sep,4}(x) = x(1-x)(11 + 16x)(1-2x) / ((1+8x)(11-8x))`: eq. (phi_sep_def) at `b = 4`
(`b² - b - 1 = 11`, `b(b-2)² = 16`, `b(b-2) = 8`). -/
noncomputable def phiSep4 (x : ℝ) : ℝ :=
  x * (1 - x) * (11 + 16 * x) * (1 - 2 * x) / ((1 + 8 * x) * (11 - 8 * x))

/-- `Ψ_ind(p) = ∑_{a : p_a ≤ 1/2} φ_ind(p_a)`. -/
noncomputable def PsiInd (p : Fin 4 → ℝ) : ℝ := ∑ a : Fin 4, if p a ≤ 1 / 2 then phiInd (p a) else 0

/-- `Ψ_{sep,4}(p) = ∑_{a : p_a ≤ 1/2} φ_{sep,4}(p_a)`. -/
noncomputable def PsiSep4 (p : Fin 4 → ℝ) : ℝ :=
  ∑ a : Fin 4, if p a ≤ 1 / 2 then phiSep4 (p a) else 0

/-- The coordinate-`i` Hansel probability
`Pr[X_i ≠ Y_i ∧ Z_i ∉ {X_i, Y_i}]` with `(X, Y) ~ pXY` and `Z ~ Unif(C)` independent. -/
noncomputable def hanselTerm {n m : ℕ} (hmn : m ≤ n) (C : Finset (Fin n → Fin 4)) (i : Fin n) : ℝ :=
  ∑ x ∈ C, ∑ y ∈ C, pXY hmn C x y *
    (if x i ≠ y i then ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card else 0)

lemma coordJoint_symm {n m : ℕ} (hmn : m ≤ n) (C : Finset (Fin n → Fin 4)) (i : Fin n)
    (a b : Fin 4) : coordJoint hmn C i a b = coordJoint hmn C i b a := by
  dsimp only [coordJoint]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => pXY_symm hmn C x y

lemma coordJoint_marg {n m : ℕ} (hmn : m ≤ n) {C : Finset (Fin n → Fin 4)} (hne : C.Nonempty)
    (i : Fin n) (a : Fin 4) : ∑ b : Fin 4, coordJoint hmn C i a b = colFreq C i a := by
  dsimp only [coordJoint]
  rw [Finset.sum_comm]
  have hinner : ∀ x ∈ C.filter (fun x => x i = a),
      (∑ b : Fin 4, ∑ y ∈ C.filter (fun y => y i = b), pXY hmn C x y) = 1 / (C.card : ℝ) := by
    intro x _
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    exact pXY_marginal hmn hne x
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, colFreq]
  ring

lemma coordJoint_diag_le {n m : ℕ} (hmn : m ≤ n) {C : Finset (Fin n → Fin 4)}
    (hne : C.Nonempty) (i : Fin n) (a : Fin 4) : coordJoint hmn C i a a ≤ colFreq C i a := by
  rw [← coordJoint_marg hmn hne i a]
  exact Finset.single_le_sum (fun b _ =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => pXY_nonneg hmn hne x y)
    (Finset.mem_univ a)

/-- **Lemma 3, identity (diag_identity) at `b = 4`.**
`Pr[X_i ≠ Y_i ∧ Z_i ∉ {X_i, Y_i}] = ∑_a (p_{i,a} - P_i(a, a)) (1 - 2 p_{i,a})`. -/
theorem lemma3_identity {n m : ℕ} (hmn : m ≤ n) {C : Finset (Fin n → Fin 4)}
    (hne : C.Nonempty) (i : Fin n) :
    hanselTerm hmn C i =
      ∑ a : Fin 4, (colFreq C i a - coordJoint hmn C i a a) * (1 - 2 * colFreq C i a) := by
  classical
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  have hfreq_comp : ∀ a b : Fin 4, a ≠ b →
      ((C.filter (fun z => z i ≠ a ∧ z i ≠ b)).card : ℝ) / C.card =
        1 - colFreq C i a - colFreq C i b := by
    intro a b hab
    have hdisj : Disjoint (C.filter (fun z => z i = a)) (C.filter (fun z => z i = b)) := by
      refine Finset.disjoint_left.2 fun z hza hzb => hab ?_
      exact (Finset.mem_filter.1 hza).2.symm.trans (Finset.mem_filter.1 hzb).2
    have hcard_eq :
        (C.filter (fun z => z i ≠ a ∧ z i ≠ b)).card +
          (C.filter (fun z => z i = a)).card + (C.filter (fun z => z i = b)).card = C.card := by
      have hunion :
          (C.filter (fun z => z i ≠ a ∧ z i ≠ b)) ∪
            ((C.filter (fun z => z i = a)) ∪ (C.filter (fun z => z i = b))) = C := by
        ext z; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hz
          by_cases h1 : z i = a
          · right; left; exact ⟨hz, h1⟩
          · by_cases h2 : z i = b
            · right; right; exact ⟨hz, h2⟩
            · left; exact ⟨hz, h1, h2⟩
      have hdisj2 : Disjoint (C.filter (fun z => z i ≠ a ∧ z i ≠ b))
          ((C.filter (fun z => z i = a)) ∪ (C.filter (fun z => z i = b))) := by
        refine Finset.disjoint_left.2 fun z h1 h2 => ?_
        simp only [Finset.mem_filter, Finset.mem_union] at h1 h2
        rcases h2 with ⟨_, hza⟩ | ⟨_, hzb⟩
        · exact h1.2.1 hza
        · exact h1.2.2 hzb
      have := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj] at this
      omega
    have hR : ((C.filter (fun z => z i ≠ a ∧ z i ≠ b)).card : ℝ) +
        ((C.filter (fun z => z i = a)).card : ℝ) +
        ((C.filter (fun z => z i = b)).card : ℝ) = (C.card : ℝ) := by exact_mod_cast hcard_eq
    dsimp only [colFreq]
    field_simp [hCpos.ne']
    linarith
  have hgroup_ab : hanselTerm hmn C i =
      ∑ a : Fin 4, ∑ b : Fin 4,
        if a ≠ b then coordJoint hmn C i a b * (1 - colFreq C i a - colFreq C i b) else 0 := by
    dsimp only [hanselTerm]
    rw [← Finset.sum_fiberwise_of_maps_to (s := C) (t := (Finset.univ : Finset (Fin 4)))
      (g := fun x => x i) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hy_fib : ∀ x ∈ C.filter (fun x => x i = a),
        (∑ y ∈ C, pXY hmn C x y *
            (if x i ≠ y i then
              ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card
             else 0)) =
          ∑ b : Fin 4, ∑ y ∈ C.filter (fun y => y i = b),
            pXY hmn C x y *
              (if a ≠ b then (1 - colFreq C i a - colFreq C i b) else 0) := by
      intro x hx
      have hxi : x i = a := (Finset.mem_filter.1 hx).2
      rw [← Finset.sum_fiberwise_of_maps_to (s := C) (t := (Finset.univ : Finset (Fin 4)))
        (g := fun y => y i) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y hy => ?_
      have hyi : y i = b := (Finset.mem_filter.1 hy).2
      rw [hxi, hyi]
      by_cases hab : a ≠ b
      · rw [if_pos hab, if_pos hab, hfreq_comp a b hab]
      · rw [if_neg hab, if_neg hab]
    rw [Finset.sum_congr rfl hy_fib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a ≠ b
    · rw [if_pos hab, if_pos hab]
      simp only [← Finset.sum_mul, coordJoint]
    · simp [hab]
  rw [hgroup_ab]
  exact coord_identity (colFreq C i) (coordJoint hmn C i) (coordJoint_symm hmn C i)
    (coordJoint_marg hmn hne i)

/-- **Lemma 3 (1) at `b = 4`** (valid on every coordinate, in particular `i ∉ S`). -/
theorem lemma3_ind {n m : ℕ} (hmn : m ≤ n) {C : Finset (Fin n → Fin 4)}
    (hne : C.Nonempty) (i : Fin n) : hanselTerm hmn C i ≤ PsiInd (colFreq C i) := by
  rw [lemma3_identity hmn hne i]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : colFreq C i a ≤ 1 / 2
  · rw [if_pos ha]
    have hq := coordJoint_diag_ge_sq hmn hne i a
    have : phiInd (colFreq C i a) =
        (colFreq C i a - (colFreq C i a) ^ 2) * (1 - 2 * colFreq C i a) := by
      dsimp only [phiInd]; ring
    rw [this]
    nlinarith
  · rw [if_neg ha]
    have hle := coordJoint_diag_le hmn hne i a
    nlinarith

/-- **Lemma 3 (2) at `b = 4`** (prefix coordinates `i ∈ S = {0, …, m-1}`). -/
theorem lemma3_sep {n m : ℕ} (hmn : m ≤ n) {C : Finset (Fin n → Fin 4)}
    (hne : C.Nonempty) (i : Fin n) (him : i.1 < m) :
    hanselTerm hmn C i ≤ PsiSep4 (colFreq C i) := by
  rw [lemma3_identity hmn hne i]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : colFreq C i a ≤ 1 / 2
  · rw [if_pos ha]
    have hq := coordJoint_diag_ge_Qsep hmn hne i him a
    have h0 := colFreq_nonneg C i a
    have : phiSep4 (colFreq C i a) =
        (colFreq C i a - Qsep (colFreq C i a)) * (1 - 2 * colFreq C i a) := by
      rw [Qsep_sub_identity h0 (by linarith)]; rfl
    rw [this]
    nlinarith
  · rw [if_neg ha]
    have hle := coordJoint_diag_le hmn hne i a
    nlinarith

/-! ### Lemma 4 at `b = 4` -/

/-- **Lemma 4, `Ψ_ind` part, at `b = 4`:** `Ψ_ind(p) ≤ (b-1)(b-2)/b² = 3/8` on `Δ₄`. -/
theorem lemma4_ind (p : Fin 4 → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hsum : ∑ a : Fin 4, p a = 1) :
    PsiInd p ≤ 3 / 8 := psi_three_quarters_le p hp0 hsum

/-- **Lemma 4, `Ψ_sep` part, at `b = 4`:** `Ψ_{sep,4}(p) ≤ (b-2)(2b-3)/(b²(b-1)) = 5/24`. -/
theorem lemma4_sep (p : Fin 4 → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hsum : ∑ a : Fin 4, p a = 1) :
    PsiSep4 p ≤ 5 / 24 := by
  refine le_trans (le_of_eq ?_) (psi_quarter_le p hp0 hsum)
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · rw [Qsep_sub_identity (hp0 a) (by linarith)]; rfl
  · rfl

/-- **Lemma 4, equality at the uniform distribution, `b = 4`.** -/
theorem lemma4_uniform :
    PsiInd (fun _ => 1 / 4) = 3 / 8 ∧ PsiSep4 (fun _ => 1 / 4) = 5 / 24 := by
  constructor
  · simp only [PsiInd, phiInd, Fin.sum_univ_four]; norm_num
  · simp only [PsiSep4, phiSep4, Fin.sum_univ_four]; norm_num

/-! ### The combined Hansel + coupling inequality, coordinatewise -/

/-- **Averaged Hansel bound with per-coordinate functionals.** For a 4-hash code with
`|C| ≥ 3` and the coupling on the prefix `{0, …, m-1}`:
`(1 - Pr[X = Y]) ((M-2)/M) log₂(M-2) ≤ ∑_{i<m} Ψ_sep(p_i) + ∑_{i≥m} Ψ_ind(p_i)`. -/
theorem hansel_coupling_psi {n m : ℕ} (hmn : m ≤ n) {C : Finset (Fin n → Fin 4)}
    (hC : IsFourHashCode n C) (hcard : 3 ≤ C.card) :
    (1 - ∑ x ∈ C, pXY hmn C x x) * ((C.card - 2 : ℝ) / C.card) * log2 (C.card - 2 : ℝ) ≤
      ∑ i : Fin n, (if i.1 < m then PsiSep4 (colFreq C i) else PsiInd (colFreq C i)) := by
  classical
  have hne : C.Nonempty := Finset.card_pos.1 (by omega)
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  have htot : ∑ x ∈ C, ∑ y ∈ C, pXY hmn C x y = 1 := by
    simp only [pXY_marginal hmn hne, Finset.sum_const, nsmul_eq_mul]
    field_simp [hCpos.ne']
  have hneq_sum :
      (∑ x ∈ C, ∑ y ∈ C, if x ≠ y then pXY hmn C x y else 0) = 1 - ∑ x ∈ C, pXY hmn C x x := by
    have hsplit : ∀ x ∈ C,
        (∑ y ∈ C, pXY hmn C x y) = pXY hmn C x x + ∑ y ∈ C, if x ≠ y then pXY hmn C x y else 0 := by
      intro x hx
      rw [← Finset.add_sum_erase _ _ hx]
      congr 1
      rw [← Finset.add_sum_erase _ _ hx, if_neg (not_not.2 rfl), zero_add]
      refine Finset.sum_congr rfl fun y hy => (if_pos (Ne.symm (Finset.mem_erase.1 hy).1)).symm
    have h1 := Finset.sum_congr rfl hsplit
    rw [Finset.sum_add_distrib, htot] at h1
    linarith
  have havg :
      (1 - ∑ x ∈ C, pXY hmn C x x) * ((C.card - 2 : ℝ) / C.card) * log2 (C.card - 2 : ℝ) ≤
        ∑ i : Fin n, hanselTerm hmn C i := by
    have hpair : ∀ x ∈ C, ∀ y ∈ C,
        (if x ≠ y then pXY hmn C x y else 0) * (((C.card - 2 : ℝ) / C.card) * log2 (C.card - 2 : ℝ)) ≤
          pXY hmn C x y * ∑ i : Fin n,
            if x i ≠ y i then
              ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card
            else 0 := by
      intro x hx y hy
      by_cases hxy : x ≠ y
      · rw [if_pos hxy]
        exact mul_le_mul_of_nonneg_left (hansel_fourHash hC hcard hx hy hxy) (pXY_nonneg hmn hne x y)
      · rw [if_neg hxy, zero_mul]
        exact mul_nonneg (pXY_nonneg hmn hne x y) (Finset.sum_nonneg fun i _ => by
          split_ifs <;> positivity)
    have hsum := Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpair x hx y hy
    simp only [← Finset.sum_mul, hneq_sum] at hsum
    rw [mul_assoc]
    refine hsum.trans_eq ?_
    simp_rw [Finset.mul_sum]
    dsimp only [hanselTerm]
    have h1 : ∀ x ∈ C,
        (∑ y ∈ C, ∑ i : Fin n,
          pXY hmn C x y *
            (if x i ≠ y i then
              ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card
             else 0)) =
        ∑ i : Fin n, ∑ y ∈ C,
          pXY hmn C x y *
            (if x i ≠ y i then
              ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card
             else 0) := fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine havg.trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs with him
  · exact lemma3_sep hmn hne i him
  · exact lemma3_ind hmn hne i

end InfoTheory.PaperProofs.PerfectHashingFourCapacity
