import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.Binary

/-!
# Explicit constructions: sharpness of Theorem 1 and the binary family of Theorem 3

* `theorem1_sharp_exact`: the uniform-diagonal / depolarized pair on `[d] × [d]` with equal
  marginals, `TV = δ` and `I_P - I_Q = h(δ) + δ log₂(d - 1)` for every `δ ∈ [0, 1]`.
* `theorem1_sharp`: sharpness of `φ_d(ε)` for every `ε ∈ [0, 1]`.
* `binary_family`: eq. (binary-family-val) of Theorem 3.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

/-! ### Helpers -/

lemma nplp_inv_mul {c : ℝ} (hc : 0 < c) : c * negPLogP (1 / c) = log2 c := by
  unfold negPLogP log2
  rw [if_neg (not_le.mpr (by positivity)), one_div, Real.log_inv]
  field_simp

lemma sum_row_ite {d : ℕ} (i : Fin d) (u v : ℝ) :
    ∑ j : Fin d, (if i = j then u else v) = u + ((d : ℝ) - 1) * v := by
  classical
  have : ∀ j : Fin d, (if i = j then u else v) = v + (if i = j then u - v else 0) := by
    intro j; split_ifs <;> ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma sum_col_ite {d : ℕ} (j : Fin d) (u v : ℝ) :
    ∑ i : Fin d, (if i = j then u else v) = u + ((d : ℝ) - 1) * v := by
  classical
  have : ∀ i : Fin d, (if i = j then u else v) = v + (if i = j then u - v else 0) := by
    intro i; split_ifs <;> ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma sum_diag_ite {d : ℕ} (u v : ℝ) :
    ∑ p : Fin d × Fin d, (if p.1 = p.2 then u else v) = d * u + ((d : ℝ) * d - d) * v := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_row_ite]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma sum_const_fin {d : ℕ} (u : ℝ) : ∑ _i : Fin d, u = d * u := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Theorem 1 sharpness -/

section Thm1

variable {d : ℕ}

/-- `P(i, j) = δ_{ij} / d`. -/
noncomputable def diagUnif (d : ℕ) (hd : 2 ≤ d) : ProbDist (Fin d × Fin d) where
  pmf := fun p => if p.1 = p.2 then 1 / (d : ℝ) else 0
  nonneg := fun p => by
    have : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                             linarith
    split_ifs <;> positivity
  sum_one := by
    have : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                             linarith
    rw [sum_diag_ite]; field_simp; ring

/-- `Q_δ(i, j) = (1-δ)/d` on the diagonal and `δ/(d(d-1))` off it. -/
noncomputable def depolDist (d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ProbDist (Fin d × Fin d) where
  pmf := fun p => if p.1 = p.2 then (1 - δ) / d else δ / ((d : ℝ) * (d - 1))
  nonneg := fun p => by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hd0 : (0 : ℝ) < d := by linarith
    split_ifs
    · exact div_nonneg (by linarith) hd0.le
    · exact div_nonneg h0 (mul_pos hd0 hd1).le
  sum_one := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hd0 : (0 : ℝ) < d := by linarith
    rw [sum_diag_ite]
    field_simp
    ring

lemma diagUnif_fst (hd : 2 ≤ d) (i : Fin d) : (diagUnif d hd).fst.pmf i = 1 / d := by
  change ∑ j, (if i = j then 1 / (d : ℝ) else 0) = _
  rw [sum_row_ite]; ring

lemma diagUnif_snd (hd : 2 ≤ d) (j : Fin d) : (diagUnif d hd).snd.pmf j = 1 / d := by
  change ∑ i, (if i = j then 1 / (d : ℝ) else 0) = _
  rw [sum_col_ite]; ring

lemma depol_fst (hd : 2 ≤ d) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (i : Fin d) :
    (depolDist d hd δ h0 h1).fst.pmf i = 1 / d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  change ∑ j, (if i = j then (1 - δ) / (d : ℝ) else δ / ((d : ℝ) * (d - 1))) = _
  rw [sum_row_ite]; field_simp; ring

lemma depol_snd (hd : 2 ≤ d) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (j : Fin d) :
    (depolDist d hd δ h0 h1).snd.pmf j = 1 / d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  change ∑ i, (if i = j then (1 - δ) / (d : ℝ) else δ / ((d : ℝ) * (d - 1))) = _
  rw [sum_col_ite]; field_simp; ring

lemma entropy_unif_marg {R : ProbDist (Fin d)} (hd : 2 ≤ d) (h : ∀ i, R.pmf i = 1 / d) :
    shannonEntropy R = log2 d := by
  have : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                           linarith
  unfold shannonEntropy
  simp_rw [h]
  rw [sum_const_fin, nplp_inv_mul this]

lemma theorem1_sharp_exact_aux (hd : 2 ≤ d) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (diagUnif d hd).fst = (depolDist d hd δ h0 h1).fst ∧
    (diagUnif d hd).snd = (depolDist d hd δ h0 h1).snd ∧
    tvDistance (diagUnif d hd) (depolDist d hd δ h0 h1) = δ ∧
    mutualInfo (diagUnif d hd) - mutualInfo (depolDist d hd δ h0 h1) =
      binaryEntropy δ + δ * log2 ((d : ℝ) - 1) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  refine ⟨probDist_ext fun i => by rw [diagUnif_fst, depol_fst],
    probDist_ext fun j => by rw [diagUnif_snd, depol_snd], ?_, ?_⟩
  · unfold tvDistance
    have : ∀ p : Fin d × Fin d, |(diagUnif d hd).pmf p - (depolDist d hd δ h0 h1).pmf p| =
        if p.1 = p.2 then δ / d else δ / ((d : ℝ) * (d - 1)) := by
      intro p
      change |(if p.1 = p.2 then 1 / (d : ℝ) else 0) -
        (if p.1 = p.2 then (1 - δ) / d else δ / ((d : ℝ) * (d - 1)))| = _
      split_ifs
      · rw [show 1 / (d : ℝ) - (1 - δ) / d = δ / d by ring]
        exact abs_of_nonneg (div_nonneg h0 hd0.le)
      · rw [zero_sub, abs_neg]; exact abs_of_nonneg (div_nonneg h0 (mul_pos hd0 hd1).le)
    simp_rw [this]
    rw [sum_diag_ite]
    field_simp
    ring
  · unfold mutualInfo
    rw [entropy_unif_marg hd (diagUnif_fst hd), entropy_unif_marg hd (diagUnif_snd hd),
      entropy_unif_marg hd (depol_fst hd h0 h1), entropy_unif_marg hd (depol_snd hd h0 h1)]
    have hP : shannonEntropy (diagUnif d hd) = log2 d := by
      unfold shannonEntropy
      have : ∀ p : Fin d × Fin d, negPLogP ((diagUnif d hd).pmf p) =
          if p.1 = p.2 then negPLogP (1 / (d : ℝ)) else 0 := by
        intro p; change negPLogP (if p.1 = p.2 then 1 / (d : ℝ) else 0) = _
        split_ifs <;> simp [nplp_zero]
      simp_rw [this]
      rw [sum_diag_ite, mul_zero, add_zero, nplp_inv_mul hd0]
    have hQ : shannonEntropy (depolDist d hd δ h0 h1) =
        log2 d + binaryEntropy δ + δ * log2 ((d : ℝ) - 1) := by
      unfold shannonEntropy
      have : ∀ p : Fin d × Fin d, negPLogP ((depolDist d hd δ h0 h1).pmf p) =
          if p.1 = p.2 then negPLogP ((1 - δ) / d) else negPLogP (δ / ((d : ℝ) * (d - 1))) := by
        intro p
        change negPLogP (if p.1 = p.2 then (1 - δ) / (d : ℝ) else δ / ((d : ℝ) * (d - 1))) = _
        split_ifs <;> rfl
      simp_rw [this]
      rw [sum_diag_ite]
      have hc : (0 : ℝ) < (d : ℝ) * (d - 1) := mul_pos hd0 hd1
      rw [show (1 - δ) / (d : ℝ) = (1 - δ) * (1 / d) by ring,
        show δ / ((d : ℝ) * (d - 1)) = δ * (1 / ((d : ℝ) * (d - 1))) by ring,
        nplp_mul (by linarith) (by positivity), nplp_mul h0 (by positivity)]
      have e1 := nplp_inv_mul hd0
      have e2 := nplp_inv_mul hc
      rw [log2_mul_pos hd0 hd1] at e2
      have e3 : ((d : ℝ) * d - d) = (d : ℝ) * (d - 1) := by ring
      rw [e3]
      have e4 : (d : ℝ) * ((1 - δ) * negPLogP (1 / d) + 1 / d * negPLogP (1 - δ)) =
          (1 - δ) * (d * negPLogP (1 / d)) + negPLogP (1 - δ) := by field_simp
      have e5 : (d : ℝ) * (d - 1) * (δ * negPLogP (1 / ((d : ℝ) * (d - 1))) +
          1 / ((d : ℝ) * (d - 1)) * negPLogP δ) =
          δ * ((d : ℝ) * (d - 1) * negPLogP (1 / ((d : ℝ) * (d - 1)))) + negPLogP δ := by
        field_simp
      rw [e4, e5, e1, e2]
      unfold binaryEntropy
      ring
    rw [hP, hQ]
    ring

/-- **Theorem 1, sharpness of eq. (equal-marginal-exact)**: for `d ≥ 2` and every `δ ∈ [0,1]`
there are `P, Q` on `[d] × [d]` with `P_X = Q_X`, `P_Y = Q_Y`, `TV(P, Q) = δ` and
`I(X;Y)_P - I(X;Y)_Q = h(δ) + δ log₂(d - 1)`. -/
theorem theorem1_sharp_exact_mi (hd : 2 ≤ d) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∃ P Q : ProbDist (Fin d × Fin d), P.fst = Q.fst ∧ P.snd = Q.snd ∧ tvDistance P Q = δ ∧
      mutualInfo P - mutualInfo Q = binaryEntropy δ + δ * log2 ((d : ℝ) - 1) :=
  ⟨_, _, theorem1_sharp_exact_aux hd h0 h1⟩

/-- **Theorem 1, sharpness of eq. (equal-marginal)**: for `d ≥ 2` and every `ε ∈ [0,1]` there are
`P, Q` on `[d] × [d]` with equal marginals, `TV(P, Q) ≤ ε` and `I_P - I_Q = φ_d(ε)`. -/
theorem theorem1_sharp_mi (hd : 2 ≤ d) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∃ P Q : ProbDist (Fin d × Fin d), P.fst = Q.fst ∧ P.snd = Q.snd ∧ tvDistance P Q ≤ ε ∧
      mutualInfo P - mutualInfo Q = phi d ε := by
  obtain ⟨t0, t1⟩ := tstar_mem hd
  set δ := min ε (1 - 1 / (d : ℝ))
  obtain ⟨P, Q, hf, hs, htv, hmi⟩ :=
    theorem1_sharp_exact_mi hd (δ := δ) (le_min h0 t0) ((min_le_right _ _).trans t1)
  refine ⟨P, Q, hf, hs, htv ▸ min_le_left _ _, ?_⟩
  rw [hmi, phi_eq_fanoFn_min hd]
  rfl

end Thm1

/-! ### `2 × 2` tables and the binary family of Theorem 3 -/

section TwoByTwo

/-- The `2 × 2` table `[[a, b], [c, e]]`. -/
def tab2 (a b c e : ℝ) : Fin 2 × Fin 2 → ℝ := fun q =>
  if q.1 = 0 then (if q.2 = 0 then a else b) else (if q.2 = 0 then c else e)

lemma sum_tab2 (g : ℝ → ℝ) (a b c e : ℝ) :
    ∑ q, g (tab2 a b c e q) = g a + g b + g c + g e := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [tab2]
  ring

lemma sum_tab2_two (g : ℝ → ℝ → ℝ) (a b c e a' b' c' e' : ℝ) :
    ∑ q, g (tab2 a b c e q) (tab2 a' b' c' e' q) = g a a' + g b b' + g c c' + g e e' := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [tab2]
  ring

/-- A probability distribution given by a nonnegative `2 × 2` table summing to one. -/
noncomputable def tabDist (a b c e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hs : a + b + c + e = 1) : ProbDist (Fin 2 × Fin 2) where
  pmf := tab2 a b c e
  nonneg := fun q => by unfold tab2; split_ifs <;> assumption
  sum_one := by
    have h := sum_tab2 (fun x => x) a b c e
    exact h.trans hs

variable {a b c e : ℝ} {ha : 0 ≤ a} {hb : 0 ≤ b} {hc : 0 ≤ c} {he : 0 ≤ e}
  {hs : a + b + c + e = 1}

lemma tabDist_entropy : shannonEntropy (tabDist a b c e ha hb hc he hs) =
    negPLogP a + negPLogP b + negPLogP c + negPLogP e := sum_tab2 negPLogP a b c e

lemma tabDist_fst_entropy : shannonEntropy (tabDist a b c e ha hb hc he hs).fst =
    negPLogP (a + b) + negPLogP (c + e) := by
  unfold shannonEntropy
  rw [Fin.sum_univ_two]
  congr 2
  · show ∑ j : Fin 2, tab2 a b c e (0, j) = a + b
    rw [Fin.sum_univ_two]; simp [tab2]
  · show ∑ j : Fin 2, tab2 a b c e (1, j) = c + e
    rw [Fin.sum_univ_two]; simp [tab2]

lemma tabDist_snd_entropy : shannonEntropy (tabDist a b c e ha hb hc he hs).snd =
    negPLogP (a + c) + negPLogP (b + e) := by
  unfold shannonEntropy
  rw [Fin.sum_univ_two]
  congr 2
  · show ∑ i : Fin 2, tab2 a b c e (i, 0) = a + c
    rw [Fin.sum_univ_two]; simp [tab2]
  · show ∑ i : Fin 2, tab2 a b c e (i, 1) = b + e
    rw [Fin.sum_univ_two]; simp [tab2]

lemma tabDist_mi : mutualInfo (tabDist a b c e ha hb hc he hs) =
    negPLogP (a + b) + negPLogP (c + e) + (negPLogP (a + c) + negPLogP (b + e)) -
      (negPLogP a + negPLogP b + negPLogP c + negPLogP e) := by
  unfold mutualInfo; rw [tabDist_fst_entropy, tabDist_snd_entropy, tabDist_entropy]

lemma tabDist_tv {a' b' c' e' : ℝ} {ha' : 0 ≤ a'} {hb' : 0 ≤ b'} {hc' : 0 ≤ c'} {he' : 0 ≤ e'}
    {hs' : a' + b' + c' + e' = 1} :
    tvDistance (tabDist a b c e ha hb hc he hs) (tabDist a' b' c' e' ha' hb' hc' he' hs') =
      (1 / 2) * (|a - a'| + |b - b'| + |c - c'| + |e - e'|) := by
  unfold tvDistance
  congr 1
  exact sum_tab2_two (fun x y => |x - y|) a b c e a' b' c' e'

lemma nplp_half : negPLogP (1 / 2) = 1 / 2 := by
  have h := nplp_inv_mul (show (0 : ℝ) < 2 by norm_num)
  have : log2 2 = 1 := by unfold log2; exact div_self log2_two_pos.ne'
  rw [this] at h; linarith

/-- **Theorem 3, eq. (binary-family-val)**: for `0 < ε ≤ p ≤ 1`, the pair
`P = diag(1-p, p)`, `Q = [[1-p, ε/2], [ε/2, p-ε]]` has `TV(P, Q) = ε` and
`I(X;Y)_P - I(X;Y)_Q = 2(h(p) - h(p - ε/2)) + p h(ε/p) + ε`.
(The paper states this for `ε ∈ (0, √2 - 1]`, `p ∈ [ε, 1]`; the identity holds for all
`0 < ε ≤ p ≤ 1`.) -/
theorem binary_family {ε p : ℝ} (hε : 0 < ε) (hεp : ε ≤ p) (hp : p ≤ 1) :
    tvDistance (tabDist (1 - p) 0 0 p (by linarith) le_rfl le_rfl (by linarith) (by ring))
        (tabDist (1 - p) (ε / 2) (ε / 2) (p - ε) (by linarith) (by linarith) (by linarith)
          (by linarith) (by ring)) = ε ∧
    mutualInfo (tabDist (1 - p) 0 0 p (by linarith) le_rfl le_rfl (by linarith) (by ring)) -
        mutualInfo (tabDist (1 - p) (ε / 2) (ε / 2) (p - ε) (by linarith) (by linarith)
          (by linarith) (by linarith) (by ring)) =
      2 * (binaryEntropy p - binaryEntropy (p - ε / 2)) + p * binaryEntropy (ε / p) + ε := by
  constructor
  · rw [tabDist_tv]
    simp only [sub_self, abs_zero, zero_sub, abs_neg, show p - (p - ε) = ε by ring,
      abs_of_pos hε, abs_of_pos (show 0 < ε / 2 by linarith)]
    ring
  · rw [tabDist_mi, tabDist_mi]
    have hp0 : 0 < p := lt_of_lt_of_le hε hεp
    have hG := G2_eq_mul_bE hε.le (show 0 ≤ p - ε by linarith) (by linarith)
    unfold G2 at hG
    rw [show ε + (p - ε) = p by ring] at hG
    have hhalf : negPLogP (ε / 2) = ε * (1 / 2) + 1 / 2 * negPLogP ε := by
      rw [show ε / 2 = ε * (1 / 2) by ring, nplp_mul hε.le (by norm_num), nplp_half]
    unfold binaryEntropy
    simp only [add_zero, zero_add, nplp_zero]
    rw [show 1 - p + ε / 2 = 1 - (p - ε / 2) by ring, show ε / 2 + (p - ε) = p - ε / 2 by ring,
      hhalf]
    unfold binaryEntropy at hG
    linarith [hG]

end TwoByTwo

/-! ### The binary CMI example of Theorem 2(3) -/

section BinaryCMI

abbrev B3 := Fin 2 × Fin 2 × Fin 2

lemma sum_B3 (F : B3 → ℝ) : ∑ s, F s =
    F (0, 0, 0) + F (0, 0, 1) + F (0, 1, 0) + F (0, 1, 1) +
      (F (1, 0, 0) + F (1, 0, 1) + F (1, 1, 0) + F (1, 1, 1)) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

lemma sum_F22 (F : Fin 2 × Fin 2 → ℝ) : ∑ s, F s = F (0, 0) + F (0, 1) + F (1, 0) + F (1, 1) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring

lemma sum_F2 (F : Fin 2 → ℝ) : ∑ s, F s = F 0 + F 1 := Fin.sum_univ_two F

/-- `P_ε`: `P(0,1,0) = (1-ε)/2`, `P(1,0,0) = ε`, `P(0,0,1) = P(1,1,1) = (1-ε)/4`. -/
noncomputable def bcmiP (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : ProbDist B3 where
  pmf := fun t => if t = (0, 1, 0) then (1 - ε) / 2 else if t = (1, 0, 0) then ε else
    if t = (0, 0, 1) then (1 - ε) / 4 else if t = (1, 1, 1) then (1 - ε) / 4 else 0
  nonneg := fun t => by split_ifs <;> linarith
  sum_one := by rw [sum_B3]; simp; ring

/-- `Q_ε`: `Q(0,1,0) = (1-ε)/2`, `Q(0,1,1) = Q(1,0,1) = ε/2`, `Q(0,0,1) = Q(1,1,1) = (1-ε)/4`. -/
noncomputable def bcmiQ (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : ProbDist B3 where
  pmf := fun t => if t = (0, 1, 0) then (1 - ε) / 2 else if t = (0, 1, 1) then ε / 2 else
    if t = (1, 0, 1) then ε / 2 else if t = (0, 0, 1) then (1 - ε) / 4 else
    if t = (1, 1, 1) then (1 - ε) / 4 else 0
  nonneg := fun t => by split_ifs <;> linarith
  sum_one := by rw [sum_B3]; simp; ring

lemma nplp_quarter_mul {x : ℝ} (hx : 0 ≤ x) : 2 * negPLogP (x / 2) = x + negPLogP x := by
  rw [show x / 2 = x * (1 / 2) by ring, nplp_mul hx (by norm_num), nplp_half]; ring

/-- **Theorem 2(3), eq. (binary-cmi-lower)**: for `ε ∈ [0, 1]` (the paper states `[0, 1/3]`), the
pair above on `{0,1}³` has `TV = ε` and
`I(X;Y|Z)_P - I(X;Y|Z)_Q = (1 + ε) h(2ε/(1+ε)) - ε`. -/
theorem binary_cmi_example {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    tvDistance (bcmiP ε h0 h1) (bcmiQ ε h0 h1) = ε ∧
    condMutualInfo (bcmiP ε h0 h1) - condMutualInfo (bcmiQ ε h0 h1) =
      (1 + ε) * binaryEntropy (2 * ε / (1 + ε)) - ε := by
  constructor
  · unfold tvDistance
    rw [sum_B3]
    simp [bcmiP, bcmiQ]
    rw [abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ ε / 2)]
    ring
  · unfold condMutualInfo
    simp only [shannonEntropy_map_eq_Sent]
    unfold Sent shannonEntropy push
    simp only [sum_F22, sum_F2, sum_B3]
    simp [bcmiP, bcmiQ, nplp_zero]
    -- express everything through `G2 ε ((1-ε)/2)`
    have hG := G2_eq_mul_bE h0 (show 0 ≤ (1 - ε) / 2 by linarith) (by linarith)
    rw [show ε + (1 - ε) / 2 = (1 + ε) / 2 by ring,
      show ε / ((1 + ε) / 2) = 2 * ε / (1 + ε) by field_simp] at hG
    unfold G2 at hG
    rw [show ε + (1 - ε) / 2 = (1 + ε) / 2 by ring] at hG
    have q1 := nplp_quarter_mul (show 0 ≤ (1 - ε) / 2 by linarith)
    have q2 := nplp_quarter_mul (show 0 ≤ (1 + ε) / 2 by linarith)
    have q3 := nplp_quarter_mul h0
    rw [show (1 - ε) / 2 / 2 = (1 - ε) / 4 by ring] at q1
    rw [show (1 + ε) / 2 / 2 = (1 + ε) / 4 by ring] at q2
    have e1 : (1 - ε) / 4 + ε / 2 = (1 + ε) / 4 := by ring
    have e2 : ε / 2 + (1 - ε) / 4 = (1 + ε) / 4 := by ring
    have e3 : (1 - ε) / 2 + ε = (1 + ε) / 2 := by ring
    have e4 : ε + (1 - ε) / 2 = (1 + ε) / 2 := by ring
    have e5 : (1 - ε) / 4 + (1 - ε) / 4 = (1 - ε) / 2 := by ring
    have e6 : (1 + ε) / 4 + (1 + ε) / 4 = (1 + ε) / 2 := by ring
    simp only [e1, e2, e3, e4, e5, e6] at *
    linarith

/-- At `ε = 1/3` the binary CMI example attains one bit. -/
theorem binary_cmi_example_third :
    (1 + 1 / 3 : ℝ) * binaryEntropy (2 * (1 / 3) / (1 + 1 / 3)) - 1 / 3 = 1 := by
  rw [show (2 : ℝ) * (1 / 3) / (1 + 1 / 3) = 1 / 2 by norm_num, Known.binaryEntropy_half]
  norm_num

end BinaryCMI

/-! ### The `(k, d-k)` block construction of Theorem 2(2) -/

section Block

lemma mul_nplp_div {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    c * negPLogP (x / c) = x * log2 c + negPLogP x := by
  rw [show x / c = x * (1 / c) by ring, nplp_mul hx (by positivity)]
  have := nplp_inv_mul hc
  field_simp
  rw [← this]; field_simp

variable {k m : ℕ}

/-- `P`: diagonal, `(1-ε)/k` on the first `k` symbols and `ε/m` on the last `m = d - k`. -/
noncomputable def blkPf (k m : ℕ) (ε : ℝ) : (Fin k ⊕ Fin m) × (Fin k ⊕ Fin m) → ℝ
  | (Sum.inl i, Sum.inl j) => if i = j then (1 - ε) / k else 0
  | (Sum.inr i, Sum.inr j) => if i = j then ε / m else 0
  | _ => 0

/-- `Q`: on the first `k × k` block, `(1-ε)/k` on the diagonal and `ε/(k(k-1))` off it. -/
noncomputable def blkQf (k m : ℕ) (ε : ℝ) : (Fin k ⊕ Fin m) × (Fin k ⊕ Fin m) → ℝ
  | (Sum.inl i, Sum.inl j) => if i = j then (1 - ε) / k else ε / ((k : ℝ) * (k - 1))
  | _ => 0

lemma sum_sumsq (F : (Fin k ⊕ Fin m) × (Fin k ⊕ Fin m) → ℝ) :
    ∑ p, F p = (∑ p : Fin k × Fin k, F (Sum.inl p.1, Sum.inl p.2)) +
      (∑ p : Fin k × Fin m, F (Sum.inl p.1, Sum.inr p.2)) +
      (∑ p : Fin m × Fin k, F (Sum.inr p.1, Sum.inl p.2)) +
      (∑ p : Fin m × Fin m, F (Sum.inr p.1, Sum.inr p.2)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, Fintype.sum_prod_type]
  ring

lemma sum_sum_fin (F : Fin k ⊕ Fin m → ℝ) :
    ∑ x, F x = ∑ i, F (Sum.inl i) + ∑ i, F (Sum.inr i) := Fintype.sum_sum_type F

noncomputable def blkP (hk : 2 ≤ k) (hm : 1 ≤ m) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ProbDist ((Fin k ⊕ Fin m) × (Fin k ⊕ Fin m)) where
  pmf := blkPf k m ε
  nonneg := fun p => by
    have hk0 : (0 : ℝ) < k := by have : (2 : ℝ) ≤ k := by exact_mod_cast hk
                                 linarith
    have hm0 : (0 : ℝ) < m := by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                                 linarith
    rcases p with ⟨i | i, j | j⟩ <;> simp only [blkPf] <;> (try split_ifs) <;>
      first | exact le_rfl | exact div_nonneg (by linarith) hk0.le | exact div_nonneg h0 hm0.le
  sum_one := by
    have hk0 : (0 : ℝ) < k := by have : (2 : ℝ) ≤ k := by exact_mod_cast hk
                                 linarith
    have hm0 : (0 : ℝ) < m := by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                                 linarith
    rw [sum_sumsq]
    simp only [blkPf, Finset.sum_const_zero, add_zero]
    rw [sum_diag_ite, sum_diag_ite]
    field_simp
    ring

noncomputable def blkQ (hk : 2 ≤ k) (hm : 1 ≤ m) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ProbDist ((Fin k ⊕ Fin m) × (Fin k ⊕ Fin m)) where
  pmf := blkQf k m ε
  nonneg := fun p => by
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    rcases p with ⟨i | i, j | j⟩ <;> simp only [blkQf] <;> (try split_ifs) <;>
      first | exact le_rfl | exact div_nonneg (by linarith) hk0.le |
        exact div_nonneg h0 (mul_pos hk0 hk1).le
  sum_one := by
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    rw [sum_sumsq]
    simp only [blkQf, Finset.sum_const_zero, add_zero]
    rw [sum_diag_ite]
    field_simp
    ring

lemma blkP_pmf (hk : 2 ≤ k) (hm : 1 ≤ m) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (blkP hk hm h0 h1).pmf = blkPf k m ε := rfl

lemma blkQ_pmf (hk : 2 ≤ k) (hm : 1 ≤ m) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (blkQ hk hm h0 h1).pmf = blkQf k m ε := rfl

/-- **Theorem 2(2), eq. (classical-block)**: for `k ≥ 2`, `m = d - k ≥ 1` and `ε ∈ [0,1]`, the
block pair on alphabets of size `d = k + m` has `TV(P, Q) = ε` and
`I(X;Y)_P - I(X;Y)_Q = 2h(ε) + ε log₂((k-1)(d-k)/k)`. -/
theorem block_lower (hk : 2 ≤ k) (hm : 1 ≤ m) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    tvDistance (blkP hk hm h0 h1) (blkQ hk hm h0 h1) = ε ∧
    mutualInfo (blkP hk hm h0 h1) - mutualInfo (blkQ hk hm h0 h1) =
      2 * binaryEntropy ε + ε * log2 (((k : ℝ) - 1) * m / k) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hm0 : (0 : ℝ) < m := by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                               linarith
  constructor
  · unfold tvDistance
    rw [sum_sumsq]
    simp only [blkP_pmf, blkQ_pmf, blkPf, blkQf, sub_zero, sub_self, abs_zero,
      Finset.sum_const_zero, add_zero]
    have e1 : ∀ p : Fin k × Fin k, |(if p.1 = p.2 then (1 - ε) / (k : ℝ) else 0) -
        (if p.1 = p.2 then (1 - ε) / (k : ℝ) else ε / ((k : ℝ) * (k - 1)))| =
        if p.1 = p.2 then 0 else ε / ((k : ℝ) * (k - 1)) := by
      intro p; split_ifs
      · simp
      · rw [zero_sub, abs_neg, abs_of_nonneg (div_nonneg h0 (mul_pos hk0 hk1).le)]
    have e2 : ∀ p : Fin m × Fin m, |(if p.1 = p.2 then ε / (m : ℝ) else 0)| =
        if p.1 = p.2 then ε / (m : ℝ) else 0 := by
      intro p; split_ifs
      · exact abs_of_nonneg (div_nonneg h0 hm0.le)
      · exact abs_zero
    simp_rw [e1, e2]
    rw [sum_diag_ite, sum_diag_ite]
    field_simp
    ring
  · -- entropies
    have hPfst : ∀ x, (blkP hk hm h0 h1).fst.pmf x =
        Sum.elim (fun _ => (1 - ε) / (k : ℝ)) (fun _ => ε / (m : ℝ)) x := by
      intro x
      change ∑ y, blkPf k m ε (x, y) = _
      rw [sum_sum_fin]
      rcases x with i | i <;> simp only [blkPf, Finset.sum_const_zero, Sum.elim_inl,
        Sum.elim_inr, add_zero, zero_add]
      · rw [sum_row_ite]; ring
      · rw [sum_row_ite]; ring
    have hPsnd : ∀ y, (blkP hk hm h0 h1).snd.pmf y =
        Sum.elim (fun _ => (1 - ε) / (k : ℝ)) (fun _ => ε / (m : ℝ)) y := by
      intro y
      change ∑ x, blkPf k m ε (x, y) = _
      rw [sum_sum_fin]
      rcases y with j | j <;> simp only [blkPf, Finset.sum_const_zero, Sum.elim_inl,
        Sum.elim_inr, add_zero, zero_add]
      · rw [sum_col_ite]; ring
      · rw [sum_col_ite]; ring
    have hQfst : ∀ x, (blkQ hk hm h0 h1).fst.pmf x =
        Sum.elim (fun _ => 1 / (k : ℝ)) (fun _ => 0) x := by
      intro x
      change ∑ y, blkQf k m ε (x, y) = _
      rw [sum_sum_fin]
      rcases x with i | i <;> simp only [blkQf, Finset.sum_const_zero, Sum.elim_inl,
        Sum.elim_inr, add_zero]
      rw [sum_row_ite]; field_simp; ring
    have hQsnd : ∀ y, (blkQ hk hm h0 h1).snd.pmf y =
        Sum.elim (fun _ => 1 / (k : ℝ)) (fun _ => 0) y := by
      intro y
      change ∑ x, blkQf k m ε (x, y) = _
      rw [sum_sum_fin]
      rcases y with j | j <;> simp only [blkQf, Finset.sum_const_zero, Sum.elim_inl,
        Sum.elim_inr, add_zero]
      rw [sum_col_ite]; field_simp; ring
    have hHPm : ∀ R : ProbDist (Fin k ⊕ Fin m), (∀ x, R.pmf x =
        Sum.elim (fun _ => (1 - ε) / (k : ℝ)) (fun _ => ε / (m : ℝ)) x) →
        shannonEntropy R = (1 - ε) * log2 k + negPLogP (1 - ε) + (ε * log2 m + negPLogP ε) := by
      intro R hR
      unfold shannonEntropy
      rw [sum_sum_fin]
      simp only [hR, Sum.elim_inl, Sum.elim_inr, sum_const_fin]
      rw [mul_nplp_div hk0 (by linarith), mul_nplp_div hm0 h0]
    have hHQm : ∀ R : ProbDist (Fin k ⊕ Fin m), (∀ x, R.pmf x =
        Sum.elim (fun _ => 1 / (k : ℝ)) (fun _ => 0) x) → shannonEntropy R = log2 k := by
      intro R hR
      unfold shannonEntropy
      rw [sum_sum_fin]
      simp only [hR, Sum.elim_inl, Sum.elim_inr, sum_const_fin, nplp_zero, mul_zero, add_zero]
      exact nplp_inv_mul hk0
    have hHP : shannonEntropy (blkP hk hm h0 h1) =
        (1 - ε) * log2 k + negPLogP (1 - ε) + (ε * log2 m + negPLogP ε) := by
      unfold shannonEntropy
      rw [sum_sumsq]
      simp only [blkP_pmf, blkPf, nplp_zero, Finset.sum_const_zero, add_zero]
      have a1 : ∀ p : Fin k × Fin k, negPLogP (if p.1 = p.2 then (1 - ε) / (k : ℝ) else 0) =
          if p.1 = p.2 then negPLogP ((1 - ε) / k) else 0 := by
        intro p; split_ifs <;> simp [nplp_zero]
      have a2 : ∀ p : Fin m × Fin m, negPLogP (if p.1 = p.2 then ε / (m : ℝ) else 0) =
          if p.1 = p.2 then negPLogP (ε / m) else 0 := by
        intro p; split_ifs <;> simp [nplp_zero]
      simp_rw [a1, a2]
      rw [sum_diag_ite, sum_diag_ite, mul_zero, add_zero, mul_zero, add_zero,
        mul_nplp_div hk0 (by linarith), mul_nplp_div hm0 h0]
    have hHQ : shannonEntropy (blkQ hk hm h0 h1) =
        (1 - ε) * log2 k + negPLogP (1 - ε) +
          (ε * (log2 k + log2 ((k : ℝ) - 1)) + negPLogP ε) := by
      unfold shannonEntropy
      rw [sum_sumsq]
      simp only [blkQ_pmf, blkQf, nplp_zero, Finset.sum_const_zero, add_zero]
      have a1 : ∀ p : Fin k × Fin k, negPLogP (if p.1 = p.2 then (1 - ε) / (k : ℝ) else
          ε / ((k : ℝ) * (k - 1))) =
          if p.1 = p.2 then negPLogP ((1 - ε) / k) else negPLogP (ε / ((k : ℝ) * (k - 1))) := by
        intro p; split_ifs <;> rfl
      simp_rw [a1]
      rw [sum_diag_ite, show (k : ℝ) * k - k = (k : ℝ) * (k - 1) by ring,
        mul_nplp_div hk0 (by linarith), mul_nplp_div (mul_pos hk0 hk1) h0, log2_mul_pos hk0 hk1]
    unfold mutualInfo
    rw [hHPm _ hPfst, hHPm _ hPsnd, hHQm _ hQfst, hHQm _ hQsnd, hHP, hHQ,
      log2_div_pos (mul_pos hk1 hm0) hk0, log2_mul_pos hk1 hm0]
    unfold binaryEntropy
    ring

end Block

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
