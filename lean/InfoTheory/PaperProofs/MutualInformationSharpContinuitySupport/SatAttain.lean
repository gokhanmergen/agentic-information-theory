import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.SatConverse

/-!
# Attaining pairs for the classical saturation thresholds (paper, Theorem 4, Parts 1–2)

* MI: `P = I_d/d` and `Q = s sᵀ` (`s = (1/√d, …, 1/√d, 1 - m/√d, 0, …)`, `m` copies of
  `1/√d`) have `I_P = log₂ d`, `I_Q = 0` and `TV(P, Q) = ε*_MI(d)`.
* CMI: with `|Z| = 2`, `P(·|z) = I_d/d`, `Q(·|z) = u_z u_zᵀ` (`u₀` uniform on `m` symbols, `u₁`
  uniform on `m+1`), and the paper's weights `a_z`, `b_z`: `I_P = log₂ d`, `I_Q = 0` and
  `TV(P, Q) = ε*_CMI(d)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

section Helpers

lemma sum_fin_lt {d k : ℕ} (hk : k ≤ d) (c : ℝ) :
    ∑ i : Fin d, (if (i : ℕ) < k then c else 0) = k * c := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then c else 0) d, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr
  have : (Finset.range d).filter (fun j => j < k) = Finset.range k := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

lemma sum_fin_eq {d k : ℕ} (hk : k < d) (c : ℝ) :
    ∑ i : Fin d, (if (i : ℕ) = k then c else 0) = c := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro j _ hj
    have : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Gu_smul {α : Type*} [Fintype α] {c : ℝ} (hc : 0 ≤ c) {v : α → ℝ} (hv : ∀ x, 0 ≤ v x) :
    Gu (fun x => c * v x) = c * Gu v := by
  unfold Gu
  rw [← Finset.mul_sum]
  simp_rw [nplp_mul hc (hv _)]
  rw [nplp_mul hc (Finset.sum_nonneg fun x _ => hv x), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

/-- `I(X;Y|Z) = ∑_z G(P_{XZ}(·,z)) - ∑_{y,z} G(P(·,y,z))`. -/
lemma cmi_eq_Gu_sums {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β × γ)) :
    condMutualInfo P = ∑ z, Gu (fun x => ∑ y, P.pmf (x, y, z)) -
      ∑ w : β × γ, Gu (fun x => P.pmf (x, w)) := by
  rw [cmi_eq_condEntropy_sub, condEntropy_eq_sum_Gu, condEntropy_eq_sum_Gu]
  simp_rw [pXZ_pmf]

/-- Facts about `m = ⌊√d⌋` for `d ≥ 2`. -/
lemma floor_sqrt_facts {d : ℕ} (hd : 2 ≤ d) :
    1 ≤ ⌊Real.sqrt d⌋₊ ∧ ⌊Real.sqrt d⌋₊ + 1 ≤ d ∧
      (⌊Real.sqrt d⌋₊ : ℝ) ≤ Real.sqrt d ∧ Real.sqrt d < ⌊Real.sqrt d⌋₊ + 1 ∧
      (⌊Real.sqrt d⌋₊ : ℝ) ^ 2 ≤ d ∧ (d : ℝ) < ((⌊Real.sqrt d⌋₊ : ℝ) + 1) ^ 2 := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hs0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have h1 : (⌊Real.sqrt d⌋₊ : ℝ) ≤ Real.sqrt d := Nat.floor_le hs0
  have h2 : Real.sqrt d < ⌊Real.sqrt d⌋₊ + 1 := Nat.lt_floor_add_one _
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0
  have h3 : (⌊Real.sqrt d⌋₊ : ℝ) ^ 2 ≤ d := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2; rwa [hsq] at this
  have h4 : (d : ℝ) < ((⌊Real.sqrt d⌋₊ : ℝ) + 1) ^ 2 := by
    have := pow_lt_pow_left₀ h2 hs0 (by norm_num : (2 : ℕ) ≠ 0); rwa [hsq] at this
  have hm1 : 1 ≤ ⌊Real.sqrt d⌋₊ := by
    apply Nat.le_floor
    rw [show ((1 : ℕ) : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ d by omega))
  have hmm : ⌊Real.sqrt d⌋₊ * ⌊Real.sqrt d⌋₊ ≤ d := by
    have : ((⌊Real.sqrt d⌋₊ * ⌊Real.sqrt d⌋₊ : ℕ) : ℝ) ≤ d := by push_cast; nlinarith
    exact_mod_cast this
  refine ⟨hm1, ?_, h1, h2, h3, h4⟩
  rcases Nat.lt_or_ge ⌊Real.sqrt d⌋₊ 2 with h | h
  · omega
  · nlinarith

end Helpers

/-! ### MI -/

section MIAttain

variable {d : ℕ}

/-- The vector `s`. -/
noncomputable def sVec (d : ℕ) (i : Fin d) : ℝ :=
  if (i : ℕ) < ⌊Real.sqrt d⌋₊ then 1 / Real.sqrt d
  else if (i : ℕ) = ⌊Real.sqrt d⌋₊ then 1 - (⌊Real.sqrt d⌋₊ : ℝ) / Real.sqrt d else 0

lemma sVec_nonneg (hd : 2 ≤ d) (i : Fin d) : 0 ≤ sVec d i := by
  obtain ⟨_, _, h1, _, _, _⟩ := floor_sqrt_facts hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))
  unfold sVec
  split_ifs
  · positivity
  · rw [sub_nonneg, div_le_one hs]; exact h1
  · exact le_rfl

lemma sVec_sum (hd : 2 ≤ d) : ∑ i, sVec d i = 1 := by
  obtain ⟨_, hmd, _, _, _, _⟩ := floor_sqrt_facts hd
  have : ∀ i : Fin d, sVec d i = (if (i : ℕ) < ⌊Real.sqrt d⌋₊ then 1 / Real.sqrt d else 0) +
      (if (i : ℕ) = ⌊Real.sqrt d⌋₊ then 1 - (⌊Real.sqrt d⌋₊ : ℝ) / Real.sqrt d else 0) := by
    intro i; unfold sVec
    split_ifs with h1 h2 <;> first | omega | ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, sum_fin_lt (by omega), sum_fin_eq (by omega)]
  ring

noncomputable def sDist (hd : 2 ≤ d) : ProbDist (Fin d) where
  pmf := sVec d
  nonneg := sVec_nonneg hd
  sum_one := sVec_sum hd

lemma prod_fst {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist α) (Q : ProbDist β) :
    (P.prod Q).fst = P := by
  refine probDist_ext fun a => ?_
  change ∑ b, P.pmf a * Q.pmf b = _
  rw [← Finset.mul_sum, Q.sum_one, mul_one]

lemma prod_snd {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist α) (Q : ProbDist β) :
    (P.prod Q).snd = Q := by
  refine probDist_ext fun b => ?_
  change ∑ a, P.pmf a * Q.pmf b = _
  rw [← Finset.sum_mul, P.sum_one, one_mul]

lemma mutualInfo_prod {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist α) (Q : ProbDist β) :
    mutualInfo (P.prod Q) = 0 := by
  unfold mutualInfo; rw [prod_fst, prod_snd, shannonEntropy_prod]; ring

lemma mutualInfo_diagUnif (hd : 2 ≤ d) : mutualInfo (diagUnif d hd) = log2 d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold mutualInfo
  rw [entropy_unif_marg hd (diagUnif_fst hd), entropy_unif_marg hd (diagUnif_snd hd)]
  have hP : shannonEntropy (diagUnif d hd) = log2 d := by
    unfold shannonEntropy
    have : ∀ p : Fin d × Fin d, negPLogP ((diagUnif d hd).pmf p) =
        if p.1 = p.2 then negPLogP (1 / (d : ℝ)) else 0 := by
      intro p; change negPLogP (if p.1 = p.2 then 1 / (d : ℝ) else 0) = _
      split_ifs <;> simp [nplp_zero]
    simp_rw [this]
    rw [sum_diag_ite, mul_zero, add_zero, nplp_inv_mul hd0]
  rw [hP]; ring

/-- **Theorem 4, Part 1, attainment**: for `d ≥ 2` there are `P, Q` on `[d] × [d]` with
`I_P = log₂ d`, `I_Q = 0` and `TV(P, Q) = ε*_MI(d)`. -/
theorem mi_saturation_attained (hd : 2 ≤ d) :
    mutualInfo (diagUnif d hd) = log2 d ∧ mutualInfo ((sDist hd).prod (sDist hd)) = 0 ∧
      tvDistance (diagUnif d hd) ((sDist hd).prod (sDist hd)) = epsMI d := by
  refine ⟨mutualInfo_diagUnif hd, mutualInfo_prod _ _, ?_⟩
  obtain ⟨_, hmd, h1, h2, _, _⟩ := floor_sqrt_facts hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0.le
  rw [tvDistance_eq_one_sub_sum_min, Fintype.sum_prod_type]
  have hrow : ∀ i : Fin d, ∑ j, min ((diagUnif d hd).pmf (i, j)) (((sDist hd).prod (sDist hd)).pmf (i, j)) =
      min (1 / (d : ℝ)) (sVec d i ^ 2) := by
    intro i
    rw [Finset.sum_eq_single i]
    · change min (if i = i then 1 / (d : ℝ) else 0) (sVec d i * sVec d i) = _
      rw [if_pos rfl, sq]
    · intro j _ hj
      change min (if i = j then 1 / (d : ℝ) else 0) (sVec d i * sVec d j) = 0
      rw [if_neg (Ne.symm hj)]
      exact min_eq_left (mul_nonneg (sVec_nonneg hd i) (sVec_nonneg hd j))
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hrow]
  have hval : ∀ i : Fin d, min (1 / (d : ℝ)) (sVec d i ^ 2) =
      (if (i : ℕ) < ⌊Real.sqrt d⌋₊ then 1 / (d : ℝ) else 0) +
      (if (i : ℕ) = ⌊Real.sqrt d⌋₊ then (1 - (⌊Real.sqrt d⌋₊ : ℝ) / Real.sqrt d) ^ 2 else 0) := by
    intro i
    unfold sVec
    split_ifs with ha hb
    · omega
    · rw [div_pow, one_pow, hsq]; simp
    · have hle : (1 - (⌊Real.sqrt d⌋₊ : ℝ) / Real.sqrt d) ^ 2 ≤ 1 / d := by
        set sd := Real.sqrt (d : ℝ)
        set mm : ℝ := (⌊sd⌋₊ : ℝ)
        rw [← hsq, show 1 - mm / sd = (sd - mm) / sd by field_simp, div_pow,
          div_le_div_iff_of_pos_right (by positivity)]
        have : 0 ≤ sd - mm := by linarith
        nlinarith
      rw [min_eq_right hle]; ring
    · simp
  simp_rw [hval]
  rw [Finset.sum_add_distrib, sum_fin_lt (by omega), sum_fin_eq (by omega)]
  unfold epsMI
  ring

end MIAttain

/-! ### CMI -/

section CMIAttain

variable {d : ℕ}

/-- `k₀ = m`, `k₁ = m + 1`. -/
noncomputable def kz (d : ℕ) (z : Bool) : ℕ := if z then ⌊Real.sqrt d⌋₊ + 1 else ⌊Real.sqrt d⌋₊

/-- The weights `a₀ = ((m+1)² - d)/(2m+1)`, `a₁ = (d - m²)/(2m+1)`. -/
noncomputable def az (d : ℕ) (z : Bool) : ℝ :=
  if z then ((d : ℝ) - (⌊Real.sqrt d⌋₊ : ℝ) ^ 2) / (2 * ⌊Real.sqrt d⌋₊ + 1)
  else (((⌊Real.sqrt d⌋₊ : ℝ) + 1) ^ 2 - d) / (2 * ⌊Real.sqrt d⌋₊ + 1)

/-- `b_z = (k_z² / d) a_z`. -/
noncomputable def bz (d : ℕ) (z : Bool) : ℝ := ((kz d z : ℝ) ^ 2 / d) * az d z

/-- `u_z` uniform on the first `k_z` symbols. -/
noncomputable def uz (d : ℕ) (z : Bool) (i : Fin d) : ℝ :=
  if (i : ℕ) < kz d z then 1 / (kz d z : ℝ) else 0

lemma kz_facts (hd : 2 ≤ d) (z : Bool) : 1 ≤ kz d z ∧ kz d z ≤ d := by
  obtain ⟨h1, h2, _⟩ := floor_sqrt_facts hd
  cases z
  · simp only [kz, Bool.false_eq_true, if_false]; omega
  · simp only [kz, if_true]; omega

lemma az_nonneg (hd : 2 ≤ d) (z : Bool) : 0 ≤ az d z := by
  obtain ⟨_, _, _, _, h3, h4⟩ := floor_sqrt_facts hd
  unfold az; cases z <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    exact div_nonneg (by linarith) (by positivity)

lemma az_sum (hd : 2 ≤ d) : ∑ z, az d z = 1 := by
  rw [Fintype.sum_bool]; unfold az
  simp only [if_true, Bool.false_eq_true, if_false]
  have : (0 : ℝ) < 2 * ⌊Real.sqrt d⌋₊ + 1 := by positivity
  field_simp; ring

lemma bz_nonneg (hd : 2 ≤ d) (z : Bool) : 0 ≤ bz d z := by
  unfold bz; exact mul_nonneg (by positivity) (az_nonneg hd z)

lemma bz_sum (hd : 2 ≤ d) : ∑ z, bz d z = 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [Fintype.sum_bool]; unfold bz kz az
  simp only [if_true, Bool.false_eq_true, if_false]
  have : (0 : ℝ) < 2 * ⌊Real.sqrt d⌋₊ + 1 := by positivity
  push_cast
  field_simp; ring

lemma uz_nonneg (z : Bool) (i : Fin d) : 0 ≤ uz d z i := by
  unfold uz; split_ifs
  · positivity
  · exact le_rfl

lemma uz_sum (hd : 2 ≤ d) (z : Bool) : ∑ i, uz d z i = 1 := by
  obtain ⟨hk1, hkd⟩ := kz_facts hd z
  unfold uz
  rw [sum_fin_lt hkd]
  have : (0 : ℝ) < kz d z := by exact_mod_cast hk1
  field_simp

lemma sum_triple_reorder {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (F : α × β × γ → ℝ) : ∑ t, F t = ∑ z, ∑ x, ∑ y, F (x, y, z) := by
  calc ∑ t, F t = ∑ x, ∑ p : β × γ, F (x, p) := Fintype.sum_prod_type _
    _ = ∑ x, ∑ y, ∑ z, F (x, y, z) := Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type _
    _ = ∑ x, ∑ z, ∑ y, F (x, y, z) := Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

lemma sum_diag_one (hd : 2 ≤ d) :
    ∑ x : Fin d, ∑ y : Fin d, (if x = y then 1 / (d : ℝ) else 0) = 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  simp_rw [sum_row_ite]
  rw [sum_const_fin]; field_simp; ring

/-- `P(x, y, z) = a_z [x = y]/d`. -/
noncomputable def satP (hd : 2 ≤ d) : ProbDist (Fin d × Fin d × Bool) where
  pmf := fun t => az d t.2.2 * (if t.1 = t.2.1 then 1 / (d : ℝ) else 0)
  nonneg := fun t => mul_nonneg (az_nonneg hd _) (by split_ifs <;> positivity)
  sum_one := by
    rw [sum_triple_reorder]
    simp only
    simp_rw [← Finset.mul_sum]
    simp_rw [sum_diag_one hd, mul_one]
    exact az_sum hd

/-- `Q(x, y, z) = b_z u_z(x) u_z(y)`. -/
noncomputable def satQ (hd : 2 ≤ d) : ProbDist (Fin d × Fin d × Bool) where
  pmf := fun t => bz d t.2.2 * uz d t.2.2 t.1 * uz d t.2.2 t.2.1
  nonneg := fun t => mul_nonneg (mul_nonneg (bz_nonneg hd _) (uz_nonneg _ _)) (uz_nonneg _ _)
  sum_one := by
    rw [sum_triple_reorder]
    simp only
    have : ∀ z : Bool, ∑ x : Fin d, ∑ y : Fin d, bz d z * uz d z x * uz d z y = bz d z := by
      intro z
      simp_rw [← Finset.mul_sum]
      simp_rw [uz_sum hd, mul_one]
      rw [← Finset.mul_sum, uz_sum hd, mul_one]
    simp_rw [this]
    exact bz_sum hd

lemma Gu_const (hd : 2 ≤ d) {c : ℝ} (hc : 0 ≤ c) :
    Gu (fun _ : Fin d => c / d) = c * log2 d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold Gu
  rw [sum_const_fin, sum_const_fin, mul_nplp_div hd0 hc, mul_div_cancel₀ _ hd0.ne']
  ring

lemma Gu_indicator (hd : 2 ≤ d) (y : Fin d) :
    Gu (fun x : Fin d => if x = y then 1 / (d : ℝ) else 0) = 0 := by
  classical
  unfold Gu
  have h1 : ∑ x : Fin d, negPLogP (if x = y then 1 / (d : ℝ) else 0) = negPLogP (1 / (d : ℝ)) := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hx; simp [hx, nplp_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ x : Fin d, (if x = y then 1 / (d : ℝ) else 0) = 1 / d := by
    rw [Finset.sum_ite_eq']; simp
  rw [h1, h2, sub_self]

/-- `I(X;Y|Z)_P = log₂ d`. -/
lemma satP_cmi (hd : 2 ≤ d) : condMutualInfo (satP hd) = log2 d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [cmi_eq_Gu_sums]
  have e1 : ∀ z : Bool, Gu (fun x => ∑ y, (satP hd).pmf (x, y, z)) = az d z * log2 d := by
    intro z
    have : (fun x => ∑ y, (satP hd).pmf (x, y, z)) = fun _ => az d z / d := by
      funext x
      change ∑ y, az d z * (if x = y then 1 / (d : ℝ) else 0) = _
      rw [← Finset.mul_sum, sum_row_ite]; ring
    rw [this, Gu_const hd (az_nonneg hd z)]
  have e2 : ∀ w : Fin d × Bool, Gu (fun x => (satP hd).pmf (x, w)) = 0 := by
    intro w
    change Gu (fun x => az d w.2 * (if x = w.1 then 1 / (d : ℝ) else 0)) = 0
    rw [Gu_smul (az_nonneg hd _) (fun x => by split_ifs <;> positivity), Gu_indicator hd,
      mul_zero]
  simp_rw [e1, e2]
  rw [Finset.sum_const_zero, sub_zero, ← Finset.sum_mul, az_sum hd, one_mul]

/-- `I(X;Y|Z)_Q = 0`. -/
lemma satQ_cmi (hd : 2 ≤ d) : condMutualInfo (satQ hd) = 0 := by
  rw [cmi_eq_Gu_sums]
  have e1 : ∀ z : Bool, Gu (fun x => ∑ y, (satQ hd).pmf (x, y, z)) = bz d z * Gu (uz d z) := by
    intro z
    have : (fun x => ∑ y, (satQ hd).pmf (x, y, z)) = fun x => bz d z * uz d z x := by
      funext x
      change ∑ y, bz d z * uz d z x * uz d z y = _
      rw [← Finset.mul_sum, uz_sum hd, mul_one]
    rw [this, Gu_smul (bz_nonneg hd z) (uz_nonneg z)]
  have e2 : ∀ w : Fin d × Bool, Gu (fun x => (satQ hd).pmf (x, w)) =
      bz d w.2 * uz d w.2 w.1 * Gu (uz d w.2) := by
    intro w
    change Gu (fun x => bz d w.2 * uz d w.2 x * uz d w.2 w.1) = _
    have : (fun x => bz d w.2 * uz d w.2 x * uz d w.2 w.1) =
        fun x => (bz d w.2 * uz d w.2 w.1) * uz d w.2 x := by funext x; ring
    rw [this, Gu_smul (mul_nonneg (bz_nonneg hd _) (uz_nonneg _ _)) (uz_nonneg _)]
  simp_rw [e1, e2]
  rw [Fintype.sum_prod_type_right]
  have : ∀ z : Bool, ∑ y : Fin d, bz d z * uz d z y * Gu (uz d z) = bz d z * Gu (uz d z) := by
    intro z
    rw [← Finset.sum_mul, ← Finset.mul_sum, uz_sum hd, mul_one]
  simp_rw [this]
  ring

/-- Overlap of a single fibre: `∑ₓ ∑_y min(a [x=y]/d, (k²a/d) uₓ u_y) = k a / d`. -/
lemma fibre_overlap (hd : 2 ≤ d) (z : Bool) :
    ∑ x : Fin d, ∑ y : Fin d, min (az d z * (if x = y then 1 / (d : ℝ) else 0))
      (bz d z * uz d z x * uz d z y) = (kz d z : ℝ) * az d z / d := by
  classical
  obtain ⟨hk1, hkd⟩ := kz_facts hd z
  have hk0 : (0 : ℝ) < kz d z := by exact_mod_cast hk1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ha := az_nonneg hd z
  have hrow : ∀ x : Fin d, ∑ y : Fin d, min (az d z * (if x = y then 1 / (d : ℝ) else 0))
      (bz d z * uz d z x * uz d z y) = if (x : ℕ) < kz d z then az d z / d else 0 := by
    intro x
    rw [Finset.sum_eq_single x]
    · rw [if_pos rfl]
      unfold bz uz
      split_ifs with hx
      · rw [min_eq_left (le_of_eq (by field_simp))]; ring
      · simp only [mul_zero]; exact min_eq_right (by positivity)
    · intro y _ hy
      rw [if_neg (Ne.symm hy), mul_zero]
      exact min_eq_left (mul_nonneg (mul_nonneg (bz_nonneg hd z) (uz_nonneg z x)) (uz_nonneg z y))
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hrow]
  rw [sum_fin_lt hkd]
  ring

/-- **Theorem 4, Part 2, attainment** (with `|Z| = 2`): `I(X;Y|Z)_P = log₂ d`, `I(X;Y|Z)_Q = 0` and
`TV(P, Q) = ε*_CMI(d)`. -/
theorem cmi_saturation_attained (hd : 2 ≤ d) :
    condMutualInfo (satP hd) = log2 d ∧ condMutualInfo (satQ hd) = 0 ∧
      tvDistance (satP hd) (satQ hd) = epsCMI d := by
  refine ⟨satP_cmi hd, satQ_cmi hd, ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [tvDistance_eq_one_sub_sum_min, sum_triple_reorder]
  change 1 - ∑ z, ∑ x : Fin d, ∑ y : Fin d, min (az d z * (if x = y then 1 / (d : ℝ) else 0))
      (bz d z * uz d z x * uz d z y) = _
  simp_rw [fibre_overlap hd]
  rw [Fintype.sum_bool]
  unfold epsCMI kz az
  simp only [if_true, Bool.false_eq_true, if_false]
  have : (0 : ℝ) < 2 * ⌊Real.sqrt d⌋₊ + 1 := by positivity
  push_cast
  field_simp
  ring

end CMIAttain

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
