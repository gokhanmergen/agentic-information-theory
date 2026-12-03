import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.Stability

/-!
# Theorem 4, Parts 1–2: the saturation thresholds as sup/inf statements

The paper defines the continuity moduli by suprema over **all** finite alphabets,
```
M_d(ε)   = sup { |I(X;Y)_P - I(X;Y)_Q|     : min(|X|,|Y|) = d, TV(P_XY, Q_XY) ≤ ε },
M_d^c(ε) = sup { |I(X;Y|Z)_P - I(X;Y|Z)_Q| : min(|X|,|Y|) = d, TV(P_XYZ, Q_XYZ) ≤ ε },
```
and the saturation thresholds `ε*_MI(d) = inf { ε ∈ [0,1] : M_d(ε) = log₂ d }`,
`ε*_CMI(d) = inf { ε ∈ [0,1] : M_d^c(ε) = log₂ d }`. Here alphabets range over all finite types
in `Type` (every finite alphabet is one). Lemma 1 (`stability_classical`) reduces near-extremizers
to exact extremizers, which gives `ε*_MI(d) = 1 - m/d - (1 - m/√d)²` and
`ε*_CMI(d) = 1 - (d + m² + m)/(d(2m+1))`, `m = ⌊√d⌋`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

/-- The set whose supremum is `M_d(ε)`. -/
def miGapSet (d : ℕ) (ε : ℝ) : Set ℝ :=
  {t : ℝ | ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (P Q : ProbDist (α × β)),
    min (Fintype.card α) (Fintype.card β) = d ∧ tvDistance P Q ≤ ε ∧
      t = |mutualInfo P - mutualInfo Q|}

/-- The set whose supremum is `M_d^c(ε)`. -/
def cmiGapSet (d : ℕ) (ε : ℝ) : Set ℝ :=
  {t : ℝ | ∃ (α β γ : Type) (_ : Fintype α) (_ : Fintype β) (_ : Fintype γ)
    (P Q : ProbDist (α × β × γ)),
    min (Fintype.card α) (Fintype.card β) = d ∧ tvDistance P Q ≤ ε ∧
      t = |condMutualInfo P - condMutualInfo Q|}

/-- `M_d(ε)`, the uniform continuity modulus of mutual information. -/
noncomputable def miModulus (d : ℕ) (ε : ℝ) : ℝ := sSup (miGapSet d ε)

/-- `M_d^c(ε)`, the uniform continuity modulus of conditional mutual information. -/
noncomputable def cmiModulus (d : ℕ) (ε : ℝ) : ℝ := sSup (cmiGapSet d ε)

/-- `ε*_MI(d) = inf { ε ∈ [0,1] : M_d(ε) = log₂ d }`. -/
noncomputable def epsStarMI (d : ℕ) : ℝ :=
  sInf {ε : ℝ | ε ∈ Set.Icc (0 : ℝ) 1 ∧ miModulus d ε = log2 d}

/-- `ε*_CMI(d) = inf { ε ∈ [0,1] : M_d^c(ε) = log₂ d }`. -/
noncomputable def epsStarCMI (d : ℕ) : ℝ :=
  sInf {ε : ℝ | ε ∈ Set.Icc (0 : ℝ) 1 ∧ cmiModulus d ε = log2 d}

section Bounds

lemma card_pos_of_min {α β : Type*} [Fintype α] [Fintype β] {d : ℕ} (hd : 2 ≤ d)
    (h : min (Fintype.card α) (Fintype.card β) = d) : Nonempty α ∧ Nonempty β := by
  have h1 : d ≤ Fintype.card α := h ▸ min_le_left _ _
  have h2 : d ≤ Fintype.card β := h ▸ min_le_right _ _
  exact ⟨Fintype.card_pos_iff.mp (by omega), Fintype.card_pos_iff.mp (by omega)⟩

lemma cmiGapSet_le {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} : ∀ t ∈ cmiGapSet d ε, t ≤ log2 d := by
  rintro t ⟨α, β, γ, _, _, _, P, Q, hmin, _, rfl⟩
  obtain ⟨_, _⟩ := card_pos_of_min hd hmin
  have h := cmi_abs_sub_le_log P Q
  rwa [hmin] at h

lemma miGapSet_le {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} : ∀ t ∈ miGapSet d ε, t ≤ log2 d := by
  rintro t ⟨α, β, _, _, P, Q, hmin, _, rfl⟩
  obtain ⟨_, _⟩ := card_pos_of_min hd hmin
  have h := cmi_abs_sub_le_log (withUnit P) (withUnit Q)
  rw [← mutualInfo_eq_withUnit, ← mutualInfo_eq_withUnit, hmin] at h
  exact h

lemma cmiGapSet_nonempty {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 ≤ ε) :
    (cmiGapSet d ε).Nonempty :=
  ⟨_, Fin d, Fin d, Bool, inferInstance, inferInstance, inferInstance, satP hd, satP hd,
    by simp, by rw [tvDistance_self]; exact hε, rfl⟩

lemma miGapSet_nonempty {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 ≤ ε) :
    (miGapSet d ε).Nonempty :=
  ⟨_, Fin d, Fin d, inferInstance, inferInstance, diagUnif d hd, diagUnif d hd,
    by simp, by rw [tvDistance_self]; exact hε, rfl⟩

lemma cmiModulus_le {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 ≤ ε) : cmiModulus d ε ≤ log2 d :=
  csSup_le (cmiGapSet_nonempty hd hε) (cmiGapSet_le hd)

lemma miModulus_le {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 ≤ ε) : miModulus d ε ≤ log2 d :=
  csSup_le (miGapSet_nonempty hd hε) (miGapSet_le hd)

lemma le_cmiModulus {d : ℕ} (hd : 2 ≤ d) {ε t : ℝ} (ht : t ∈ cmiGapSet d ε) :
    t ≤ cmiModulus d ε :=
  le_csSup ⟨_, cmiGapSet_le hd⟩ ht

lemma le_miModulus {d : ℕ} (hd : 2 ≤ d) {ε t : ℝ} (ht : t ∈ miGapSet d ε) :
    t ≤ miModulus d ε :=
  le_csSup ⟨_, miGapSet_le hd⟩ ht

lemma epsCMI_mem {d : ℕ} (hd : 2 ≤ d) : 0 ≤ epsCMI d ∧ epsCMI d ≤ 1 := by
  obtain ⟨_, _, h⟩ := cmi_saturation_attained hd
  rw [← h]
  exact ⟨tvDistance_nonneg _ _, tvDistance_le_one _ _⟩

lemma epsMI_mem {d : ℕ} (hd : 2 ≤ d) : 0 ≤ epsMI d ∧ epsMI d ≤ 1 := by
  obtain ⟨_, _, h⟩ := mi_saturation_attained hd
  rw [← h]
  exact ⟨tvDistance_nonneg _ _, tvDistance_le_one _ _⟩

/-- Above the exact threshold the modulus saturates (attaining pairs). -/
lemma cmiModulus_eq_of_ge {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : epsCMI d ≤ ε) :
    cmiModulus d ε = log2 d := by
  obtain ⟨hP, hQ, htv⟩ := cmi_saturation_attained hd
  have h0 := (epsCMI_mem hd).1
  refine le_antisymm (cmiModulus_le hd (h0.trans hε)) (le_cmiModulus hd ?_)
  refine ⟨Fin d, Fin d, Bool, inferInstance, inferInstance, inferInstance, satP hd, satQ hd,
    by simp, htv ▸ hε, ?_⟩
  rw [hP, hQ, sub_zero, abs_of_nonneg]
  unfold log2
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega)))
    (Real.log_nonneg (by norm_num))

lemma miModulus_eq_of_ge {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : epsMI d ≤ ε) :
    miModulus d ε = log2 d := by
  obtain ⟨hP, hQ, htv⟩ := mi_saturation_attained hd
  have h0 := (epsMI_mem hd).1
  refine le_antisymm (miModulus_le hd (h0.trans hε)) (le_miModulus hd ?_)
  refine ⟨Fin d, Fin d, inferInstance, inferInstance, diagUnif d hd, (sDist hd).prod (sDist hd),
    by simp, htv ▸ hε, ?_⟩
  rw [hP, hQ, sub_zero, abs_of_nonneg]
  unfold log2
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega)))
    (Real.log_nonneg (by norm_num))

end Bounds

section NearExtremizers

/-- A small `η > 0` with `2 (ln 2) η + √(2 (ln 2) η) < δ`. -/
lemma exists_eta {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ 2 * Real.log 2 * η + Real.sqrt (2 * Real.log 2 * η) < δ := by
  have hc : 0 < 2 * Real.log 2 := by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); linarith
  set u := min (δ / 4) (δ ^ 2 / 4) with hu
  have hu0 : 0 < u := lt_min (by positivity) (by positivity)
  refine ⟨u / (2 * Real.log 2), div_pos hu0 hc, ?_⟩
  rw [mul_div_cancel₀ _ hc.ne']
  have h1 : u ≤ δ / 4 := min_le_left _ _
  have h2 : u ≤ δ ^ 2 / 4 := min_le_right _ _
  have h3 : Real.sqrt u ≤ δ / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  linarith

/-- If `0 ≤ a, b ≤ L` and `|a - b| > L - η`, one of `a, b` is `≥ L - η` and the other `≤ η`. -/
lemma near_split {a b L η : ℝ} (ha : 0 ≤ a ∧ a ≤ L) (hb : 0 ≤ b ∧ b ≤ L)
    (h : L - η < |a - b|) : (L - η ≤ a ∧ b ≤ η) ∨ (L - η ≤ b ∧ a ≤ η) := by
  rcases le_total b a with hab | hab
  · rw [abs_of_nonneg (by linarith)] at h
    left; constructor <;> linarith
  · rw [abs_of_nonpos (by linarith)] at h
    right; constructor <;> linarith

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- CMI near-extremizers (`|X| = d`) are at TV distance `≥ ε*_CMI(d) - g(η)`. -/
lemma cmi_near_tv (hd : 2 ≤ Fintype.card α) {η : ℝ} (hη : 0 ≤ η) (P Q : ProbDist (α × β × γ))
    (hP : log2 (Fintype.card α : ℝ) - η ≤ condMutualInfo P) (hQ : condMutualInfo Q ≤ η) :
    epsCMI (Fintype.card α) ≤
      tvDistance P Q + 2 * Real.log 2 * η + Real.sqrt (2 * Real.log 2 * η) := by
  obtain ⟨P', Q', hP', hQ', htv⟩ := stability_classical hd hη P Q hP hQ
  exact (cmi_saturation_converse hd P' Q' hP' hQ').trans htv

lemma map_id_eq {ι : Type*} [Fintype ι] (R : ProbDist ι) : R.map id = R := by
  refine probDist_ext fun a => ?_
  rw [map_pmf_eq_push, push_id]

/-- Dropping a trivial `Z`. -/
lemma mutualInfo_dropUnit (R : ProbDist (α × β × Unit)) :
    mutualInfo (R.map (fun t => (t.1, t.2.1))) = condMutualInfo R := by
  rw [mutualInfo_eq_withUnit]
  congr 1
  unfold withUnit
  rw [map_comp_eq]
  exact map_id_eq R

/-- MI near-extremizers (`|X| = d`, trivial `Z`) are at TV distance `≥ ε*_MI(d) - g(η)`. -/
lemma mi_near_tv (hd : 2 ≤ Fintype.card α) {η : ℝ} (hη : 0 ≤ η) (P Q : ProbDist (α × β × Unit))
    (hP : log2 (Fintype.card α : ℝ) - η ≤ condMutualInfo P) (hQ : condMutualInfo Q ≤ η) :
    epsMI (Fintype.card α) ≤
      tvDistance P Q + 2 * Real.log 2 * η + Real.sqrt (2 * Real.log 2 * η) := by
  obtain ⟨P', Q', hP', hQ', htv⟩ := stability_classical hd hη P Q hP hQ
  have h := mi_saturation_converse hd (P'.map (fun t => (t.1, t.2.1)))
    (Q'.map (fun t => (t.1, t.2.1))) (by rw [mutualInfo_dropUnit, hP'])
    (by rw [mutualInfo_dropUnit, hQ'])
  exact h.trans ((tvDistance_map_le _ P' Q').trans htv)

end NearExtremizers

section Thresholds

/-- Below the exact threshold the CMI modulus stays strictly below `log₂ d`. -/
lemma cmiModulus_lt {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < epsCMI d) :
    cmiModulus d ε < log2 d := by
  refine lt_of_le_of_ne (cmiModulus_le hd hε0) fun heq => ?_
  obtain ⟨η, hη0, hηδ⟩ := exists_eta (sub_pos.mpr hε)
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_lt_csSup (cmiGapSet_nonempty hd hε0)
    (show log2 d - η < cmiModulus d ε by rw [heq]; linarith)
  obtain ⟨α, β, γ, _, _, _, P, Q, hmin, htv, rfl⟩ := ht
  obtain ⟨_, _⟩ := card_pos_of_min hd hmin
  -- both values lie in `[0, log₂ d]`
  have hb : ∀ R : ProbDist (α × β × γ), 0 ≤ condMutualInfo R ∧ condMutualInfo R ≤ log2 d :=
    fun R => by have := cmi_nonneg_le R; rwa [hmin] at this
  -- reduce to `|X| = d`
  have key : ∀ (P Q : ProbDist (α × β × γ)), log2 (d : ℝ) - η ≤ condMutualInfo P →
      condMutualInfo Q ≤ η → tvDistance P Q ≤ ε → False := by
    intro P Q hP hQ htv
    rcases le_total (Fintype.card α) (Fintype.card β) with hab | hab
    · have hα : Fintype.card α = d := by rw [← hmin, min_eq_left hab]
      have := cmi_near_tv (hα ▸ hd) hη0.le P Q (by rw [hα]; exact hP) hQ
      rw [hα] at this
      linarith
    · have hβ : Fintype.card β = d := by rw [← hmin, min_eq_right hab]
      have := cmi_near_tv (α := β) (hβ ▸ hd) hη0.le (swapXY P) (swapXY Q)
        (by rw [hβ, swapXY_cmi]; exact hP) (by rw [swapXY_cmi]; exact hQ)
      rw [hβ] at this
      linarith [swapXY_tv P Q]
  rcases near_split (hb P) (hb Q) hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key P Q h1 h2 htv
  · exact key Q P h1 h2 (by rw [tvDistance_comm]; exact htv)

lemma miModulus_lt {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < epsMI d) :
    miModulus d ε < log2 d := by
  refine lt_of_le_of_ne (miModulus_le hd hε0) fun heq => ?_
  obtain ⟨η, hη0, hηδ⟩ := exists_eta (sub_pos.mpr hε)
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_lt_csSup (miGapSet_nonempty hd hε0)
    (show log2 d - η < miModulus d ε by rw [heq]; linarith)
  obtain ⟨α, β, _, _, P, Q, hmin, htv, rfl⟩ := ht
  obtain ⟨_, _⟩ := card_pos_of_min hd hmin
  have hb : ∀ R : ProbDist (α × β), 0 ≤ mutualInfo R ∧ mutualInfo R ≤ log2 d := fun R => by
    have := cmi_nonneg_le (withUnit R)
    rwa [← mutualInfo_eq_withUnit, hmin] at this
  have key : ∀ (P Q : ProbDist (α × β)), log2 (d : ℝ) - η ≤ mutualInfo P →
      mutualInfo Q ≤ η → tvDistance P Q ≤ ε → False := by
    intro P Q hP hQ htv
    rw [mutualInfo_eq_withUnit] at hP hQ
    have htvU := (tvDistance_withUnit_le P Q).trans htv
    rcases le_total (Fintype.card α) (Fintype.card β) with hab | hab
    · have hα : Fintype.card α = d := by rw [← hmin, min_eq_left hab]
      have := mi_near_tv (hα ▸ hd) hη0.le (withUnit P) (withUnit Q) (by rw [hα]; exact hP) hQ
      rw [hα] at this
      linarith
    · have hβ : Fintype.card β = d := by rw [← hmin, min_eq_right hab]
      have := mi_near_tv (α := β) (hβ ▸ hd) hη0.le (swapXY (withUnit P)) (swapXY (withUnit Q))
        (by rw [hβ, swapXY_cmi]; exact hP) (by rw [swapXY_cmi]; exact hQ)
      rw [hβ] at this
      linarith [swapXY_tv (withUnit P) (withUnit Q)]
  rcases near_split (hb P) (hb Q) hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key P Q h1 h2 htv
  · exact key Q P h1 h2 (by rw [tvDistance_comm]; exact htv)

lemma threshold_set_eq {d : ℕ} {M : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e ∧ e ≤ 1)
    (hge : ∀ ε, e ≤ ε → M ε = log2 d) (hlt : ∀ ε, 0 ≤ ε → ε < e → M ε < log2 d) :
    {ε : ℝ | ε ∈ Set.Icc (0 : ℝ) 1 ∧ M ε = log2 d} = Set.Icc e 1 := by
  ext ε
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨⟨h0, h1⟩, hM⟩
    refine ⟨?_, h1⟩
    by_contra hcon
    push Not at hcon
    exact (hlt ε h0 hcon).ne hM
  · rintro ⟨h0, h1⟩
    exact ⟨⟨he.1.trans h0, h1⟩, hge ε h0⟩

/-- **Theorem 4, Part 1**: `ε*_MI(d) = 1 - m/d - (1 - m/√d)²`, `m = ⌊√d⌋`. -/
theorem epsStarMI_eq {d : ℕ} (hd : 2 ≤ d) : epsStarMI d = epsMI d := by
  unfold epsStarMI
  rw [threshold_set_eq (epsMI_mem hd) (fun ε h => miModulus_eq_of_ge hd h)
    (fun ε h0 h => miModulus_lt hd h0 h)]
  exact csInf_Icc (epsMI_mem hd).2

/-- **Theorem 4, Part 2**: `ε*_CMI(d) = 1 - (d + m² + m)/(d(2m+1))`, `m = ⌊√d⌋`. -/
theorem epsStarCMI_eq {d : ℕ} (hd : 2 ≤ d) : epsStarCMI d = epsCMI d := by
  unfold epsStarCMI
  rw [threshold_set_eq (epsCMI_mem hd) (fun ε h => cmiModulus_eq_of_ge hd h)
    (fun ε h0 h => cmiModulus_lt hd h0 h)]
  exact csInf_Icc (epsCMI_mem hd).2

end Thresholds

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
