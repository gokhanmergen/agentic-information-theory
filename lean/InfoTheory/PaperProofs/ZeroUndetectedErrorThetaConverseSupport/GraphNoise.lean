import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Geometry
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Functional

/-! Upper bounds for the symmetric graph-noise channel. -/

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {V : Type*} [Fintype V] [Nonempty V]

/-- The symmetric noise channel of a regular graph with positive degree. -/
noncomputable def graphNoise (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d)
    (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) : DMC V V := by
  classical
  have hdn : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨fun x y => if x = y then 1 - ε else if G.Adj x y then ε / d else 0, ?_, ?_⟩
  · intro x y
    split_ifs
    · exact sub_nonneg.mpr hε₁.le
    · exact div_nonneg hε.le hdn.le
    · exact le_rfl
  · intro x
    have he (y : V) :
        (if x = y then 1 - ε else if G.Adj x y then ε / d else 0) =
          (if x = y then 1 - ε else 0) + (if G.Adj x y then ε / d else 0) := by
      by_cases h : x = y
      · subst y
        simp
      · simp [h]
    simp_rw [he, Finset.sum_add_distrib]
    rw [show (∑ y : V, if x = y then 1 - ε else 0) = 1 - ε by simp]
    rw [← Finset.sum_filter]
    simp [hreg, nsmul_eq_mul, mul_div_cancel₀ _ hdn.ne']

private theorem positive_graphNoise_iff (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d)
    (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) (x y : V) :
    0 < (graphNoise G d hreg hd ε hε hε₁).trans x y ↔ x = y ∨ G.Adj x y := by
  classical
  change 0 < (if x = y then 1 - ε else if G.Adj x y then ε / (d : ℝ) else 0) ↔ _
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  by_cases h : x = y <;> by_cases h' : G.Adj x y <;>
    simp [h, h', sub_pos.mpr hε₁, div_pos hε hd']

private theorem uniformOutput_thetaBody (W : DMC V V) :
    InThetaBody (compatGraph W)ᶜ (fun _ => (Fintype.card V : ℝ)⁻¹) := by
  have hN : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let Q : ProbDist V := ⟨fun _ => _, fun _ => inv_nonneg.mpr hN.le,
    by simp [nsmul_eq_mul, hN.ne']⟩
  exact outputLaw_thetaBody W Q

private theorem graphNoise_rowCost (W : DMC V V) (G : SimpleGraph V) (d : ℕ) (ε : ℝ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d)
    (hd : 0 < d) (hε : 0 < ε) (hε₁ : ε < 1)
    (hW : W = graphNoise G d hreg hd ε hε hε₁)
    (w : Supp W → ℝ) (a b : ℝ)
    (hw : ∀ p, w p = if p.val.1 = p.val.2 then a else b) (x : V) :
    rowCost W w x = (1 - ε) * log2 ((1 - ε) / a) + ε * log2 ((ε / d) / b) := by
  classical
  subst W
  let W := graphNoise G d hreg hd ε hε hε₁
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have he (y : V) : W.trans x y * logLikelihood W w x y =
      (if x = y then (1 - ε) * log2 ((1 - ε) / a) else 0) +
      (if G.Adj x y then (ε / d) * log2 ((ε / d) / b) else 0) := by
    by_cases h : x = y
    · subst y
      have hp := (positive_graphNoise_iff G d hreg hd ε hε hε₁ x x).mpr (Or.inl rfl)
      unfold logLikelihood
      rw [supportWeight_of_pos w hp, hw]
      simp [W, graphNoise]
    · by_cases ha : G.Adj x y
      · have hp := (positive_graphNoise_iff G d hreg hd ε hε hε₁ x y).mpr (Or.inr ha)
        unfold logLikelihood
        rw [supportWeight_of_pos w hp, hw]
        simp [W, graphNoise, h, ha]
      · simp [logLikelihood, W, graphNoise, h, ha]
  change ∑ y, W.trans x y * logLikelihood W w x y = _
  simp_rw [he, Finset.sum_add_distrib]
  rw [show (∑ y : V, if x = y then (1 - ε) * log2 ((1 - ε) / a) else 0) =
    (1 - ε) * log2 ((1 - ε) / a) by simp]
  rw [← Finset.sum_filter]
  simp [hreg, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hd'.ne']

/-- The linear branch of the general regular graph-noise bound. -/
theorem graphNoise_thetaCirc_le_linear (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d)
    (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (hsmall : ε ≤ 1 - lovaszTheta G / (Fintype.card V : ℝ)) :
    thetaCirc (graphNoise G d hreg hd ε hε hε₁) ≤
      (1 - ε) * log2 (lovaszTheta G) + ε * log2 (((Fintype.card V : ℝ) - lovaszTheta G) / d) := by
  classical
  let W := graphNoise G d hreg hd ε hε hε₁
  let N : ℝ := Fintype.card V
  let T := lovaszTheta G
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hNT : T < N := by
    have h := (div_lt_one hN).mp (by linarith : T / N < 1)
    exact h
  obtain ⟨s, hs, hsG, hTs, _⟩ := lovaszTheta_constant G
  change T = s⁻¹ at hTs
  have hT : 0 < T := hTs ▸ inv_pos.mpr hs
  let γ := (N * ε) / (N - T)
  have hγ : 0 < γ := div_pos (mul_pos hN hε) (sub_pos.mpr hNT)
  have hγ₁ : γ ≤ 1 := by
    apply (div_le_one (sub_pos.mpr hNT)).mpr
    have he := (le_div_iff₀ hN).mp (show ε ≤ (N - T) / N by
      rwa [sub_div, div_self hN.ne'])
    simpa [mul_comm] using he
  let z (p : Supp W) : ℝ := if p.val.1 = p.val.2 then s else 0
  have hz : InThetaBody (compatGraph W)ᶜ z := by
    refine thetaBody_extend (G := Gᶜ) (H := (compatGraph W)ᶜ)
      (fun p : Supp W => p.val.1 = p.val.2) (fun p => p.val.1) ?_ hsG
    intro p q hp hp' hq'
    change p ≠ q ∧ ¬ (compatGraph W).Adj p q at hp
    refine ⟨fun h => hp.1 (Subtype.ext (Prod.ext h (hp'.symm.trans (h.trans hq')))), ?_⟩
    intro hadj
    exact hp.2 ⟨G.ne_of_adj hadj,
      (positive_graphNoise_iff G d hreg hd ε hε hε₁ _ _).mpr (Or.inr (hq' ▸ hadj)),
      (positive_graphNoise_iff G d hreg hd ε hε hε₁ _ _).mpr (Or.inr (hp' ▸ G.adj_symm hadj))⟩
  let w : Supp W → ℝ := (1 - γ) • z + γ • (fun _ => N⁻¹)
  have hw : InThetaBody (compatGraph W)ᶜ w :=
    (thetaBody_convex (compatGraph W)ᶜ) hz (uniformOutput_thetaBody W)
      (sub_nonneg.mpr hγ₁) hγ.le (by ring)
  have hq₁ : γ * N⁻¹ = ε / (N - T) := by
    dsimp [γ]
    field_simp [hN.ne', (sub_pos.mpr hNT).ne']
  have hs' : s = T⁻¹ := by rw [hTs, inv_inv]
  have hq₀ : (1 - γ) * s + γ * N⁻¹ = (1 - ε) / T := by
    rw [hq₁, hs']
    dsimp [γ]
    field_simp [(sub_pos.mpr hNT).ne', hT.ne']
    ring
  have he (p : Supp W) : w p = if p.val.1 = p.val.2 then (1 - ε) / T else ε / (N - T) := by
    change (1 - γ) * z p + γ * N⁻¹ = _
    by_cases h : p.val.1 = p.val.2
    · simpa only [z, if_pos h] using hq₀
    · simp [z, h, hq₁]
  have hwp (p : Supp W) : 0 < w p := by
    rw [he]
    split_ifs
    · exact div_pos (sub_pos.mpr hε₁) hT
    · exact div_pos hε (sub_pos.mpr hNT)
  apply (thetaCirc_le_witnessCost W hw hwp).trans
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  rw [graphNoise_rowCost W G d ε hreg hd hε hε₁ rfl w _ _ he x]
  have he₁ : (1 - ε) / ((1 - ε) / T) = T := by
    field_simp [(sub_pos.mpr hε₁).ne', hT.ne']
  have he₂ : (ε / d) / (ε / (N - T)) = (N - T) / d := by
    field_simp [hε.ne', hd'.ne', (sub_pos.mpr hNT).ne']
  simp [he₁, he₂, N, T]


/-- The uniform output law certifies the high-noise branch. -/
theorem graphNoise_thetaCirc_le_uniform (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d)
    (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
    thetaCirc (graphNoise G d hreg hd ε hε hε₁) ≤
      log2 (Fintype.card V) - binaryEntropy ε - ε * log2 (d : ℝ) := by
  classical
  let W := graphNoise G d hreg hd ε hε hε₁
  let N : ℝ := Fintype.card V
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let w : Supp W → ℝ := fun _ => N⁻¹
  have hw : InThetaBody (compatGraph W)ᶜ w := uniformOutput_thetaBody W
  have he (p : Supp W) : w p = if p.val.1 = p.val.2 then N⁻¹ else N⁻¹ := by simp [w]
  apply (thetaCirc_le_witnessCost W hw (fun _ => inv_pos.mpr hN)).trans
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  rw [graphNoise_rowCost W G d ε hreg hd hε hε₁ rfl w _ _ he x]
  have hε' := sub_pos.mpr hε₁
  simp only [binaryEntropy, negPLogP, if_neg hε.not_ge, if_neg hε'.not_ge, log2]
  change _ ≤ Real.log N / Real.log 2 - _ - _
  rw [div_inv_eq_mul, div_inv_eq_mul,
    Real.log_mul hε'.ne' hN.ne', Real.log_mul (div_pos hε hd').ne' hN.ne',
    Real.log_div hε.ne' hd'.ne']
  ring_nf
  exact le_rfl

/-- The linear branch is strictly below the noise-free value when theta
exceeds the number of vertices divided by the closed-neighborhood size. -/
theorem graphNoise_thetaCirc_lt_log_theta (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d)
    (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (hsmall : ε ≤ 1 - lovaszTheta G / (Fintype.card V : ℝ))
    (hgap : (Fintype.card V : ℝ) / (d + 1) < lovaszTheta G) :
    thetaCirc (graphNoise G d hreg hd ε hε hε₁) < log2 (lovaszTheta G) := by
  let N : ℝ := Fintype.card V
  let T := lovaszTheta G
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hNT : T < N := (div_lt_one hN).mp (by linarith : T / N < 1)
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hratio : (N - T) / d < T := by
    rw [div_lt_iff₀ hd']
    have hg := (div_lt_iff₀ (show (0 : ℝ) < d + 1 by positivity)).mp hgap
    linarith
  have hlog : log2 ((N - T) / d) < log2 T := by
    unfold log2
    exact div_lt_div_of_pos_right (Real.log_lt_log (div_pos (sub_pos.mpr hNT) hd') hratio)
      (Real.log_pos (by norm_num))
  have h := graphNoise_thetaCirc_le_linear G d hreg hd ε hε hε₁ hsmall
  exact h.trans_lt (by nlinarith)

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
