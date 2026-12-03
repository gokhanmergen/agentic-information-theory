import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.KernelBound

/-! Single-letter and time-shared CF ceilings of Theorem 1. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Known.Certificates.PrimitiveRelayChannelBsc
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

set_option maxHeartbeats 1500000

noncomputable def cfSlope (p : ℝ) : ℝ := (1 - 2*p)^2 / (1 + (1 - 2*p)^2)

/-- Bound the centered CF Lagrangian by averaging the bound on the Bernoulli-posterior
kernel. The inequality includes deterministic input distributions. -/
lemma cf_weighted_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (kU : ℕ) (Px : ProbDist Bool) (Q : DMC Bool (Fin kU)) {L : ℝ} (hL : 0 ≤ L)
    (hKernel : 0 < Px.pmf true → Px.pmf true < 1 → ∀ θ ∈ Set.Icc (0 : ℝ) 1, cfGnat p (Px.pmf true) θ ≤ Real.log 2 * L) :
    let J := cfJoint p hp0.le (by linarith) Px Q
    let b1 := mutualInfo (J.map (fun t => (t.1, (t.2.1.1, t.2.2))))
    let b2 := mutualInfo (J.map (fun t => (t.1, t.2.1.1))) -
              condMutualInfo (J.map (fun t => (t.2.2, t.2.1.2, (t.1, t.2.1.1))))
    (1 - cfSlope p) * b1 + cfSlope p * b2 ≤
      binaryEntropy (p + (1 - 2*p) * Px.pmf true) - binaryEntropy p + L := by
  classical
  dsimp only [cfSlope]
  have hp1_le : p ≤ 1 := by linarith
  set J := cfJoint p hp0.le hp1_le Px Q
  set PXYU := J.map (fun t => (t.1, (t.2.1.1, t.2.2)))
  set PXY := J.map (fun t => (t.1, t.2.1.1))
  set PUYrXY := J.map (fun t => (t.2.2, t.2.1.2, (t.1, t.2.1.1)))
  set PXU := J.map (fun t => (t.1, t.2.2))
  set PYU := J.map (fun t => (t.2.1.1, t.2.2))
  set PYrU := J.map (fun t => (t.2.1.2, t.2.2))
  set PU := J.map (fun t => t.2.2)
  set b1 := mutualInfo PXYU
  set b2 := mutualInfo PXY - condMutualInfo PUYrXY
  set k : ℝ := 1 - 2 * p
  set s : ℝ := k ^ 2 / (1 + k ^ 2)
  have hk_pos : 0 < k := by dsimp [k]; linarith
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := by dsimp [s]; rw [div_le_one (by positivity)]; linarith
  set π : ℝ := Px.pmf true
  have hPx_false : Px.pmf false = 1 - π := by
    have hsum := Px.sum_one; rw [Fintype.sum_bool] at hsum; dsimp [π]; linarith
  have hπ0_le : 0 ≤ π := Px.nonneg true
  have hπ1_le : π ≤ 1 := by linarith [Px.nonneg false]
  by_cases hπ_bdry : π = 0 ∨ π = 1
  · have hHX0 : shannonEntropy Px = 0 := by
      unfold shannonEntropy
      rw [Fintype.sum_bool, hPx_false]
      rcases hπ_bdry with h | h <;> simp [π, h, negPLogP, log2]
    have hb1_le : b1 ≤ 0 := by
      have h := mutualInfo_le_entropy_fst PXYU
      rw [map_fst_eq, cfJoint_map_x hp0.le hp1_le Px Q, hHX0] at h
      exact h
    have hb2_le : b2 ≤ 0 := by
      have h := mutualInfo_le_entropy_fst PXY
      rw [map_fst_eq, cfJoint_map_x hp0.le hp1_le Px Q, hHX0] at h
      exact sub_nonpos.mpr (h.trans (condMutualInfo_nonneg _))
    change (1 - s) * b1 + s * b2 ≤ binaryEntropy (p + k * π) - binaryEntropy p + L
    have hm : binaryEntropy (p + k * π) = binaryEntropy p := by
      rcases hπ_bdry with h | h
      · simp [h]
      · rw [h, show p + k * 1 = 1 - p by dsimp [k]; ring]
        unfold binaryEntropy
        rw [show 1 - (1 - p) = p by ring, add_comm]
    rw [hm, sub_self, zero_add]
    exact (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) hb1_le)
      (mul_nonpos_of_nonneg_of_nonpos hs0 hb2_le)).trans hL
  · push Not at hπ_bdry
    have hπ0 : 0 < π := lt_of_le_of_ne hπ0_le (Ne.symm hπ_bdry.1)
    have hπ1 : π < 1 := lt_of_le_of_ne hπ1_le hπ_bdry.2
    change (1 - s) * b1 + s * b2 ≤ binaryEntropy (p + k * π) - binaryEntropy p + L
    set μ : ℝ := p + k * π
    have hμ0 : 0 < μ := by dsimp [μ, k]; nlinarith
    have hμ1 : μ < 1 := by dsimp [μ, k]; nlinarith
    have hPXYU_fst : PXYU.fst = Px := by rw [map_fst_eq]; exact cfJoint_map_x hp0.le hp1_le Px Q
    have hPXY_fst : PXY.fst = Px := by rw [map_fst_eq]; exact cfJoint_map_x hp0.le hp1_le Px Q
    have hPXYU_snd : PXYU.snd = PYU := map_snd_eq J _ _
    have hPYrU_snd : PYrU.snd = PU := map_snd_eq J _ _
    have hPXU_snd : PXU.snd = PU := map_snd_eq J _ _
    have hPYU_snd : PYU.snd = PU := map_snd_eq J _ _
    have hH_Y : shannonEntropy PXY.snd = binaryEntropy μ := by
      rw [map_snd_eq]
      unfold shannonEntropy binaryEntropy
      rw [Fintype.sum_bool, cfJoint_map_y_pmf hp0.le hp1_le Px Q false,
          cfJoint_map_y_pmf hp0.le hp1_le Px Q true]
      simp [μ, k, π]
    have hH_Yr : shannonEntropy PYrU.fst = binaryEntropy μ := by
      rw [map_fst_eq]
      unfold shannonEntropy binaryEntropy
      rw [Fintype.sum_bool, cfJoint_map_yr_pmf hp0.le hp1_le Px Q false,
          cfJoint_map_yr_pmf hp0.le hp1_le Px Q true]
      simp [μ, k, π]
    have hH_X : shannonEntropy Px = binaryEntropy π := by
      unfold shannonEntropy binaryEntropy
      rw [Fintype.sum_bool, hPx_false]
    have hH_UXY : shannonEntropy (PUYrXY.map (fun t => (t.1, t.2.2))) = shannonEntropy PXYU := by
      let e : Fin kU × (Bool × Bool) ≃ Bool × (Bool × Fin kU) :=
        { toFun := fun t => (t.2.1, (t.2.2, t.1))
          invFun := fun s => (s.2.2, (s.1, s.2.1))
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      rw [← shannonEntropy_map_equiv e]
      congr 1
      refine probDist_ext fun _ => ?_
      rw [map_comp_eq, map_comp_eq]
      rfl
    have hH_PXY_eq : shannonEntropy (PUYrXY.map (fun t => t.2.2)) = shannonEntropy PXY := by
      congr 1
      refine probDist_ext fun _ => ?_
      rw [map_comp_eq]
      rfl
    have hMarkov := cfJoint_markov_Q hp0.le hp1_le Px Q
    have hH_PXYU := cfJoint_H_PXYU hp0.le hp1_le Px Q
    have hcomb_eq :
        (1 - s) * b1 + s * b2 =
          binaryEntropy π - binaryEntropy p +
            (1 - s) * (shannonEntropy PYU - shannonEntropy PU) +
            s * (shannonEntropy PYrU - shannonEntropy PU) -
            (shannonEntropy PXU - shannonEntropy PU) := by
      have hb1_def :
          b1 = shannonEntropy Px + shannonEntropy PYU - (shannonEntropy PXU + binaryEntropy p) := by
        dsimp only [b1]
        unfold mutualInfo
        rw [hPXYU_fst, hPXYU_snd, hH_PXYU]
      have hb2_def :
          b2 =
            shannonEntropy Px + shannonEntropy PYrU - (shannonEntropy PXU + binaryEntropy p) := by
        dsimp only [b2]
        unfold mutualInfo condMutualInfo
        dsimp only
        rw [hPXY_fst, hH_UXY, hH_PXY_eq, hH_PXYU]
        linarith [hMarkov, hH_Y, hH_Yr]
      rw [hb1_def, hb2_def, hH_X]
      ring
    -- Conditional distributions given `U = u`
    let r₀ : ℝ := π * p / (1 - μ)
    let r₁ : ℝ := π * (1 - p) / μ
    let θ : Fin kU → ℝ := fun u => if PU.pmf u = 0 then μ else PYrU.pmf (true, u) / PU.pmf u
    let xθ : Fin kU → ℝ := fun u => (1 - θ u) * r₀ + θ u * r₁
    let yθ : Fin kU → ℝ := fun u => p + k * xθ u
    have hPYrU_pmf : ∀ (yr : Bool) (u : Fin kU),
        PYrU.pmf (yr, u) = (if yr then μ else 1 - μ) * Q.trans yr u := fun yr u =>
      cfJoint_map_yru_pmf hp0.le hp1_le Px Q yr u
    have hPU_pmf : ∀ u : Fin kU, PU.pmf u = (1 - μ) * Q.trans false u + μ * Q.trans true u := fun u => by
      rw [← hPYrU_snd]
      simp only [ProbDist.snd, Fintype.sum_bool, hPYrU_pmf]
      simp [add_comm]
    have hθ_bounds : ∀ u : Fin kU, 0 ≤ θ u ∧ θ u ≤ 1 := fun u => by
      dsimp only [θ]
      by_cases hpu : PU.pmf u = 0
      · rw [ite_eq_left hpu]; exact ⟨hμ0.le, hμ1.le⟩
      · rw [ite_eq_right hpu]
        have hpu_pos : 0 < PU.pmf u := lt_of_le_of_ne (PU.nonneg u) (Ne.symm hpu)
        constructor
        · exact div_nonneg (PYrU.nonneg (true, u)) hpu_pos.le
        · rw [div_le_one hpu_pos, hPYrU_pmf true u, hPU_pmf u]
          have : 0 ≤ (1 - μ) * Q.trans false u := mul_nonneg (by linarith) (Q.nonneg false u)
          simp; linarith
    have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
    have hr₁_lt1 : r₁ < 1 := by
      dsimp [r₁]; rw [div_lt_one hμ0]; dsimp [μ, k]; nlinarith
    have hr₀_le_r₁ : r₀ ≤ r₁ := by
      dsimp [r₀, r₁]; rw [div_le_div_iff₀ (by linarith) hμ0]
      have hdiff : π * (1 - p) * (1 - μ) - π * p * μ = π * (1 - π) * k := by dsimp [μ, k]; ring
      have hpos : 0 < π * (1 - π) * k := mul_pos (mul_pos hπ0 (by linarith)) hk_pos
      linarith
    have hxθ_bounds : ∀ u : Fin kU, 0 ≤ xθ u ∧ xθ u ≤ 1 := fun u => by
      obtain ⟨h0, h1⟩ := hθ_bounds u
      have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hr₀_pos hr₀_le_r₁
      have hr₀_lt1 : r₀ < 1 := lt_of_le_of_lt hr₀_le_r₁ hr₁_lt1
      constructor
      · exact add_nonneg (mul_nonneg (by linarith) hr₀_pos.le) (mul_nonneg h0 hr₁_pos.le)
      · have hle1 : (1 - θ u) * r₀ ≤ (1 - θ u) * 1 :=
          mul_le_mul_of_nonneg_left hr₀_lt1.le (by linarith)
        have hle2 : θ u * r₁ ≤ θ u * 1 := mul_le_mul_of_nonneg_left hr₁_lt1.le h0
        dsimp only [xθ]
        linarith
    have hyθ_bounds : ∀ u : Fin kU, 0 ≤ yθ u ∧ yθ u ≤ 1 := fun u => by
      obtain ⟨h0, h1⟩ := hxθ_bounds u
      constructor
      · exact add_nonneg hp0.le (mul_nonneg hk_pos.le h0)
      · have hle : k * xθ u ≤ k * 1 := mul_le_mul_of_nonneg_left h1 hk_pos.le
        dsimp only [yθ, k] at hle ⊢
        linarith
    have hPYrU_true : ∀ u, PYrU.pmf (true, u) = PYrU.snd.pmf u * θ u := fun u => by
      rw [hPYrU_snd]
      dsimp only [θ]
      by_cases hpu : PU.pmf u = 0
      · rw [ite_eq_left hpu, hpu, zero_mul]
        have h0 := hPU_pmf u
        rw [hpu] at h0
        have h1 : 0 ≤ (1 - μ) * Q.trans false u := mul_nonneg (by linarith) (Q.nonneg false u)
        have h2 : 0 ≤ μ * Q.trans true u := mul_nonneg hμ0.le (Q.nonneg true u)
        have h3 : PYrU.pmf (true, u) = μ * Q.trans true u := by
          rw [hPYrU_pmf true u]; simp
        linarith
      · rw [ite_eq_right hpu, mul_div_cancel₀ _ hpu]
    have hPYrU_false : ∀ u, PYrU.pmf (false, u) = PYrU.snd.pmf u * (1 - θ u) := fun u => by
      have hsum : PYrU.pmf (true, u) + PYrU.pmf (false, u) = PYrU.snd.pmf u := by
        simp [ProbDist.snd]
      linarith [hPYrU_true u]
    have hPXU_true : ∀ u, PXU.pmf (true, u) = PXU.snd.pmf u * xθ u := fun u => by
      rw [hPXU_snd, cfJoint_map_xu_pmf hp0.le hp1_le Px Q true u]
      have h3 : PU.pmf u * (1 - θ u) = (1 - μ) * Q.trans false u := by
        have h := hPYrU_false u
        rw [hPYrU_snd, hPYrU_pmf false u] at h
        simpa using h.symm
      have h4 : PU.pmf u * θ u = μ * Q.trans true u := by
        have h := hPYrU_true u
        rw [hPYrU_snd, hPYrU_pmf true u] at h
        simpa using h.symm
      have hQ0 : Q.trans false u = PU.pmf u * (1 - θ u) / (1 - μ) := by
        field_simp [(show 1 - μ ≠ 0 by linarith)]; linarith
      have hQ1 : Q.trans true u = PU.pmf u * θ u / μ := by
        field_simp [hμ0.ne']; linarith
      dsimp only [xθ, r₀, r₁]
      simp only [Bool.true_eq_false, ↓reduceIte]
      rw [hQ0, hQ1]
      change π * (p * (PU.pmf u * (1 - θ u) / (1 - μ)) + (1 - p) * (PU.pmf u * θ u / μ)) =
        PU.pmf u * ((1 - θ u) * (π * p / (1 - μ)) + θ u * (π * (1 - p) / μ))
      field_simp [(show 1 - μ ≠ 0 by linarith), hμ0.ne']
    have hPXU_false : ∀ u, PXU.pmf (false, u) = PXU.snd.pmf u * (1 - xθ u) := fun u => by
      have hsum : PXU.pmf (true, u) + PXU.pmf (false, u) = PXU.snd.pmf u := by
        simp [ProbDist.snd]
      linarith [hPXU_true u]
    have hPYU_true : ∀ u, PYU.pmf (true, u) = PYU.snd.pmf u * yθ u := fun u => by
      rw [cfJoint_map_yu_pmf hp0.le hp1_le Px Q u, hPXU_false u, hPXU_true u, hPXU_snd, hPYU_snd]
      dsimp [yθ, k]
      ring
    have hPYU_false : ∀ u, PYU.pmf (false, u) = PYU.snd.pmf u * (1 - yθ u) := fun u => by
      have hsum : PYU.pmf (true, u) + PYU.pmf (false, u) = PYU.snd.pmf u := by
        simp [ProbDist.snd]
      linarith [hPYU_true u]
    have hmean_θ : ∑ u : Fin kU, PU.pmf u * θ u = μ := by
      have h1 : ∀ u, PU.pmf u * θ u = PYrU.pmf (true, u) := fun u => by
        rw [← hPYrU_snd, hPYrU_true u]
      simp_rw [h1]
      change PYrU.fst.pmf true = μ
      rw [map_fst_eq, cfJoint_map_yr_pmf hp0.le hp1_le Px Q true]
      simp [μ, k, π]
    have hmean_xθ : ∑ u : Fin kU, PU.pmf u * xθ u = π := by
      have h1 : ∀ u, PU.pmf u * xθ u = PXU.pmf (true, u) := fun u => by
        rw [← hPXU_snd, hPXU_true u]
      simp_rw [h1]
      change PXU.fst.pmf true = π
      rw [map_fst_eq, cfJoint_map_x hp0.le hp1_le Px Q]
    have hmean_yθ : ∑ u : Fin kU, PU.pmf u * yθ u = μ := by
      have : ∑ u : Fin kU, PU.pmf u * yθ u =
          p * (∑ u : Fin kU, PU.pmf u) + k * (∑ u : Fin kU, PU.pmf u * xθ u) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => by dsimp [yθ]; ring
      rw [this, PU.sum_one, hmean_xθ]
      dsimp [μ]; ring
    have hHYrU := shannonEntropy_bool_pair_sub PYrU θ (fun u => (hθ_bounds u).1)
      (fun u => (hθ_bounds u).2) hPYrU_true hPYrU_false
    have hHXU := shannonEntropy_bool_pair_sub PXU xθ (fun u => (hxθ_bounds u).1)
      (fun u => (hxθ_bounds u).2) hPXU_true hPXU_false
    have hHYU := shannonEntropy_bool_pair_sub PYU yθ (fun u => (hyθ_bounds u).1)
      (fun u => (hyθ_bounds u).2) hPYU_true hPYU_false
    rw [hPYrU_snd] at hHYrU
    rw [hPXU_snd] at hHXU
    rw [hPYU_snd] at hHYU
    have hkl_x := binaryEntropy_sub_weighted_eq_klNat PU.pmf xθ π PU.sum_one
      (fun u => (hxθ_bounds u).1) (fun u => (hxθ_bounds u).2) hπ0 hπ1 hmean_xθ
    have hkl_y := binaryEntropy_sub_weighted_eq_klNat PU.pmf yθ μ PU.sum_one
      (fun u => (hyθ_bounds u).1) (fun u => (hyθ_bounds u).2) hμ0 hμ1 hmean_yθ
    have hkl_θ := binaryEntropy_sub_weighted_eq_klNat PU.pmf θ μ PU.sum_one
      (fun u => (hθ_bounds u).1) (fun u => (hθ_bounds u).2) hμ0 hμ1 hmean_θ
    have hfinal_id :
        (1 - s) * b1 + s * b2 =
          (binaryEntropy μ - binaryEntropy p) +
          (1 / Real.log 2) * ∑ u : Fin kU, PU.pmf u * cfGnat p π (θ u) := by
      have hGsum :
          ∑ u : Fin kU, PU.pmf u * cfGnat p π (θ u) =
            (∑ u : Fin kU, PU.pmf u * klNat (xθ u) π) -
            (1 - s) * (∑ u : Fin kU, PU.pmf u * klNat (yθ u) μ) -
            s * (∑ u : Fin kU, PU.pmf u * klNat (θ u) μ) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => by
          unfold cfGnat; dsimp only [xθ, yθ, r₀, r₁, μ, s, k]; ring
      rw [hcomb_eq, hHYU, hHYrU, hHXU, hGsum]
      have hdist :
          (1 / Real.log 2) *
            ((∑ u : Fin kU, PU.pmf u * klNat (xθ u) π) -
              (1 - s) * (∑ u : Fin kU, PU.pmf u * klNat (yθ u) μ) -
              s * (∑ u : Fin kU, PU.pmf u * klNat (θ u) μ)) =
          ((1 / Real.log 2) * ∑ u : Fin kU, PU.pmf u * klNat (xθ u) π) -
          (1 - s) * ((1 / Real.log 2) * ∑ u : Fin kU, PU.pmf u * klNat (yθ u) μ) -
          s * ((1 / Real.log 2) * ∑ u : Fin kU, PU.pmf u * klNat (θ u) μ) := by
        ring
      rw [hdist, ← hkl_x, ← hkl_y, ← hkl_θ]
      ring
    rw [hfinal_id]
    have hG : ∑ u : Fin kU, PU.pmf u * cfGnat p π (θ u) ≤ Real.log 2 * L := by
      calc
        _ ≤ ∑ u : Fin kU, PU.pmf u * (Real.log 2 * L) :=
          Finset.sum_le_sum fun u _ =>
            mul_le_mul_of_nonneg_left (hKernel hπ0 hπ1 (θ u) (hθ_bounds u)) (PU.nonneg u)
        _ = _ := by rw [← Finset.sum_mul, PU.sum_one, one_mul]
    have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hDiv : (1 / Real.log 2) * ∑ u : Fin kU, PU.pmf u * cfGnat p π (θ u) ≤ L := by
      rw [one_div_mul_eq_div, div_le_iff₀ hlog]
      rwa [mul_comm]
    linarith

/-- Universal bound on the affine combination of the two single-letter CF branches,
with the pipe rate zeroed out in the second branch. -/
lemma cf_weighted_ceiling {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (kU : ℕ) (Px : ProbDist Bool) (Q : DMC Bool (Fin kU)) :
    let J := cfJoint p hp0.le (by linarith) Px Q
    let b1 := mutualInfo (J.map (fun t => (t.1, (t.2.1.1, t.2.2))))
    let b2 := mutualInfo (J.map (fun t => (t.1, t.2.1.1))) -
              condMutualInfo (J.map (fun t => (t.2.2, t.2.1.2, (t.1, t.2.1.1))))
    (1 - cfSlope p) * b1 + cfSlope p * b2 ≤ 1 - binaryEntropy p := by
  let μ := p + (1 - 2*p) * Px.pmf true
  have hπ0 := Px.nonneg true
  have hπ1 : Px.pmf true ≤ 1 := by
    have hsum := Px.sum_one
    rw [Fintype.sum_bool] at hsum
    linarith only [hsum, Px.nonneg false]
  have hk0 : 0 < 1 - 2 * p := by linarith only [hp1]
  have hμ0 : 0 < μ := add_pos_of_pos_of_nonneg hp0 (mul_nonneg hk0.le hπ0)
  have hμ1 : μ < 1 := by
    dsimp [μ]
    nlinarith only [hp0, mul_nonneg hk0.le (sub_nonneg.mpr hπ1)]
  have hslack : 0 ≤ 1 - binaryEntropy μ :=
    sub_nonneg.mpr (binaryEntropy_le_one hμ0.le hμ1.le)
  have h := cf_weighted_bound hp0 hp1 kU Px Q hslack
    (fun hπ0' hπ1' θ hθ => cfGnat_le_entropy_slack hp0 hp1 hπ0' hπ1' hθ.1 hθ.2)
  dsimp only at h ⊢
  linarith only [h]

/-- Every single-letter CF test satisfies the universal linear upper bound. -/
theorem cf_single_letter_le_universal_tangent {p R₀ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (kU : ℕ) (Px : ProbDist Bool) (Q : DMC Bool (Fin kU)) :
    let J := cfJoint p hp0.le (by linarith) Px Q
    let b1 := mutualInfo (J.map (fun t => (t.1, (t.2.1.1, t.2.2))))
    let b2 := mutualInfo (J.map (fun t => (t.1, t.2.1.1))) + R₀ -
              condMutualInfo (J.map (fun t => (t.2.2, t.2.1.2, (t.1, t.2.1.1))))
    min b1 b2 ≤ 1 - binaryEntropy p + cfSlope p * R₀ := by
  dsimp only
  set J := cfJoint p hp0.le (by linarith) Px Q
  set b1 := mutualInfo (J.map (fun t => (t.1, (t.2.1.1, t.2.2))))
  set direct := mutualInfo (J.map (fun t => (t.1, t.2.1.1)))
  set penalty := condMutualInfo (J.map (fun t => (t.2.2, t.2.1.2, (t.1, t.2.1.1))))
  set b2 := direct + R₀ - penalty
  set s := cfSlope p
  have hs0 : 0 ≤ s := by unfold s cfSlope; positivity
  have hs1 : s ≤ 1 := by
    unfold s cfSlope
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hmin := add_le_add (mul_le_mul_of_nonneg_left (min_le_left b1 b2) (sub_nonneg.mpr hs1))
    (mul_le_mul_of_nonneg_left (min_le_right b1 b2) hs0)
  have h := cf_weighted_ceiling hp0 hp1 kU Px Q
  change (1 - s) * b1 + s * (direct - penalty) ≤ 1 - binaryEntropy p at h
  change min b1 b2 ≤ 1 - binaryEntropy p + s * R₀
  dsimp only [b2] at hmin ⊢
  linarith only [hmin, h]

/-- The upper bound on the single-letter CF rate in Theorem 1(c), on the full
crossover interval. -/
theorem cfRate_le_universal_tangent {p R₀ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    primitiveBscCFRate p p hp0.le (by linarith) hp0.le (by linarith) R₀ ≤
      1 - binaryEntropy p + cfSlope p * R₀ := by
  unfold primitiveBscCFRate
  refine csSup_le ⟨_, 1, ProbDist.uniform, trivialTest Bool, rfl⟩ fun r hr => ?_
  obtain ⟨kU, Px, Q, rfl⟩ := hr
  exact cf_single_letter_le_universal_tangent hp0 hp1 kU Px Q

/-- The upper bound on time-shared CF in Theorem 1(c), on the full crossover interval. -/
theorem timeSharedCf_le_universal_tangent {p R₀ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR₀ : 0 ≤ R₀) :
    primitiveBscCFRateConcave p p hp0.le (by linarith) hp0.le (by linarith) R₀ ≤
      1 - binaryEntropy p + cfSlope p * R₀ := by
  unfold primitiveBscCFRateConcave
  set s := cfSlope p
  have hs0 : 0 ≤ s := by unfold s cfSlope; positivity
  refine csSup_le
    ⟨_, 1, fun _ => 1, fun _ => R₀, fun _ => zero_le_one, by simp, fun _ => hR₀, by simp, rfl⟩
    fun r hr => ?_
  obtain ⟨m, w, Rs, hw0, hw1, hRs0, hsum, rfl⟩ := hr
  calc ∑ i : Fin m, w i * primitiveBscCFRate p p hp0.le (by linarith) hp0.le (by linarith) (Rs i)
    _ ≤ ∑ i : Fin m, w i * (1 - binaryEntropy p + s * Rs i) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (cfRate_le_universal_tangent hp0 hp1) (hw0 i)
    _ = (∑ i : Fin m, w i) * (1 - binaryEntropy p) + s * (∑ i : Fin m, w i * Rs i) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 1 * (1 - binaryEntropy p) + s * R₀ := by
        rw [hw1]
        linarith [mul_le_mul_of_nonneg_left hsum hs0]
    _ = 1 - binaryEntropy p + s * R₀ := by ring

/-- Both rate inequalities in Theorem 1(c). A single test is the one-point
time-sharing mixture, and the universal affine ceiling passes to all mixtures. -/
theorem cf_rates_universal_ceiling {p R₀ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR₀ : 0 ≤ R₀) :
    let raw := primitiveBscCFRate p p hp0.le (by linarith) hp0.le (by linarith)
    let shared := primitiveBscCFRateConcave p p hp0.le (by linarith) hp0.le (by linarith) R₀
    raw R₀ ≤ shared ∧ shared ≤ 1 - binaryEntropy p + cfSlope p * R₀ := by
  refine ⟨?_, timeSharedCf_le_universal_tangent hp0 hp1 hR₀⟩
  unfold primitiveBscCFRateConcave
  refine le_csSup ?_ ⟨1, fun _ => 1, fun _ => R₀, fun _ => zero_le_one, by simp,
    fun _ => hR₀, by simp, by simp⟩
  refine ⟨1, fun r ⟨m, w, Rs, hw0, hw1, _, _, hr⟩ => ?_⟩
  rw [hr]
  calc
    _ ≤ ∑ i : Fin m, w i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hp' : p ≤ 1 := by linarith
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (primitiveBscCFRate_le_one hp0.le hp' hp0.le hp' (Rs i)) (hw0 i)
    _ = 1 := hw1

end InfoTheory.PaperProofs.PrimitiveBscRelay
