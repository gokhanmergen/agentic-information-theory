import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.SmallCrossover

/-! Pointwise CF Lagrangian bound for all crossover probabilities. -/

open Set
open InfoTheory InfoTheory.Known
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

set_option maxHeartbeats 1500000

private lemma small_prior_coefficient {p k π μ δ s : ℝ}
    (hp : 0 < p) (hp' : p < 1 / 2) (hk : 3 / 4 < k) (hk' : k < 1)
    (hπ : 0 < π) (hπ' : π ≤ 1 / 4) (hδ : δ = 1 / 2 - π)
    (hμ : μ = 1 / 2 - k * δ) (hs : s = k^2 / (1 + k^2)) :
    s * k^2 * (1 - p) * δ * π / (1 - μ)^3 ≤ 2 * k^2 * δ^2 := by
  have hδ' : 1 / 4 ≤ δ := by linarith
  have hk0 : 0 < k := by linarith
  have hhigh : 11 / 16 ≤ 1 - μ := by
    rw [hμ]
    nlinarith [mul_nonneg (show 0 ≤ k - 3 / 4 by linarith)
      (show 0 ≤ δ - 1 / 4 by linarith)]
  have hsq : k^2 ≤ 1 := by nlinarith
  have hs' : s ≤ 1 / 2 := by
    rw [hs, div_le_iff₀ (by positivity)]
    linarith
  have hh : s * k^2 * (1 - p) * δ * π ≤ (1 / 2) * k^2 * δ^2 := by
    calc
      _ ≤ (1 / 2) * k^2 * 1 * δ * δ := by
        gcongr <;> linarith
      _ = _ := by ring
  have hden : 0 < (1 - μ)^3 := pow_pos (by linarith) _
  calc
    _ ≤ ((1 / 2) * k^2 * δ^2) / (1 - μ)^3 := by gcongr
    _ ≤ ((1 / 2) * k^2 * δ^2) / (11 / 16)^3 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      exact pow_le_pow_left₀ (by norm_num) hhigh _
    _ ≤ _ := by norm_num; nlinarith [sq_nonneg (k * δ)]

private lemma large_prior_coefficient {k π μ δ s : ℝ}
    (hk : 3 / 4 < k) (hk' : k < 1) (hπ : 1 / 4 ≤ π) (hπ' : π ≤ 1 / 2)
    (hδ : δ = 1 / 2 - π) (hμ : μ = 1 / 2 - k * δ)
    (hs : s = k^2 / (1 + k^2)) :
    (s * δ^2 / (4 * (π * (1 - π))^2)) * (-Real.log (1 - μ)) ≤ 2 * k^2 * δ^2 := by
  set z := 2 * δ
  have hz0 : 0 ≤ z := by dsimp [z]; linarith
  have hz1 : z ≤ 1 / 2 := by dsimp [z]; linarith
  have hμ1 : 0 < 1 - μ := by rw [hμ]; nlinarith
  have hvπ : π * (1 - π) = (1 - z^2)/4 := by dsimp [z]; rw [hδ]; ring
  have hy_pos : 0 < 1 + (3/4) * z := by linarith
  have hy' : 0 < 1 + k * z := by nlinarith
  have hlog_le : Real.log (1 + (3/4) * z) ≤ Real.log (1 + k * z) := by
    exact Real.log_le_log hy_pos (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hk.le hz0))
  have hloglow := log_one_add_ge_sub_sq (show 0 ≤ (3/4 : ℝ) * z by positivity)
  have hlog2 : Real.log 2 < 7/10 := Real.log_two_lt_d9.trans (by norm_num)
  have heq : 1 - μ = (1 + k * z)/2 := by rw [hμ]; dsimp [z]; ring
  have hlog : - Real.log (1 - μ) ≤ 7/10 - (3/4) * z + (9/32) * z^2 := by
    rw [heq, Real.log_div hy'.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    linarith [hloglow, hlog_le, hlog2]
  have hk2 : (25/16 : ℝ) ≤ 1 + k^2 := by nlinarith
  have hlog' : (64/25 : ℝ) * (-Real.log (1 - μ)) ≤ 2 * (1 - z^2)^2 := by
    have hquad : 0 ≤ (83/1000 : ℝ) + (48/25)*z - (93/25)*z^2 := by
      nlinarith [mul_nonneg hz0 (show 0 ≤ 1/2 - z by linarith)]
    nlinarith [hquad, sq_nonneg (z^2 - 1/4)]
  have hpos : 0 ≤ 2 * (1 - z^2)^2 := by positivity
  have hres : -Real.log (1 - μ) ≤ (1 + k^2) / 4 * (2 * (1 - z^2)^2) := by
    calc
      _ ≤ ((25/16 : ℝ) / 4) * (2 * (1 - z^2)^2) := by linarith
      _ ≤ _ := by gcongr
  have hvπ0 : 0 < π * (1 - π) := by
    exact mul_pos (by linarith) (by linarith)
  rw [hs]
  have hfinal : -Real.log (1 - μ) ≤ (1 + k^2) * (8 * (π * (1 - π))^2) := by
    rw [hvπ]
    linarith
  calc
    _ ≤ (k^2 / (1 + k^2) * δ^2 / (4 * (π * (1 - π))^2)) *
        ((1 + k^2) * (8 * (π * (1 - π))^2)) := by gcongr
    _ = _ := by
      have hπ0 : 0 < π := by linarith
      have hπ1 : 0 < 1 - π := by linarith
      field_simp [(show (1 + k^2 : ℝ) ≠ 0 by positivity), hπ0.ne', hπ1.ne']
      ring

/-- Universal pointwise Lagrangian bound in nats for priors below or equal to one half. -/
theorem cfGnat_le_entropy_slack_of_le_half {p π θ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hπ0 : 0 < π) (hπ_half : π ≤ 1 / 2) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    cfGnat p π θ ≤ Real.log 2 * (1 - binaryEntropy (p + (1 - 2*p)*π)) := by
  set k : ℝ := 1 - 2 * p
  set s : ℝ := k ^ 2 / (1 + k ^ 2)
  set μ : ℝ := p + k * π
  set r₀ : ℝ := π * p / (1 - μ)
  set r₁ : ℝ := π * (1 - p) / μ
  let x : ℝ → ℝ := fun t => (1 - t) * r₀ + t * r₁
  let y : ℝ → ℝ := fun t => p + k * x t
  let g : ℝ → ℝ := fun t => klNat (x t) π - (1 - s) * klNat (y t) μ - s * klNat t μ
  let g' : ℝ → ℝ := fun t =>
    (r₁ - r₀) * (Real.log (x t) - Real.log (1 - x t) - Real.log π + Real.log (1 - π)) -
    (1 - s) * (k * (r₁ - r₀)) *
      (Real.log (y t) - Real.log (1 - y t) - Real.log μ + Real.log (1 - μ)) -
    s * (Real.log t - Real.log (1 - t) - Real.log μ + Real.log (1 - μ))
  have hk_pos : 0 < k := by dsimp [k]; linarith
  have hμ0 : 0 < μ := by dsimp [μ, k]; nlinarith
  have hμ1 : μ < 1 := by dsimp [μ, k]; nlinarith
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hr₁_lt1 : r₁ < 1 := by
    dsimp [r₁]
    rw [div_lt_one hμ0]
    dsimp [μ, k]; nlinarith
  have hr₀_le_r₁ : r₀ ≤ r₁ := by
    dsimp [r₀, r₁]
    rw [div_le_div_iff₀ (by linarith) hμ0]
    have hdiff : π * (1 - p) * (1 - μ) - π * p * μ = π * (1 - π) * k := by
      dsimp [μ, k]; ring
    have hpos : 0 < π * (1 - π) * k := mul_pos (mul_pos hπ0 (by linarith)) hk_pos
    linarith
  have hx_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < x t ∧ x t < 1 := fun t ht => by
    dsimp [x]; constructor <;> nlinarith [ht.1, ht.2]
  have hy_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < y t ∧ y t < 1 := fun t ht => by
    obtain ⟨hx0, hx1⟩ := hx_mem t ht
    dsimp [y, k]; constructor <;> nlinarith
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (r₁ - r₀) t := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => (1 - u) * r₀) (-r₀) t := by
      have h := ((hasDerivAt_id' t).const_sub (1 : ℝ)).mul_const r₀
      convert h using 1; ring
    have h2 : HasDerivAt (fun u : ℝ => u * r₁) r₁ t := by
      simpa using (hasDerivAt_id' t).mul_const r₁
    have h := h1.add h2
    convert h using 1; ring
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (k * (r₁ - r₀)) t := fun t =>
    ((hx_deriv t).const_mul k).const_add p
  have hg_cont : Continuous g := by
    have hx_cont : Continuous x :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have hy_cont : Continuous y := continuous_const.add (continuous_const.mul hx_cont)
    exact (((continuous_klNat_left π).comp hx_cont).sub
      (continuous_const.mul ((continuous_klNat_left μ).comp hy_cont))).sub
      (continuous_const.mul (continuous_klNat_left μ))
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht => by
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨hx0, hx1⟩ := hx_mem t htIcc
    obtain ⟨hy0, hy1⟩ := hy_mem t htIcc
    have hd1 : HasDerivAt (fun u => klNat (x u) π)
        ((Real.log (x t) - Real.log (1 - x t) - Real.log π + Real.log (1 - π)) * (r₁ - r₀)) t :=
      (hasDerivAt_klNat_left (b := π) hx0 hx1).comp t (hx_deriv t)
    have hd2 : HasDerivAt (fun u => (1 - s) * klNat (y u) μ)
        ((1 - s) * ((Real.log (y t) - Real.log (1 - y t) - Real.log μ + Real.log (1 - μ)) *
          (k * (r₁ - r₀)))) t :=
      ((hasDerivAt_klNat_left (b := μ) hy0 hy1).comp t (hy_deriv t)).const_mul (1 - s)
    have hd3 : HasDerivAt (fun u => s * klNat u μ)
        (s * (Real.log t - Real.log (1 - t) - Real.log μ + Real.log (1 - μ))) t :=
      (hasDerivAt_klNat_left (b := μ) ht.1 ht.2).const_mul s
    have hcomb := (hd1.sub hd2).sub hd3
    have hder :
        (Real.log (x t) - Real.log (1 - x t) - Real.log π + Real.log (1 - π)) * (r₁ - r₀) -
        (1 - s) * ((Real.log (y t) - Real.log (1 - y t) - Real.log μ + Real.log (1 - μ)) *
          (k * (r₁ - r₀))) -
        s * (Real.log t - Real.log (1 - t) - Real.log μ + Real.log (1 - μ)) = g' t := by
      dsimp only [g']; ring
    rw [hder] at hcomb
    exact hcomb
  have hg'_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g'
        ((r₁ - r₀) ^ 2 / (x t * (1 - x t)) -
          (1 - s) * (k * (r₁ - r₀)) ^ 2 / (y t * (1 - y t)) -
          s / (t * (1 - t))) t := fun t ht => by
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨hx0, hx1⟩ := hx_mem t htIcc
    obtain ⟨hy0, hy1⟩ := hy_mem t htIcc
    have hd1 : HasDerivAt
        (fun u => (r₁ - r₀) * (Real.log (x u) - Real.log (1 - x u) - Real.log π + Real.log (1 - π)))
        ((r₁ - r₀) * (1 / (x t * (1 - x t)) * (r₁ - r₀))) t :=
      ((hasDerivAt_klNat_deriv_left (b := π) hx0 hx1).comp t (hx_deriv t)).const_mul (r₁ - r₀)
    have hd2 : HasDerivAt
        (fun u => (1 - s) * (k * (r₁ - r₀)) *
          (Real.log (y u) - Real.log (1 - y u) - Real.log μ + Real.log (1 - μ)))
        ((1 - s) * (k * (r₁ - r₀)) * (1 / (y t * (1 - y t)) * (k * (r₁ - r₀)))) t :=
      ((hasDerivAt_klNat_deriv_left (b := μ) hy0 hy1).comp t (hy_deriv t)).const_mul
        ((1 - s) * (k * (r₁ - r₀)))
    have hd3 : HasDerivAt
        (fun u => s * (Real.log u - Real.log (1 - u) - Real.log μ + Real.log (1 - μ)))
        (s * (1 / (t * (1 - t)))) t :=
      (hasDerivAt_klNat_deriv_left (b := μ) ht.1 ht.2).const_mul s
    have hcomb := (hd1.sub hd2).sub hd3
    have hder :
        (r₁ - r₀) * (1 / (x t * (1 - x t)) * (r₁ - r₀)) -
        (1 - s) * (k * (r₁ - r₀)) * (1 / (y t * (1 - y t)) * (k * (r₁ - r₀))) -
        s * (1 / (t * (1 - t))) =
        (r₁ - r₀) ^ 2 / (x t * (1 - x t)) -
          (1 - s) * (k * (r₁ - r₀)) ^ 2 / (y t * (1 - y t)) -
          s / (t * (1 - t)) := by ring
    rw [hder] at hcomb
    exact hcomb
  have hxμ : x μ = π := by
    dsimp [x, r₀, r₁]
    field_simp [hμ0.ne', (show 1 - μ ≠ 0 by linarith)]
    ring
  have hyμ : y μ = μ := by
    dsimp [y]; rw [hxμ]
  have hgμ : g μ = 0 := by
    dsimp [g]; rw [hxμ, hyμ, klNat_self, klNat_self]; ring
  have hg'μ : g' μ = 0 := by
    dsimp [g']; rw [hxμ, hyμ]; ring
  set δ : ℝ := 1/2 - π
  have hμeq : μ = 1/2 - k * δ := by dsimp [μ, k, δ]; ring
  have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
  have hpinsker : 2 * k^2 * δ^2 ≤ Real.log 2 * (1 - binaryEntropy μ) := by
    have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h := (div_le_iff₀ (show 0 < 2 * Real.log 2 by positivity)).mp
      (one_sub_binaryEntropy_ge hμ0 hμ1)
    rw [hμeq] at h ⊢
    nlinarith [h]
  change g θ ≤ _
  refine le_trans ?_ hpinsker
  by_cases hk3 : k^3 + k^2 ≤ 1
  · exact (cfGnat_nonpos_of_le_half hp0 hp1 hk3 hπ0 hπ_half hθ0 hθ1).trans (by positivity)
  have hk_gt : 3/4 < k := by
    by_contra! hkle
    have h2 := pow_le_pow_left₀ hk_pos.le hkle 2
    have h3 := pow_le_pow_left₀ hk_pos.le hkle 3
    norm_num at h2 h3
    exact hk3 (by linarith)
  have hk_lt : k < 1 := by dsimp [k]; linarith
  let g'' : ℝ → ℝ := fun t => (r₁ - r₀)^2 / (x t * (1 - x t)) -
    (1 - s) * (k * (r₁ - r₀))^2 / (y t * (1 - y t)) - s / (t * (1 - t))
  let A := 2 * s * k^2 * (1 - p) * δ * π / ((1 - μ)^3 * μ^2)
  let B := s * δ^2 / (4 * (π * (1 - π))^2)
  have hA : 0 ≤ A := by
    have h : 0 < 1 - μ := by linarith
    have h' : 0 < 1 - p := by linarith
    positivity
  have hB : 0 ≤ B := by positivity
  have hc (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      (μ ≤ t → g'' t ≤ 0) ∧ (t ≤ μ → g'' t ≤ A * ((μ - t) / t)) ∧
      (t ≤ μ → g'' t ≤ B * (1 / (t * (1 - t)))) :=
    cf_curvature_bounds hp0 hp1 hπ0 hπ_half ht.1 ht.2
  by_cases hθμ : μ ≤ θ
  · have hdAnti : AntitoneOn g' (Ico μ 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ico μ 1) ?_ ?_ ?_
      · exact fun t ht => (hg'_deriv t ⟨hμ0.trans_le ht.1, ht.2⟩).continuousAt.continuousWithinAt
      · exact fun t ht => (hg'_deriv t
          ⟨hμ0.trans_le (interior_subset ht).1, (interior_subset ht).2⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        have ht'' : t ∈ Ioo (0 : ℝ) 1 := ⟨hμ0.trans_le ht'.1, ht'.2⟩
        rw [(hg'_deriv t ht'').deriv]
        exact (hc t ht'').1 ht'.1
    have hgAnti : AntitoneOn g (Icc μ 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc μ 1) hg_cont.continuousOn ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg_deriv t ⟨hμ0.trans ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t ⟨hμ0.trans ht.1, ht.2⟩).deriv, ← hg'μ]
        exact hdAnti ⟨le_rfl, hμ1⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
    exact (hgAnti ⟨le_rfl, hμ1.le⟩ ⟨hθμ, hθ1⟩ hθμ).trans (by rw [hgμ]; positivity)
  have hθ : θ ∈ Icc (0 : ℝ) μ := ⟨hθ0, (lt_of_not_ge hθμ).le⟩
  by_cases hπ_small : π ≤ 1 / 4
  · let F := fun t => g t - A * firstComparison μ t
    let dF := fun t => g' t - A * (μ * (Real.log t - Real.log μ) - (t - μ))
    let ddF := fun t => g'' t - A * ((μ - t) / t)
    have hFμ : F μ = 0 := by dsimp [F, firstComparison]; rw [hgμ]; ring
    have hdFμ : 0 ≤ dF μ := by dsimp [dF]; rw [hg'μ]; ring_nf; exact le_rfl
    have hF : F θ ≤ F μ := by
      refine left_curvature_comparison hμ0
        (hg_cont.sub (continuous_const.mul (firstComparison_continuous μ))).continuousOn
        (df := dF) (ddf := ddF) ?_ ?_ hdFμ ?_ θ hθ
      · intro t ht
        exact (hg_deriv t ⟨ht.1, ht.2.trans_lt hμ1⟩).sub
          ((firstComparison_deriv ht.1).const_mul A)
      · intro t ht
        exact (hg'_deriv t ⟨ht.1, ht.2.trans_lt hμ1⟩).sub
          ((firstComparison_deriv2 ht.1).const_mul A)
      · intro t ht
        exact sub_nonpos.mpr ((hc t ⟨ht.1, ht.2.trans hμ1⟩).2.1 ht.2.le)
    have hF' : g θ ≤ A * firstComparison μ θ := by
      change g θ - A * firstComparison μ θ ≤ F μ at hF
      rw [hFμ] at hF
      linarith
    calc
      g θ ≤ A * firstComparison μ θ := hF'
      _ ≤ A * (μ^2 / 2) := mul_le_mul_of_nonneg_left (firstComparison_le hμ0 hθ) hA
      _ = s * k^2 * (1 - p) * δ * π / (1 - μ)^3 := by
        have hμ' : 1 - μ ≠ 0 := by linarith
        dsimp [A]; field_simp [hμ0.ne', hμ']
      _ ≤ _ := small_prior_coefficient hp0 hp1 hk_gt hk_lt hπ0 hπ_small rfl hμeq rfl
  · let F := fun t => g t - B * klNat t μ
    let dF := fun t => g' t - B * (Real.log t - Real.log (1-t) - Real.log μ + Real.log (1-μ))
    let ddF := fun t => g'' t - B * (1 / (t * (1 - t)))
    have hFμ : F μ = 0 := by dsimp [F]; rw [hgμ, klNat_self]; ring
    have hdFμ : 0 ≤ dF μ := by dsimp [dF]; rw [hg'μ]; ring_nf; exact le_rfl
    have hF : F θ ≤ F μ := by
      refine left_curvature_comparison hμ0
        (hg_cont.sub (continuous_const.mul (continuous_klNat_left μ))).continuousOn
        (df := dF) (ddf := ddF) ?_ ?_ hdFμ ?_ θ hθ
      · intro t ht
        have ht1 := ht.2.trans_lt hμ1
        exact (hg_deriv t ⟨ht.1, ht1⟩).sub ((hasDerivAt_klNat_left ht.1 ht1).const_mul B)
      · intro t ht
        have ht1 := ht.2.trans_lt hμ1
        exact (hg'_deriv t ⟨ht.1, ht1⟩).sub ((hasDerivAt_klNat_deriv_left (b := μ) ht.1 ht1).const_mul B)
      · intro t ht
        exact sub_nonpos.mpr ((hc t ⟨ht.1, ht.2.trans hμ1⟩).2.2 ht.2.le)
    have hF' : g θ ≤ B * klNat θ μ := by
      change g θ - B * klNat θ μ ≤ F μ at hF
      rw [hFμ] at hF
      linarith
    calc
      _ ≤ B * klNat θ μ := hF'
      _ ≤ B * (- Real.log (1 - μ)) := mul_le_mul_of_nonneg_left (klNat_le_at_zero hμ0 hμ1 hθ) hB
      _ ≤ _ := large_prior_coefficient hk_gt hk_lt (le_of_not_ge hπ_small) hπ_half rfl hμeq rfl

/-- The universal pointwise budget for the single-letter CF Lagrangian kernel. -/
theorem cfGnat_le_entropy_slack {p π θ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hπ0 : 0 < π) (hπ1 : π < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    cfGnat p π θ ≤ Real.log 2 * (1 - binaryEntropy (p + (1 - 2*p)*π)) := by
  by_cases hπ : π ≤ 1/2
  · exact cfGnat_le_entropy_slack_of_le_half hp0 hp1 hπ0 hπ hθ0 hθ1
  · rw [← cfGnat_symm p π θ hp0 hp1 hπ0 hπ1]
    have h := cfGnat_le_entropy_slack_of_le_half (π := 1-π) (θ := 1-θ) hp0 hp1
      (by linarith) (by linarith [lt_of_not_ge hπ]) (by linarith) (by linarith)
    have heq : p + (1 - 2*p)*(1-π) = 1 - (p + (1 - 2*p)*π) := by ring
    rw [heq] at h
    have hsym (a : ℝ) : binaryEntropy (1 - a) = binaryEntropy a := by
      unfold binaryEntropy
      rw [show 1 - (1 - a) = a by ring, add_comm]
    rwa [hsym] at h

end InfoTheory.PaperProofs.PrimitiveBscRelay
