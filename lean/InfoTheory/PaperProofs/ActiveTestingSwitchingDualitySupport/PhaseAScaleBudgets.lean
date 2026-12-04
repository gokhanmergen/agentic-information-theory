module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PhaseAScales
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PhaseAProbability

@[expose] public section

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- Localized expected abort charges of size D/u⁵ sum to a constant
over the geometrically decreasing scales above the fixed cutoff. -/
theorem phaseA_abort_charge_sum (u charge : ℕ → ℝ) (K : ℕ) (uₛ D : ℝ)
    (hS : 0 < uₛ) (hD : 0 ≤ D)
    (hLo : ∀ k < K, uₛ ≤ u k) (hShrink : ∀ k, k+1 < K → u (k+1) ≤ u k/2)
    (hCharge : ∀ k < K, charge k ≤ D/(u k)^5) :
    ∑ k ∈ Finset.range K, charge k ≤ (32/31:ℝ)*D/uₛ^5 := by
  have hBack (j : ℕ) (hj : j < K) : (2:ℝ)^j*uₛ ≤ u (K-1-j) := by
    induction j with
    | zero => simpa using hLo (K-1) (by omega)
    | succ j ih =>
      have he : K-1-(j+1)+1 = K-1-j := by omega
      have hs := hShrink (K-1-(j+1)) (by omega)
      rw [he] at hs
      rw [pow_succ,show (2:ℝ)^j*2*uₛ = 2*((2:ℝ)^j*uₛ) by ring]
      linarith only [hs,ih (by omega)]
  let B := D/uₛ^5
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hEach (j : ℕ) (hj : j < K) : charge (K-1-j) ≤ B*(1/32:ℝ)^j := by
    have h := hBack j hj
    have hh : 0 < (2:ℝ)^j*uₛ := by positivity
    calc
      _ ≤ D/(u (K-1-j))^5 := hCharge _ (by omega)
      _ ≤ D/((2:ℝ)^j*uₛ)^5 :=
        div_le_div_of_nonneg_left hD (by positivity) (pow_le_pow_left₀ hh.le h 5)
      _ = _ := by
        rw [mul_pow,← pow_mul,Nat.mul_comm j 5,pow_mul]
        norm_num only [div_pow,one_pow]
        dsimp only [B]
        field_simp [hS.ne']
  rw [← Finset.sum_range_reflect charge K]
  calc
    _ ≤ ∑ j ∈ Finset.range K, B*(1/32:ℝ)^j :=
      Finset.sum_le_sum fun j hj => hEach j (Finset.mem_range.mp hj)
    _ = B*(∑ j ∈ Finset.range K, (1/32:ℝ)^j) := (Finset.mul_sum _ _ _).symm
    _ ≤ B*(32/31:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hB
      apply (le_div_iff₀ (by norm_num : (0:ℝ) < 31)).mpr
      have he := geom_sum_mul_neg (1/32:ℝ) K
      have hp : 0 ≤ (1/32:ℝ)^K := by positivity
      linarith only [he,hp]
    _ = _ := by dsimp only [B]; ring

/-- The controller's local exponential tilt is eventually in any
prescribed neighborhood of zero. -/
theorem eventually_phaseA_tilt_le (C K b : ℝ) (hC : 0 < C) (hK : 0 < K) (hb : 0 < b)
    (r : ℕ) (hr : 0 < r) :
    ∀ᶠ u : ℝ in atTop, 0 < phaseAMargin C u/(16*(r:ℝ))/(2*K*(⌈2*u⌉₊:ℝ)) ∧
      phaseAMargin C u/(16*(r:ℝ))/(2*K*(⌈2*u⌉₊:ℝ)) ≤ b := by
  let D := 64*(r:ℝ)*K
  have hD : 0 < D := by positivity
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (phaseAMargin_div_tendsto_zero C).eventually (gt_mem_nhds (show 0 < b*D by positivity))] with u hu hs
  have hu0 : 0 < u := by linarith
  have hN : 2*u ≤ (⌈2*u⌉₊:ℝ) := Nat.le_ceil _
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hg : 0 < phaseAMargin C u := by
    unfold phaseAMargin
    exact mul_pos hC (Real.sqrt_pos_of_pos (mul_pos hu0 (Real.log_pos hu)))
  have hN₀ : 0 < (⌈2*u⌉₊:ℝ) := by linarith
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ phaseAMargin C u/(16*(r:ℝ))/(2*K*(2*u)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hN (by positivity))
    _ = (phaseAMargin C u/u)/D := by dsimp only [D]; ring
    _ ≤ b := (div_le_iff₀ hD).mpr hs.le

/-- Choose the fixed terminal scale so every admitted stage has the
landing and tilt margins. At most the first stage is at scale above
dL, and the admitted stage count is log₂ log L plus a constant. -/
theorem exists_phaseA_schedule (C K b ratio x₀ d : ℝ) (r : ℕ)
    (hC : 0 < C) (hK : 0 < K) (hb : 0 < b) (hRatio : 0 < ratio)
    (hx₀ : 0 < x₀) (hd : 0 < d) (hr : 0 < r) :
    ∃ uₛ E : ℝ, 1 < uₛ ∧
      (∀ u ≥ uₛ, 4 ≤ phaseAMargin C u ∧ phaseAMargin C u ≤ u/16 ∧
        phaseAMargin C u ≤ ratio*u/4 ∧ 0 < phaseAMargin C u/(16*(r:ℝ))/(2*K*(⌈2*u⌉₊:ℝ)) ∧
        phaseAMargin C u/(16*(r:ℝ))/(2*K*(⌈2*u⌉₊:ℝ)) ≤ b) ∧
      ∀ᶠ L : ℝ in atTop, ∃ n : ℕ,
        (∀ k < n, uₛ ≤ phaseAScale C (x₀*L) k) ∧ phaseAScale C (x₀*L) n < uₛ ∧
        (∀ k, 1 ≤ k → k ≤ n → phaseAScale C (x₀*L) k ≤ d*L) ∧
        (n:ℝ) ≤ Real.log (Real.log L)/Real.log 2+E := by
  have hMargins := eventually_phaseA_margin C ratio hC hRatio
  have hTilt := eventually_phaseA_tilt_le C K b hC hK hb r hr
  obtain ⟨a,ha⟩ := eventually_atTop.1 (hMargins.and hTilt)
  let uₛ := max a 2
  have hCut : 1 < uₛ := (by norm_num : (1:ℝ) < 2).trans_le (le_max_right _ _)
  have hData (u : ℝ) (hu : uₛ ≤ u) := ha u ((le_max_left _ _).trans hu)
  let E := Real.log 3/Real.log 2+1
  refine ⟨uₛ,E,hCut,?_,?_⟩
  · intro u hu
    obtain ⟨⟨_,h4,h16,hl,_,_⟩,ht,ht'⟩ := hData u hu
    exact ⟨h4,h16,hl,ht,ht'⟩
  have h₂ : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hScale : Tendsto (fun L : ℝ => x₀*L) atTop atTop := tendsto_id.const_mul_atTop hx₀
  have hSmall := (phaseAMargin_div_tendsto_zero C).comp hScale
  have hZ := Real.tendsto_log_atTop.comp hScale
  filter_upwards [eventually_gt_atTop (1:ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop
        (1+|Real.log x₀|+|2*Real.log (4*C)|)),
      hZ.eventually (eventually_ge_atTop (1:ℝ)),
      hSmall.eventually (gt_mem_nhds (show 0 < d/(2*x₀) by positivity))] with L hL hLog hZ₁ hFirst
  have hL₀ : 0 < L := zero_lt_one.trans hL
  have hShrink (u : ℝ) (hu : uₛ ≤ u) : 2*phaseAMargin C u ≤ u/2 := by
    obtain ⟨⟨hPos,_,h16,_,_,_⟩,_⟩ := hData u hu
    linarith
  obtain ⟨n,hPrior,hLast⟩ := phaseA_scale_cutoff C (x₀*L) uₛ hCut.le hShrink
  refine ⟨n,hPrior,hLast,?_,?_⟩
  · have hInit : phaseAScale C (x₀*L) 1 ≤ d*L := by
      change phaseAMargin C (x₀*L)/(x₀*L) < d/(2*x₀) at hFirst
      have hh := (div_lt_iff₀ (mul_pos hx₀ hL₀)).mp hFirst
      have he : (d/(2*x₀))*(x₀*L) = d*L/2 := by field_simp
      rw [he] at hh
      rw [phaseAScale,phaseAScale]
      linarith only [hh]
    have hAll : ∀ j : ℕ, j+1 ≤ n → phaseAScale C (x₀*L) (j+1) ≤ d*L := by
      intro j
      induction j with
      | zero => exact fun _ => hInit
      | succ j ih =>
        intro hj
        have hNext := hShrink _ (hPrior (j+1) (by omega))
        rw [phaseAScale]
        linarith only [hNext,ih (by omega),mul_pos hd hL₀]
    intro k hk hkn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact hAll j hkn
  · have hL₁ : 1 ≤ Real.log L := by linarith [abs_nonneg (Real.log x₀),abs_nonneg (2*Real.log (4*C))]
    by_cases hn : n = 0
    · rw [hn,Nat.cast_zero]
      dsimp only [E]
      exact add_nonneg (div_nonneg (Real.log_nonneg hL₁) h₂.le)
        (by positivity)
    · have hCount := phaseA_scale_stage_count C (x₀*L) uₛ n (Nat.pos_of_ne_zero hn) hPrior
        (fun u hu => (hData u hu).1.2.2.2.2.1) (fun u hu => (hData u hu).1.2.2.2.2.2)
      have hZpos : 0 < phaseALogCorrection C (x₀*L) := by
        have hh := (hData (x₀*L) (hPrior 0 (Nat.pos_of_ne_zero hn))).1.2.2.2.2.1
        linarith
      have hZup : phaseALogCorrection C (x₀*L) ≤ 3*Real.log L := by
        unfold phaseALogCorrection
        have hZ' : 1 ≤ Real.log (x₀*L) := hZ₁
        have hnn := Real.log_nonneg hZ'
        rw [Real.log_mul hx₀.ne' hL₀.ne'] at hnn ⊢
        linarith only [hLog,le_abs_self (Real.log x₀),neg_abs_le (2*Real.log (4*C)),hnn,hL₁]
      have he := Real.log_le_log hZpos hZup
      rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (Real.log_pos hL).ne'] at he
      have ht := div_le_div_of_nonneg_right he h₂.le
      rw [add_div] at ht
      dsimp only [E]
      linarith only [ht,hCount]


end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
