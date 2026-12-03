import InfoTheory.PaperProofs.SdpiHypercontractivitySeparationSupport.FourthOrder

open InfoTheory Asymptotics Filter Set
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SdpiHypercontractivitySeparation

open InfoTheory.Problems.SdpiKlVsChisqEquality

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

private theorem eigen_sign_sq {ρ a : ℝ} (ha : a = ρ ∨ a = -ρ) : a^2 = ρ^2 := by
  rcases ha with rfl | rfl <;> ring

/-- Theorem 3(2). The maximum is over the coefficients of fixed centered
quadratic directions. The maximizing direction has the full fifth-order
remainder. The stated KL equality implies the sign condition and the
sign condition implies the scale-free kurtosis bound. -/
theorem fourth_order_kl_criterion
    (Q : ProbDist I) (W : DMC I I) (hpos : ∀ i, 0 < Q.pmf i) (hrev : DetailedBalance Q W)
    {ρ a : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (ha : a = ρ ∨ a = -ρ)
    (u : I → ℝ) (hu : channelOperator W u = fun i => a*u i) (hu₂ : moment Q u 2 = 1)
    {e : J → I → ℝ} {lam c : J → ℝ} (E : SecondaryEigenbasis Q W ρ e lam)
    (hc : (fun i => u i^2-1) = expandEigenvectors e c) :
    let κ := moment Q u 4
    let C := klQuartic ρ κ lam c
    IsGreatest {x | ∃ w : I → ℝ, mean Q w = 0 ∧ x = klFourthLocal Q W ρ u w} C ∧
    (∃ w : I → ℝ, mean Q w = 0 ∧
      (fun t => reversibleKLGap Q W ρ u w t - C*t^4) =O[𝓝 (0 : ℝ)] (fun t => t^5)) ∧
    (sdpiKLAt Q W = ρ^2 → C ≤ 0) ∧ (C ≤ 0 → κ ≤ 3) := by
  dsimp only
  let κ := moment Q u 4
  let C := klQuartic ρ κ lam c
  have hmax := E.kl_greatest hrev hρ u hc
  obtain ⟨w, hw₀, hwC⟩ := hmax.1
  have hu₃ := E.third_moment_zero hrev hρ ha u hu hc
  have hO := reversibleKLGap_fourth Q W hrev ρ a (eigen_sign_sq ha) u w hu hu₃
  rw [← hwC] at hO
  have ha₁ : a ≠ 1 := by rcases ha with rfl | rfl <;> linarith [hρ.1,hρ.2]
  have hu₀ := eigen_centered Q W hrev ha₁ hu
  refine ⟨hmax, ⟨w, hw₀, hO⟩, ?_, ?_⟩
  · intro hKL
    by_contra! hC
    have hstrict := eventually_pos_of_fourth_expansion hC hO
    have hn := Filter.Eventually.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
      (reversibleKLGap_eventually_nonpos Q W hpos hrev hKL u w hu₀ hw₀)
    obtain ⟨t, hp, hn⟩ := (hstrict.and hn).exists
    exact (not_lt_of_ge hn) hp
  · exact kurtosis_of_kl_quartic_nonpos hρ.1 hρ.2 lam c E.secondary
      (E.square_parseval u hu₂ hc)

/-- Theorem 3(3). The locally optimal fourth-order coefficient is the stated
quadratic and has the stated exact self-dual form. -/
theorem fourth_order_ribbon_law
    (Q : ProbDist I) (W : DMC I I) (hrev : DetailedBalance Q W)
    {ρ a : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (ha : a = ρ ∨ a = -ρ)
    (u : I → ℝ) (hu : channelOperator W u = fun i => a*u i) (hu₂ : moment Q u 2 = 1)
    {e : J → I → ℝ} {lam c : J → ℝ} (E : SecondaryEigenbasis Q W ρ e lam)
    (hc : (fun i => u i^2-1) = expandEigenvectors e c) {s : ℝ} (hs : 0 < s) :
    let κ := moment Q u 4
    let C := klQuartic ρ κ lam c
    let B := ribbonLinear ρ lam c
    let F := ribbonQuartic ρ κ s lam c
    IsGreatest {x | ∃ w : I → ℝ, mean Q w = 0 ∧ x = hcFourthLocal Q W ρ s u w} F ∧
    (∃ w : I → ℝ, mean Q w = 0 ∧
      (fun t => reversibleHCGap Q W ρ s u w t - F*t^4) =O[𝓝 (0 : ℝ)] (fun t => t^5)) ∧
    F/s = (B+2*ρ*C)+C*(ρ*Real.sqrt s-1/Real.sqrt s)^2 := by
  dsimp only
  have hmax := E.hc_greatest hrev hρ u s hu₂ hc
  obtain ⟨w, hw₀, hwC⟩ := hmax.1
  have hu₃ := E.third_moment_zero hrev hρ ha u hu hc
  have ha₁ : a ≠ 1 := by rcases ha with rfl | rfl <;> linarith [hρ.1,hρ.2]
  have hu₀ := eigen_centered Q W hrev ha₁ hu
  have hO := reversibleHCGap_fourth Q W hrev ρ a s (eigen_sign_sq ha) hs u w hu hu₀ hw₀ hu₂ hu₃
  rw [← hwC] at hO
  exact ⟨hmax, ⟨w, hw₀, hO⟩, quadratic_self_dual _ _ _ hs⟩

/-- Ordinary weighted finite Lp norm, used at positive exponents. -/
def weightedLpNorm (Q : ProbDist I) (r : ℝ) (f : I → ℝ) : ℝ :=
  (mean Q (fun i => |f i| ^ r)) ^ (1/r)

private theorem weightedLpNorm_eq_exp (Q : ProbDist I) (r : ℝ) (f : I → ℝ)
    (hf : ∀ i, 0 < f i) :
    weightedLpNorm Q r f = Real.exp (weightedLogNorm Q r f) := by
  have hi : ∃ i, 0 < Q.pmf i := by
    by_contra! h
    have h' := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) => h i)
    linarith [Q.sum_one]
  obtain ⟨i, hi⟩ := hi
  have hm : 0 < mean Q (fun i => |f i| ^ r) := by
    unfold mean
    apply Finset.sum_pos'
    · exact fun j _ => mul_nonneg (Q.nonneg j) (Real.rpow_nonneg (abs_nonneg _) _)
    · exact ⟨i, Finset.mem_univ i,
        mul_pos hi (Real.rpow_pos_of_pos (abs_pos.mpr (hf i).ne') _)⟩
  rw [weightedLpNorm, weightedLogNorm, Real.rpow_def_of_pos hm]
  congr 1
  ring

/-- Theorem 3(4). The roots are reciprocal at the stated scale and every
exponent in the interval has an eventually strict small-tilt violation. -/
theorem fourth_order_interior_bulge
    (Q : ProbDist I) (W : DMC I I) (hrev : DetailedBalance Q W)
    {ρ a : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (ha : a = ρ ∨ a = -ρ)
    (u : I → ℝ) (hu : channelOperator W u = fun i => a*u i) (hu₂ : moment Q u 2 = 1)
    {e : J → I → ℝ} {lam c : J → ℝ} (E : SecondaryEigenbasis Q W ρ e lam)
    (hc : (fun i => u i^2-1) = expandEigenvectors e c)
    (hC : klQuartic ρ (moment Q u 4) lam c < 0)
    (hB : 2*ρ*|klQuartic ρ (moment Q u 4) lam c| < ribbonLinear ρ lam c) :
    let κ := moment Q u 4
    ∃ lo hi : ℝ, 0 < lo ∧ lo < 1/ρ ∧ 1/ρ < hi ∧ lo*hi = 1/ρ^2 ∧
      (∀ s, ribbonQuartic ρ κ s lam c = 0 ↔ s = lo ∨ s = hi) ∧
      ∀ s ∈ Ioo lo hi, ∃ w : I → ℝ, mean Q w = 0 ∧
        ∀ᶠ t : ℝ in 𝓝[>] 0,
          (∀ i, 0 < likelihoodTilt u w t i) ∧
          weightedLpNorm Q (1+ρ^2*s) (likelihoodTilt u w t) <
            weightedLpNorm Q (1+s) (channelOperator W (likelihoodTilt u w t)) := by
  dsimp only
  let κ := moment Q u 4
  let C := klQuartic ρ κ lam c
  let B := ribbonLinear ρ lam c
  obtain ⟨lo, hi, hlo, hlos, hhis, hprod, hfact⟩ := quadratic_positive_interval hρ.1 hC hB
  refine ⟨lo, hi, hlo, hlos, hhis, hprod, ?_, ?_⟩
  · intro s
    change ρ^2*C*s^2+B*s+C = 0 ↔ _
    rw [hfact]
    simp [mul_eq_zero, hρ.1.ne', hC.ne, sub_eq_zero]
  · intro s hs
    have hs₀ : 0 < s := hlo.trans hs.1
    obtain ⟨_, ⟨w, hw₀, hO⟩, _⟩ :=
      fourth_order_ribbon_law Q W hrev hρ ha u hu hu₂ E hc hs₀
    have hpositive : 0 < ribbonQuartic ρ κ s lam c := by
      change 0 < ρ^2*C*s^2+B*s+C
      rw [hfact]
      have hc₀ : C < 0 := hC
      exact mul_pos_of_neg_of_neg
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hρ.1) hC)
          (sub_pos.mpr hs.1)) (sub_neg.mpr hs.2)
    have hgap := eventually_pos_of_fourth_expansion hpositive hO
    refine ⟨w, hw₀, ?_⟩
    filter_upwards [hgap, Filter.Eventually.filter_mono nhdsWithin_le_nhds (likelihoodTilt_eventually_pos u w),
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (likelihoodTilt_eventually_pos (channelOperator W u) (channelOperator W w))] with t ht hf hg
    have hout : ∀ i, 0 < channelOperator W (likelihoodTilt u w t) i := by
      rw [channelOperator_tilt]
      exact hg
    rw [weightedLpNorm_eq_exp _ _ _ hf, weightedLpNorm_eq_exp _ _ _ hout]
    unfold reversibleHCGap at ht
    have hdiff := (lt_div_iff₀ hs₀).mp ht
    rw [zero_mul, sub_pos] at hdiff
    exact ⟨hf, Real.exp_lt_exp.mpr hdiff⟩

end

end InfoTheory.PaperProofs.SdpiHypercontractivitySeparation
