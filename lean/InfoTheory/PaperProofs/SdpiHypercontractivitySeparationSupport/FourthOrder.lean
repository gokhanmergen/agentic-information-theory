import InfoTheory.PaperProofs.SdpiHypercontractivitySeparationSupport.Eigenbasis

open InfoTheory Asymptotics Filter Set
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SdpiHypercontractivitySeparation

open InfoTheory.Problems.SdpiKlVsChisqEquality

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def secondaryGap (ρ : ℝ) (lam : J → ℝ) (j : J) : ℝ := ρ^2 - lam j^2

def klLinear (ρ : ℝ) (lam c : J → ℝ) (j : J) : ℝ := ρ^2/2 * (1-lam j) * c j

def hcLinear (ρ s : ℝ) (lam c : J → ℝ) (j : J) : ℝ :=
  ρ^2/2 * (s*(lam j-ρ^2)+(1-lam j)) * c j

def ribbonLinear (ρ : ℝ) (lam c : J → ℝ) : ℝ :=
  ρ^4/4 * ∑ j, (lam j-ρ^2)*(1-lam j) / secondaryGap ρ lam j * c j^2

def ribbonQuartic (ρ κ s : ℝ) (lam c : J → ℝ) : ℝ :=
  ρ^2 * klQuartic ρ κ lam c * s^2 + ribbonLinear ρ lam c * s + klQuartic ρ κ lam c

private def klConstant (ρ κ : ℝ) : ℝ := -(ρ^2*(1-ρ^2)/12*κ)

private def hcConstant (ρ κ s : ℝ) : ℝ :=
  ρ^2*(1-ρ^2)/24*(ρ^2*s^2*(κ-3)-2*κ)

private def spectralQuadratic (D L w : J → ℝ) : ℝ :=
  ∑ j, (-(D j)/2*(w j)^2 + L j*w j)

private theorem secondaryGap_pos (ρ : ℝ) (lam : J → ℝ) (hρ : 0 < ρ)
    (hlam : ∀ j, |lam j| < ρ) (j : J) : 0 < secondaryGap ρ lam j := by
  obtain ⟨hl, hu⟩ := abs_lt.mp (hlam j)
  unfold secondaryGap
  nlinarith only [mul_pos (show 0 < ρ-lam j by linarith) (show 0 < ρ+lam j by linarith)]

private theorem kl_coordinate (Q : ProbDist I) (W : DMC I I) (hrev : DetailedBalance Q W)
    {ρ : ℝ} {e : J → I → ℝ} {lam c : J → ℝ} (E : SecondaryEigenbasis Q W ρ e lam)
    (u w : I → ℝ) (hw : mean Q w = 0) (hc : (fun i => u i^2-1) = expandEigenvectors e c) :
    klFourthLocal Q W ρ u w =
      spectralQuadratic (secondaryGap ρ lam) (klLinear ρ lam c) (projectEigenvectors Q e w)
        + klConstant ρ (moment Q u 4) := by
  obtain ⟨h₁,h₂⟩ := E.mixed_moments hrev u w hw hc
  rw [klFourthLocal, E.variance_gap hrev w hw, h₁, h₂]
  unfold spectralQuadratic klConstant
  congr 1
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp only [secondaryGap, klLinear]; ring

private theorem hc_coordinate (Q : ProbDist I) (W : DMC I I) (hrev : DetailedBalance Q W)
    {ρ : ℝ} {e : J → I → ℝ} {lam c : J → ℝ} (E : SecondaryEigenbasis Q W ρ e lam)
    (u w : I → ℝ) (s : ℝ) (hw : mean Q w = 0)
    (hc : (fun i => u i^2-1) = expandEigenvectors e c) :
    hcFourthLocal Q W ρ s u w =
      spectralQuadratic (secondaryGap ρ lam) (hcLinear ρ s lam c) (projectEigenvectors Q e w)
        + hcConstant ρ (moment Q u 4) s := by
  obtain ⟨h₁,h₂⟩ := E.mixed_moments hrev u w hw hc
  rw [hcFourthLocal, E.variance_gap hrev w hw, h₁, h₂]
  unfold spectralQuadratic hcConstant
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp only [secondaryGap, hcLinear]; ring

private theorem kl_optimum_formula (ρ κ : ℝ) (lam c : J → ℝ)
    (hD : ∀ j, 0 < secondaryGap ρ lam j) :
    (∑ j, (klLinear ρ lam c j)^2 / (2*secondaryGap ρ lam j)) + klConstant ρ κ =
      klQuartic ρ κ lam c := by
  unfold klQuartic klConstant
  have ht : (∑ j, (klLinear ρ lam c j)^2 / (2*secondaryGap ρ lam j)) =
      ρ^2/8 * ∑ j, ρ^2 * (1-lam j)^2 / (ρ^2-lam j^2) * c j^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hj : ρ^2-lam j^2 ≠ 0 := (hD j).ne'
    simp only [secondaryGap, klLinear]
    field_simp [hj]
    <;> ring
  rw [ht]
  ring

private theorem hc_optimum_formula (ρ κ s : ℝ) (lam c : J → ℝ)
    (hc : (∑ j, (c j)^2) = κ-1)
    (hD : ∀ j, 0 < secondaryGap ρ lam j) :
    (∑ j, (hcLinear ρ s lam c j)^2 / (2*secondaryGap ρ lam j)) + hcConstant ρ κ s =
      ribbonQuartic ρ κ s lam c := by
  let A₀ := ∑ j, ρ^2*(1-lam j)^2 / secondaryGap ρ lam j * c j^2
  let A₁ := ∑ j, (lam j-ρ^2)*(1-lam j) / secondaryGap ρ lam j * c j^2
  let A₂ := ∑ j, (lam j-ρ^2)^2 / secondaryGap ρ lam j * c j^2
  have hA₂ : A₂ = A₀-(1-ρ^2)*(κ-1) := by
    rw [← hc]
    dsimp only [A₂, A₀]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hj : ρ^2-lam j^2 ≠ 0 := (hD j).ne'
    simp only [secondaryGap, spectral_identity _ _ hj]
    ring
  have ht : (∑ j, (hcLinear ρ s lam c j)^2 / (2*secondaryGap ρ lam j)) =
      ρ^4/8*s^2*A₂ + ρ^4/4*s*A₁ + ρ^2/8*A₀ := by
    dsimp only [A₀, A₁, A₂]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold hcLinear
    field_simp [(hD j).ne']
    <;> ring
  rw [ht, hA₂]
  change ρ^4/8*s^2*(A₀-(1-ρ^2)*(κ-1)) + ρ^4/4*s*A₁ + ρ^2/8*A₀ +
      hcConstant ρ κ s =
    ρ^2*(ρ^2/24*(3*A₀-2*(1-ρ^2)*κ))*s^2 +
      (ρ^4/4*A₁)*s + (ρ^2/24*(3*A₀-2*(1-ρ^2)*κ))
  unfold hcConstant
  ring

private theorem greatest_spectral_local (Q : ProbDist I) (W : DMC I I)
    {ρ : ℝ} {e : J → I → ℝ} {lam : J → ℝ} (E : SecondaryEigenbasis Q W ρ e lam)
    (hrev : DetailedBalance Q W) (hρ : ρ < 1)
    (D L : J → ℝ) (hD : ∀ j, 0 < D j) (C : ℝ) (f : (I → ℝ) → ℝ)
    (hf : ∀ w, mean Q w = 0 → f w =
      spectralQuadratic D L (projectEigenvectors Q e w) + C) :
    IsGreatest {x | ∃ w : I → ℝ, mean Q w = 0 ∧ x = f w}
      ((∑ j, (L j)^2 / (2*D j)) + C) := by
  obtain ⟨⟨x, hx⟩, hmax⟩ := quadratic_sum_max D L hD
  constructor
  · refine ⟨expandEigenvectors e x, E.expand_centered hrev hρ x, ?_⟩
    rw [hf _ (E.expand_centered hrev hρ x), E.project_expand, ← hx]
    simp only [spectralQuadratic]
    try rfl
  · rintro y ⟨w, hw, rfl⟩
    rw [hf w hw]
    exact add_le_add (hmax ⟨projectEigenvectors Q e w, rfl⟩) le_rfl

/-- Exact maximized KL coefficient for all centered directions. -/
theorem SecondaryEigenbasis.kl_greatest {Q : ProbDist I} {W : DMC I I} {ρ : ℝ}
    {e : J → I → ℝ} {lam c : J → ℝ} (E : SecondaryEigenbasis Q W ρ e lam)
    (hrev : DetailedBalance Q W) (hρ : 0 < ρ ∧ ρ < 1) (u : I → ℝ)
    (hc : (fun i => u i^2-1) = expandEigenvectors e c) :
    IsGreatest {x | ∃ w : I → ℝ, mean Q w = 0 ∧ x = klFourthLocal Q W ρ u w}
      (klQuartic ρ (moment Q u 4) lam c) := by
  have hD := secondaryGap_pos ρ lam hρ.1 E.secondary
  rw [← kl_optimum_formula _ _ _ _ hD]
  exact greatest_spectral_local Q W E hrev hρ.2 _ _ hD _ _
    (fun w hw => kl_coordinate Q W hrev E u w hw hc)

/-- Exact maximized hypercontractive coefficient for all centered directions. -/
theorem SecondaryEigenbasis.hc_greatest {Q : ProbDist I} {W : DMC I I} {ρ : ℝ}
    {e : J → I → ℝ} {lam c : J → ℝ} (E : SecondaryEigenbasis Q W ρ e lam)
    (hrev : DetailedBalance Q W) (hρ : 0 < ρ ∧ ρ < 1) (u : I → ℝ) (s : ℝ)
    (hu₂ : moment Q u 2 = 1) (hc : (fun i => u i^2-1) = expandEigenvectors e c) :
    IsGreatest {x | ∃ w : I → ℝ, mean Q w = 0 ∧ x = hcFourthLocal Q W ρ s u w}
      (ribbonQuartic ρ (moment Q u 4) s lam c) := by
  have hD := secondaryGap_pos ρ lam hρ.1 E.secondary
  rw [← hc_optimum_formula _ _ _ _ _ (E.square_parseval u hu₂ hc) hD]
  exact greatest_spectral_local Q W E hrev hρ.2 _ _ hD _ _
    (fun w hw => hc_coordinate Q W hrev E u w s hw hc)

/-- The square expansion already forces the eigenvector's third moment to vanish.
The non-maximal spectral directions do not contribute to the inner product with it. -/
theorem SecondaryEigenbasis.third_moment_zero {Q : ProbDist I} {W : DMC I I} {ρ a : ℝ}
    {e : J → I → ℝ} {lam c : J → ℝ} (E : SecondaryEigenbasis Q W ρ e lam)
    (hrev : DetailedBalance Q W) (hρ : 0 < ρ ∧ ρ < 1) (ha : a = ρ ∨ a = -ρ)
    (u : I → ℝ) (hu : channelOperator W u = fun i => a*u i)
    (hc : (fun i => u i^2-1) = expandEigenvectors e c) : moment Q u 3 = 0 := by
  have ha₁ : a ≠ 1 := by rcases ha with rfl | rfl <;> linarith [hρ.1,hρ.2]
  have h₀ := eigen_centered Q W hrev ha₁ hu
  have he : ∀ j, projectEigenvectors Q e u j = 0 := by
    intro j
    have hne : a ≠ lam j := by
      rcases ha with rfl | rfl <;> linarith [(abs_lt.mp (E.secondary j)).1,
        (abs_lt.mp (E.secondary j)).2]
    exact eigen_orthogonal Q W hrev hne hu (E.eigen j)
  have hm := innerQ_expand_right Q e c u
  rw [← hc] at hm
  simp only [he, mul_zero, Finset.sum_const_zero, innerQ, mul_sub, mean_sub, mul_one, h₀, sub_zero] at hm
  simpa only [moment, show (fun i => u i * u i^2) = (fun i => u i^3) from by funext i; ring] using hm

end

end InfoTheory.PaperProofs.SdpiHypercontractivitySeparation
