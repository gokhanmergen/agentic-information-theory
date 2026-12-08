import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.Regions
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.DensityProfile

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

/-- The general profile uses a supremum. A coordinatewise monotone profile need not attain
the supremum after the linear rate penalty is subtracted. -/
noncomputable def profilePenalty (g : ℝ → ℝ → ℝ) (c : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1, v = g a b - c * (a + b)}

theorem profilePenalty_ge {g : ℝ → ℝ → ℝ} {c a b : ℝ} (hc : 0 ≤ c)
    (h₁ : ∀ b, Monotone (fun a => g a b)) (h₂ : ∀ a, Monotone (g a))
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    g a b - c * (a + b) ≤ profilePenalty g c := by
  unfold profilePenalty
  refine le_csSup ?_ ?_
  swap
  · exact ⟨a, ha, b, hb, rfl⟩
  refine ⟨g 1 1, ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact (sub_le_self _ (mul_nonneg hc (add_nonneg hx.1 hy.1))).trans
    ((h₁ y hx.2).trans (h₂ 1 hy.2))

theorem profilePenalty_density {t c : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2)
    (hc : c ∈ Set.Icc (1 / 2 : ℝ) 1) :
    profilePenalty (densityProfile t) c = densityPenalty t c :=
  (densityPenalty_isGreatest ht hc).csSup_eq

/-- The additive entropy overhead in the dyadic-bucketing statement. -/
noncomputable def bucketingOverhead (M : ℕ) (K c : ℝ) : ℝ :=
  K + 2 * log2 (⌈2 * log2 M⌉₊ + 1) + 4 * log2 M / M + 2 * c

/-- The weighted combination of common and total rate used on both sides of separation. -/
def weightedRate (l : ℝ) (r : Rates) : ℝ := (1 + l) * r 0 + r 1 + r 2

/-- A lower bound on the weighted source rate and an upper bound on the weighted channel rate
can be combined without any attainment assumption for either region. -/
theorem separationRatio_le_weighted {U V X Y₁ Y₂ : Type*}
    [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) {l D N : ℝ}
    (hD : 0 < D)
    (hsource : ∀ r ∈ grayWynerRegion P, D ≤ weightedRate l r)
    (hchannel : ∀ r ∈ commonPrivateCapacity W, weightedRate l r ≤ N) :
    separationRatio P W ≤ N / D := by
  have hr := trivialSplitRegion_subset_grayWynerRegion P (trivialVertex_mem_trivialSplitRegion P 0)
  have hzero : (0 : ℝ) ∈ feasibleRatios (grayWynerRegion P) (commonPrivateCapacity W) :=
    ⟨le_rfl, trivialVertices P 0, hr, by simpa using zero_mem_commonPrivateCapacity W⟩
  apply csSup_le ⟨0, hzero⟩
  rintro ρ ⟨hρ, r, hr, hc⟩
  apply (le_div_iff₀ hD).mpr
  calc
    ρ * D ≤ ρ * weightedRate l r := mul_le_mul_of_nonneg_left (hsource r hr) hρ
    _ = weightedRate l (ρ • r) := by simp [weightedRate]; ring
    _ ≤ N := hchannel _ hc

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
