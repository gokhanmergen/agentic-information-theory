import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.RdpLocalizationTargets
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.RdpOneDimensionalBarycenter
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.RdpBarycenterStationarity
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.GaussianReferenceSource
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianTransportBias
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianPointwiseRate
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.NearOptimalRateDrift
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianPaperStatements
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianEntropy
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianSourceScore
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianL1
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianDerivative
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.PointwiseConverse
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.NearInfimalConverse
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.GaussianScoreEquality
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Scalar consequences of the Fisher–Wasserstein profile

The profile estimates here apply to `J = E[‖s_X(X)‖²]` and
`K = Tr(Σ⁻¹)` once the analytic inequality `K ≤ J` and the
high-rate law for the source are available. They isolate the scalar
monotonicity, equality range, and the two distinct critical budgets
in Corollary 1. `InformationTransport` proves the conditional entropy
and Gaussian-reference KL calculations, the exact identity in Lemma 3,
and its quadratic transport inequality. `PointwiseConverse` uses the deterministic
posterior map to sharpen the finite-distortion bound and derives the coefficient
of the pointwise converse from the asymptotic posterior drift.
`ResidualStability` controls quadratically bounded tests of the normalized
posterior residual against the independent Gaussian reference.
`PosteriorTaylor` proves the compact-test Taylor bounds and cancellation.
`GaussianPosteriorExpansion` verifies the Gaussian Hessian comparison
and integrated posterior Taylor expansion with coefficient `1/(2d)`.
`CompactScoreApproximation` proves the weighted gradient approximation
of Lemma 4 with the audited Friedrichs input, and `SobolevPosteriorDrift`
combines it with the compact-test limit and transport estimate for Lemma 5.
-/

open Filter Set MeasureTheory InformationTheory
open scoped Topology ContDiff ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

/-- The leading coefficient at distortion `D` and squared budget `c D²`. -/
noncomputable def overheadCoefficient (d J c : ℝ) : ℝ :=
  max (Real.sqrt J - 2 * d * Real.sqrt c) 0 ^ 2 / (8 * d)

private theorem thresholdComparison {d J c : ℝ} (hd : 0 < d) (hJ : 0 ≤ J) (hc : 0 ≤ c) :
    2 * d * Real.sqrt c < Real.sqrt J ↔ c < J / (4 * d ^ 2) := by
  rw [lt_div_iff₀ (by positivity : 0 < 4 * d ^ 2)]
  have hs₁ := Real.sq_sqrt hc
  have hs₂ := Real.sq_sqrt hJ
  have hnon₁ : 0 ≤ 2 * d * Real.sqrt c := by positivity
  have hnon₂ : 0 ≤ Real.sqrt J := Real.sqrt_nonneg _
  have hsq : (2 * d * Real.sqrt c) ^ 2 = c * (4 * d ^ 2) := by
    rw [mul_pow, hs₁]
    ring
  calc
    2 * d * Real.sqrt c < Real.sqrt J ↔
        (2 * d * Real.sqrt c) ^ 2 < (Real.sqrt J) ^ 2 := by
      exact ⟨fun h => pow_lt_pow_left₀ h hnon₁ (by decide),
        fun h => lt_of_not_ge fun hn => h.not_ge (pow_le_pow_left₀ hnon₂ hn 2)⟩
    _ ↔ _ := by rw [hsq, hs₂]

/-- The coefficient is strictly positive precisely below the critical budget. -/
theorem coefficient_pos_iff {d J c : ℝ} (hd : 0 < d) (hJ : 0 ≤ J) (hc : 0 ≤ c) :
    0 < overheadCoefficient d J c ↔ c < J / (4 * d ^ 2) := by
  rw [← thresholdComparison hd hJ hc]
  unfold overheadCoefficient
  have den : 0 < 8 * d := by positivity
  constructor
  · intro h
    by_contra! hn
    rw [max_eq_right (sub_nonpos.mpr hn), zero_pow (by decide), zero_div] at h
    exact (lt_irrefl 0) h
  · intro h
    rw [max_eq_left (sub_nonneg.mpr h.le)]
    exact div_pos (pow_pos (sub_pos.mpr h) _) den

/-- The scalar comparison in the middle of Corollary 1. -/
theorem coefficient_mono {d K J c : ℝ} (hd : 0 < d) (hKJ : K ≤ J) :
    overheadCoefficient d K c ≤ overheadCoefficient d J c := by
  have hroot := Real.sqrt_le_sqrt hKJ
  have hmax := max_le_max (sub_le_sub_right hroot (2 * d * Real.sqrt c)) (le_refl (0 : ℝ))
  unfold overheadCoefficient
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) hmax _) (by positivity)

/-- Below the Gaussian threshold, equality of the coefficients is equivalent to `J = K`. -/
theorem coefficient_eq_iff_of_below {d K J c : ℝ} (hd : 0 < d) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hKJ : K ≤ J) (hbelow : c < K / (4 * d ^ 2)) :
    overheadCoefficient d J c = overheadCoefficient d K c ↔ J = K := by
  constructor
  · intro heq
    by_contra! hne
    have h₀ := (thresholdComparison hd hK hc).mpr hbelow
    have h₁ := Real.sqrt_lt_sqrt hK (lt_of_le_of_ne hKJ (Ne.symm hne))
    have h₂ := lt_trans h₀ h₁
    have hlt : overheadCoefficient d K c < overheadCoefficient d J c := by
      unfold overheadCoefficient
      rw [max_eq_left (sub_nonneg.mpr h₀.le), max_eq_left (sub_nonneg.mpr h₂.le)]
      exact div_lt_div_of_pos_right
        (pow_lt_pow_left₀ (sub_lt_sub_right h₁ _) (sub_nonneg.mpr h₀.le) (by decide))
        (by positivity)
    exact hlt.ne heq.symm
  · rintro rfl
    rfl

/-- Between the two thresholds the Gaussian coefficient vanishes and the larger one is positive. -/
theorem coefficient_between_thresholds {d K J c : ℝ}
    (hd : 0 < d) (hK : 0 ≤ K) (hc : 0 ≤ c) (hKJ : K ≤ J)
    (hlo : K / (4 * d ^ 2) ≤ c) (hhi : c < J / (4 * d ^ 2)) :
    overheadCoefficient d K c = 0 ∧ 0 < overheadCoefficient d J c := by
  have hnon : 0 ≤ overheadCoefficient d K c := by unfold overheadCoefficient; positivity
  exact ⟨le_antisymm (le_of_not_gt fun h => hlo.not_gt ((coefficient_pos_iff hd hK hc).mp h))
    hnon, (coefficient_pos_iff hd (hK.trans hKJ) hc).mpr hhi⟩

/-- At and beyond the source threshold the Gaussian and source coefficients agree even
when the source Fisher information is strictly larger. -/
theorem coefficient_eq_zero_of_above {d K J c : ℝ} (hd : 0 < d) (hK : 0 ≤ K)
    (hc : J / (4 * d ^ 2) ≤ c) (hKJ : K ≤ J) :
    overheadCoefficient d J c = 0 ∧ overheadCoefficient d K c = 0 := by
  have hc₀ : 0 ≤ c := (div_nonneg (hK.trans hKJ) (by positivity)).trans hc
  have hnonJ : 0 ≤ overheadCoefficient d J c := by unfold overheadCoefficient; positivity
  have hnonK : 0 ≤ overheadCoefficient d K c := by unfold overheadCoefficient; positivity
  have hz := le_antisymm (le_of_not_gt fun h =>
    hc.not_gt ((coefficient_pos_iff hd (hK.trans hKJ) hc₀).mp h)) hnonJ
  exact ⟨hz, le_antisymm (hz ▸ coefficient_mono hd hKJ) hnonK⟩

private theorem budget_substitution {d J c D : ℝ}
    (hJ : 0 < J) (hc : 0 ≤ c) (hD : 0 < D) :
    J / (8 * d) * max (1 - 2 * d * Real.sqrt (c * D ^ 2) /
      (D * Real.sqrt J)) 0 ^ 2 = overheadCoefficient d J c := by
  have hs : 0 < Real.sqrt J := Real.sqrt_pos.2 hJ
  have hinner : Real.sqrt J * (1 - 2 * d * Real.sqrt (c * D ^ 2) /
      (D * Real.sqrt J)) = Real.sqrt J - 2 * d * Real.sqrt c := by
    rw [Real.sqrt_mul hc, Real.sqrt_sq hD.le]
    field_simp
  have hmax : Real.sqrt J * max (1 - 2 * d * Real.sqrt (c * D ^ 2) /
      (D * Real.sqrt J)) 0 = max (Real.sqrt J - 2 * d * Real.sqrt c) 0 := by
    rw [mul_max_of_nonneg _ _ hs.le, hinner, mul_zero]
  unfold overheadCoefficient
  rw [← hmax, mul_pow, Real.sq_sqrt hJ.le]
  ring

set_option maxHeartbeats 600000 in
/-- The fixed-quadratic-budget limit in Corollary 1, conditional on the uniform law
of Theorem 2. `overhead D P` is the unnormalized rate difference in the paper. -/
theorem fixed_budget_limit {d J c : ℝ} (hJ : 0 < J) (hc : 0 ≤ c)
    (overhead : ℝ → ℝ → ℝ)
    (uniformLaw : ∀ ε > 0, ∀ᶠ D in 𝓝[>] (0 : ℝ), ∀ P ≥ 0,
      |overhead D P / D - J / (8 * d) *
        max (1 - 2 * d * Real.sqrt P / (D * Real.sqrt J)) 0 ^ 2| < ε) :
    Tendsto (fun D => overhead D (c * D ^ 2) / D) (𝓝[>] (0 : ℝ))
      (𝓝 (overheadCoefficient d J c)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : ∀ᶠ D : ℝ in 𝓝[>] (0 : ℝ), D ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  filter_upwards [uniformLaw ε hε, hpos] with D hLaw hD
  have h := hLaw (c * D ^ 2) (by positivity)
  rw [budget_substitution hJ hc (show 0 < D from hD)] at h
  simpa only [Real.dist_eq] using h


/-- The normalized profile in the fixed-scale expansion, where the budget is
`α² Pcrit(D)`. -/
noncomputable def scaledProfile (C α : ℝ) : ℝ := C * max (1 - α) 0 ^ 2

private theorem scaledProfile_differences {C x y : ℝ} (hC : 0 ≤ C)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ scaledProfile C x - scaledProfile C y ∧
      scaledProfile C x - scaledProfile C y ≤ 2 * C * (y - x) := by
  let a := max (1 - x) 0
  let b := max (1 - y) 0
  have ha : 0 ≤ a := le_max_right _ _
  have hb : 0 ≤ b := le_max_right _ _
  have hab : b ≤ a := max_le_max (by linarith) le_rfl
  have ha1 : a ≤ 1 := max_le (by linarith) (by norm_num)
  have hab' : a - b ≤ y - x := by
    have h : a ≤ b + (y - x) := by
      apply max_le
      · linarith [le_max_left (1-y) 0]
      · exact add_nonneg hb (sub_nonneg.mpr hxy)
    linarith
  change 0 ≤ C * a ^ 2 - C * b ^ 2 ∧ C * a ^ 2 - C * b ^ 2 ≤ _
  have hid : C * a ^ 2 - C * b ^ 2 = C * ((a - b) * (a + b)) := by ring
  rw [hid]
  exact ⟨by positivity, by
    calc
      C * ((a - b) * (a + b)) ≤ C * ((y - x) * 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hab' (by linarith) (by linarith) (sub_nonneg.mpr hxy)) hC
      _ = _ := by ring⟩

/-- The uniformization step in Theorem 2. Pointwise convergence of the normalized
overhead, its nonnegativity, and monotonicity in the scaled budget suffice for
uniform convergence over the entire nonnegative half-line. -/
theorem scaled_profile_uniform {ι : Type*} {l : Filter ι} {C : ℝ} (hC : 0 ≤ C)
    (f : ι → ℝ → ℝ)
    (hshape : ∀ᶠ d in l, (∀ x ≥ 0, 0 ≤ f d x) ∧ AntitoneOn (f d) (Ici 0))
    (hpoint : ∀ x ≥ 0, Tendsto (fun d => f d x) l (𝓝 (scaledProfile C x))) :
    ∀ ε > 0, ∀ᶠ d in l, ∀ x ≥ 0, |f d x - scaledProfile C x| < ε := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / (4 * (C + 1)) by positivity)
  let k : ℕ := n + 1
  have hk : 0 < (k : ℝ) := by dsimp [k]; positivity
  have hstep : 2 * C * (1 / (k : ℝ)) < ε / 2 := by
    have hn' : 1 / (k : ℝ) < ε / (4 * (C + 1)) := by simpa [k] using hn
    have h := (lt_div_iff₀ (show 0 < 4 * (C + 1) by positivity)).mp hn'
    nlinarith [show 0 < 1 / (k : ℝ) by positivity]
  have hgrid : ∀ᶠ d in l, ∀ i ∈ Finset.range (k + 2),
      |f d ((i : ℝ) / k) - scaledProfile C ((i : ℝ) / k)| < ε / 2 :=
    (eventually_all_finset _).mpr fun i _ => by
      have h := (Metric.tendsto_nhds.mp (hpoint ((i : ℝ) / k) (by positivity))) (ε / 2) (by positivity)
      simpa only [Real.dist_eq] using h
  filter_upwards [hshape, hgrid] with d hd hdgrid
  intro x hx
  by_cases hx1 : 1 ≤ x
  · have hfx := hd.2 (show 1 ∈ Ici (0 : ℝ) by norm_num) hx hx1
    have h1 := hdgrid k (Finset.mem_range.mpr (by omega))
    rw [div_self (ne_of_gt hk)] at h1
    simp only [scaledProfile, sub_self, max_self, zero_pow (by decide : 2 ≠ 0), mul_zero,
      sub_zero] at h1
    rw [scaledProfile, max_eq_right (by linarith : 1 - x ≤ 0), zero_pow (by decide : 2 ≠ 0),
      mul_zero, sub_zero, abs_of_nonneg (hd.1 x hx)]
    exact hfx.trans_lt ((le_abs_self _).trans_lt h1) |>.trans (by linarith)
  · let i := ⌊x * (k : ℝ)⌋₊
    have hi : i ≤ k := Nat.floor_le_of_le (by nlinarith [le_of_not_ge hx1])
    let u : ℝ := (i : ℝ) / k
    let v : ℝ := ((i + 1 : ℕ) : ℝ) / k
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hv : 0 ≤ v := by dsimp [v]; positivity
    have hux : u ≤ x := (div_le_iff₀ hk).mpr (Nat.floor_le (by positivity))
    have hxv : x ≤ v := ((lt_div_iff₀ hk).mpr (by
      simpa [i, Nat.cast_add] using Nat.lt_floor_add_one (x * (k : ℝ)))).le
    have hwidth : v - u = 1 / (k : ℝ) := by dsimp [u, v]; push_cast; ring
    have hlu := abs_lt.mp (hdgrid i (Finset.mem_range.mpr (by omega)))
    have hlv := abs_lt.mp (hdgrid (i + 1) (Finset.mem_range.mpr (by omega)))
    have hs₁ := (scaledProfile_differences hC hu hux).2
    have hs₂ := (scaledProfile_differences hC hx hxv).2
    have hw₁ : 2 * C * (x - u) ≤ 2 * C * (1 / (k : ℝ)) := by
      rw [← hwidth]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hw₂ : 2 * C * (v - x) ≤ 2 * C * (1 / (k : ℝ)) := by
      rw [← hwidth]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hdu : f d x ≤ f d u := hd.2 hu hx hux
    have hdv : f d v ≤ f d x := hd.2 hx hv hxv
    change -(ε / 2) < f d u - scaledProfile C u ∧ _ at hlu
    change -(ε / 2) < f d v - scaledProfile C v ∧ _ at hlv
    exact abs_lt.mpr ⟨by linarith [hlv.1], by linarith [hlu.2]⟩


/-- Unnormalized perception budget corresponding to scale one. -/
noncomputable def criticalBudget (d J D : ℝ) : ℝ := D ^ 2 * J / (4 * d ^ 2)

/-- The exact change of variable from fixed scaled perception to all budgets in
Theorem 2. The sole asymptotic hypothesis is the manuscript's pointwise expansion.
Nonnegativity and monotonicity are required for the actual overhead. -/
theorem pointwise_overhead_to_uniform {d J : ℝ} (hd : 0 < d) (hJ : 0 < J)
    (overhead : ℝ → ℝ → ℝ)
    (hshape : ∀ᶠ D in 𝓝[>] (0 : ℝ),
      (∀ P ≥ 0, 0 ≤ overhead D P) ∧ AntitoneOn (overhead D) (Ici 0))
    (hpoint : ∀ α ≥ 0, Tendsto (fun D => overhead D (α ^ 2 * criticalBudget d J D) / D)
      (𝓝[>] (0 : ℝ)) (𝓝 (scaledProfile (J / (8 * d)) α))) :
    ∀ ε > 0, ∀ᶠ D in 𝓝[>] (0 : ℝ), ∀ P ≥ 0,
      |overhead D P / D - J / (8 * d) *
        max (1 - 2 * d * Real.sqrt P / (D * Real.sqrt J)) 0 ^ 2| < ε := by
  have hD : ∀ᶠ D : ℝ in 𝓝[>] (0 : ℝ), D ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hscaled : ∀ᶠ D : ℝ in 𝓝[>] (0 : ℝ),
      (∀ α ≥ 0, 0 ≤ overhead D (α ^ 2 * criticalBudget d J D) / D) ∧
      AntitoneOn (fun α => overhead D (α ^ 2 * criticalBudget d J D) / D) (Ici 0) := by
    filter_upwards [hD, hshape] with D hD₀ hm
    have hD₀ : 0 < D := hD₀
    have hp : 0 ≤ criticalBudget d J D := by unfold criticalBudget; positivity
    refine ⟨fun α _ => div_nonneg (hm.1 _ (mul_nonneg (sq_nonneg α) hp)) hD₀.le, ?_⟩
    intro a ha b hb hab
    exact div_le_div_of_nonneg_right (hm.2 (mul_nonneg (sq_nonneg a) hp)
      (mul_nonneg (sq_nonneg b) hp)
      (mul_le_mul_of_nonneg_right (by nlinarith [show 0 ≤ a from ha, show 0 ≤ b from hb]) hp)) hD₀.le
  intro ε hε
  have hu := scaled_profile_uniform (C := J / (8 * d)) (by positivity)
    (fun D α => overhead D (α ^ 2 * criticalBudget d J D) / D) hscaled hpoint ε hε
  filter_upwards [hD, hu] with D hD₀ hD₁
  intro P hP
  have hD₀ : 0 < D := hD₀
  let α := 2 * d * Real.sqrt P / (D * Real.sqrt J)
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hscale : α ^ 2 * criticalBudget d J D = P := by
    dsimp [α, criticalBudget]
    rw [div_pow, mul_pow (2 * d), Real.sq_sqrt hP, mul_pow D, Real.sq_sqrt hJ.le]
    field_simp
    <;> ring
  simpa only [hscale, scaledProfile, α] using hD₁ α hα

/-- The first part of Theorem 2, with the actual constrained and
unconstrained rates. The published transport and entropy theorems
are applied to the actual Gaussian law before taking the rate limit. -/
theorem universal_fisher_wasserstein_overhead {d : ℕ} (hd : 0 < d) [Nonempty (Fin d)]
    (hF : FriedrichsApproximationL2 (Fin d))
    (hD : RioulPositiveTimeDeBruijn d) (hE : RioulGaussianEntropyEndpoint d)
    (hB : AGSQuadraticOptimalMap d) (hA : AGSLogEntropySubdifferential d)
    (hV : MatthesMcCannSavareHeatEVI d)
    (ξ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ)
    (hloc : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ x ∂volume, x ∈ K → A.u x ^ 2 ≤ B) :
    let J := posteriorFisherEnergy ξ A.score
    ∀ ε > 0, ∀ᶠ D : ℝ in 𝓝[>] 0, ∀ P ≥ 0,
      |perceptualOverhead ξ D P / D -
        J / (8 * (d : ℝ)) * max (1 - 2 * (d : ℝ) * Real.sqrt P / (D * Real.sqrt J)) 0 ^ 2| < ε := by
  let J := posteriorFisherEnergy ξ A.score
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hJ : 0 < J := weakScore_energy_pos ξ A.second_moment hd A.score (A.hasWeakScore hF) A.score_memLp
  obtain ⟨S,T,hST⟩ := exists_forwardGaussian_optimal_maps hB ξ A
  have hmS (t : ℝ) (ht : 0 < t) := (hST t ht).1
  have hmT (t : ℝ) (ht : 0 < t) := (hST t ht).2.1
  have hOpt (t : ℝ) (ht : 0 < t) := (hST t ht).2.2.1
  have hTmap (t : ℝ) (ht : 0 < t) := (hST t ht).2.2.2.2.1
  have hInv (t : ℝ) (ht : 0 < t) := (hST t ht).2.2.2.2.2
  have hQ := (forwardGaussian_transport_paper hd hF hV hA hD hE ξ A S T hmS hmT hOpt hInv).2.2
  have hfeas := forwardGaussianRDP_fixed_interpolation hD hE hd hF ξ A T hmT hTmap hQ
    (a := 0) (α := 0) le_rfl (Or.inl ⟨rfl,rfl⟩) (ε := 1) zero_lt_one
  have hpos : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  have hshape : ∀ᶠ D : ℝ in 𝓝[>] 0,
      (∀ P ≥ 0, 0 ≤ perceptualOverhead ξ D P) ∧ AntitoneOn (perceptualOverhead ξ D) (Ici 0) := by
    filter_upwards [hpos,hfeas] with D hDp hP
    have hh := hP.1
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at hh
    exact perceptualOverhead_shape hd ξ A hDp hh
  have hpoint (α : ℝ) (hα : 0 ≤ α) :
      Tendsto (fun D => perceptualOverhead ξ D (α ^ 2 * criticalBudget (d : ℝ) J D) / D)
        (𝓝[>] (0 : ℝ)) (𝓝 (scaledProfile (J / (8 * (d : ℝ))) α)) :=
    forwardGaussian_overhead_pointwise_from_bias hD hE hd hF ξ A hloc T hmT hTmap hQ hα
  exact pointwise_overhead_to_uniform hd' hJ (perceptualOverhead ξ) hshape hpoint

/-- The perfect-perception coefficient and the uniform zero
coefficient at and above the critical budget in Theorem 2. -/
theorem universal_fisher_wasserstein_endpoints {d : ℕ} (hd : 0 < d) [Nonempty (Fin d)]
    (hF : FriedrichsApproximationL2 (Fin d))
    (hD : RioulPositiveTimeDeBruijn d) (hE : RioulGaussianEntropyEndpoint d)
    (hB : AGSQuadraticOptimalMap d) (hA : AGSLogEntropySubdifferential d)
    (hV : MatthesMcCannSavareHeatEVI d)
    (ξ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ)
    (hloc : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ x ∂volume, x ∈ K → A.u x ^ 2 ≤ B) :
    let J := posteriorFisherEnergy ξ A.score
    Tendsto (fun D => perceptualOverhead ξ D 0 / D) (𝓝[>] (0 : ℝ)) (𝓝 (J / (8 * (d : ℝ)))) ∧
    ∀ ε > 0, ∀ᶠ D : ℝ in 𝓝[>] 0, ∀ P ≥ criticalBudget (d : ℝ) J D,
      |perceptualOverhead ξ D P / D| < ε := by
  let J := posteriorFisherEnergy ξ A.score
  have huni := universal_fisher_wasserstein_overhead hd hF hD hE hB hA hV ξ A hloc
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hJ : 0 < J := weakScore_energy_pos ξ A.second_moment hd A.score (A.hasWeakScore hF) A.score_memLp
  have hpos : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    refine (huni ε hε).mono fun D h => ?_
    simpa only [Real.dist_eq, Real.sqrt_zero, mul_zero, zero_div, sub_zero,
      max_eq_left zero_le_one, one_pow, mul_one] using h 0 le_rfl
  · intro ε hε
    filter_upwards [hpos,huni ε hε] with D hDp h
    intro P hP
    have hp : 0 ≤ P := (show 0 ≤ criticalBudget (d : ℝ) J D by unfold criticalBudget; positivity).trans hP
    have hrt (hs : Real.sqrt (criticalBudget (d : ℝ) J D) ≤ Real.sqrt P) :
        D * Real.sqrt J ≤ 2 * (d : ℝ) * Real.sqrt P := by
      have he : Real.sqrt (criticalBudget (d : ℝ) J D) = D * Real.sqrt J / (2 * (d : ℝ)) := by
        unfold criticalBudget
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hDp.le,
          Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), Real.sqrt_sq hd'.le,
          show Real.sqrt 4 = 2 by
            rw [show (4:ℝ) = (2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rw [he] at hs
      nlinarith only [(div_le_iff₀ (by positivity : 0 < 2 * (d : ℝ))).mp hs]
    have hcoef : 1 - 2 * (d : ℝ) * Real.sqrt P / (D * Real.sqrt J) ≤ 0 :=
      sub_nonpos.mpr ((le_div_iff₀ (by positivity : 0 < D * Real.sqrt J)).mpr
        (by simpa only [one_mul] using hrt (Real.sqrt_le_sqrt hP)))
    have hh := h P hp
    rwa [max_eq_right hcoef, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, sub_zero] at hh


/-- The fixed-covariance comparison of the actual high-rate overheads.
Both limits are at the same absolute quadratic budget, with the Gaussian
equality case below its threshold and strict separation between thresholds. -/
theorem gaussian_minimal_high_rate_overhead {d : ℕ} (hd : 0 < d) [Nonempty (Fin d)]
    (hF : FriedrichsApproximationL2 (Fin d))
    (hD : RioulPositiveTimeDeBruijn d) (hE : RioulGaussianEntropyEndpoint d)
    (hB : AGSQuadraticOptimalMap d) (hA : AGSLogEntropySubdifferential d)
    (hV : MatthesMcCannSavareHeatEVI d)
    (ξ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ξ] (S : ForwardSobolevSource ξ)
    (hloc : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ x ∂volume, x ∈ K → S.u x ^ 2 ≤ B)
    (C : Matrix (Fin d) (Fin d) ℝ) (hC : C.PosDef)
    (m : Fin d → ℝ) (hm : ∀ i, (∫ x, x i ∂ξ) = m i)
    (hCov : ∀ i j, (∫ x, (x i - m i) * (x j - m j) ∂ξ) = C i j)
    {c : ℝ} (hc : 0 ≤ c) :
    let J := posteriorFisherEnergy ξ S.score
    let K := C⁻¹.trace
    let L := overheadCoefficient (d : ℝ) J c
    let G := overheadCoefficient (d : ℝ) K c
    Tendsto (fun D => perceptualOverhead ξ D (c * D^2) / D) (𝓝[>] 0) (𝓝 L) ∧
    (∀ μ, Tendsto (fun D => perceptualOverhead (gaussianReferenceLaw C μ) D (c * D^2) / D)
      (𝓝[>] 0) (𝓝 G)) ∧ G ≤ L ∧
    (c < K / (4 * (d : ℝ)^2) → (L = G ↔ ∃ μ, ξ = gaussianReferenceLaw C μ)) ∧
    (K / (4 * (d : ℝ)^2) < c → c < J / (4 * (d : ℝ)^2) → G = 0 ∧ 0 < L) := by
  let J := posteriorFisherEnergy ξ S.score
  let K := C⁻¹.trace
  let L := overheadCoefficient (d : ℝ) J c
  let G := overheadCoefficient (d : ℝ) K c
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => ((Matrix.posDef_inv_iff.mpr hC).diag_pos (i := i)).le
  have hJ : 0 < J := weakScore_energy_pos ξ S.second_moment hd S.score (S.hasWeakScore hF) S.score_memLp
  have hAC : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit)
  have hs (i : Fin d) : MemLp (fun x : Fin d → ℝ => x i - m i) 2 ξ :=
    (S.second_moment i).sub (memLp_const (m i))
  have hfisher := fisher_trace_square_of_weak_score ξ C⁻¹ C S.score (S.hasWeakScore hF)
    m hs S.score_memLp hCov hAC
  have hJsum : J = ∑ i, ∫ x, S.score x i ^ 2 ∂ξ := by
    unfold J posteriorFisherEnergy squaredError
    simp only [Pi.zero_apply, sub_zero]
    exact integral_finsetSum _ fun i _ => (S.score_memLp i).integrable_sq
  rw [← hJsum] at hfisher
  have hKJ := hfisher.2.1
  have hsrc : Tendsto (fun D => perceptualOverhead ξ D (c * D ^ 2) / D) (𝓝[>] 0) (𝓝 L) :=
    fixed_budget_limit hJ hc (perceptualOverhead ξ)
      (universal_fisher_wasserstein_overhead hd hF hD hE hB hA hV ξ S hloc)
  have href (μ : Fin d → ℝ) : Tendsto
      (fun D => perceptualOverhead (gaussianReferenceLaw C μ) D (c * D ^ 2) / D)
      (𝓝[>] 0) (𝓝 G) := by
    obtain ⟨hprob, S', hp, _, _, hf⟩ := gaussianReference_regular hF C hC μ
    letI : IsProbabilityMeasure (gaussianReferenceLaw C μ) := hprob
    have hcont : Continuous (gaussianReferenceDensity C μ) := by
      unfold gaussianReferenceDensity
      exact (Real.continuous_exp.comp (gaussianScorePotential_contDiff C⁻¹ μ).continuous.neg).const_mul _
    have hb (K : Set (Fin d → ℝ)) (hK : IsCompact K) :
        ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂volume, x ∈ K → S'.u x ^ 2 ≤ B := by
      obtain ⟨B,hB'⟩ := (hK.image hcont).bddAbove
      exact ⟨max 0 B, le_max_left _ _, Filter.Eventually.of_forall fun x hx =>
        (hp x).le.trans ((hB' ⟨x,hx,rfl⟩).trans (le_max_right _ _))⟩
    have hJ' := weakScore_energy_pos (gaussianReferenceLaw C μ) S'.second_moment hd
      S'.score (S'.hasWeakScore hF) S'.score_memLp
    have h := fixed_budget_limit hJ' hc (perceptualOverhead (gaussianReferenceLaw C μ))
      (universal_fisher_wasserstein_overhead hd hF hD hE hB hA hV (gaussianReferenceLaw C μ) S' hb)
    change Tendsto _ _ (𝓝 (overheadCoefficient (d : ℝ)
      (posteriorFisherEnergy (gaussianReferenceLaw C μ) S'.score) c)) at h
    rw [hf] at h
    exact h
  change _ ∧ _ ∧ G ≤ L ∧ _ ∧ _
  refine ⟨hsrc,href,coefficient_mono hd' hKJ,?_,?_⟩
  · intro hbelow
    constructor
    · intro heq
      have hJK := (coefficient_eq_iff_of_below hd' hK hc hKJ hbelow).mp heq
      let p (x : Fin d → ℝ) := S.u x ^ 2
      have hpI : Integrable p := S.root_memLp.integrable_sq
      have hp0 : 0 ≤ᵐ[volume] p := Filter.Eventually.of_forall fun _ => sq_nonneg _
      have hn : (∫ x, p x) = 1 := by
        calc
          _ = ∫ _x, (1 : ℝ) ∂ξ := by
            rw [S.density_eq, integral_withDensity_eq_integral_toReal_smul₀
              hpI.aemeasurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun x => by simp [p, ENNReal.toReal_ofReal (sq_nonneg _)]
          _ = 1 := by simp
      have hscore := hfisher.2.2.mp hJK.symm
      have hw := S.hasWeakScore hF
      let s : (Fin d → ℝ) → Fin d → ℝ := S.score
      change (∀ᵐ x ∂ξ, ∀ i, s x i = -precisionApply C⁻¹ (fun x j => x j-m j) i x) at hscore
      change HasWeakScore ξ s at hw
      rw [S.density_eq] at hscore hw
      obtain ⟨z,_,hLaw,hz⟩ := gaussian_density_of_linear_weak_score C⁻¹
        (quadratic_isSymm hC) m p s hp0 hpI hn hw hscore
      refine ⟨m,?_⟩
      rw [S.density_eq]
      unfold gaussianReferenceLaw
      apply withDensity_congr_ae
      exact hLaw.mono fun x hx => congrArg ENNReal.ofReal (by
        change p x = gaussianReferenceDensity C m x
        rw [hx,hz]
        rfl)
    · rintro ⟨μ,rfl⟩
      exact tendsto_nhds_unique hsrc (href μ)
  · intro hlow hhigh
    exact coefficient_between_thresholds hd' hK hc hKJ hlow.le hhigh

private theorem localization_distortion_constraints {d : ℕ}
    (ξ : Measure (Fin d → ℝ)) (π : ℝ → Measure ((Fin d → ℝ) × (Fin d → ℝ))) (P : ℝ → ℝ)
    (hfeas : ∀ᶠ D : ℝ in 𝓝[>] 0, π D ∈ feasiblePerceptualJointLaws ξ D (P D)) :
    ∀ᶠ D : ℝ in 𝓝[>] 0, IsProbabilityMeasure (π D) ∧ (π D).map Prod.fst = ξ ∧
      Integrable (fun z => squaredError z.1 z.2) (π D) ∧
      (∫ z, squaredError z.1 z.2 ∂(π D)) ≤ D ∧
      klDiv ((π D).map (fun z => (z.2,z.1))) (((π D).map Prod.snd).prod ξ) ≠ ⊤ :=
  hfeas.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

/-- The near-optimal reproduction field using the paper's actual
distortion and perception feasible laws and its actual rate infimum. -/
theorem constrained_geodesic_field_paper {d : ℕ} (hd : 0 < d) [Nonempty (Fin d)]
    (hF : FriedrichsApproximationL2 (Fin d))
    (hD : RioulPositiveTimeDeBruijn d) (hE : RioulGaussianEntropyEndpoint d)
    (hB : AGSQuadraticOptimalMap d) (hA : AGSLogEntropySubdifferential d)
    (hV : MatthesMcCannSavareHeatEVI d)
    (ξ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ)
    (hloc : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ x ∂volume, x ∈ K → A.u x ^ 2 ≤ B)
    {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (π : ℝ → Measure ((Fin d → ℝ) × (Fin d → ℝ)))
    (hfeas : ∀ᶠ D : ℝ in 𝓝[>] 0, π D ∈ feasiblePerceptualJointLaws ξ D
      (α^2 * criticalBudget (d : ℝ) (posteriorFisherEnergy ξ A.score) D))
    (hnear : Tendsto (fun D => (reconstructionInformationGap (π D) Prod.fst Prod.snd D -
      perceptualRateGap ξ D (α^2 * criticalBudget (d : ℝ) (posteriorFisherEnergy ξ A.score) D)) / D)
      (𝓝[>] 0) (𝓝 0)) :
    ∃ U : ℝ → (Fin d → ℝ) → Fin d → ℝ, (∀ D, Measurable (U D)) ∧
      ∃ hU₂ : ∀ D i, MemLp (fun x => U D x i) 2 ξ,
        (∀ᶠ D : ℝ in 𝓝[>] 0, IsQuadraticOptimalPlan ξ ((π D).map Prod.snd)
          (ξ.map (fun x => (x,U D x)))) ∧
        Tendsto (fun D => transportDisplacementLp ξ D (U D) A.second_moment (hU₂ D))
          (𝓝[>] 0) (𝓝 (reconstructionBudgetDisplacement ξ A α)) := by
  let J := posteriorFisherEnergy ξ A.score
  let P (D : ℝ) := α^2 * criticalBudget (d : ℝ) J D
  let c : ℝ := α^2 * (J / (4*(d : ℝ)^2))
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hJ : 0 < J := weakScore_energy_pos ξ A.second_moment hd A.score (A.hasWeakScore hF) A.score_memLp
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hCap (D : ℝ) : P D = c * D^2 := by unfold P c criticalBudget; ring
  have hrt : Real.sqrt c = α * Real.sqrt J / (2*(d : ℝ)) := by
    unfold c
    rw [Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα, Real.sqrt_div hJ.le,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), Real.sqrt_sq hd'.le,
      show Real.sqrt 4 = 2 by rw [show (4:ℝ) = (2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hcoef : overheadCoefficient (d : ℝ) J c = J / (8*(d : ℝ)) * (1-α)^2 := by
    unfold overheadCoefficient
    rw [hrt, show Real.sqrt J - 2 * (d : ℝ) * (α * Real.sqrt J / (2*(d : ℝ))) =
      (1-α)*Real.sqrt J by field_simp <;> ring,
      max_eq_left (mul_nonneg (sub_nonneg.mpr hα₁) (Real.sqrt_nonneg _)), mul_pow, Real.sq_sqrt hJ.le]
    ring
  have hover : Tendsto (fun D => perceptualOverhead ξ D (P D) / D)
      (𝓝[>] 0) (𝓝 (J / (8 * (d : ℝ)) * (1-α)^2)) := by
    have h := fixed_budget_limit hJ hc (perceptualOverhead ξ)
      (universal_fisher_wasserstein_overhead hd hF hD hE hB hA hV ξ A hloc)
    rw [hcoef] at h
    exact h.congr fun D => by rw [hCap D]
  have hslb := (forwardGaussian_slb_paper hd hF hD hE ξ A).2.1
  have hGap : Tendsto (fun D => reconstructionInformationGap (π D) Prod.fst Prod.snd D / D)
      (𝓝[>] 0) (𝓝 (J / (8 * (d : ℝ)) * (1-α)^2)) := by
    have h := hnear.add (hslb.add hover)
    simp only [zero_add] at h
    refine h.congr fun D => ?_
    change (reconstructionInformationGap (π D) Prod.fst Prod.snd D - perceptualRateGap ξ D (P D)) / D +
      (unconstrainedRateGap ξ D / D + perceptualOverhead ξ D (P D) / D) = _
    unfold perceptualOverhead
    ring
  have hB₀ := localization_distortion_constraints ξ π P hfeas
  have hW (ε : ℝ) (hε : 0 < ε) : ∀ᶠ D : ℝ in 𝓝[>] 0,
      (squaredWassersteinCost ξ ((π D).map Prod.snd)).toReal / D^2 ≤
        α^2 * (J / (4*(d : ℝ)^2)) + ε := by
    have hpos : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
    filter_upwards [hfeas,hpos] with D hf hD₀
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hf.2.2.2.2.2
    have hh : 0 ≤ P D := by unfold P criticalBudget; positivity
    change _ ≤ (ENNReal.ofReal (P D)).toReal at hreal
    rw [ENNReal.toReal_ofReal hh] at hreal
    calc
      _ ≤ P D / D^2 := div_le_div_of_nonneg_right hreal (sq_nonneg D)
      _ = α^2 * (J / (4*(d : ℝ)^2)) := by unfold P criticalBudget; field_simp <;> ring
      _ ≤ _ := le_add_of_nonneg_right hε.le
  exact near_optimal_reconstruction_map_family hd hF hB ξ A hloc π hα hα₁ hB₀ hW hGap

/-- The three normalized Wasserstein limits in Theorem 3. The smooth
source-return interpolation is the actual forward-MMSE law and the
McCann interpolation is induced by an actual quadratic optimal map. -/
theorem geodesic_localization_paper {d : ℕ} (hd : 0 < d) [Nonempty (Fin d)]
    (hF : FriedrichsApproximationL2 (Fin d))
    (hD : RioulPositiveTimeDeBruijn d) (hE : RioulGaussianEntropyEndpoint d)
    (hB : AGSQuadraticOptimalMap d) (hA : AGSLogEntropySubdifferential d)
    (hV : MatthesMcCannSavareHeatEVI d)
    (ξ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ)
    (hloc : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ x ∂volume, x ∈ K → A.u x ^ 2 ≤ B)
    {α : ℝ} (hα : 0 ≤ α) (hα₁ : α < 1)
    (π : ℝ → Measure ((Fin d → ℝ) × (Fin d → ℝ)))
    (hfeas : ∀ᶠ D : ℝ in 𝓝[>] 0, π D ∈ feasiblePerceptualJointLaws ξ D
      (α^2 * criticalBudget (d : ℝ) (posteriorFisherEnergy ξ A.score) D))
    (hnear : Tendsto (fun D => (reconstructionInformationGap (π D) Prod.fst Prod.snd D -
      perceptualRateGap ξ D (α^2 * criticalBudget (d : ℝ) (posteriorFisherEnergy ξ A.score) D)) / D)
      (𝓝[>] 0) (𝓝 0)) :
    ∃ S T G : ℝ → (Fin d → ℝ) → Fin d → ℝ,
      (∀ t > 0, Measurable (S t) ∧ Measurable (T t) ∧
        IsQuadraticOptimalPlan ξ (forwardGaussianLaw ξ t) (ξ.map (fun x => (x,S t x))) ∧
        IsQuadraticOptimalPlan (forwardGaussianLaw ξ t) ξ
          ((forwardGaussianLaw ξ t).map (fun y => (y,T t y)))) ∧
      (∀ D > 0, Measurable (G D) ∧
        IsQuadraticOptimalPlan ξ ((forwardGaussianLaw ξ (D/(d : ℝ))).map
          (forwardGaussianPosteriorMap ξ (D/(d : ℝ)))) (ξ.map (fun x => (x,G D x)))) ∧
      Tendsto (fun D => (rootWassersteinCost ((π D).map Prod.snd)
        (ξ.map (scoreLocalizationMap ξ A α D))).toReal / D) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun D => (rootWassersteinCost ((π D).map Prod.snd) ((forwardGaussianLaw ξ (D/(d : ℝ))).map
        (fun y => (1-α) • T (D/(d : ℝ)) y + α • forwardGaussianPosteriorMap ξ (D/(d : ℝ)) y))).toReal / D)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun D => (rootWassersteinCost ((π D).map Prod.snd)
        (ξ.map (sourceProjectionInterpolation α (G D)))).toReal / D) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨U,hU,hU₂,hUO,hUL⟩ := constrained_geodesic_field_paper hd hF hD hE hB hA hV
    ξ A hloc hα hα₁.le π hfeas hnear
  obtain ⟨S,T,hST⟩ := exists_forwardGaussian_optimal_maps hB ξ A
  have hSm (t : ℝ) (ht : 0 < t) := (hST t ht).1
  have hTm (t : ℝ) (ht : 0 < t) := (hST t ht).2.1
  have hSO (t : ℝ) (ht : 0 < t) := (hST t ht).2.2.1
  have hInv (t : ℝ) (ht : 0 < t) := (hST t ht).2.2.2.2.2
  have hSmap (t : ℝ) (ht : 0 < t) := quadraticOptimalPlan_map_targets (hSm t ht) (hSO t ht)
  have hSL := (forwardGaussian_transport_paper hd hF hV hA hD hE ξ A S T hSm hTm hSO hInv).2.1
  let V := smoothPosteriorOnSource ξ S
  have hVm (D : ℝ) : Measurable (V D) := smoothPosteriorOnSource_measurable hd ξ A S hSm D
  have hV₂ (D : ℝ) (i : Fin d) : MemLp (fun x => V D x i) 2 ξ :=
    smoothPosteriorOnSource_memLp hd ξ A S hSm hSmap D i
  have hVL := smoothPosteriorOnSource_displacement_limit hd ξ A S hSm hSmap hSL
  have hν₂ (D : ℝ) (i : Fin d) : MemLp (fun y : Fin d → ℝ => y i) 2 (ξ.map (V D)) :=
    (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable (hVm D).aemeasurable).mpr (hV₂ D i)
  haveI (D : ℝ) : IsProbabilityMeasure (ξ.map (V D)) :=
    (Measure.isProbabilityMeasure_map_iff (hVm D).aemeasurable).mpr inferInstance
  choose G hG hGO _ using fun D => hB ξ (ξ.map (V D)) A.ac A.second_moment (hν₂ D)
  have hG₂ (D : ℝ) (i : Fin d) : MemLp (fun x => G D x i) 2 ξ :=
    (hν₂ D i).comp_measurePreserving ⟨hG D,quadraticOptimalPlan_map_targets (hG D) (hGO D)⟩
  let s := A.score
  have hApprox : ∀ ε > 0, ∃ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∫ x, squaredError (posteriorTestGradient φ x) (s x) ∂ξ) < ε := by
    let s' (x : Fin d → ℝ) (i : Fin d) := 2*A.g x i/A.u x
    change ∀ ε > 0, ∃ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∫ x, squaredError (posteriorTestGradient φ x) (s' x) ∂ξ) < ε
    letI : IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (A.u x^2))) :=
      A.density_eq ▸ inferInstance
    rw [A.density_eq]
    exact compact_score_gradient_approximation hF A.u A.g A.root_memLp A.gradient_memLp A.weak_gradient hloc
  have hGL := optimal_transport_same_marginal_score_limit hd ξ s A.score_memLp hApprox A.second_moment
    V G hVm hG hV₂ hG₂ hGO hVL
  have hUmap : ∀ᶠ D in 𝓝[>] (0 : ℝ), ξ.map (U D) = (π D).map Prod.snd :=
    hUO.mono fun D he => quadraticOptimalPlan_map_targets (hU D) he
  have hpos : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  refine ⟨S,T,G,fun t ht => ⟨hSm t ht,hTm t ht,hSO t ht,(hST t ht).2.2.2.1⟩,?_,?_,?_,?_⟩
  · intro D hD₀
    let t := D/(d : ℝ)
    have ht := div_pos hD₀ hd'
    have hm : ξ.map (V D) = (forwardGaussianLaw ξ t).map (forwardGaussianPosteriorMap ξ t) := by
      have hh (x : Fin d → ℝ) :
        V D x = forwardGaussianPosteriorMap ξ t (S t x) := by
        unfold V smoothPosteriorOnSource
        simp only [if_pos hD₀,t]
      change ξ.map (V D) = _
      rw [funext hh, ← hSmap t ht,Measure.map_map
        (forwardGaussianPosteriorMap_measurable ξ A.second_moment ht) (hSm t ht)]
      rfl
    exact ⟨hG D, hm ▸ hGO D⟩
  · have hh := wasserstein_localization_of_common_displacement ξ A.second_moment U
      (fun D => scoreLocalizationMap ξ A α D) (fun D => (hU D).aemeasurable)
      (scoreLocalizationMap_aemeasurable ξ A α) hU₂ (scoreLocalizationMap_memLp ξ A α)
      _ hUL (scoreLocalizationMap_displacement_limit ξ A α)
    exact hh.congr' (hUmap.mono fun D he => by rw [he])
  · have hh := wasserstein_localization_of_common_displacement ξ A.second_moment U
      (fun D => sourceProjectionInterpolation α (V D)) (fun D => (hU D).aemeasurable)
      (fun D => (sourceProjectionInterpolation_measurable α (hVm D)).aemeasurable) hU₂
      (fun D => sourceProjectionInterpolation_memLp ξ α (V D) A.second_moment (hV₂ D))
      _ hUL (sourceProjectionInterpolation_score_limit ξ A V hV₂ hVL α)
    refine hh.congr' ?_
    filter_upwards [hUmap,hpos] with D he hD₀
    rw [he, smooth_interpolation_law_eq_source_map hd ξ A S T hSm hTm hSmap hInv α hD₀]
  · have hh := wasserstein_localization_of_common_displacement ξ A.second_moment U
      (fun D => sourceProjectionInterpolation α (G D)) (fun D => (hU D).aemeasurable)
      (fun D => (sourceProjectionInterpolation_measurable α (hG D)).aemeasurable) hU₂
      (fun D => sourceProjectionInterpolation_memLp ξ α (G D) A.second_moment (hG₂ D))
      _ hUL (sourceProjectionInterpolation_score_limit ξ A G hG₂ hGL α)
    exact hh.congr' (hUmap.mono fun D he => by rw [he])

/-- The additional Theorem 3 limit for the exact McCann interpolant
to an arbitrary near-optimal unconstrained family with sharp drift. -/
theorem geodesic_localization_unconstrained_reference {d : ℕ} (hd : 0 < d) [Nonempty (Fin d)]
    (hF : FriedrichsApproximationL2 (Fin d))
    (hD : RioulPositiveTimeDeBruijn d) (hE : RioulGaussianEntropyEndpoint d)
    (hB : AGSQuadraticOptimalMap d) (hA : AGSLogEntropySubdifferential d)
    (hV : MatthesMcCannSavareHeatEVI d)
    (ξ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ)
    (hloc : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ x ∂volume, x ∈ K → A.u x ^ 2 ≤ B)
    {α : ℝ} (hα : 0 ≤ α) (hα₁ : α < 1)
    (π ρ : ℝ → Measure ((Fin d → ℝ) × (Fin d → ℝ)))
    (hfeas : ∀ᶠ D : ℝ in 𝓝[>] 0, π D ∈ feasiblePerceptualJointLaws ξ D
      (α^2 * criticalBudget (d : ℝ) (posteriorFisherEnergy ξ A.score) D))
    (hnear : Tendsto (fun D => (reconstructionInformationGap (π D) Prod.fst Prod.snd D -
      perceptualRateGap ξ D (α^2 * criticalBudget (d : ℝ) (posteriorFisherEnergy ξ A.score) D)) / D)
      (𝓝[>] 0) (𝓝 0))
    (hRDfeas : ∀ᶠ D : ℝ in 𝓝[>] 0, ρ D ∈ feasiblePerceptualJointLaws ξ D D)
    (hRDnear : Tendsto (fun D => (reconstructionInformationGap (ρ D) Prod.fst Prod.snd D -
      unconstrainedRateGap ξ D) / D) (𝓝[>] 0) (𝓝 0))
    (hRDdrift : Tendsto (fun D => (squaredWassersteinCost ξ ((ρ D).map Prod.snd)).toReal / D^2)
      (𝓝[>] 0) (𝓝 (posteriorFisherEnergy ξ A.score / (4*(d : ℝ)^2)))) :
    ∃ T : ℝ → (Fin d → ℝ) → Fin d → ℝ, (∀ D, Measurable (T D)) ∧
      (∀ᶠ D : ℝ in 𝓝[>] 0,
        IsQuadraticOptimalPlan ξ ((ρ D).map Prod.snd) (ξ.map (fun x => (x,T D x)))) ∧
      Tendsto (fun D => (rootWassersteinCost ((π D).map Prod.snd)
        (ξ.map (sourceProjectionInterpolation α (T D)))).toReal / D) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨U,hU,hU₂,hUO,hUL⟩ := constrained_geodesic_field_paper hd hF hD hE hB hA hV
    ξ A hloc hα hα₁.le π hfeas hnear
  let J := posteriorFisherEnergy ξ A.score
  have hB₀ := localization_distortion_constraints ξ ρ id hRDfeas
  have hslb := (forwardGaussian_slb_paper hd hF hD hE ξ A).2.1
  have hGap₀ : Tendsto (fun D => reconstructionInformationGap (ρ D) Prod.fst Prod.snd D / D)
      (𝓝[>] 0) (𝓝 0) := by
    have h := hRDnear.add hslb
    rw [zero_add] at h
    refine h.congr fun D => ?_
    rw [← add_div, sub_add_cancel]
  have hGap : Tendsto (fun D => reconstructionInformationGap (ρ D) Prod.fst Prod.snd D / D)
      (𝓝[>] 0) (𝓝 (J / (8 * (d : ℝ)) * (1-(1 : ℝ))^2)) := by simpa using hGap₀
  have hW (ε : ℝ) (hε : 0 < ε) : ∀ᶠ D : ℝ in 𝓝[>] 0,
      (squaredWassersteinCost ξ ((ρ D).map Prod.snd)).toReal / D^2 ≤
        (1 : ℝ)^2 * (J / (4*(d : ℝ)^2)) + ε := by
    have hh := (tendsto_order.1 hRDdrift).2 _ (lt_add_of_pos_right (J/(4*(d : ℝ)^2)) hε)
    refine hh.mono fun D h => ?_
    simpa only [one_pow,one_mul] using h.le
  obtain ⟨T,hT,hT₂,hTO,hTL⟩ := near_optimal_reconstruction_map_family hd hF hB ξ A hloc ρ
    (α := 1) zero_le_one le_rfl hB₀ hW hGap
  have hTlim : Tendsto (fun D => transportDisplacementLp ξ D (T D) A.second_moment (hT₂ D))
      (𝓝[>] 0) (𝓝 (normalizedScoreDisplacement ξ A.score A.score_memLp)) := by
    simpa only [reconstructionBudgetDisplacement,one_smul] using hTL
  refine ⟨T,hT,hTO,?_⟩
  have hUmap : ∀ᶠ D in 𝓝[>] (0 : ℝ), ξ.map (U D) = (π D).map Prod.snd :=
    hUO.mono fun D he => quadraticOptimalPlan_map_targets (hU D) he
  have hh := wasserstein_localization_of_common_displacement ξ A.second_moment U
    (fun D => sourceProjectionInterpolation α (T D)) (fun D => (hU D).aemeasurable)
    (fun D => (sourceProjectionInterpolation_measurable α (hT D)).aemeasurable) hU₂
    (fun D => sourceProjectionInterpolation_memLp ξ α (T D) A.second_moment (hT₂ D))
    _ hUL (sourceProjectionInterpolation_score_limit ξ A T hT₂ hTlim α)
  exact hh.congr' (hUmap.mono fun D he => by rw [he])


end InfoTheory.PaperProofs.RdpFisherWassersteinLaw

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.constrained_geodesic_field_paper,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.geodesic_localization_paper,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.geodesic_localization_unconstrained_reference,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.near_optimal_reconstruction_map_family,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.smoothPosteriorOnSource_displacement_limit,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.optimal_transport_same_marginal_score_limit,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.wasserstein_localization_of_common_displacement,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.constrained_reproduction_displacement_limit,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.posterior_bias_normalized_le_information_gap,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.posterior_pullback_law_and_bias,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.transportDisplacementLp_pairing_limit_iff,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.transport_displacement_score_limit,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.displacement_strong_limit_of_split,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.displacement_strong_limit_of_approximate_tests,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.scoreLocalizationMap_displacement_limit,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.smooth_interpolation_law_eq_source_map,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.rdp_scalar_gibbs_barycenter,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.exponential_tilt_family_reference,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.mean_lt_of_strict_exponential_tilt,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.quadraticMap_monotoneOn_ae,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.comonotone_map_hasMonotoneLineSupport,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.rdp_lagrangian_barycenter_stationarity,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.gaussian_minimal_high_rate_overhead,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.gaussianReference_regular,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.universal_fisher_wasserstein_overhead,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.universal_fisher_wasserstein_endpoints,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.near_optimal_unconstrained_drift,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussian_transport_paper,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.exists_forwardGaussian_optimal_maps,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianWasserstein_le,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussian_pairing_le,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussian_heat_map_displacement,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianScore_transport_tendsto,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianRDP_fixed_interpolation,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussian_overhead_pointwise_from_bias,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.quadraticOptimalMaps_ae_inverse,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussian_smoothing_paper,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussian_slb_paper,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianSLB_finite_time,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianSLB_gap_div_tendsto_zero,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianSLB_lipschitz,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianFisher_tendsto,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianFisher_antitone,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianFisher_lipschitz_bound,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianDeBruijn_integral,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianDeBruijn_average,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianInterpolant_costs,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.weakScore_energy_pos,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianWitness_information_le,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianSLB_at_budget,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianBayes_ae_condExp,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianBayes_eq_score,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianPosterior_ae_tweedie,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianMMSE_eq,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianMMSE_pos,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.log_forwardGaussianDensity_bounds,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.integrable_log_forwardGaussianDensity,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianInformation_eq,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianScore_eq_bayes_weakScore,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianScore_ae_condExp,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianScore_projection,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.heatNoise_conv,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianLaw_eq_conv,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianLaw_semigroup,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.heatNoise_eq_map_standard,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianJoint_eq_map_standard,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianLaw_eq_map_standard,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.integral_norm_translation_sub_tendsto,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.heatKernel_deriv_coordinate,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.heatKernel_deriv_bound,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianDensity_deriv_coordinate,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.heatKernel_eq_exp,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.heatKernel_pos,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.heatNoise_eq_density,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.heatNoise_secondMoment,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianJoint_eq_density,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianLaw_eq_density,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.forwardGaussianDensity_pos,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.sobolev_posterior_drift,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.feasible_family_pointwise_converse,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.perceptual_rate_gap_pointwise_converse,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.compact_score_gradient_approximation,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.regularized_score_weighted_sq_tendsto_zero,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.scorePrimitive_contDiff,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.scorePrimitive_hasDerivAt,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.scorePrimitiveSlope_continuous,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.scorePrimitive_bound,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.scorePrimitiveSlope_bound,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.scorePrimitiveSlope_weight_bound,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.scoreCutoff_eventually,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.scoreCutoff_derivative_bound,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.posterior_transport_drift_of_compact_score,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.abs_integral_test_sub_le_coupling,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.abs_integral_test_sub_le_wasserstein,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.eventually_rootWassersteinCost_div_ge_of_test,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.integral_gaussian_directionalHessian,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.posterior_taylor_remainder_bound,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.posteriorTestGradient_contDiff,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.posteriorTestGradient_hasCompactSupport,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.integral_posteriorTestLaplacian_eq_neg_score,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.abs_integral_lipschitz_sub_le,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.posterior_laplacian_transfer,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.posterior_compact_test_estimate,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.posterior_compact_test_limit,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.posterior_hessian_gaussian_comparison,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.posterior_integrated_taylor_expansion,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.abs_integral_sub_le_weighted_kl,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.standardGaussianCoordinates_eq_pi,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.standardGaussianCoordinates_covariance,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.standardGaussianCoordinates_second_moment,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.standardGaussianCoordinates_squaredError_memLp,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.normalizedPosteriorResidual_test_bound,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.posteriorTaylorRemainder_bounds,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.coordinate_norm_le_sqrt_squaredError,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.directionalHessian_eq_sum,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.posterior_linear_taylor_integral_zero,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.reconstruction_memLp_of_finite_distortion,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.reconstructionPosteriorMean_factors,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.wassersteinCost_le_add_map,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.rootWassersteinCost_toReal,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.information_gap_ge_transport_difference,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.pointwise_converse_of_posterior_drift,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.entropyRelativeTo_map_scale,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.conditional_entropy_affine,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.log_standardGaussianDensity,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.mutualInformation_eq_sub_conditional_entropy,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.conditional_gaussian_kl,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.conditional_kl_eq_average,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.entropyRelativeTo_of_density,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.information_transport_identity,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.conditional_distortion_decomposition,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.reconstruction_distortion_decomposition,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.scaled_reconstruction_residual_moment,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.squaredWassersteinCost_le_reconstruction_bias,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.ae_constant_of_zero_weak_gradient,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.density_eq_normalized_exp_of_weak_score,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.gaussian_density_of_linear_weak_score,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.gaussian_density_of_fisher_trace_equality,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.coefficient_pos_iff,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.coefficient_mono,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.coefficient_eq_iff_of_below,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.fixed_budget_limit,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.scaled_profile_uniform,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.pointwise_overhead_to_uniform,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.fisher_trace_square,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.weak_score_mixed_moment,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.fisher_trace_square_of_weak_score,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.coefficient_between_thresholds,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.coefficient_eq_zero_of_above,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.weak_square_rule_of_L2_approximation,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.weak_score_of_L2_approximation,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.weak_score_of_sobolev_gradient,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.square_root_score_memLp,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.weak_score_of_sqrt_density,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.square_root_score_energy,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.square_root_score_energy_of_weak_gradient,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.fisher_trace_square_of_sqrt_density] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
