import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Scalar consequences of the Fisher–Wasserstein profile

The profile estimates here apply to `J = E[‖s_X(X)‖²]` and
`K = Tr(Σ⁻¹)` once the analytic inequality `K ≤ J` and the
high-rate law for the source are available. They isolate the scalar
monotonicity, equality range, and the two distinct critical budgets
in Corollary 1.
-/

open Filter Set
open scoped Topology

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

end InfoTheory.PaperProofs.RdpFisherWassersteinLaw

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.coefficient_pos_iff,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.coefficient_mono,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.coefficient_eq_iff_of_below,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.fixed_budget_limit,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.coefficient_between_thresholds,
      ``InfoTheory.PaperProofs.RdpFisherWassersteinLaw.coefficient_eq_zero_of_above] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
