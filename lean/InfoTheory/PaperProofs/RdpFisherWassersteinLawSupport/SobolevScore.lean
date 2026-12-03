import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.WeakScore
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.L2Space

open Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem weighted_L2_products_tendsto {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f g w : A → ℝ} {F G : ℕ → A → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hw : MemLp w ∞ μ)
    (hF : ∀ n, MemLp (F n) 2 μ) (hG : ∀ n, MemLp (G n) 2 μ)
    (hFconv : Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)))
    (hGconv : Tendsto (fun n => (hG n).toLp (G n)) atTop (𝓝 (hg.toLp g))) :
    Tendsto (fun n => ∫ x, F n x * G n x * w x ∂μ) atTop
      (𝓝 (∫ x, f x * g x * w x ∂μ)) := by
  let B := ContinuousLinearMap.mul ℝ ℝ
  let M := B.holderL μ 2 2 1
  let L := (B.lpPairing μ 1 ∞).flip (hw.toLp w)
  have hintegral (a b : A → ℝ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
      L (M (ha.toLp a) (hb.toLp b)) = ∫ x, a x * b x * w x ∂μ := by
    change B.lpPairing μ 1 ∞ (B.holder 1 (ha.toLp a) (hb.toLp b)) (hw.toLp w) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [B.coeFn_holder (r := 1) (ha.toLp a) (hb.toLp b),
      ha.coeFn_toLp, hb.coeFn_toLp, hw.coeFn_toLp] with x hAB hA hB hW
    rw [hAB, hA, hB, hW]
    rfl
  have hmul := M.continuous₂.continuousAt.tendsto.comp (hFconv.prodMk_nhds hGconv)
  have h := L.continuous.continuousAt.tendsto.comp hmul
  change Tendsto (fun n => L (M ((hF n).toLp (F n)) ((hG n).toLp (G n))))
    atTop (𝓝 (L (M (hf.toLp f) (hg.toLp g)))) at h
  simpa only [hintegral] using h

/-- The weak square rule for a square root with smooth approximants in the
Sobolev norm. Both the functions and their coordinate derivatives converge
strongly in Lebesgue L². -/
theorem weak_square_rule_of_L2_approximation (u : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (v : ℕ → (ι → ℝ) → ℝ)
    (hu : MemLp u 2) (hg : ∀ i, MemLp (fun x => g x i) 2)
    (hv : ∀ n, ContDiff ℝ ∞ (v n)) (hv₀ : ∀ n, MemLp (v n) 2)
    (hv₁ : ∀ i n, MemLp (fun x => fderiv ℝ (v n) x (Pi.single i 1)) 2)
    (hconv₀ : Tendsto (fun n => (hv₀ n).toLp (v n)) atTop (𝓝 (hu.toLp u)))
    (hconv₁ : ∀ i, Tendsto (fun n => (hv₁ i n).toLp
      (fun x => fderiv ℝ (v n) x (Pi.single i 1))) atTop
      (𝓝 ((hg i).toLp (fun x => g x i))))
    (i : ι) (φ : (ι → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hsφ : HasCompactSupport φ) :
    (∫ x, 2 * (u x * g x i * φ x)) =
      -(∫ x, u x ^ 2 * fderiv ℝ φ x (Pi.single i 1)) := by
  let e : ι → ℝ := Pi.single i 1
  let ψ := fun x => fderiv ℝ φ x e
  let dv := fun n x => fderiv ℝ (v n) x e
  have hψ : Continuous ψ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsψ : HasCompactSupport ψ := hsφ.fderiv_apply ℝ e
  have hwφ : MemLp φ ∞ := hφ.continuous.memLp_top_of_hasCompactSupport hsφ _
  have hwψ : MemLp ψ ∞ := hψ.memLp_top_of_hasCompactSupport hsψ _
  have hleft := weighted_L2_products_tendsto hu hu hwψ hv₀ hv₀ hconv₀ hconv₀
  have hright := weighted_L2_products_tendsto hu (hg i) hwφ hv₀ (hv₁ i) hconv₀ (hconv₁ i)
  change Tendsto (fun n => ∫ x, v n x * dv n x * φ x) atTop
    (𝓝 (∫ x, u x * g x i * φ x)) at hright
  have hparts (n : ℕ) :
      (∫ x, v n x * v n x * ψ x) = -(2 * ∫ x, v n x * dv n x * φ x) := by
    let v₂ := fun x => v n x * v n x
    have hv₂ : ContDiff ℝ ∞ v₂ := (hv n).mul (hv n)
    have hder (x : ι → ℝ) : fderiv ℝ v₂ x e = 2 * (v n x * dv n x) := by
      have hd := (hv n).differentiable (by simp) x
      change fderiv ℝ (fun y => v n y * v n y) x e = _
      rw [fderiv_fun_mul hd hd]
      simp [dv]
      ring
    have hda : Continuous fun x => fderiv ℝ v₂ x e :=
      (hv₂.continuous_fderiv (by simp)).clm_apply continuous_const
    have h :=
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := e)
        ((hda.mul hφ.continuous).integrable_of_hasCompactSupport hsφ.mul_left)
        ((hv₂.continuous.mul hψ).integrable_of_hasCompactSupport hsψ.mul_left)
        ((hv₂.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hsφ.mul_left)
        (fun x _ => hv₂.differentiable (by simp) x)
        (fun x _ => hφ.differentiable (by simp) x)
    change (∫ x, v n x * v n x * ψ x) = _ at h
    simpa only [hder, mul_assoc, integral_const_mul] using h
  have hneg : Tendsto (fun n => -(2 * ∫ x, v n x * dv n x * φ x)) atTop
      (𝓝 (-(2 * ∫ x, u x * g x i * φ x))) := (tendsto_const_nhds.mul hright).neg
  have hid := tendsto_nhds_unique hleft
    (hneg.congr' (Filter.Eventually.of_forall fun n => (hparts n).symm))
  change (∫ x, 2 * (u x * g x i * φ x)) = -(∫ x, u x ^ 2 * ψ x)
  rw [integral_const_mul]
  simp only [pow_two]
  linarith only [hid]

/-- Dividing the square-root derivative by the square root yields a weak
score for its squared density, including on the zero set. -/
theorem weak_score_of_L2_approximation (u : (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ι → ℝ) (v : ℕ → (ι → ℝ) → ℝ)
    (hu : MemLp u 2) (hg : ∀ i, MemLp (fun x => g x i) 2)
    (hv : ∀ n, ContDiff ℝ ∞ (v n)) (hv₀ : ∀ n, MemLp (v n) 2)
    (hv₁ : ∀ i n, MemLp (fun x => fderiv ℝ (v n) x (Pi.single i 1)) 2)
    (hconv₀ : Tendsto (fun n => (hv₀ n).toLp (v n)) atTop (𝓝 (hu.toLp u)))
    (hconv₁ : ∀ i, Tendsto (fun n => (hv₁ i n).toLp
      (fun x => fderiv ℝ (v n) x (Pi.single i 1))) atTop
      (𝓝 ((hg i).toLp (fun x => g x i)))) :
    HasWeakScore (volume.withDensity (fun x => ENNReal.ofReal (u x ^ 2)))
      (fun x i => 2 * g x i / u x) := by
  intro i φ hφ hsφ
  have hd : AEMeasurable (fun x => ENNReal.ofReal (u x ^ 2)) volume :=
    (hu.aemeasurable.pow_const _).ennreal_ofReal
  simp only [integral_withDensity_eq_integral_toReal_smul₀ hd
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  have hl (x : ι → ℝ) : u x ^ 2 * (2 * g x i / u x * φ x) = 2 * (u x * g x i * φ x) := by
    by_cases hx : u x = 0
    · simp [hx]
    · field_simp [hx]
  simp_rw [hl]
  exact weak_square_rule_of_L2_approximation u g v hu hg hv hv₀ hv₁ hconv₀ hconv₁ i φ hφ hsφ

/-- The coordinatewise distributional derivative identity with Lebesgue
measure. The function and its proposed derivative are taken in L² in the
statements that use this predicate. -/
def HasWeakGradient (u : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ i, ∀ φ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, g x i * φ x) = -(∫ x, u x * fderiv ℝ φ x (Pi.single i 1))

/-- H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations*, Springer, 2011, Theorem 9.2 (Friedrichs), p. 265, whole-space
case at exponent `p = 2`, with the weak definition on pp. 263–264.
<https://www.math.utoronto.ca/almut/Brezis.pdf#page=280>

For Lebesgue measure on a positive-dimensional real coordinate space, any
`u` in L² with all distributional coordinate derivatives in L² admits smooth
compactly supported approximants that converge in L² together with every
coordinate derivative. The finite index type merely reindexes Euclidean
coordinates. This is a proposition used as an explicit premise. -/
def FriedrichsApproximationL2 (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] : Prop :=
  let μ : Measure (ι → ℝ) := volume
  ∀ (u : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (hu : MemLp u 2 μ) (hg : ∀ i : ι, MemLp (fun x => g x i) 2 μ), HasWeakGradient u g →
    ∃ (v : ℕ → (ι → ℝ) → ℝ)
      (hv₀ : ∀ n : ℕ, MemLp (v n) 2 μ)
      (hv₁ : ∀ (i : ι) (n : ℕ), MemLp (fun x => fderiv ℝ (v n) x (Pi.single i 1)) 2 μ),
      (∀ n : ℕ, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n)) ∧
      Tendsto (fun n : ℕ => (hv₀ n).toLp (v n)) atTop (𝓝 (hu.toLp u)) ∧
      ∀ i : ι, Tendsto (fun n : ℕ => (hv₁ i n).toLp (fun x => fderiv ℝ (v n) x (Pi.single i 1)))
        atTop (𝓝 ((hg i).toLp (fun x => g x i)))

/-- The (L^2) weak gradient of a square root supplies the compact-test
score identity of its squared density, using Friedrichs approximation. -/
theorem weak_score_of_sobolev_gradient [Nonempty ι] (hApprox : FriedrichsApproximationL2 ι)
    (u : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (hu : MemLp u 2) (hg : ∀ i, MemLp (fun x => g x i) 2) (hWeak : HasWeakGradient u g) :
    HasWeakScore (volume.withDensity (fun x => ENNReal.ofReal (u x ^ 2)))
      (fun x i => 2 * g x i / u x) := by
  obtain ⟨v, hv₀, hv₁, hv, hconv₀, hconv₁⟩ := hApprox u g hu hg hWeak
  exact weak_score_of_L2_approximation u g v hu hg (fun n => (hv n).1) hv₀ hv₁ hconv₀ hconv₁

omit [DecidableEq ι] in
set_option maxHeartbeats 700000 in
/-- The square-root score is coordinatewise in L² under the squared density.
The quotient has its required value zero wherever the square root is zero. -/
theorem square_root_score_memLp (u : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (hu : MemLp u 2) (hg : ∀ i, MemLp (fun x => g x i) 2) (i : ι) :
    MemLp (fun x => 2 * g x i / u x) 2
      (volume.withDensity (fun x => ENNReal.ofReal (u x ^ 2))) := by
  let d := fun x => ENNReal.ofReal (u x ^ 2)
  have hd : AEMeasurable d volume := (hu.aemeasurable.pow_const _).ennreal_ofReal
  have hd' : ∀ᵐ x ∂volume, d x < (⊤ : ℝ≥0∞) := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  let s := fun x => 2 * g x i / u x
  have hs : AEStronglyMeasurable s volume :=
    ((hg i).aestronglyMeasurable.const_mul (2 : ℝ)).div₀ hu.aestronglyMeasurable
  have hs' : AEStronglyMeasurable s ((volume : Measure (ι → ℝ)).withDensity d) :=
    AEStronglyMeasurable.mono_ac (withDensity_absolutelyContinuous volume d) hs
  change MemLp s 2 (volume.withDensity d)
  apply (memLp_two_iff_integrable_sq hs').2
  apply (integrable_withDensity_iff_integrable_smul₀' hd hd' (g := fun x => s x ^ 2)).2
  refine ((hg i).integrable_sq.const_mul 4).mono' ?_ ?_
  · exact hd.ennreal_toReal.aestronglyMeasurable.smul (hs.pow 2)
  · refine Eventually.of_forall fun x => ?_
    change ‖(d x).toReal * s x ^ 2‖ ≤ 4 * g x i ^ 2
    have hnn : 0 ≤ u x ^ 2 * s x ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [show (d x).toReal = u x ^ 2 from ENNReal.toReal_ofReal (sq_nonneg _),
      Real.norm_of_nonneg hnn]
    by_cases hx : u x = 0
    · simp [hx, sq_nonneg]
    · have he : u x ^ 2 * s x ^ 2 = 4 * g x i ^ 2 := by
        dsimp only [s]
        field_simp [hx] <;> ring
      exact he.le

/-- In the manuscript's notation, the distributional score of the given
nonnegative density is twice the weak gradient of its square root divided
by that square root. The division agrees with the zero extension in (A2). -/
theorem weak_score_of_sqrt_density [Nonempty ι] (hApprox : FriedrichsApproximationL2 ι)
    (p : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (hp : ∀ᵐ x ∂volume, 0 ≤ p x)
    (hu : MemLp (fun x => Real.sqrt (p x)) 2) (hg : ∀ i, MemLp (fun x => g x i) 2)
    (hWeak : HasWeakGradient (fun x => Real.sqrt (p x)) g) :
    HasWeakScore (volume.withDensity (fun x => ENNReal.ofReal (p x)))
      (fun x i => 2 * g x i / Real.sqrt (p x)) := by
  have hμ : volume.withDensity (fun x => ENNReal.ofReal ((Real.sqrt (p x))^2)) =
      volume.withDensity (fun x => ENNReal.ofReal (p x)) := by
    apply withDensity_congr_ae
    filter_upwards [hp] with x hx
    rw [Real.sq_sqrt hx]
  rw [← hμ]
  exact weak_score_of_sobolev_gradient hApprox _ g hu hg hWeak

omit [DecidableEq ι] in
/-- The weighted square of the score equals four times the gradient square on
points where the square root is nonzero. The right-hand side uses a pointwise
indicator, which also makes sense for almost-everywhere representatives. -/
theorem square_root_score_energy (u : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (hu : MemLp u 2) (i : ι) :
    (∫ x, (2 * g x i / u x) ^ 2 ∂ volume.withDensity (fun x => ENNReal.ofReal (u x ^ 2))) =
      4 * ∫ x, if u x = 0 then 0 else g x i ^ 2 := by
  classical
  have hd : AEMeasurable (fun x => ENNReal.ofReal (u x ^ 2)) volume :=
    (hu.aemeasurable.pow_const _).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hd
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  by_cases hx : u x = 0
  · simp [hx]
  · rw [ite_eq_right hx]
    field_simp [hx]
    ring

/-- Evans and Gariepy, *Measure Theory and Fine Properties of Functions*,
CRC Press, 1992, §4.2.2, Theorem 4(iv), p. 130. On the zero level of a
Sobolev function its weak gradient is zero Lebesgue-a.e. Here the published
result is stated on the whole positive-dimensional real coordinate space,
at exponent 2 and for the specified distributional gradient. -/
def SobolevGradientZeroOnZeroSet (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] : Prop :=
  ∀ (u : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ),
    MemLp u 2 → (∀ i, MemLp (fun x => g x i) 2) → HasWeakGradient u g →
      ∀ᵐ x ∂volume, u x = 0 → ∀ i, g x i = 0

/-- The exact Fisher energy of the manuscript's square-root score in each
coordinate, with zero-level locality as a separate literature premise. -/
theorem square_root_score_energy_of_weak_gradient [Nonempty ι]
    (hZero : SobolevGradientZeroOnZeroSet ι)
    (u : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ)
    (hu : MemLp u 2) (hg : ∀ i, MemLp (fun x => g x i) 2)
    (hWeak : HasWeakGradient u g) (i : ι) :
    (∫ x, (2 * g x i / u x) ^ 2 ∂ volume.withDensity (fun x => ENNReal.ofReal (u x ^ 2))) =
      4 * ∫ x, g x i ^ 2 := by
  classical
  rw [square_root_score_energy u g hu i]
  congr 1
  apply integral_congr_ae
  filter_upwards [hZero u g hu hg hWeak] with x hx
  by_cases h : u x = 0
  · simp [h, hx h i]
  · simp [h]

/-- The Fisher trace inequality and its linear-score equality condition for
a probability density with a square root in H¹. The covariance matrix is
specified by the actual centered moments, and Friedrichs approximation is
the only literature premise. -/
theorem fisher_trace_square_of_sqrt_density [Nonempty ι]
    (hApprox : FriedrichsApproximationL2 ι)
    (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (p : (ι → ℝ) → ℝ) (g : (ι → ℝ) → ι → ℝ) (hp : ∀ᵐ x ∂volume, 0 ≤ p x)
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (hu : MemLp (fun x => Real.sqrt (p x)) 2) (hg : ∀ i, MemLp (fun x => g x i) 2)
    (hWeak : HasWeakGradient (fun x => Real.sqrt (p x)) g)
    (A C : Matrix ι ι ℝ) (m : ι → ℝ) (hx : ∀ i, MemLp (fun x : ι → ℝ => x i - m i) 2 μ)
    (hcov : ∀ i j, (∫ x, (x i - m i) * (x j - m j) ∂μ) = C i j)
    (hAC : A * C = 1) :
    let s := fun x i => 2 * g x i / Real.sqrt (p x)
    (∑ i, ∫ x, (s x i + precisionApply A (fun x j => x j - m j) i x) ^ 2 ∂μ) =
        (∑ i, ∫ x, s x i ^ 2 ∂μ) - A.trace ∧
    A.trace ≤ (∑ i, ∫ x, s x i ^ 2 ∂μ) ∧
    (A.trace = (∑ i, ∫ x, s x i ^ 2 ∂μ) ↔
      ∀ᵐ x ∂μ, ∀ i, s x i = -precisionApply A (fun x j => x j - m j) i x) := by
  let s := fun x i => 2 * g x i / Real.sqrt (p x)
  have hscore : HasWeakScore μ s := by
    rw [hμ]
    exact weak_score_of_sqrt_density hApprox p g hp hu hg hWeak
  have hs : ∀ i, MemLp (fun x => s x i) 2 μ := by
    have he : volume.withDensity (fun x => ENNReal.ofReal ((Real.sqrt (p x))^2)) = μ := by
      rw [hμ]
      apply withDensity_congr_ae
      filter_upwards [hp] with x hpx
      rw [Real.sq_sqrt hpx]
    intro i
    rw [← he]
    exact square_root_score_memLp (fun x => Real.sqrt (p x)) g hu hg i
  exact fisher_trace_square_of_weak_score μ A C s hscore m hx hs hcov hAC

end

end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
