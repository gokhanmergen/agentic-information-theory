import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.Density
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

universe u

/-- An ordered sample with the final observation split off in the successor case. -/
def Word (X : Type u) : ℕ → Type u
  | 0 => PUnit.{u+1}
  | n + 1 => Word X n × X

variable {X : Type*} [MeasurableSpace X]

instance wordMeasurable : (n : ℕ) → MeasurableSpace (Word X n)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | n + 1 => @Prod.instMeasurableSpace (Word X n) X (wordMeasurable n) inferInstance

/-- The i.i.d. product law, indexed by ordered sample length. -/
noncomputable def iid (μ : Measure X) : (n : ℕ) → Measure (Word X n)
  | 0 => Measure.dirac PUnit.unit
  | n + 1 => (iid μ n).prod μ

instance iid_isProbability (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (iid μ n) := by
  induction n with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (IsProbabilityMeasure ((iid μ n).prod μ))

/-- The product of a one-observation function over an ordered sample. -/
noncomputable def likelihood (f : X → ℝ) : (n : ℕ) → (Word X n → ℝ)
  | 0 => fun _ => 1
  | n + 1 => fun w => likelihood f n w.1 * f w.2

theorem measurable_likelihood {f : X → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (likelihood f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (ih.comp measurable_fst).mul (hf.comp measurable_snd)

theorem likelihood_nonneg {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (n : ℕ) :
    ∀ w, 0 ≤ likelihood f n w := by
  induction n with
  | zero => exact fun _ => zero_le_one
  | succ n ih => exact fun w => mul_nonneg (ih w.1) (hf w.2)

theorem likelihood_pos {f : X → ℝ} (hf : ∀ x, 0 < f x) (n : ℕ) :
    ∀ w, 0 < likelihood f n w := by
  induction n with
  | zero => exact fun _ => zero_lt_one
  | succ n ih => exact fun w => mul_pos (ih w.1) (hf w.2)

theorem likelihood_le_scale {f g : X → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hfg : ∀ x, f x ≤ c * g x) (n : ℕ) :
    ∀ w, likelihood f n w ≤ c^n * likelihood g n w := by
  induction n with
  | zero => intro w; simp [likelihood]
  | succ n ih =>
    intro w
    calc
      _ ≤ (c^n * likelihood g n w.1) * (c * g w.2) :=
        mul_le_mul (ih w.1) (hfg w.2) (hf w.2) (mul_nonneg (pow_nonneg hc _) (likelihood_nonneg hg _ _))
      _ = _ := by simp [likelihood, pow_succ]; ring

theorem likelihood_density {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : IsDensity μ f) (n : ℕ) : IsDensity (iid μ n) (likelihood f n) := by
  refine ⟨measurable_likelihood hf.measurable n, likelihood_nonneg hf.nonneg n, ?_⟩
  induction n with
  | zero => simp [likelihood, measureReal_def]
  | succ n ih =>
    change (∫ w, likelihood f n w.1 * f w.2 ∂(iid μ n).prod μ) = 1
    rw [integral_prod_mul, ih, hf.integral, one_mul]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Equal-weight mixture of product densities. -/
noncomputable def blockMixture (q : ι → X → ℝ) (n : ℕ) (w : Word X n) : ℝ :=
  (∑ i, likelihood (q i) n w) / Fintype.card ι

theorem blockMixture_density {μ : Measure X} [IsProbabilityMeasure μ] {q : ι → X → ℝ}
    (hq : ∀ i, IsDensity μ (q i)) (n : ℕ) :
    IsDensity (iid μ n) (blockMixture q n) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have h (i : ι) := likelihood_density (hq i) n
  refine ⟨(Finset.measurable_sum _ (fun i _ => (h i).measurable)).div_const _,
    fun w => div_nonneg (Finset.sum_nonneg fun i _ => (h i).nonneg w) hn.le, ?_⟩
  simp [blockMixture, integral_div,
    integral_finsetSum Finset.univ (fun i _ => (h i).integrable), (fun i => (h i).integral), hn.ne']

theorem blockMixture_pos (q : ι → X → ℝ) (hq : ∀ i x, 0 < q i x) (n : ℕ) (w : Word X n) :
    0 < blockMixture q n w :=
  div_pos (Finset.sum_pos (fun i _ => likelihood_pos (hq i) n w) Finset.univ_nonempty)
    (Nat.cast_pos.mpr Fintype.card_pos)

theorem likelihood_le_mixture (q : ι → X → ℝ) (hq : ∀ i x, 0 ≤ q i x)
    (i : ι) (n : ℕ) (w : Word X n) :
    likelihood (q i) n w ≤ (Fintype.card ι : ℝ) * blockMixture q n w := by
  classical
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  unfold blockMixture
  rw [mul_div_cancel₀ _ hn.ne']
  exact Finset.single_le_sum (fun j _ => likelihood_nonneg (hq j) n w) (Finset.mem_univ i)

/-- Pointwise domination by the smoothed mixture, including zero-likelihood samples. -/
theorem blockMixture_smooth_dominates {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : IsDensity μ f) {g : ι → X → ℝ} (hg : ∀ i, IsDensity μ (g i))
    {δ : ℝ} (hδ : 0 < δ) (i : ι) (hcover : ∀ x, |f x - g i x| ≤ δ)
    (n : ℕ) (w : Word X n) :
    likelihood f n w ≤ (Fintype.card ι : ℝ) * (1 + δ)^n *
      blockMixture (fun j => smoothCenter δ (g j)) n w := by
  have hc : 0 ≤ 1 + δ := by positivity
  have hq (j : ι) := smoothCenter_density (hg j) hδ
  calc
    _ ≤ (1+δ)^n * likelihood (smoothCenter δ (g i)) n w :=
      likelihood_le_scale hc hf.nonneg (hq i).nonneg (le_smul_smoothCenter hδ hcover) n w
    _ ≤ (1+δ)^n * ((Fintype.card ι : ℝ) * blockMixture (fun j => smoothCenter δ (g j)) n w) :=
      mul_le_mul_of_nonneg_left (likelihood_le_mixture _ (fun j => (hq j).nonneg) i n w)
        (pow_nonneg hc _)
    _ = _ := by ring

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
