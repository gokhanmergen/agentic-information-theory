import Cascade.Glue
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Pull-back of a real-valued cascade converse to a quantized finite source

This module proves the measure-theoretic half of gemini Claim 3
(`attempts/cascade-rate-distortion-side-info/2026-11-26-gemini-4-neon.md`): a code for a quantized
source is also a code for the underlying real source, at the same message sizes, with
mean-squared error controlled by the finite-alphabet distortion and the quantization error.

Setting. `μ` is any probability law of a real pair `(X, Y)`; `qX, qY : ℝ → Fin K` are measurable
quantizers and `c : Fin K → ℝ` a reconstruction grid. The finite source is the law of
`(qX X, qY Y)` (`quantLaw`), with squared-error distortion `(c a - c b)²` (`sqDist c`).

* `RealCascadeConverse μ Φ` says: every blocklength-`n` real-valued cascade code (measurable
  encoders, at most `2^{n r₁}` and `2^{n r₂}` messages, reconstruction in `ℝⁿ`) has mean-squared
  error `≥ Φ r₁ r₂` on the i.i.d. source `μ^{⊗n}`. It is stated with a lower Lebesgue integral in
  `ℝ≥0∞`, so it needs no integrability side conditions.
* `cascadeCodeConverse_of_real` (proved): if `RealCascadeConverse μ Φ` holds and
  `E[(X - c(qX X))²] ≤ η²`, then for every `t > 0` the quantized source satisfies the finite
  code-level converse `CascadeCodeConverse (quantLaw μ) (sqDist c) Φ_t` with
  `Φ_t r₁ r₂ = (Φ r₁ r₂ - (1 + 1/t) η²) / (1 + t)`.
  The proof composes the finite code with the coordinatewise quantizer, uses
  `(a + b)² ≤ (1 + t) b² + (1 + 1/t) a²` pointwise (the `t`-form of Minkowski; at the optimal
  `t = η/√D` it gives `(√D + η)²`), and identifies the law of the quantized block with
  `P^{⊗n}` (`lintegral_comp_qBlock`, via `Measure.pi_pi`).
-/

open MeasureTheory
open scoped BigOperators ENNReal

namespace InfoTheory.CascadeDisproof

open InfoTheory

section Pullback

variable {K : ℕ}

/-- Coordinatewise quantization of a real pair. -/
def qPair (qX qY : ℝ → Fin K) (p : ℝ × ℝ) : Fin K × Fin K := (qX p.1, qY p.2)

theorem measurable_qPair {qX qY : ℝ → Fin K} (hqX : Measurable qX) (hqY : Measurable qY) :
    Measurable (qPair qX qY) :=
  (hqX.comp measurable_fst).prodMk (hqY.comp measurable_snd)

/-- The law of the quantized pair `(qX X, qY Y)` for `(X, Y) ~ μ`, as a finite distribution. -/
noncomputable def quantLaw (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] {qX qY : ℝ → Fin K}
    (hqX : Measurable qX) (hqY : Measurable qY) : ProbDist (Fin K × Fin K) where
  pmf ab := (μ (qPair qX qY ⁻¹' {ab})).toReal
  nonneg _ := ENNReal.toReal_nonneg
  sum_one := by
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    rw [sum_measure_preimage_singleton Finset.univ
      (fun y _ => measurable_qPair hqX hqY (measurableSet_singleton y))]
    simp

theorem ofReal_quantLaw_pmf (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] {qX qY : ℝ → Fin K}
    (hqX : Measurable qX) (hqY : Measurable qY) (ab : Fin K × Fin K) :
    ENNReal.ofReal ((quantLaw μ hqX hqY).pmf ab) = μ (qPair qX qY ⁻¹' {ab}) :=
  ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- Squared-error distortion through the reconstruction grid `c`. -/
def sqDist (c : Fin K → ℝ) : Distortion (Fin K) (Fin K) :=
  ⟨fun a b => (c a - c b) ^ 2, fun _ _ => sq_nonneg _⟩

/-- Coordinatewise quantization of a block. -/
def qBlock {n : ℕ} (qX qY : ℝ → Fin K) (ω : Fin n → ℝ × ℝ) : Fin n → Fin K × Fin K :=
  fun i => qPair qX qY (ω i)

theorem measurable_qBlock {n : ℕ} {qX qY : ℝ → Fin K} (hqX : Measurable qX)
    (hqY : Measurable qY) : Measurable (qBlock (n := n) qX qY) :=
  measurable_pi_iff.mpr fun i => (measurable_qPair hqX hqY).comp (measurable_pi_apply i)

/-- **The quantized block has law `P^{⊗n}`.** Integrating a function of the quantized block
    against `μ^{⊗n}` is the finite sum against the product pmf. -/
theorem lintegral_comp_qBlock (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    {qX qY : ℝ → Fin K} (hqX : Measurable qX) (hqY : Measurable qY) {n : ℕ}
    (G : (Fin n → Fin K × Fin K) → ℝ≥0∞) :
    ∫⁻ ω, G (qBlock qX qY ω) ∂(Measure.pi fun _ : Fin n => μ) =
      ∑ z, G z * ∏ i, ENNReal.ofReal ((quantLaw μ hqX hqY).pmf (z i)) := by
  rw [← lintegral_map (measurable_of_finite G) (measurable_qBlock hqX hqY), lintegral_fintype]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  rw [Measure.map_apply (measurable_qBlock hqX hqY) (measurableSet_singleton z)]
  have hpre : qBlock qX qY ⁻¹' {z} = Set.pi Set.univ (fun i => qPair qX qY ⁻¹' {z i}) := by
    ext ω
    simp [qBlock, funext_iff]
  rw [hpre, Measure.pi_pi]
  simp_rw [ofReal_quantLaw_pmf]

/-- One coordinate of an i.i.d. block has law `μ`. -/
theorem lintegral_coord (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] {n : ℕ} (i : Fin n)
    {B : ℝ × ℝ → ℝ≥0∞} (hB : Measurable B) :
    ∫⁻ ω, B (ω i) ∂(Measure.pi fun _ : Fin n => μ) = ∫⁻ p, B p ∂μ :=
  (measurePreserving_eval (fun _ : Fin n => μ) i).lintegral_comp hB

/-- `(a + b)² ≤ (1 + t) b² + (1 + 1/t) a²` for `t > 0` (the `t`-form of Minkowski). -/
theorem sq_add_le_of_pos (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    (a + b) ^ 2 ≤ (1 + t) * b ^ 2 + (1 + 1 / t) * a ^ 2 := by
  have h : (1 + t) * b ^ 2 + (1 + 1 / t) * a ^ 2 - (a + b) ^ 2 = (t * b - a) ^ 2 / t := by
    field_simp
    ring
  have : 0 ≤ (t * b - a) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
  linarith

/-- **Real-valued cascade code-level converse** for the i.i.d. source `μ^{⊗n}` on `(ℝ × ℝ)ⁿ`:
    Node 1 sees `Xⁿ`, the relay sees `(M₁, Yⁿ)`, Node 3 outputs `g(M₂) ∈ ℝⁿ`; every such code with
    measurable encoders and at most `2^{n r₁}`, `2^{n r₂}` messages has mean-squared error at least
    `Φ r₁ r₂`. For the Gaussian source this is gemini Claim 2 (paper Theorem 2). -/
def RealCascadeConverse (μ : Measure (ℝ × ℝ)) (Φ : ℝ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (M₁ M₂ : ℕ) (r₁ r₂ : ℝ),
    (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * r₁) → (M₂ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * r₂) →
    ∀ (f₁ : (Fin n → ℝ) → Fin M₁) (f₂ : Fin M₁ → (Fin n → ℝ) → Fin M₂)
      (g : Fin M₂ → Fin n → ℝ), Measurable f₁ → (∀ m, Measurable (f₂ m)) →
      ENNReal.ofReal (Φ r₁ r₂) ≤
        ∫⁻ ω, ENNReal.ofReal ((1 / (n : ℝ)) * ∑ i : Fin n,
          ((ω i).1 - g (f₂ (f₁ fun j => (ω j).1) fun j => (ω j).2) i) ^ 2)
          ∂(Measure.pi fun _ : Fin n => μ)

theorem cascadeCodeDist_nonneg {X Y Xh : Type*} [Fintype X] [Fintype Y] [Fintype Xh]
    (P : ProbDist (X × Y)) (d : Distortion X Xh) {n M₁ M₂ : ℕ}
    (enc₁ : (Fin n → X) → Fin M₁) (enc₂ : Fin M₁ → (Fin n → Y) → Fin M₂)
    (dec : Fin M₂ → (Fin n → Xh)) : 0 ≤ cascadeCodeDist P d enc₁ enc₂ dec :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => P.nonneg _)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => d.nonneg _ _))

/-- **Pull-back theorem.** A real-valued converse `Φ` for `μ` and a quantization-error bound
    `E[(X - c(qX X))²] ≤ η²` give, for every `t > 0`, the finite code-level converse
    `Φ_t = (Φ - (1 + 1/t) η²)/(1 + t)` for the quantized source with squared-error distortion. -/
theorem cascadeCodeConverse_of_real (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    {qX qY : ℝ → Fin K} (hqX : Measurable qX) (hqY : Measurable qY) (c : Fin K → ℝ)
    {Φ : ℝ → ℝ → ℝ} (hconv : RealCascadeConverse μ Φ) {η2 t : ℝ} (hη2 : 0 ≤ η2) (ht : 0 < t)
    (hη : ∫⁻ p, ENNReal.ofReal ((p.1 - c (qX p.1)) ^ 2) ∂μ ≤ ENNReal.ofReal η2) :
    CascadeCodeConverse (quantLaw μ hqX hqY) (sqDist c)
      (fun r₁ r₂ => (Φ r₁ r₂ - (1 + 1 / t) * η2) / (1 + t)) := by
  intro n hn M₁ M₂ r₁ r₂ hM₁ hM₂ enc₁ enc₂ dec
  set P := quantLaw μ hqX hqY with hP
  set π : Measure (Fin n → ℝ × ℝ) := Measure.pi fun _ : Fin n => μ with hπ
  have hmX : Measurable fun x : Fin n → ℝ => fun j => qX (x j) :=
    measurable_pi_iff.mpr fun j => hqX.comp (measurable_pi_apply j)
  have hmY : Measurable fun y : Fin n → ℝ => fun j => qY (y j) :=
    measurable_pi_iff.mpr fun j => hqY.comp (measurable_pi_apply j)
  -- the real code induced by the finite code
  have hR := hconv n hn M₁ M₂ r₁ r₂ hM₁ hM₂ (fun x => enc₁ fun j => qX (x j))
    (fun m y => enc₂ m fun j => qY (y j)) (fun m i => c (dec m i))
    ((measurable_of_finite enc₁).comp hmX) (fun m => (measurable_of_finite (enc₂ m)).comp hmY)
  -- the finite per-block distortion, as a function of the quantized block
  set A : (Fin n → Fin K × Fin K) → ℝ := fun z => (1 / (n : ℝ)) * ∑ i : Fin n,
    (c (z i).1 - c (dec (enc₂ (enc₁ fun j => (z j).1) fun j => (z j).2) i)) ^ 2 with hA
  set B : ℝ × ℝ → ℝ := fun p => (p.1 - c (qX p.1)) ^ 2 with hB
  have hA0 : ∀ z, 0 ≤ A z := fun z =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hB0 : ∀ p, 0 ≤ B p := fun p => sq_nonneg _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht1 : 0 ≤ 1 + 1 / t := by positivity
  -- pointwise domination
  have hpt : ∀ ω : Fin n → ℝ × ℝ,
      (1 / (n : ℝ)) * ∑ i : Fin n, ((ω i).1 -
        c (dec (enc₂ (enc₁ fun j => qX (ω j).1) fun j => qY (ω j).2) i)) ^ 2 ≤
      (1 + t) * A (qBlock qX qY ω) + (1 + 1 / t) * ((1 / (n : ℝ)) * ∑ i : Fin n, B (ω i)) := by
    intro ω
    have key : ∀ i : Fin n, ((ω i).1 -
        c (dec (enc₂ (enc₁ fun j => qX (ω j).1) fun j => qY (ω j).2) i)) ^ 2 ≤
        (1 + t) * (c (qX (ω i).1) -
          c (dec (enc₂ (enc₁ fun j => qX (ω j).1) fun j => qY (ω j).2) i)) ^ 2 +
        (1 + 1 / t) * B (ω i) := by
      intro i
      have h := sq_add_le_of_pos ((ω i).1 - c (qX (ω i).1))
        (c (qX (ω i).1) - c (dec (enc₂ (enc₁ fun j => qX (ω j).1) fun j => qY (ω j).2) i)) ht
      simp only [hB]
      convert h using 2
      ring
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hA' : A (qBlock qX qY ω) = (1 / (n : ℝ)) * ∑ i : Fin n, (c (qX (ω i).1) -
        c (dec (enc₂ (enc₁ fun j => qX (ω j).1) fun j => qY (ω j).2) i)) ^ 2 := rfl
    rw [hA']
    have h1n : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsum h1n]
  -- integrate
  have hmeasA : Measurable fun ω : Fin n → ℝ × ℝ =>
      ENNReal.ofReal ((1 + t) * A (qBlock qX qY ω)) :=
    (measurable_of_finite (fun z => ENNReal.ofReal ((1 + t) * A z))).comp
      (measurable_qBlock hqX hqY)
  have hmeasB : ∀ i : Fin n, Measurable fun ω : Fin n → ℝ × ℝ =>
      ENNReal.ofReal ((1 + 1 / t) / n * B (ω i)) := by
    intro i
    have hBm : Measurable B :=
      ((measurable_fst.sub ((measurable_of_finite c).comp (hqX.comp measurable_fst))).pow_const 2)
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.mul (hBm.comp (measurable_pi_apply i)))
  have hle : ∫⁻ ω, ENNReal.ofReal ((1 / (n : ℝ)) * ∑ i : Fin n, ((ω i).1 -
        c (dec (enc₂ (enc₁ fun j => qX (ω j).1) fun j => qY (ω j).2) i)) ^ 2) ∂π ≤
      ∫⁻ ω, (ENNReal.ofReal ((1 + t) * A (qBlock qX qY ω)) +
        ∑ i : Fin n, ENNReal.ofReal ((1 + 1 / t) / n * B (ω i))) ∂π := by
    refine lintegral_mono fun ω => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (by positivity) (hB0 _)),
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) (hA0 _))
        (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hB0 _))]
    refine ENNReal.ofReal_le_ofReal (le_trans (hpt ω) (le_of_eq ?_))
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [lintegral_add_left hmeasA, lintegral_finsetSum _ fun i _ => hmeasB i] at hle
  -- first term: the finite distortion
  have h1 : ∫⁻ ω, ENNReal.ofReal ((1 + t) * A (qBlock qX qY ω)) ∂π =
      ENNReal.ofReal ((1 + t) * cascadeCodeDist P (sqDist c) enc₁ enc₂ dec) := by
    rw [hπ, lintegral_comp_qBlock μ hqX hqY (fun z => ENNReal.ofReal ((1 + t) * A z))]
    unfold cascadeCodeDist
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => P.nonneg _), ← ENNReal.ofReal_mul
        (mul_nonneg (by linarith) (hA0 _))]
      congr 1
      simp only [hA, sqDist]
      ring
    · intro z _
      exact mul_nonneg (by linarith) (mul_nonneg (Finset.prod_nonneg fun _ _ => P.nonneg _)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  -- second term: the quantization error
  have h2 : ∑ i : Fin n, ∫⁻ ω, ENNReal.ofReal ((1 + 1 / t) / n * B (ω i)) ∂π ≤
      ENNReal.ofReal ((1 + 1 / t) * η2) := by
    have hBm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((1 + 1 / t) / n * B p) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul
        ((measurable_fst.sub ((measurable_of_finite c).comp (hqX.comp measurable_fst))).pow_const 2))
    have hcoord : ∀ i : Fin n, ∫⁻ ω, ENNReal.ofReal ((1 + 1 / t) / n * B (ω i)) ∂π =
        ENNReal.ofReal ((1 + 1 / t) / n) * ∫⁻ p, ENNReal.ofReal (B p) ∂μ := by
      intro i
      rw [hπ, lintegral_coord μ i hBm]
      simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (1 + 1 / t) / n)]
      have hBmeas : Measurable B :=
        (measurable_fst.sub ((measurable_of_finite c).comp (hqX.comp measurable_fst))).pow_const 2
      exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hBmeas)
    simp_rw [hcoord]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (n : ℝ≥0∞) * (ENNReal.ofReal ((1 + 1 / t) / n) * ∫⁻ p, ENNReal.ofReal (B p) ∂μ)
        ≤ (n : ℝ≥0∞) * (ENNReal.ofReal ((1 + 1 / t) / n) * ENNReal.ofReal η2) := by
          gcongr
      _ = ENNReal.ofReal ((1 + 1 / t) * η2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  -- combine
  have hfin : ENNReal.ofReal (Φ r₁ r₂) ≤
      ENNReal.ofReal ((1 + t) * cascadeCodeDist P (sqDist c) enc₁ enc₂ dec + (1 + 1 / t) * η2) := by
    rw [ENNReal.ofReal_add (mul_nonneg (by linarith) (cascadeCodeDist_nonneg _ _ _ _ _))
      (mul_nonneg ht1 hη2)]
    calc ENNReal.ofReal (Φ r₁ r₂) ≤ _ := hR
      _ ≤ _ := hle
      _ ≤ _ := by rw [h1]; gcongr
  have hreal := (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (mul_nonneg (by linarith) (cascadeCodeDist_nonneg _ _ _ _ _)) (mul_nonneg ht1 hη2))).mp hfin
  rw [div_le_iff₀ (by linarith)]
  linarith

end Pullback

end InfoTheory.CascadeDisproof

#print axioms InfoTheory.CascadeDisproof.cascadeCodeConverse_of_real
