import InfoTheory.PaperProofs.HolderKlFastRateSupport.FloorRate
import Mathlib.MeasureTheory.Order.Lattice

/-! # Risk from cell-wise covers with cell-dependent accuracy

Let finitely many measurable cells `S k` cover the sample space, and on each
cell let a finite family `g k i` cover the restrictions of the class to
`S k` in sup-norm with accuracy `δ k`. Gluing one centre per cell, clamping it
into an upper bracket `max(f, δ k) ≤ r ≤ f + 2 δ k` and normalizing gives a
product family of densities of log-cardinality `∑ k log T k`. If a function `H`
satisfies `4 δ_k² ≤ H(x) max(f(x), δ_k)` on every cell, the chi-square bound
gives `D(f ‖ r/∫r) ≤ ∫ H`, hence

  `minimax risk ≤ (∑ k log T k)/(n+1) + ∫ H`.

This is the envelope-adapted cover-to-risk step: the accuracy may shrink where
the class is known to be small.
-/

open MeasureTheory
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.HolderKlFastRate

open InfoTheory.PaperProofs.HolderKlLogFreeRisk

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-- Clamp a cover value into the upper bracket of accuracy `δ` and ceiling `M`. -/
noncomputable def clampCenter (M δ y : ℝ) : ℝ := max δ (min (y + δ) (M + δ))

theorem clampCenter_bounds {M δ y v : ℝ} (hδ : 0 < δ) (hv0 : 0 ≤ v) (hvM : v ≤ M)
    (hvy : |v - y| ≤ δ) :
    max v δ ≤ clampCenter M δ y ∧ clampCenter M δ y ≤ v + 2*δ := by
  have h := abs_le.mp hvy
  unfold clampCenter
  constructor
  · refine max_le ?_ (le_max_left _ _)
    exact (le_min (by linarith) (by linarith)).trans (le_max_right _ _)
  · refine max_le (by linarith) ((min_le_left _ _).trans (by linarith))

theorem clampCenter_le {M δ y : ℝ} (hM : 0 ≤ M) : clampCenter M δ y ≤ M + δ :=
  max_le (by linarith) (min_le_right _ _)

theorem clampCenter_ge (M δ y : ℝ) : δ ≤ clampCenter M δ y := le_max_left _ _

theorem measurable_clampCenter {X : Type*} [MeasurableSpace X] (M δ : ℝ) {g : X → ℝ}
    (hg : Measurable g) : Measurable fun x => clampCenter M δ (g x) :=
  measurable_const.max ((hg.add_const δ).min measurable_const)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {κ : Type*} [Fintype κ] [Nonempty κ]

/-- The glued bracket: on each point, the largest clamped centre among the cells
containing it. -/
noncomputable def cellBracket (S : κ → Set X) (δ : κ → ℝ) (M : ℝ) (g : κ → X → ℝ) : X → ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k => (S k).indicator fun x => clampCenter M (δ k) (g k x)

theorem cellBracket_apply (S : κ → Set X) (δ : κ → ℝ) (M : ℝ) (g : κ → X → ℝ) (x : X) :
    cellBracket S δ M g x =
      Finset.univ.sup' Finset.univ_nonempty fun k =>
        (S k).indicator (fun x => clampCenter M (δ k) (g k x)) x := by
  unfold cellBracket
  rw [Finset.sup'_apply]

theorem cellBracket_eq {S : κ → Set X} (hcov : ∀ x, ∃ k, x ∈ S k) {δ : κ → ℝ}
    (hδ : ∀ k, 0 < δ k) (M : ℝ) (g : κ → X → ℝ) (x : X) :
    ∃ k, x ∈ S k ∧ cellBracket S δ M g x = clampCenter M (δ k) (g k x) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
    (fun k => (S k).indicator (fun x => clampCenter M (δ k) (g k x)) x)
  rw [← cellBracket_apply] at hk
  obtain ⟨k', hk'⟩ := hcov x
  have hle : (S k').indicator (fun x => clampCenter M (δ k') (g k' x)) x ≤ cellBracket S δ M g x := by
    rw [cellBracket_apply]
    exact Finset.le_sup' (fun k => (S k).indicator (fun x => clampCenter M (δ k) (g k x)) x)
      (Finset.mem_univ k')
  rw [Set.indicator_of_mem hk'] at hle
  by_cases hx : x ∈ S k
  · exact ⟨k, hx, by rw [hk, Set.indicator_of_mem hx]⟩
  · rw [hk, Set.indicator_of_notMem hx] at hle
    exact absurd ((hδ k').trans_le ((clampCenter_ge _ _ _).trans hle)) (lt_irrefl 0)

theorem measurable_cellBracket {S : κ → Set X} (hS : ∀ k, MeasurableSet (S k)) (δ : κ → ℝ)
    (M : ℝ) {g : κ → X → ℝ} (hg : ∀ k, Measurable (g k)) :
    Measurable (cellBracket S δ M g) :=
  Finset.measurable_sup' _ fun k _ => (measurable_clampCenter M (δ k) (hg k)).indicator (hS k)

/-- **Cell-wise covers give risk `(∑ log T_k)/(n+1) + ∫ H`.** -/
theorem minimaxRisk_of_cellCovers {F : Set (X → ℝ)} {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ f ∈ F, IsDensity μ f) (hB : ∀ f ∈ F, ∀ x, f x ≤ M)
    (S : κ → Set X) (hS : ∀ k, MeasurableSet (S k)) (hcov : ∀ x, ∃ k, x ∈ S k)
    (δ : κ → ℝ) (hδ : ∀ k, 0 < δ k)
    (T : κ → ℕ) (hT : ∀ k, 0 < T k) (g : (k : κ) → Fin (T k) → X → ℝ)
    (hg : ∀ k i, Measurable (g k i))
    (hnet : ∀ f ∈ F, ∀ k, ∃ i, ∀ x ∈ S k, |f x - g k i x| ≤ δ k)
    (H : X → ℝ) (hH : Integrable H μ)
    (hHb : ∀ f ∈ F, ∀ k, ∀ x ∈ S k, 4 * δ k ^ 2 ≤ H x * max (f x) (δ k)) (n : ℕ) :
    minimaxForwardRisk μ F n ≤
      ENNReal.ofReal ((∑ k, Real.log (T k)) / ((n : ℝ)+1) + ∫ x, H x ∂μ) := by
  classical
  let ι := (k : κ) → Fin (T k)
  haveI : Nonempty ι := ⟨fun k => ⟨0, hT k⟩⟩
  let lo := Finset.univ.inf' Finset.univ_nonempty δ
  let hi := M + Finset.univ.sup' Finset.univ_nonempty δ
  have hlo : 0 < lo := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty δ
    change 0 < Finset.univ.inf' Finset.univ_nonempty δ
    rw [hk]; exact hδ k
  have hlok (k : κ) : lo ≤ δ k := Finset.inf'_le _ (Finset.mem_univ k)
  have hhik (k : κ) : M + δ k ≤ hi := by
    have := Finset.le_sup' δ (Finset.mem_univ k)
    change M + δ k ≤ M + Finset.univ.sup' Finset.univ_nonempty δ
    linarith
  let r : ι → X → ℝ := fun i => cellBracket S δ M (fun k => g k (i k))
  have hrm (i : ι) : Measurable (r i) := measurable_cellBracket hS δ M (fun k => hg k (i k))
  have hrb (i : ι) (x : X) : lo ≤ r i x ∧ r i x ≤ hi := by
    obtain ⟨k, -, hk⟩ := cellBracket_eq hcov hδ M (fun k => g k (i k)) x
    change lo ≤ cellBracket S δ M (fun k => g k (i k)) x ∧ cellBracket S δ M (fun k => g k (i k)) x ≤ hi
    rw [hk]
    exact ⟨(hlok k).trans (clampCenter_ge _ _ _), (clampCenter_le hM).trans (hhik k)⟩
  have hhi : 0 < hi := by
    have h1 := hhik (Classical.arbitrary κ)
    have h2 := hδ (Classical.arbitrary κ)
    linarith
  have hrI (i : ι) : Integrable (r i) μ :=
    Integrable.of_bound (hrm i).aestronglyMeasurable hi (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (hlo.trans_le (hrb i x).1)]; exact (hrb i x).2)
  let Z : ι → ℝ := fun i => ∫ x, r i x ∂μ
  have hZ (i : ι) : lo ≤ Z i ∧ Z i ≤ hi := by
    constructor
    · have h := integral_mono (integrable_const lo) (hrI i) (fun x => (hrb i x).1)
      simpa [measureReal_def] using h
    · have h := integral_mono (hrI i) (integrable_const hi) (fun x => (hrb i x).2)
      simpa [measureReal_def] using h
  let q : ι → X → ℝ := fun i x => r i x / Z i
  have hq (i : ι) : IsDensity μ (q i) := by
    have hZp : 0 < Z i := hlo.trans_le (hZ i).1
    refine ⟨(hrm i).div_const _, fun x => div_nonneg (hlo.trans_le (hrb i x).1).le hZp.le, ?_⟩
    change (∫ x, r i x / Z i ∂μ) = 1
    rw [integral_div]
    exact div_self hZp.ne'
  have hqb (i : ι) (x : X) : lo / hi ≤ q i x ∧ q i x ≤ hi / lo := by
    have hZp : 0 < Z i := hlo.trans_le (hZ i).1
    constructor
    · exact div_le_div₀ (hlo.trans_le (hrb i x).1).le (hrb i x).1 hZp (hZ i).2
    · exact div_le_div₀ hhi.le (hrb i x).2 hlo (hZ i).1
  have hl : 0 < lo / hi := div_pos hlo hhi
  have hest : IsEstimator μ n (prefixAverage q n) := ⟨measurable_prefixAverage hq n,
    prefixAverage_density hq (fun i x => hl.trans_le (hqb i x).1) n⟩
  have hcard : Real.log (Fintype.card ι) = ∑ k, Real.log (T k) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin, Nat.cast_prod]
    exact Real.log_prod (fun k _ => (Nat.cast_pos.mpr (hT k)).ne')
  unfold minimaxForwardRisk
  refine iInf_le_of_le (prefixAverage q n) (iInf_le_of_le hest ?_)
  refine iSup_le fun f => ?_
  have hfd := hd f f.property
  have hnetf := hnet f f.property
  choose i hi' using hnetf
  refine (forwardRisk_le_log_card_add_kl hfd (hB f f.property) hq hl hqb n i).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [hcard]
  refine add_le_add le_rfl ?_
  have hchi := kl_normalized_le_chiSq hfd (hB f f.property) (hrm i) hlo (hrb i)
  refine hchi.trans ?_
  have hpt (x : X) : (f.1 x - r i x)^2 / r i x ≤ H x := by
    obtain ⟨k, hxk, hk⟩ := cellBracket_eq hcov hδ M (fun k => g k (i k)) x
    have hrx : r i x = clampCenter M (δ k) (g k (i k) x) := hk
    obtain ⟨h1, h2⟩ := clampCenter_bounds (hδ k) (hfd.nonneg x) (hB f f.property x) (hi' k x hxk)
    rw [← hrx] at h1 h2
    have hmax : 0 < max (f.1 x) (δ k) := (hδ k).trans_le (le_max_right _ _)
    have hsq : (f.1 x - r i x)^2 ≤ 4 * δ k ^ 2 := by
      have := le_max_left (f.1 x) (δ k)
      nlinarith
    have hH := hHb f f.property k x hxk
    calc (f.1 x - r i x)^2 / r i x ≤ 4 * δ k ^ 2 / r i x :=
          div_le_div_of_nonneg_right hsq (hmax.trans_le h1).le
      _ ≤ 4 * δ k ^ 2 / max (f.1 x) (δ k) := div_le_div_of_nonneg_left (by positivity) hmax h1
      _ ≤ H x := (div_le_iff₀ hmax).2 hH
  exact integral_mono_of_nonneg (ae_of_all _ fun x =>
    div_nonneg (sq_nonneg _) (hlo.trans_le (hrb i x).1).le) hH (ae_of_all _ hpt)

run_cmd do
  for result in #[``clampCenter_bounds, ``cellBracket_eq, ``measurable_cellBracket,
      ``minimaxRisk_of_cellCovers] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlFastRate
