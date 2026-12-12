import InfoTheory.PaperProofs.QubitEdgePenalty

/-! The remaining short-block estimate stated directly on a posterior ensemble.
No lower bound on its output probabilities or on its conditional entropies
is assumed. The entropy comparison on Hamming neighbours is a hypothesis. -/

open scoped BigOperators Matrix
open InfoTheory.Bridge
namespace InfoTheory.PaperProofs.QubitShortBlock
open QubitEdgePenalty QubitUniformHorizon

abbrev Word (k : ℕ) := Fin k → Bool

/-- Data for a purification, indexed by observed and original words.
The error part of each normalized vector is orthogonal to the no-error sector. -/
structure Ensemble (k : ℕ) (q : ℝ) where
  P : Word k → ℝ
  d : Word k → ℝ
  b : Word k → ℝ
  p : Word k → Word k → ℝ
  ψ : Word k → Fin (2^k) → ℂ
  τ : Word k → DensityMatrix (2^k)
  ω : Word k → DensityMatrix (2^k)
  err : Word k → EuclideanSpace ℂ (Word k × Word k)
  hP : ∀ x, 0 ≤ P x
  hP1 : ∑ x, P x = 1
  hd : ∀ x, 0 < d x
  hd1 : ∑ x, d x = 1
  hb : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1
  hp : ∀ x y, 0 ≤ p x y
  hψ : ∀ x, ∑ i, ‖ψ x i‖ ^ 2 = 1
  hτ : ∀ x, (τ x).mat = ∑ y, (p x y : ℂ) • (pureState (ψ y) (hψ y)).mat
  hmix : ∀ x, (τ x).mat = ((1 - b x : ℝ) : ℂ) • (pureState (ψ x) (hψ x)).mat +
    (b x : ℂ) • (ω x).mat
  herr : ∀ x, ‖err x‖ = Real.sqrt (b x)
  hzero : ∀ x, d x * (1 - b x) = (1 - q)^k * P x
  hsingle : ∀ x i, d x * p x (flipBit i x) = q * (1 - q)^(k - 1) * P (flipBit i x)

variable {k : ℕ} {q : ℝ} (E : Ensemble k q)
noncomputable def base (x y : Word k) : ℂ := ∑ j, star (E.ψ x j) * E.ψ y j
noncomputable def overlap (x y : Word k) : ℂ :=
  (Real.sqrt ((1 - E.b x) * (1 - E.b y)) : ℂ) * base E x y +
  inner ℂ (E.err x) (E.err y)
noncomputable def loss (x : Word k) : ℝ :=
  E.d x * (Real.log 2 * vonNeumannEntropy (E.τ x))

noncomputable def comparison (z : ℝ) : ℝ :=
  10^6 * z^2 - (∑ x, loss E x) + 40 * q *
    ∑ x, ∑ y ∈ Finset.univ.filter (fun y => hammingDist x y = 1),
      edgeWeight (E.d x) (E.d y) * (1 - ‖overlap E x y‖ ^ 2)

private def neighbor (x : Word k) : Fin k ↪ Word k :=
  ⟨fun i => flipBit i x, by
    intro i j hij
    by_contra h
    have hh := congrFun hij i
    cases hx : x i <;> simp [flipBit, h, hx] at hh⟩

theorem comparison_le (hk : 0 < k) {z : ℝ}
    (hqz : 80 * (k : ℝ) * q = z) (hz : 0 < z) (hzsmall : z ≤ 1/2) :
    comparison E z ≤ converseBound z := by
  refine le_converseBound flipBit flipBit_involutive hk E.d E.b E.P (loss E)
    (fun x y => ‖base E x y‖) (fun x y => ‖overlap E x y‖)
    E.hd E.hd1 E.hb E.hP E.hP1 ?_ ?_ ?_ (fun _ _ => norm_nonneg _) ?_
    hqz hz hzsmall E.hzero ?_ ?_
  · intro x
    exact mul_nonneg (E.hd x).le (mul_nonneg (Real.log_nonneg (by norm_num))
      (vonNeumannEntropy_nonneg _))
  · intro x y
    refine ⟨norm_nonneg _, ?_⟩
    have h : ‖base E x y‖ ^ 2 ≤ 1 :=
      unit_overlap_sq_le_one _ _ (E.hψ x) (E.hψ y)
    nlinarith
  · intro x y
    have hs : star (base E x y) = base E y x := by
      simp [base, star_sum, star_mul', mul_comm]
    rw [← hs, norm_star]
  · intro x y
    exact overlap_lower_of_components _ _ _ _ (E.hb x).1 (E.herr x) (E.herr y) rfl
  · intro x hx
    have hm := E.hmix x
    exact nats_entropy_penalty_of_selected_flips (E.τ x) (E.ω x) (E.ψ x) E.ψ
      (E.hψ x) E.hψ (E.p x) (E.hp x) (E.hτ x) (neighbor x) (fun i => E.P (flipBit i x))
      (a := 1-E.b x) (q := q) (sub_le_sub_left hx 1) (sub_le_self _ (E.hb x).1)
      (E.hd x).le (by simpa only [sub_sub_cancel] using hm) (E.hsingle x)
  · rw [cube_edgeSum_eq_hamming_filter]
    exact le_rfl

end InfoTheory.PaperProofs.QubitShortBlock
run_cmd do
  for result in #[``InfoTheory.PaperProofs.QubitShortBlock.comparison_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
