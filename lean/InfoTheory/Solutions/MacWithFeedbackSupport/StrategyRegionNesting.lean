import InfoTheory.Solutions.MacWithFeedbackSupport.IndependentBlocks
import InfoTheory.Solutions.MacWithFeedbackSupport.StrategyConcatenation
import InfoTheory.Solutions.MacWithFeedbackSupport.ErasureRegionBound

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open Set
open InfoTheory.Bridge (sum_pmf_mul_comp)
open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat coverLeungKLetterRegion)

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y] [DecidableEq Y]

/-- Unclosed strategy region written directly as the three information inequalities. -/
noncomputable def rawStrategyRegion (k : ℕ) (W : MACChannel X₁ X₂ Y) : Set (ℝ × ℝ) :=
  {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧
    ∃ (u : ℕ) (p : ProbDist (Fin u)) (P₁ : Fin u → ProbDist (MACFeedbackStrat k X₁ Y))
      (P₂ : Fin u → ProbDist (MACFeedbackStrat k X₂ Y)),
      let V := strategyChannel W k
      r.1 ≤ (1 / (k : ℝ)) * firstPrivate V p P₁ P₂ ∧
      r.2 ≤ (1 / (k : ℝ)) * secondPrivate V p P₁ P₂ ∧
      r.1 + r.2 ≤ (1 / (k : ℝ)) * mutualInfo (V.joint (macInputMixture p P₁ P₂)) }

theorem region_eq_closure_rawStrategyRegion (k : ℕ) (W : MACChannel X₁ X₂ Y) :
    coverLeungKLetterRegion k W = closure (rawStrategyRegion k W) := by
  rw [region_eq_strategyLaw_with_decEq]
  unfold rawStrategyRegion
  simp only [strategyLaw_firstPrivate_eq, strategyLaw_secondPrivate_eq, strategyLaw_joint_eq]

open Classical in
private theorem firstPrivate_reindex {A B Z U V : Type*}
    [Fintype A] [Fintype B] [Fintype Z] [Fintype U] [Fintype V]
    (W : MACChannel A B Z) (e : U ≃ V)
    (p : ProbDist U) (p₁ : U → ProbDist A) (p₂ : U → ProbDist B) :
    firstPrivate W (p.map e) (p₁ ∘ e.symm) (p₂ ∘ e.symm) = firstPrivate W p p₁ p₂ := by
  unfold firstPrivate
  rw [← sum_pmf_mul_comp]
  simp

open Classical in
private theorem secondPrivate_reindex {A B Z U V : Type*}
    [Fintype A] [Fintype B] [Fintype Z] [Fintype U] [Fintype V]
    (W : MACChannel A B Z) (e : U ≃ V)
    (p : ProbDist U) (p₁ : U → ProbDist A) (p₂ : U → ProbDist B) :
    secondPrivate W (p.map e) (p₁ ∘ e.symm) (p₂ ∘ e.symm) = secondPrivate W p p₁ p₂ := by
  unfold secondPrivate
  rw [← sum_pmf_mul_comp]
  simp

open Classical in
private theorem mixture_reindex {A B U V : Type*}
    [Fintype A] [Fintype B] [Fintype U] [Fintype V]
    (e : U ≃ V) (p : ProbDist U) (p₁ : U → ProbDist A) (p₂ : U → ProbDist B) :
    macInputMixture (p.map e) (p₁ ∘ e.symm) (p₂ ∘ e.symm) = macInputMixture p p₁ p₂ := by
  unfold macInputMixture
  congr 1
  funext a
  simp only [mul_assoc]
  rw [← sum_pmf_mul_comp]
  simp

private theorem independent_to_concat {m n : ℕ} (W : MACChannel X₁ X₂ Y) :
    ∀ (a : MACFeedbackStrat m X₁ Y × MACFeedbackStrat n X₁ Y)
      (b : MACFeedbackStrat m X₂ Y × MACFeedbackStrat n X₂ Y)
      (z : (Fin m → Y) × (Fin n → Y)),
      (independentMAC (strategyChannel W m) (strategyChannel W n)).trans (a, b) z =
        (strategyChannel W (m + n)).trans (concatStrategy a.1 a.2, concatStrategy b.1 b.2)
          ((wordSplit m n).symm z) := by
  intro a b z
  exact (strategyLikelihood_concat W a.1 a.2 b.1 b.2 z.1 z.2).symm

/-- Concatenating independent auxiliaries and strategy priors adds all three
unnormalized information constraints. -/
theorem concatStrategy_information {m n u v : ℕ} (W : MACChannel X₁ X₂ Y)
    (p : ProbDist (Fin u)) (p₁ : Fin u → ProbDist (MACFeedbackStrat m X₁ Y))
    (p₂ : Fin u → ProbDist (MACFeedbackStrat m X₂ Y))
    (q : ProbDist (Fin v)) (q₁ : Fin v → ProbDist (MACFeedbackStrat n X₁ Y))
    (q₂ : Fin v → ProbDist (MACFeedbackStrat n X₂ Y)) :
    let V := strategyChannel W m
    let R := strategyChannel W n
    let S := strategyChannel W (m + n)
    ∃ (j : ℕ) (r : ProbDist (Fin j)) (r₁ : Fin j → ProbDist (MACFeedbackStrat (m + n) X₁ Y))
      (r₂ : Fin j → ProbDist (MACFeedbackStrat (m + n) X₂ Y)),
      firstPrivate S r r₁ r₂ = firstPrivate V p p₁ p₂ + firstPrivate R q q₁ q₂ ∧
      secondPrivate S r r₁ r₂ = secondPrivate V p p₁ p₂ + secondPrivate R q q₁ q₂ ∧
      mutualInfo (S.joint (macInputMixture r r₁ r₂)) =
        mutualInfo (V.joint (macInputMixture p p₁ p₂)) + mutualInfo (R.joint (macInputMixture q q₁ q₂)) := by
  let f := fun ab : MACFeedbackStrat m X₁ Y × MACFeedbackStrat n X₁ Y => concatStrategy ab.1 ab.2
  let g := fun ab : MACFeedbackStrat m X₂ Y × MACFeedbackStrat n X₂ Y => concatStrategy ab.1 ab.2
  let P₁ := fun a : Fin u × Fin v => (p₁ a.1).prod (q₁ a.2)
  let P₂ := fun a : Fin u × Fin v => (p₂ a.1).prod (q₂ a.2)
  let cf₁ := fun a => (P₁ a).map f
  let cf₂ := fun a => (P₂ a).map g
  let e : Fin u × Fin v ≃ Fin (u * v) := finProdFinEquiv
  let R := independentMAC (strategyChannel W m) (strategyChannel W n)
  let S := strategyChannel W (m + n)
  refine ⟨u * v, (p.prod q).map e, cf₁ ∘ e.symm, cf₂ ∘ e.symm, ?_, ?_, ?_⟩
  · change firstPrivate S _ _ _ = _
    rw [firstPrivate_reindex]
    rw [← firstPrivate_symbolMaps R S f g (wordSplit m n).symm (independent_to_concat W)]
    exact independentMAC_firstPrivate _ _ _ _ _ _ _ _
  · change secondPrivate S _ _ _ = _
    rw [secondPrivate_reindex]
    rw [← secondPrivate_symbolMaps R S f g (wordSplit m n).symm (independent_to_concat W)]
    exact independentMAC_secondPrivate _ _ _ _ _ _ _ _
  · change mutualInfo (S.joint _) = _
    rw [mixture_reindex]
    rw [← jointInformation_symbolMaps R S f g (wordSplit m n).symm (independent_to_concat W)]
    exact independentMAC_jointInformation _ _ _ _ _ _ _ _

/-- Two independent strategy blocks preserve a rate pair that is feasible in both. -/
theorem rawStrategyRegion_add {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (W : MACChannel X₁ X₂ Y) {r : ℝ × ℝ}
    (hr : r ∈ rawStrategyRegion m W) (hs : r ∈ rawStrategyRegion n W) :
    r ∈ rawStrategyRegion (m + n) W := by
  obtain ⟨hr₁, hr₂, u, p, p₁, p₂, h₁, h₂, h₁₂⟩ := hr
  obtain ⟨_, _, v, q, q₁, q₂, g₁, g₂, g₁₂⟩ := hs
  have hscale {x a b : ℝ} (ha : x ≤ (1 / (m : ℝ)) * a) (hb : x ≤ (1 / (n : ℝ)) * b) :
      x ≤ (1 / ((m + n : ℕ) : ℝ)) * (a + b) := by
    have dm : (0 : ℝ) < m := by exact_mod_cast hm
    have dn : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by positivity
    rw [one_div, inv_mul_eq_div] at ha hb ⊢
    apply (le_div_iff₀ hs).mpr
    have h := add_le_add ((le_div_iff₀ dm).mp ha) ((le_div_iff₀ dn).mp hb)
    simpa only [Nat.cast_add, mul_add] using h
  obtain ⟨j, z, z₁, z₂, J₁, J₂, J₁₂⟩ := concatStrategy_information W p p₁ p₂ q q₁ q₂
  refine ⟨hr₁, hr₂, j, z, z₁, z₂, ?_, ?_, ?_⟩
  · simpa only [J₁] using hscale h₁ g₁
  · simpa only [J₂] using hscale h₂ g₂
  · simpa only [J₁₂] using hscale h₁₂ g₁₂

/-- The exact Cover–Leung strategy regions are nested along positive multiples. -/
theorem strategyRegion_divisibility {m : ℕ} (hm : 0 < m) (n : ℕ) (hn : 0 < n)
    (W : MACChannel X₁ X₂ Y) :
    coverLeungKLetterRegion m W ⊆ coverLeungKLetterRegion (n * m) W := by
  simp only [region_eq_closure_rawStrategyRegion]
  apply closure_mono
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; simpa using (Subset.rfl : rawStrategyRegion m W ⊆ rawStrategyRegion m W)
    · intro r hr
      rw [Nat.succ_mul]
      exact rawStrategyRegion_add (Nat.mul_pos (Nat.pos_of_ne_zero h) hm) hm W
        (ih (Nat.pos_of_ne_zero h) hr) hr

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.strategyRegion_divisibility
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
