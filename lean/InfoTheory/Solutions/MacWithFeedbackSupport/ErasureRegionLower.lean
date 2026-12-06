import InfoTheory.Solutions.MacWithFeedbackSupport.ErasureRegionBound
import InfoTheory.Solutions.MacWithFeedbackSupport.ErasureRetainedInformation
import InfoTheory.Solutions.MacWithFeedbackSupport.MaskConcentration

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat coverLeungKLetterRegion)

private theorem firstPrivate_nonneg {U A B Y : Type*} [Fintype U] [Fintype A] [Fintype B]
    [Fintype Y] (V : MACChannel A B Y) (p : ProbDist U) (p₁ : U → ProbDist A) (p₂ : U → ProbDist B) :
    0 ≤ firstPrivate V p p₁ p₂ :=
  Finset.sum_nonneg fun u _ => mul_nonneg (p.nonneg u) <|
    Finset.sum_nonneg fun b _ => mul_nonneg ((p₂ u).nonneg b) (Bridge.mutualInfo_nonneg _)

private theorem secondPrivate_nonneg {U A B Y : Type*} [Fintype U] [Fintype A] [Fintype B]
    [Fintype Y] (V : MACChannel A B Y) (p : ProbDist U) (p₁ : U → ProbDist A) (p₂ : U → ProbDist B) :
    0 ≤ secondPrivate V p p₁ p₂ :=
  Finset.sum_nonneg fun u _ => mul_nonneg (p.nonneg u) <|
    Finset.sum_nonneg fun a _ => mul_nonneg ((p₁ u).nonneg a) (Bridge.mutualInfo_nonneg _)

/-- Probability of retaining at least (m) symbols in (k) half-erasure uses. -/
noncomputable def retainedProbability (m k : ℕ) : ℝ :=
  (1 / 2 : ℝ)^k * ((Finset.univ.filter (fun s : Finset (Fin k) => m ≤ s.card)).card : ℝ)

private theorem retained_average_le {m k : ℕ} {b : ℝ} (x : Finset (Fin k) → ℝ)
    (hx : ∀ s, 0 ≤ x s) (hle : ∀ s : Finset (Fin k), m ≤ s.card → b ≤ x s) :
    retainedProbability m k * b ≤ ∑ s : Finset (Fin k), (1 / 2 : ℝ)^k * x s := by
  let g := Finset.univ.filter (fun s : Finset (Fin k) => m ≤ s.card)
  unfold retainedProbability
  rw [mul_assoc, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (g.card : ℝ) * b ≤ _
  calc
    _ = ∑ s ∈ g, b := by simp
    _ ≤ ∑ s ∈ g, x s := Finset.sum_le_sum fun s hs => hle s (Finset.mem_filter.mp hs).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hx _)

variable (W : MACChannel (Fin 2) (Fin 2) (Fin 2))

open Classical in
/-- If a base rate pair uses (m) strategy symbols, lifting its inputs into (k)
physical uses preserves the pair after multiplying by (m/k) and the probability
of retaining at least (m) symbols. -/
theorem half_region_retained_lower {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    {r : ℝ × ℝ} (hr : r ∈ coverLeungKLetterRegion m W) :
    (retainedProbability m k * ((m : ℝ) / k) * r.1,
      retainedProbability m k * ((m : ℝ) / k) * r.2) ∈
        coverLeungKLetterRegion k (thinBinary W (1 / 2) (by norm_num) (by norm_num)) := by
  let V := thinBinary W (1 / 2) (by norm_num) (by norm_num)
  let c := retainedProbability m k * ((m : ℝ) / k)
  let f : ℝ × ℝ → ℝ × ℝ := fun t => (c * t.1, c * t.2)
  have hf : Continuous f := (continuous_fst.const_mul _).prodMk (continuous_snd.const_mul _)
  have hc : 0 ≤ c := by unfold c retainedProbability; positivity
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  change f r ∈ coverLeungKLetterRegion k V
  rw [region_eq_strategyLaw_with_decEq m W] at hr
  apply closure_minimal (t := f ⁻¹' coverLeungKLetterRegion k V) _
    (isClosed_closure.preimage hf) hr
  rintro t ⟨ht₁, ht₂, u, p, P₁, P₂, h₁, h₂, h₁₂⟩
  rw [strategyLaw_firstPrivate_eq] at h₁
  rw [strategyLaw_secondPrivate_eq] at h₂
  rw [strategyLaw_joint_eq] at h₁₂
  change f t ∈ coverLeungKLetterRegion k V
  rw [region_eq_strategyLaw_with_decEq k V]
  apply subset_closure
  let Q₁ : Fin u → ProbDist (MACFeedbackStrat k (Fin 2) (Fin 3)) :=
    fun a => (P₁ a).map (liftErasureStrategy 0)
  let Q₂ : Fin u → ProbDist (MACFeedbackStrat k (Fin 2) (Fin 3)) :=
    fun a => (P₂ a).map (liftErasureStrategy 0)
  have packed {a b e : ℝ} (h : a ≤ (1 / (m : ℝ)) * b) (he : retainedProbability m k * b ≤ e) :
      c * a ≤ (1 / (k : ℝ)) * e := by
    refine (mul_le_mul_of_nonneg_left h hc).trans ?_
    have hid : c * ((1 / (m : ℝ)) * b) =
        (1 / (k : ℝ)) * (retainedProbability m k * b) := by
      dsimp [c]
      field_simp
    rw [hid]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  refine ⟨mul_nonneg hc ht₁, mul_nonneg hc ht₂, u, p, Q₁, Q₂, ?_, ?_, ?_⟩
  · rw [strategyLaw_firstPrivate_eq, half_firstPrivate]
    exact packed h₁ (retained_average_le _
      (fun _ => firstPrivate_nonneg _ _ _ _) (fun b hb => (retained_information_le W b hb p P₁ P₂).1))
  · rw [strategyLaw_secondPrivate_eq, half_secondPrivate]
    exact packed h₂ (retained_average_le _
      (fun _ => secondPrivate_nonneg _ _ _ _) (fun b hb => (retained_information_le W b hb p P₁ P₂).2.1))
  · rw [strategyLaw_joint_eq, half_jointInformation]
    change c * t.1 + c * t.2 ≤ _
    rw [← mul_add]
    exact packed h₁₂ (retained_average_le _
      (fun _ => Bridge.mutualInfo_nonneg _) (fun b hb => (retained_information_le W b hb p P₁ P₂).2.2))

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.half_region_retained_lower
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
