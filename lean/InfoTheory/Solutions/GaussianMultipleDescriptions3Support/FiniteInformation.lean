import InfoTheory.Solutions.GaussianMultipleDescriptions3Support.FiniteCells
import InfoTheory.Known.GaussianAchievability

/-! Joint encoder laws and the finite Donsker–Varadhan mutual-information inequality. -/

open MeasureTheory
open scoped BigOperators ENNReal
namespace InfoTheory.GaussianMD3Converse


private lemma probDist_ext {A : Type*} [Fintype A] {P Q : ProbDist A}
    (h : P.pmf = Q.pmf) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

section Marginals

variable {X A B : Type*} [MeasurableSpace X]
  [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
  (μ : Measure X) [IsProbabilityMeasure μ]

noncomputable def pairLaw {f : X → A} {g : X → B} (hf : Measurable f)
    (hg : Measurable g) : ProbDist (A × B) :=
  sourceLaw μ (hf.prodMk hg)

lemma pairLaw_fst {f : X → A} {g : X → B} (hf : Measurable f) (hg : Measurable g) :
    (pairLaw μ hf hg).fst = sourceLaw μ hf := by
  apply probDist_ext
  funext a
  change (∑ b : B, μ.real ((fun x => (f x, g x)) ⁻¹' {(a, b)})) =
    μ.real (f ⁻¹' {a})
  let C : B → Set X := fun b => (fun x => (f x, g x)) ⁻¹' {(a, b)}
  have hu : ⋃ b, C b = f ⁻¹' {a} := by
    ext x
    simp [C, Prod.mk.injEq]
  rw [← hu, measureReal_iUnion_fintype]
  · intro b b' hneq
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    simp [C, Prod.mk.injEq] at hx hx'
    exact hneq (hx.2.symm.trans hx'.2)
  · intro b
    exact (hf.prodMk hg) (measurableSet_singleton _)

lemma pairLaw_snd {f : X → A} {g : X → B} (hf : Measurable f) (hg : Measurable g) :
    (pairLaw μ hf hg).snd = sourceLaw μ hg := by
  apply probDist_ext
  funext b
  change (∑ a : A, μ.real ((fun x => (f x, g x)) ⁻¹' {(a, b)})) =
    μ.real (g ⁻¹' {b})
  let C : A → Set X := fun a => (fun x => (f x, g x)) ⁻¹' {(a, b)}
  have hu : ⋃ a, C a = g ⁻¹' {b} := by
    ext x
    simp [C, Prod.mk.injEq]
  rw [← hu, measureReal_iUnion_fintype]
  · intro a a' hneq
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    simp [C, Prod.mk.injEq] at hx hx'
    exact hneq (hx.1.symm.trans hx'.1)
  · intro a
    exact (hf.prodMk hg) (measurableSet_singleton _)

lemma integral_pairLaw {f : X → A} {g : X → B} (hf : Measurable f) (hg : Measurable g)
    (T : A → B → ℝ) :
    ∫ x, T (f x) (g x) ∂μ = ∑ a, ∑ b, (pairLaw μ hf hg).pmf (a, b) * T a b := by
  rw [integral_cellSelected μ (hf.prodMk hg) (g := fun ab _ => T ab.1 ab.2)
    (fun _ => integrable_const _), Fintype.sum_prod_type]
  simp only [setIntegral_const, smul_eq_mul]
  rfl

end Marginals

section DV

variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]

noncomputable def channelOfJoint (p : ProbDist (A × B)) : DMC A B where
  trans a b := if p.fst.pmf a = 0 then ProbDist.uniform.pmf b else p.pmf (a, b) / p.fst.pmf a
  nonneg a b := by
    split_ifs
    · exact ProbDist.uniform.nonneg b
    · exact div_nonneg (p.nonneg _) (p.fst.nonneg _)
  sum_one a := by
    by_cases hz : p.fst.pmf a = 0
    · simp only [hz, ite_true, ProbDist.uniform.sum_one]
    · simp only [hz, ite_false, ← Finset.sum_div]
      change p.fst.pmf a / p.fst.pmf a = 1
      exact div_self hz

lemma joint_channelOfJoint (p : ProbDist (A × B)) :
    (channelOfJoint p).joint p.fst = p := by
  apply probDist_ext
  funext ab
  rcases ab with ⟨a, b⟩
  change p.fst.pmf a * (channelOfJoint p).trans a b = p.pmf (a, b)
  change p.fst.pmf a * (if p.fst.pmf a = 0 then ProbDist.uniform.pmf b else p.pmf (a, b) / p.fst.pmf a) = p.pmf (a, b)
  split_ifs with hz
  · have hle := Known.pmf_le_fst p a b
    rw [hz] at hle
    rw [hz, zero_mul]
    exact (le_antisymm hle (p.nonneg _)).symm
  · field_simp

lemma joint_dv (p : ProbDist (A × B)) (T : A → B → ℝ) :
    (∑ a, ∑ b, p.pmf (a, b) * T a b) -
      Real.log (∑ a, ∑ b, p.fst.pmf a * p.snd.pmf b * Real.exp (T a b)) ≤
      mutualInfo p * Real.log 2 := by
  let W := channelOfJoint p
  have h := Known.GaussianAchievability.mutualInfo_ge_dv W p.fst T
  change (∑ a, ∑ b, (W.joint p.fst).pmf (a, b) * T a b) -
    Real.log (∑ a, ∑ b, p.fst.pmf a * (W.joint p.fst).snd.pmf b * Real.exp (T a b)) ≤
      mutualInfo (W.joint p.fst) * Real.log 2 at h
  rwa [joint_channelOfJoint] at h

end DV

end InfoTheory.GaussianMD3Converse
