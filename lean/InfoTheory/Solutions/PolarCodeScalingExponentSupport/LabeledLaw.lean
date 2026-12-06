import InfoTheory.Bridge.ChannelCoding
import InfoTheory.Bridge.ContinuityAndShearer

/-! A finite law given by a label and a conditional source distribution. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open Bridge

variable {L X Y : Type*} [Fintype L] [Fintype X] [Fintype Y]

private theorem labelLaw_pmf_ext {A : Type*} [Fintype A] {P Q : ProbDist A}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

private def conditionalDMC (P : L → ProbDist X) : DMC L X :=
  ⟨fun l => (P l).pmf, fun l => (P l).nonneg, fun l => (P l).sum_one⟩

/-- Joint law of a word and its label, with the word as the first coordinate. -/
noncomputable def labelJoint (Q : ProbDist L) (P : L → ProbDist X) : ProbDist (X × L) :=
  ((conditionalDMC P).joint Q).map (Equiv.prodComm L X)

theorem labelJoint_pmf (Q : ProbDist L) (P : L → ProbDist X) (x : X) (l : L) :
    (labelJoint Q P).pmf (x, l) = Q.pmf l * (P l).pmf x := by
  classical
  unfold labelJoint ProbDist.map DMC.joint conditionalDMC
  dsimp only
  rw [Finset.sum_eq_single (l, x)]
  · simp
  · rintro ⟨l', x'⟩ _ hn
    rw [ite_eq_right (fun h => hn (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))]
  · simp

private theorem labelJoint_hash (Q : ProbDist L) (P : L → ProbDist X) (f : X → Y) :
    (labelJoint Q P).map (fun z => (z.2, f z.1)) =
      (conditionalDMC (fun l => (P l).map f)).joint Q := by
  classical
  apply labelLaw_pmf_ext
  rintro ⟨l, y⟩
  unfold ProbDist.map DMC.joint conditionalDMC
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single l]
  · have h (x : X) : ((l, f x) = (l, y)) ↔ f x = y := by simp
    simp only [h, labelJoint_pmf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by by_cases h : f x = y <;> simp [h]
  · intro l' _ hl
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [ite_eq_right (fun h => hl (congrArg Prod.fst h))]
  · simp

private theorem map_pair_snd {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (P : ProbDist A) (f : A → B) (g : A → C) :
    (P.map (fun a => (f a, g a))).snd = P.map g := by
  classical
  apply labelLaw_pmf_ext
  intro c
  unfold ProbDist.snd ProbDist.map
  dsimp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb
    rw [ite_eq_right (fun h => hb (congrArg Prod.fst h).symm)]
  · simp

/-- Residual entropy of a labeled source after a hash, expressed as the
mean difference between the conditional input and output entropies. -/
theorem labelJoint_hash_residual (Q : ProbDist L) (P : L → ProbDist X) (f : X → Y) :
    condEntropy ((labelJoint Q P).map (fun z => (z.1, (z.2, f z.1)))) =
      ∑ l, Q.pmf l * (shannonEntropy (P l) - shannonEntropy ((P l).map f)) := by
  unfold condEntropy
  have hinj : Function.Injective (fun z : X × L => (z.1, (z.2, f z.1))) := by
    intro x y h
    exact Prod.ext (congrArg (fun z : X × (L × Y) => z.1) h)
      (congrArg (fun z : X × (L × Y) => z.2.1) h)
  rw [map_pair_snd, labelJoint_hash, shannonEntropy_map_injective _ hinj]
  unfold labelJoint
  rw [shannonEntropy_map_equiv, dmc_joint_shannonEntropy, dmc_joint_shannonEntropy]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  change shannonEntropy Q + (∑ l, Q.pmf l * shannonEntropy (P l)) -
      (shannonEntropy Q + (∑ l, Q.pmf l * shannonEntropy ((P l).map f))) = _
  ring

run_cmd do
  let decl := ``labelJoint_hash_residual
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
