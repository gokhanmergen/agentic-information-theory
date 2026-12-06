import InfoTheory.Solutions.MacWithFeedbackSupport.DyadicInterval
import InfoTheory.Solutions.MacWithFeedbackSupport.MacPrivateInformation
import InfoTheory.Solutions.MacWithFeedbackSupport.SelectorTwoStep
import InfoTheory.Solutions.MacWithFeedbackSupport.SupportingWeight

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Bridge (dmcPrecomp dmcRow dmc_joint_fst dmc_joint_shannonEntropy pmf_le_one)

def witnessDenom : ℕ := 4096

private theorem witnessDenom_pos : 0 < witnessDenom := by decide

/-- The probability rows for the four-auxiliary, two-use witnesses. -/
structure SelectorWitness where
  auxiliary : Fin 4 → ℕ
  first : Fin 4 → Fin 8 → ℕ
  second : Fin 4 → Fin 8 → ℕ

namespace SelectorWitness

def Valid (s : SelectorWitness) : Prop :=
  (∑ u, s.auxiliary u) = witnessDenom ∧
  (∀ u, ∑ a, s.first u a = witnessDenom) ∧
  (∀ u, ∑ b, s.second u b = witnessDenom)

instance (s : SelectorWitness) : Decidable s.Valid := by unfold Valid; infer_instance

private noncomputable def probability {A : Type*} [Fintype A] (n : A → ℕ)
    (h : ∑ a, n a = witnessDenom) : ProbDist A where
  pmf a := (n a : ℝ) / witnessDenom
  nonneg _ := by positivity
  sum_one := by
    rw [← Finset.sum_div, ← Nat.cast_sum, h]
    exact div_self (by exact_mod_cast witnessDenom_pos.ne')

noncomputable def auxiliaryLaw (s : SelectorWitness) (h : s.Valid) : ProbDist (Fin 4) :=
  probability s.auxiliary h.1

noncomputable def firstLaw (s : SelectorWitness) (h : s.Valid) (u : Fin 4) : ProbDist (Fin 8) :=
  probability (s.first u) (h.2.1 u)

noncomputable def secondLaw (s : SelectorWitness) (h : s.Valid) (u : Fin 4) : ProbDist (Fin 8) :=
  probability (s.second u) (h.2.2 u)

private def entropy {A : Type*} [Fintype A] (n : A → ℕ) (d : ℕ) : DyadicInterval :=
  DyadicInterval.sum (fun a => DyadicInterval.entropyTerm (n a) d)

private theorem entropy_sound {A : Type*} [Fintype A] (n : A → ℕ) {d : ℕ} (hd : 0 < d)
    (P : ProbDist A) (hP : ∀ a, P.pmf a = (n a : ℝ) / d) :
    (entropy n d).encloses (shannonEntropy P) := by
  apply DyadicInterval.sum_sound
  intro a
  rw [hP]
  refine DyadicInterval.entropyTerm_sound hd ?_
  have hx := pmf_le_one P a
  rw [hP, div_le_one (by exact_mod_cast hd : (0 : ℝ) < d)] at hx
  exact_mod_cast hx

private def average {A : Type*} [Fintype A] (n : A → ℕ) (v : A → DyadicInterval) : DyadicInterval :=
  DyadicInterval.sum (fun a => (v a).scale (n a) witnessDenom)

private theorem average_sound {A : Type*} [Fintype A] {n : A → ℕ} {v : A → DyadicInterval}
    {f : A → ℝ} (h : ∀ a, (v a).encloses (f a)) :
    (average n v).encloses (∑ a, ((n a : ℝ) / witnessDenom) * f a) := by
  apply DyadicInterval.sum_sound
  intro a
  simpa only [mul_comm] using DyadicInterval.scale_sound (n := n a) (h a) witnessDenom_pos

private def firstOutputCount (s : SelectorWitness) (u : Fin 4) (b : Fin 8)
    (z : Fin 2 × Fin 2) : ℕ := ∑ a, s.first u a * twoStepCount a b z

private def secondOutputCount (s : SelectorWitness) (u : Fin 4) (a : Fin 8)
    (z : Fin 2 × Fin 2) : ℕ := ∑ b, s.second u b * twoStepCount a b z

private def mixedOutputCount (s : SelectorWitness) (z : Fin 2 × Fin 2) : ℕ :=
  ∑ u, ∑ a, ∑ b, s.auxiliary u * s.first u a * s.second u b * twoStepCount a b z

private def firstOutputEntropy (s : SelectorWitness) : DyadicInterval :=
  average s.auxiliary fun u => average (s.second u) fun b =>
    entropy (s.firstOutputCount u b) (witnessDenom * 4)

private def secondOutputEntropy (s : SelectorWitness) : DyadicInterval :=
  average s.auxiliary fun u => average (s.first u) fun a =>
    entropy (s.secondOutputCount u a) (witnessDenom * 4)

private def rowEntropy (s : SelectorWitness) : DyadicInterval :=
  average s.auxiliary fun u => average (s.first u) fun a => average (s.second u) fun b =>
    entropy (twoStepCount a b) 4

private def mixedOutputEntropy (s : SelectorWitness) : DyadicInterval :=
  entropy s.mixedOutputCount (witnessDenom ^ 3 * 4)

private theorem firstOutputEntropy_sound (s : SelectorWitness) (h : s.Valid) :
    s.firstOutputEntropy.encloses
      (∑ u, (s.auxiliaryLaw h).pmf u * ∑ b, (s.secondLaw h u).pmf b *
        shannonEntropy (((dmcPrecomp twoStepSelector (fun a => (a, b))).joint (s.firstLaw h u)).snd)) := by
  apply average_sound
  intro u
  apply average_sound
  intro b
  refine entropy_sound _ (by positivity [witnessDenom_pos]) _ ?_
  intro z
  simp only [ProbDist.snd, DMC.joint, dmcPrecomp, firstLaw, probability,
    twoStepSelector_trans, firstOutputCount, Nat.cast_sum, Nat.cast_mul]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => by ring

private theorem secondOutputEntropy_sound (s : SelectorWitness) (h : s.Valid) :
    s.secondOutputEntropy.encloses
      (∑ u, (s.auxiliaryLaw h).pmf u * ∑ a, (s.firstLaw h u).pmf a *
        shannonEntropy (((dmcPrecomp twoStepSelector (fun b => (a, b))).joint (s.secondLaw h u)).snd)) := by
  apply average_sound
  intro u
  apply average_sound
  intro a
  refine entropy_sound _ (by positivity [witnessDenom_pos]) _ ?_
  intro z
  simp only [ProbDist.snd, DMC.joint, dmcPrecomp, secondLaw, probability,
    twoStepSelector_trans, secondOutputCount, Nat.cast_sum, Nat.cast_mul]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by ring

private theorem rowEntropy_sound (s : SelectorWitness) (h : s.Valid) :
    s.rowEntropy.encloses
      (∑ u, (s.auxiliaryLaw h).pmf u * ∑ a, (s.firstLaw h u).pmf a *
        ∑ b, (s.secondLaw h u).pmf b * shannonEntropy (dmcRow twoStepSelector (a, b))) := by
  apply average_sound
  intro u
  apply average_sound
  intro a
  apply average_sound
  intro b
  exact entropy_sound _ (by decide) _ (twoStepSelector_trans a b)

private theorem mixedOutputEntropy_sound (s : SelectorWitness) (h : s.Valid) :
    s.mixedOutputEntropy.encloses
      (shannonEntropy (twoStepSelector.joint
        (macInputMixture (s.auxiliaryLaw h) (s.firstLaw h) (s.secondLaw h))).snd) := by
  refine entropy_sound _ (by positivity [witnessDenom_pos]) _ ?_
  intro z
  simp only [ProbDist.snd, DMC.joint, macInputMixture, mixedOutputCount,
    auxiliaryLaw, firstLaw, secondLaw, probability, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.sum_div, twoStepSelector_trans]
  trans ∑ a : Fin 8, ∑ u : Fin 4, ∑ b : Fin 8,
    (((s.auxiliary u : ℝ) / witnessDenom) * ((s.first u a : ℝ) / witnessDenom) *
      ((s.second u b : ℝ) / witnessDenom)) * ((twoStepCount a b z : ℝ) / 4)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring

/-- Interval for the private-information sum, normalized by the horizon of two. -/
def privateSum (s : SelectorWitness) : DyadicInterval :=
  ((s.firstOutputEntropy.add s.secondOutputEntropy).scale 1 2).sub s.rowEntropy

/-- Interval for the joint information, normalized by the horizon of two. -/
def jointSum (s : SelectorWitness) : DyadicInterval :=
  (s.mixedOutputEntropy.sub s.rowEntropy).scale 1 2

theorem privateSum_sound (s : SelectorWitness) (h : s.Valid) :
    s.privateSum.encloses ((firstPrivate twoStepSelector (s.auxiliaryLaw h) (s.firstLaw h) (s.secondLaw h) +
      secondPrivate twoStepSelector (s.auxiliaryLaw h) (s.firstLaw h) (s.secondLaw h)) / 2) := by
  have hs := DyadicInterval.sub_sound
    (DyadicInterval.scale_sound (n := 1) (DyadicInterval.add_sound
      (s.firstOutputEntropy_sound h) (s.secondOutputEntropy_sound h)) (by decide : 0 < 2))
    (s.rowEntropy_sound h)
  change s.privateSum.encloses _ at hs
  unfold firstPrivate secondPrivate
  simp_rw [mutualInfo_eq_output_sub_rows, mul_sub, Finset.sum_sub_distrib,
    mul_sub, Finset.sum_sub_distrib]
  have hswap (u : Fin 4) :
      (∑ b, (s.secondLaw h u).pmf b * ∑ a, (s.firstLaw h u).pmf a *
        shannonEntropy (dmcRow (dmcPrecomp twoStepSelector (fun a' => (a', b))) a)) =
      ∑ a, (s.firstLaw h u).pmf a * ∑ b, (s.secondLaw h u).pmf b *
        shannonEntropy (dmcRow twoStepSelector (a, b)) := by
    simp only [Finset.mul_sum, dmcRow, dmcPrecomp]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hswap]
  convert hs using 1
  simp only [dmcRow, dmcPrecomp, Nat.cast_one, Nat.cast_ofNat]
  ring

theorem jointSum_sound (s : SelectorWitness) (h : s.Valid) :
    s.jointSum.encloses ((mutualInfo (twoStepSelector.joint
      (macInputMixture (s.auxiliaryLaw h) (s.firstLaw h) (s.secondLaw h)))) / 2) := by
  have hs := DyadicInterval.scale_sound (n := 1)
    (DyadicInterval.sub_sound (s.mixedOutputEntropy_sound h) (s.rowEntropy_sound h)) (by decide : 0 < 2)
  change s.jointSum.encloses _ at hs
  rw [mutualInfo_eq_output_sub_rows]
  convert hs using 1
  have hrow :
      (∑ x, (macInputMixture (s.auxiliaryLaw h) (s.firstLaw h) (s.secondLaw h)).pmf x *
        shannonEntropy (dmcRow twoStepSelector x)) =
      ∑ u, (s.auxiliaryLaw h).pmf u * ∑ a, (s.firstLaw h u).pmf a *
        ∑ b, (s.secondLaw h u).pmf b * shannonEntropy (dmcRow twoStepSelector (a, b)) := by
    simp only [macInputMixture, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [hrow]
  ring

/-- Evaluate the line supported by the witness at a weight in hundredths. -/
def score (s : SelectorWitness) (w : ℕ) : DyadicInterval :=
  (s.privateSum.scale (100 - w) 100).add (s.jointSum.scale w 100)

noncomputable def scorePair (s : SelectorWitness) (h : s.Valid) : ℝ × ℝ :=
  (((firstPrivate twoStepSelector (s.auxiliaryLaw h) (s.firstLaw h) (s.secondLaw h) +
      secondPrivate twoStepSelector (s.auxiliaryLaw h) (s.firstLaw h) (s.secondLaw h)) / 2),
    mutualInfo (twoStepSelector.joint
      (macInputMixture (s.auxiliaryLaw h) (s.firstLaw h) (s.secondLaw h))) / 2)

theorem score_sound (s : SelectorWitness) (h : s.Valid) {w : ℕ} (hw : w ≤ 100) :
    (s.score w).encloses (weightedInformation ((w : ℝ) / 100) (s.scorePair h)) := by
  have hp := DyadicInterval.scale_sound (n := 100 - w) (s.privateSum_sound h) (by decide : 0 < 100)
  have hj := DyadicInterval.scale_sound (n := w) (s.jointSum_sound h) (by decide : 0 < 100)
  have hs := DyadicInterval.add_sound hp hj
  change (s.score w).encloses _ at hs
  rw [Nat.cast_sub hw] at hs
  convert hs using 1
  unfold weightedInformation scorePair
  simp only [Prod.fst, Prod.snd, Nat.cast_ofNat]
  ring

end SelectorWitness
end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.SelectorWitness.score_sound
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
