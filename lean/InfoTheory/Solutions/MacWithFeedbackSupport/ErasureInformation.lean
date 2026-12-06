import InfoTheory.Solutions.MacWithFeedbackSupport.ErasureMask
import InfoTheory.Solutions.MacWithFeedbackSupport.FlaggedInformation
import Mathlib.Data.Fintype.Powerset

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat)
open InfoTheory.Bridge (dmcPrecomp dmcPrecomp_mutualInfo_eq)

variable {k : ℕ}

private abbrev BinaryStrategies (k : ℕ) (Y : Type*) :=
  MACFeedbackStrat k (Fin 2) Y × MACFeedbackStrat k (Fin 2) Y

def compressPair (mask : Finset (Fin k)) (st : BinaryStrategies k (Fin 3)) :
    BinaryStrategies mask.card (Fin 2) :=
  (compressStrategy mask st.1, compressStrategy mask st.2)

private theorem uniformMask_pmf (s : Finset (Fin k)) :
    (ProbDist.uniform (α := Finset (Fin k))).pmf s = (1 / 2 : ℝ) ^ k := by
  simp only [ProbDist.uniform, Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    div_pow, one_pow]

open Classical in
/-- The joint-output information in the frozen region is the average of the joint-output
informations of the strategy channels with their masks fixed. -/
theorem half_strategy_mutualInfo (W : MACChannel (Fin 2) (Fin 2) (Fin 2))
    (P : ProbDist (BinaryStrategies k (Fin 3))) :
    mutualInfo ((strategyChannel (thinBinary W (1 / 2) (by norm_num) (by norm_num)) k).joint P) =
      ∑ mask : Finset (Fin k), (1 / 2 : ℝ) ^ k *
        mutualInfo ((strategyChannel W mask.card).joint (P.map (compressPair mask))) := by
  let G : ∀ mask : Finset (Fin k), DMC (BinaryStrategies k (Fin 3)) (Fin mask.card → Fin 2) :=
    fun mask => dmcPrecomp (strategyChannel W mask.card) (compressPair mask)
  let p := ProbDist.uniform (α := Finset (Fin k))
  have heq (st : BinaryStrategies k (Fin 3))
      (z : Σ mask : Finset (Fin k), Fin mask.card → Fin 2) :
      (flagChannel p G).trans st z =
        (strategyChannel (thinBinary W (1 / 2) (by norm_num) (by norm_num)) k).trans st
          (maskOutputEquiv k z) := by
    change p.pmf z.1 * strategyLikelihood W (compressPair z.1 st) z.2 =
      strategyLikelihood (thinBinary W (1 / 2) (by norm_num) (by norm_num)) st
        (insertErasures z.1 z.2)
    rw [show p.pmf z.1 = (1 / 2 : ℝ) ^ k from uniformMask_pmf z.1]
    exact (half_mask_transition W z.1 st.1 st.2 z.2).symm
  rw [← channel_mutualInfo_of_output_equiv _ _ (maskOutputEquiv k) heq P]
  rw [flagChannel_mutualInfo]
  exact Finset.sum_congr rfl fun mask _ => by
    dsimp only [G, p]
    rw [uniformMask_pmf, dmcPrecomp_mutualInfo_eq]

open Classical in
/-- The same mask identity when the strategy pair is a deterministic function of an input.
In particular the input can be one user's strategy with the other strategy fixed. -/
theorem half_strategy_precomp_mutualInfo {A : Type*} [Fintype A]
    (W : MACChannel (Fin 2) (Fin 2) (Fin 2)) (P : ProbDist A)
    (enc : A → BinaryStrategies k (Fin 3)) :
    mutualInfo ((dmcPrecomp
      (strategyChannel (thinBinary W (1 / 2) (by norm_num) (by norm_num)) k) enc).joint P) =
      ∑ mask : Finset (Fin k), (1 / 2 : ℝ) ^ k *
        mutualInfo ((dmcPrecomp (strategyChannel W mask.card) (compressPair mask ∘ enc)).joint P) := by
  simp_rw [dmcPrecomp_mutualInfo_eq, ← Bridge.map_comp_eq]
  exact half_strategy_mutualInfo W (P.map enc)

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.half_strategy_mutualInfo,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.half_strategy_precomp_mutualInfo] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
