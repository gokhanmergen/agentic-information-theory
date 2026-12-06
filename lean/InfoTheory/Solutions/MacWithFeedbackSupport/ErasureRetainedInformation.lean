import InfoTheory.Solutions.MacWithFeedbackSupport.StrategyPadding
import InfoTheory.Solutions.MacWithFeedbackSupport.MacOutputProcessing

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat)

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

open Classical in
private theorem strategyLikelihood_extend_prefix_le {m k : ℕ} (hm : m ≤ k)
    (W : MACChannel X₁ X₂ Y)
    (idle₁ : X₁) (idle₂ : X₂) (s : MACFeedbackStrat m X₁ Y) (t : MACFeedbackStrat m X₂ Y)
    (y : Fin m → Y) :
    (∑ z : Fin k → Y, if (fun i : Fin m => z (i.castLE hm)) = y then
      strategyLikelihood W (extendStrategy idle₁ s, extendStrategy idle₂ t) z else 0) =
        strategyLikelihood W (s, t) y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact strategyLikelihood_extend_prefix (n := n) W idle₁ idle₂ s t y

open Classical in
private theorem lift_compressed_map {m k : ℕ} {X : Type*} [Fintype X]
    (mask : Finset (Fin k)) (idle : X) (P : ProbDist (MACFeedbackStrat m X (Fin 2))) :
    (P.map (liftErasureStrategy idle)).map (compressStrategy mask) =
      P.map (extendStrategy idle) := by
  rw [Bridge.map_comp_eq]
  congr 1
  funext s
  exact compress_liftErasureStrategy idle s mask

open Classical in
/-- A mask with at least as many retained positions as the original strategies have
uses preserves all three information constraints after lifting and compressing. -/
theorem retained_information_le {m k : ℕ} {U : Type*} [Fintype U]
    (W : MACChannel (Fin 2) (Fin 2) (Fin 2)) (b : Finset (Fin k)) (hm : m ≤ b.card)
    (p : ProbDist U) (P₁ P₂ : U → ProbDist (MACFeedbackStrat m (Fin 2) (Fin 2))) :
    let V := strategyChannel W m
    let W' := strategyChannel W b.card
    let Q₁ := fun u => ((P₁ u).map (liftErasureStrategy 0)).map (compressStrategy b)
    let Q₂ := fun u => ((P₂ u).map (liftErasureStrategy 0)).map (compressStrategy b)
    firstPrivate V p P₁ P₂ ≤ firstPrivate W' p Q₁ Q₂ ∧
      secondPrivate V p P₁ P₂ ≤ secondPrivate W' p Q₁ Q₂ ∧
      mutualInfo (V.joint (macInputMixture p P₁ P₂)) ≤ mutualInfo (W'.joint (macInputMixture p Q₁ Q₂)) := by
  dsimp only
  simp_rw [lift_compressed_map]
  let project (y : Fin b.card → Fin 2) (i : Fin m) := y (i.castLE hm)
  letI : DecidableEq (Fin m → Fin 2) := Classical.decEq _
  have h (s t : MACFeedbackStrat m (Fin 2) (Fin 2)) (y : Fin m → Fin 2) :
      (∑ z, if project z = y then (strategyChannel W b.card).trans
        (extendStrategy 0 s, extendStrategy 0 t) z else 0) = (strategyChannel W m).trans (s, t) y :=
    by
      have hh := strategyLikelihood_extend_prefix_le hm W 0 0 s t y
      change _ = strategyLikelihood W (s, t) y
      rw [← hh]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : project z = y
      · have hz' : (fun i : Fin m => z (i.castLE hm)) = y := hz
        simp only [ite_eq_left hz, ite_eq_left hz']
        rfl
      · have hz' : (fun i : Fin m => z (i.castLE hm)) ≠ y := hz
        simp only [ite_eq_right hz, ite_eq_right hz']
  exact ⟨firstPrivate_le_of_output_processing _ _ _ _ project h _ _ _,
    secondPrivate_le_of_output_processing _ _ _ _ project h _ _ _,
    jointInformation_le_of_output_processing _ _ _ _ project h _ _ _⟩

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.retained_information_le
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
