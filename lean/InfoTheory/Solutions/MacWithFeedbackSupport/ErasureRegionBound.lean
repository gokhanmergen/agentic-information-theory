import InfoTheory.Solutions.MacWithFeedbackSupport.ErasurePrivateInformation
import InfoTheory.Solutions.MacWithFeedbackSupport.MacSymbolMaps
import InfoTheory.Solutions.MacWithFeedbackSupport.MaskSupportBound
import InfoTheory.Solutions.MacWithFeedbackSupport.SupportingWeight

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open Set
open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat coverLeungKLetterRegion)

variable {Y : Type*} [Fintype Y] [inst : DecidableEq Y]

open Classical in
theorem region_eq_strategyLaw_with_decEq {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
    (k : ℕ) (W : MACChannel X₁ X₂ Y) :
    coverLeungKLetterRegion k W =
      closure { r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧
        ∃ (u : ℕ) (Pu : ProbDist (Fin u))
          (P₁ : Fin u → ProbDist (MACFeedbackStrat k X₁ Y))
          (P₂ : Fin u → ProbDist (MACFeedbackStrat k X₂ Y)),
          let J := strategyLaw W Pu P₁ P₂
          r.1 ≤ (1 / (k : ℝ)) *
            condMutualInfo (J.map (fun t => (t.2.1, t.2.2.2, (t.2.2.1, t.1)))) ∧
          r.2 ≤ (1 / (k : ℝ)) *
            condMutualInfo (J.map (fun t => (t.2.2.1, t.2.2.2, (t.2.1, t.1)))) ∧
          r.1 + r.2 ≤ (1 / (k : ℝ)) *
            mutualInfo (J.map (fun t => ((t.2.1, t.2.2.1), t.2.2.2))) } := by
  have he : inst = Classical.decEq Y := Subsingleton.elim _ _
  subst inst
  exact region_eq_strategyLaw k W

/-- The unnormalized support functional of the three information constraints. -/
noncomputable def strategySupport {k u : ℕ} (W : MACChannel (Fin 2) (Fin 2) Y)
    (w : ℝ) (p : ProbDist (Fin u)) (P₁ P₂ : Fin u → ProbDist (MACFeedbackStrat k (Fin 2) Y)) : ℝ :=
  let V := strategyChannel W k
  weightedInformation w (firstPrivate V p P₁ P₂ + secondPrivate V p P₁ P₂,
    mutualInfo (V.joint (macInputMixture p P₁ P₂)))

open Classical in
/-- The unconditional joint-information constraint also averages under the same
separate maps on the two conditional strategy priors. -/
theorem half_jointInformation {k u : ℕ} (W : MACChannel (Fin 2) (Fin 2) (Fin 2))
    (p : ProbDist (Fin u)) (P₁ P₂ : Fin u → ProbDist (MACFeedbackStrat k (Fin 2) (Fin 3))) :
    mutualInfo ((strategyChannel (thinBinary W (1 / 2) (by norm_num) (by norm_num)) k).joint
        (macInputMixture p P₁ P₂)) =
      ∑ m : Finset (Fin k), (1 / 2 : ℝ)^k * mutualInfo ((strategyChannel W m.card).joint
        (macInputMixture p (fun u => (P₁ u).map (compressStrategy m))
          (fun u => (P₂ u).map (compressStrategy m)))) := by
  rw [half_strategy_mutualInfo]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show (macInputMixture p P₁ P₂).map (compressPair m) =
      macInputMixture p (fun u => (P₁ u).map (compressStrategy m))
        (fun u => (P₂ u).map (compressStrategy m)) from
    macInputMixture_map p P₁ P₂ (compressStrategy m) (compressStrategy m)]

open Classical in
/-- The support of a half-erasure law averages its exact compressed strategy supports. -/
theorem half_strategySupport {k u : ℕ} (W : MACChannel (Fin 2) (Fin 2) (Fin 2))
    (w : ℝ) (p : ProbDist (Fin u)) (P₁ P₂ : Fin u → ProbDist (MACFeedbackStrat k (Fin 2) (Fin 3))) :
    strategySupport (thinBinary W (1 / 2) (by norm_num) (by norm_num)) w p P₁ P₂ =
      (1 / 2 : ℝ)^k * ∑ m : Finset (Fin k), strategySupport W w p
        (fun u => (P₁ u).map (compressStrategy m)) (fun u => (P₂ u).map (compressStrategy m)) := by
  simp only [strategySupport, weightedInformation, Prod.fst, Prod.snd]
  rw [half_firstPrivate, half_secondPrivate, half_jointInformation]
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

open Classical in
/-- A one-step deficit and a global base-channel support bound give a strict
finite-horizon upper bound on the thinned Cover–Leung sum rate. -/
theorem half_region_sum_le {k : ℕ} (hk : 0 < k) (W : MACChannel (Fin 2) (Fin 2) (Fin 2))
    {w cap gap : ℝ} (hw : w ∈ Icc 0 1)
    (hcap : ∀ (m u : ℕ) (p : ProbDist (Fin u))
      (P₁ P₂ : Fin u → ProbDist (MACFeedbackStrat m (Fin 2) (Fin 2))),
        strategySupport W w p P₁ P₂ ≤ (m : ℝ) * cap)
    (hgap : ∀ (u : ℕ) (p : ProbDist (Fin u))
      (P₁ P₂ : Fin u → ProbDist (MACFeedbackStrat 1 (Fin 2) (Fin 2))),
        strategySupport W w p P₁ P₂ + gap ≤ cap) :
    coverLeungKLetterRegion k (thinBinary W (1 / 2) (by norm_num) (by norm_num)) ⊆
      {r : ℝ × ℝ | r.1 + r.2 ≤ cap / 2 - ((1 / 2 : ℝ)^k / k) * gap} := by
  let V := thinBinary W (1 / 2) (by norm_num) (by norm_num)
  change coverLeungKLetterRegion k V ⊆ _
  rw [region_eq_strategyLaw_with_decEq k V]
  refine closure_minimal ?_ (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  rintro r ⟨_, _, u, p, P₁, P₂, h₁, h₂, h₁₂⟩
  rw [strategyLaw_firstPrivate_eq] at h₁
  rw [strategyLaw_secondPrivate_eq] at h₂
  rw [strategyLaw_joint_eq] at h₁₂
  have ha := add_le_add h₁ h₂
  rw [← mul_add] at ha
  have hb := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left h₁₂ hw.1)
  have hr : r.1 + r.2 ≤ (1 / (k : ℝ)) * strategySupport V w p P₁ P₂ := by
    have hleft : (1 - w) * (r.1 + r.2) + w * (r.1 + r.2) = r.1 + r.2 := by ring
    rw [hleft] at hb
    refine hb.trans_eq ?_
    simp only [strategySupport, weightedInformation, Prod.fst, Prod.snd]
    ring
  rw [half_strategySupport] at hr
  refine hr.trans ?_
  let x (m : Finset (Fin k)) := strategySupport W w p
        (fun u => (P₁ u).map (compressStrategy m)) (fun u => (P₂ u).map (compressStrategy m))
  have hgap' (m : ℕ) (hm : m = 1)
      (Q₁ Q₂ : Fin u → ProbDist (MACFeedbackStrat m (Fin 2) (Fin 2))) :
      strategySupport W w p Q₁ Q₂ + gap ≤ cap := by
    subst m
    exact hgap u p Q₁ Q₂
  have hsingleton : x {⟨0, hk⟩} + gap ≤ cap :=
    hgap' _ (Finset.card_singleton _) _ _
  have h := half_mask_support_le (⟨0, hk⟩ : Fin k) x
    (fun m => hcap m.card u p _ _) hsingleton
  have heq : (1 / (k : ℝ)) * ((1 / 2 : ℝ)^k * ∑ m, x m) =
      ((1 / 2 : ℝ)^k / k) * (∑ m, x m) := by ring
  simpa only [← heq] using h

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.half_jointInformation,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.half_strategySupport,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.half_region_sum_le] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
