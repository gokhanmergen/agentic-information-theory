import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.Sweep
import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.ProductLaw
import InfoTheory.Known.Entropy

/-! A fair binary pair and the exact entropy terms of its Gibbs scan. -/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known.Operational
open Filter Set Topology

namespace InfoTheory.PaperProofs.ShearerGibbsStability

abbrev TwoSpins := Fin 2 → Bool

/-- Probability of a transition in the fair spin channel with correlation `t`. -/
noncomputable def spinTransition (t : ℝ) (a b : Bool) : ℝ :=
  if a = b then (1 + t) / 2 else (1 - t) / 2

theorem spinTransition_comm (t : ℝ) (a b : Bool) : spinTransition t a b = spinTransition t b a := by
  cases a <;> cases b <;> rfl

theorem spinTransition_sum (t : ℝ) (a : Bool) : ∑ b, spinTransition t a b = 1 := by
  cases a <;> simp [spinTransition] <;> ring

private theorem spinTransition_comp (t : ℝ) (a b : Bool) :
    (∑ c, spinTransition t a c * spinTransition t c b) = spinTransition (t ^ 2) a b := by
  cases a <;> cases b <;> simp [spinTransition] <;> ring

/-- The binary channel corresponding to the given correlation. -/
noncomputable def spinChannel (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : DMC Bool Bool where
  trans := spinTransition t
  nonneg a b := by
    have hl := ht.1
    have hu := ht.2
    unfold spinTransition
    split <;> linarith
  sum_one := spinTransition_sum t

/-- A fair binary pair with correlation `t`. -/
noncomputable def twoSpinLaw (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ProbDist TwoSpins :=
  ((spinChannel t ht).joint (ProbDist.uniform (α := Bool))).map (finTwoArrowEquiv Bool).symm

private theorem twoSpinLaw_pmf (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (x : TwoSpins) :
    (twoSpinLaw t ht).pmf x = (1 / 2) * spinTransition t (x 0) (x 1) := by
  rw [twoSpinLaw, map_equiv_pmf]
  rfl

private def otherSpin (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private theorem otherSpin_ne (i : Fin 2) : otherSpin i ≠ i := by
  fin_cases i <;> decide

private theorem siteChannel_spin (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1)
    (i : Fin 2) (c : Complement (fun _ : Fin 2 => Bool) i) (a : Bool) :
    (siteChannel (twoSpinLaw t ht) i).trans c a = spinTransition t (c ⟨otherSpin i, otherSpin_ne i⟩) a := by
  let μ := twoSpinLaw t ht
  let b := c ⟨otherSpin i, otherSpin_ne i⟩
  have hw (a : Bool) : (μ.map (dropSite i)).pmf c * (siteChannel μ i).trans c a =
      (1 / 2) * spinTransition t b a := by
    rw [siteChannel_weighted, twoSpinLaw_pmf]
    fin_cases i
    · change _ * spinTransition t (putSite 0 c a 0) (putSite 0 c a 1) =
        _ * spinTransition t (c ⟨1, by decide⟩) a
      rw [insert_at, insert_away _ _ _ _ (by decide), spinTransition_comm]
    · change _ * spinTransition t (putSite 1 c a 0) (putSite 1 c a 1) =
        _ * spinTransition t (c ⟨0, by decide⟩) a
      rw [insert_at, insert_away _ _ _ _ (by decide)]
  have hm : (μ.map (dropSite i)).pmf c = 1 / 2 := by
    have hh := congrArg (fun f : Bool → ℝ => ∑ v, f v) (funext hw)
    simp only [← Finset.mul_sum, DMC.sum_one, spinTransition_sum, mul_one] at hh
    exact hh
  have h := hw a
  rw [hm] at h
  exact mul_left_cancel₀ (by norm_num : (1 / 2 : ℝ) ≠ 0) h

private theorem partialSweep_zero_pmf {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    (μ : ProbDist (Configuration A)) (x : Configuration A) :
    (partialSweep μ 0).pmf (x, x) = μ.pmf x := by
  classical
  simp only [partialSweep, ProbDist.map, Prod.mk.injEq, and_self]
  rw [Finset.sum_eq_single x] <;> simp_all

/-- The four-spin endpoint law of the single sweep, in chain order
`X₁, X₂, U₁, U₂`. -/
theorem twoSpinSweep_pmf (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (x u : TwoSpins) :
    (gibbsSweep (twoSpinLaw t ht)).pmf (x, u) =
      (1 / 2) * spinTransition t (x 0) (x 1) * spinTransition t (x 1) (u 0) *
        spinTransition t (u 0) (u 1) := by
  let μ := twoSpinLaw t ht
  have h1 : (gibbsSweep μ).pmf (x, u) =
      (siteStep μ 1 (partialSweep μ 1)).pmf (x, u) := by
    unfold gibbsSweep
    rw [partialSweep, dite_eq_left (show 1 < 2 by decide)]
    rfl
  have h0 (y : TwoSpins) : (partialSweep μ 1).pmf (x, y) =
      (siteStep μ 0 (partialSweep μ 0)).pmf (x, y) := by
    rfl
  rw [h1, siteStep_pmf μ 1 _ (partialSweep_unupdated μ 1 1 le_rfl),
    h0, siteStep_pmf μ 0 _ (partialSweep_unupdated μ 0 0 (Nat.zero_le _)),
    siteChannel_spin, siteChannel_spin]
  let z := putSite 1 (dropSite 1 u) (x 1)
  have hz0 : z 0 = u 0 := insert_away 1 _ _ 0 (by decide)
  have hz1 : z 1 = x 1 := insert_at 1 _ _
  have hx : putSite 0 (dropSite 0 z) (x 0) = x := by
    funext j
    fin_cases j
    · exact insert_at 0 _ _
    · exact (insert_away 0 _ _ 1 (by decide)).trans hz1
  change (partialSweep μ 0).pmf (x, putSite 0 (dropSite 0 z) (x 0)) *
    spinTransition t (z 1) (z 0) * spinTransition t (u 0) (u 1) = _
  rw [hx, partialSweep_zero_pmf, twoSpinLaw_pmf, hz0, hz1]

private theorem site_map_pmf {n : ℕ} {A : Fin n → Type*} [∀ j, Fintype (A j)]
    {U : Type*} [Fintype U] (J : ProbDist (Configuration A × U)) (i : Fin n) (a : A i) (u : U) :
    (J.map (fun p => (p.1 i, p.2))).pmf (a, u) = ∑ c, J.pmf (putSite i c a, u) := by
  classical
  simp only [ProbDist.map, Prod.mk.injEq]
  rw [Fintype.sum_prod_type]
  have hterm (x : Configuration A) :
      (∑ v, if x i = a ∧ v = u then J.pmf (x, v) else 0) =
        if x i = a then J.pmf (x, u) else 0 := by
    by_cases h : x i = a <;> simp [h]
  simp_rw [hterm]
  let e := Equiv.piSplitAt i A
  calc
    _ = ∑ p : A i × Complement A i, if p.1 = a then J.pmf (e.symm p, u) else 0 :=
      Fintype.sum_equiv e _ _ (fun x => by rw [e.symm_apply_apply]; rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp [e, putSite]
      · intro b _ hb
        simp [hb]
      · simp

private theorem complement_sum_bool (i : Fin 2)
    (f : Complement (fun _ : Fin 2 => Bool) i → ℝ) :
    (∑ c, f c) = f (fun _ => false) + f (fun _ => true) := by
  let e : Complement (fun _ : Fin 2 => Bool) i ≃ Bool :=
    { toFun := fun c => c ⟨otherSpin i, otherSpin_ne i⟩
      invFun := fun b _ => b
      left_inv := fun c => by
        funext j
        have hj : j = ⟨otherSpin i, otherSpin_ne i⟩ := by
          apply Subtype.ext
          have h := j.property
          generalize hv : j.val = k at *
          fin_cases i <;> fin_cases k <;> simp_all [otherSpin]
        rw [hj]
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e f (fun b => f (fun _ => b)) (fun c => by
    exact congrArg f (e.symm_apply_apply c).symm), Fintype.sum_bool]
  exact add_comm _ _

theorem rowEntropy_spin (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (a : Bool) :
    shannonEntropy (dmcRow (spinChannel t ht) a) = binaryEntropy ((1 - t) / 2) := by
  cases a <;> simp [shannonEntropy, binaryEntropy, dmcRow, spinChannel, spinTransition] <;> ring_nf

/-- Each site conditional on the other has the binary channel entropy. -/
theorem twoSpin_siteEntropy (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (i : Fin 2) :
    siteEntropy (twoSpinLaw t ht) i = binaryEntropy ((1 - t) / 2) := by
  rw [siteEntropy_as_mean]
  have hrow (c : Complement (fun _ : Fin 2 => Bool) i) :
      dmcRow (siteChannel (twoSpinLaw t ht) i) c =
        dmcRow (spinChannel t ht) (c ⟨otherSpin i, otherSpin_ne i⟩) :=
    probDist_eq_of_pmf (siteChannel_spin t ht i c)
  simp_rw [hrow, rowEntropy_spin, ← Finset.sum_mul, ProbDist.sum_one, one_mul]

theorem fairBool_entropy : shannonEntropy (ProbDist.uniform (α := Bool)) = 1 := by
  rw [(shannonEntropy_eq_log2_card_iff (ProbDist.uniform (α := Bool))).mpr rfl]
  change log2 (2 : ℝ) = 1
  exact div_self (Real.log_pos (by norm_num)).ne'

/-- The entropy of the input and the site entropy combine to give the binary
mutual information at correlation `t`. -/
theorem twoSpin_deficit (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    shearerDeficit (twoSpinLaw t ht) = 1 - binaryEntropy ((1 - t) / 2) := by
  unfold shearerDeficit twoSpinLaw
  rw [shannonEntropy_map_equiv, dmc_joint_shannonEntropy, fairBool_entropy]
  change 1 + (∑ x, (ProbDist.uniform (α := Bool)).pmf x * shannonEntropy (dmcRow (spinChannel t ht) x)) -
    (∑ i, siteEntropy (twoSpinLaw t ht) i) = _
  simp_rw [twoSpin_siteEntropy t ht, rowEntropy_spin, ← Finset.sum_mul, ProbDist.sum_one, one_mul]
  simp
  ring

private theorem twoSpin_coord_mass (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1)
    (i : Fin 2) (a : Bool) (u : TwoSpins) :
    ((gibbsSweep (twoSpinLaw t ht)).map (fun p => (p.1 i, p.2))).pmf (a, u) =
      (twoSpinLaw t ht).pmf u * spinTransition (if i = 0 then t ^ 2 else t) (u 0) a := by
  rw [site_map_pmf, complement_sum_bool, twoSpinSweep_pmf, twoSpinSweep_pmf, twoSpinLaw_pmf]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · simp only [insert_at, insert_away _ _ _ _ (show (1 : Fin 2) ≠ 0 by decide), ite_true]
    have h := spinTransition_comp t a (u 0)
    rw [Fintype.sum_bool] at h
    rw [spinTransition_comm (t ^ 2) (u 0) a, ← h]
    ring
  · simp only [insert_at, insert_away _ _ _ _ (show (0 : Fin 2) ≠ 1 by decide),
      ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
    have h := spinTransition_sum t a
    rw [Fintype.sum_bool] at h
    rw [spinTransition_comm t false a, spinTransition_comm t true a, spinTransition_comm t (u 0) a]
    linear_combination (1 / 2 : ℝ) * spinTransition t a (u 0) * spinTransition t (u 0) (u 1) * h

/-- The two old-coordinate conditional entropies are those of binary channels
with correlations `t²` and `t` respectively. -/
theorem twoSpin_condEntropy (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (i : Fin 2) :
    condEntropy ((gibbsSweep (twoSpinLaw t ht)).map (fun p => (p.1 i, p.2))) =
      binaryEntropy ((1 - (if i = 0 then t ^ 2 else t)) / 2) := by
  let μ := twoSpinLaw t ht
  let r := if i = 0 then t ^ 2 else t
  have hrt : r ∈ Icc (-1 : ℝ) 1 := by
    have hl := ht.1
    have hu := ht.2
    dsimp [r]
    split
    · exact ⟨by nlinarith [sq_nonneg t], (sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ⟨hl, hu⟩)⟩
    · exact ht
  let J := (gibbsSweep μ).map (fun p => (p.1 i, p.2))
  have hs : J.snd = μ := by
    unfold J
    rw [← map_snd_eq_snd, map_comp_eq]
    exact (map_snd_eq_snd _).trans (partialSweep_snd μ 2)
  change condEntropy J = _
  rw [condEntropy_as_mean, hs]
  have hrow (u : TwoSpins) (hu : μ.pmf u ≠ 0) :
      conditionalRow J u = dmcRow (spinChannel r hrt) (u 0) := by
    refine probDist_eq_of_pmf fun a => ?_
    apply mul_left_cancel₀ hu
    rw [← hs, conditionalRow_mul, hs]
    exact twoSpin_coord_mass t ht i a u
  calc
    _ = ∑ u, μ.pmf u * binaryEntropy ((1 - r) / 2) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : μ.pmf u = 0
      · simp [hu]
      · rw [hrow u hu, rowEntropy_spin]
    _ = _ := by rw [← Finset.sum_mul, μ.sum_one, one_mul]

end InfoTheory.PaperProofs.ShearerGibbsStability
