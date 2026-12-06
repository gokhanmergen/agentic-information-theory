import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.FlashBlockChannel
import Mathlib.Logic.Equiv.Fin.Basic

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

private def twoTags (l : ℕ) : Fin l ⊕ Fin l ≃ Fin l × Fin 2 where
  toFun
    | .inl j => (j,0)
    | .inr j => (j,1)
  invFun x := if x.2 = 0 then .inl x.1 else .inr x.1
  left_inv := by intro x; cases x <;> simp
  right_inv := by rintro ⟨i,j⟩; fin_cases j <;> simp

/-- The even and odd slots of each full block, followed by a silent suffix. -/
def flashSlots (l r : ℕ) : (Fin l ⊕ Fin l) ⊕ Fin r ≃ Fin (l * 2 + r) :=
  (Equiv.sumCongr ((twoTags l).trans finProdFinEquiv) (Equiv.refl _)).trans finSumFinEquiv

@[simp] theorem even_slot_val {l r : ℕ} (i : Fin l) :
    (flashSlots l r (.inl (.inl i))).val = i.val * 2 := by
  simp [flashSlots, twoTags, finProdFinEquiv, finSumFinEquiv, Nat.mul_comm]

@[simp] theorem odd_slot_val {l r : ℕ} (i : Fin l) :
    (flashSlots l r (.inl (.inr i))).val = i.val * 2 + 1 := by
  simp [flashSlots, twoTags, finProdFinEquiv, finSumFinEquiv]
  omega

@[simp] theorem padding_slot_val {l r : ℕ} (i : Fin r) :
    (flashSlots l r (.inr i)).val = l * 2 + i.val := by
  rfl

noncomputable def flashBlockEncoder {l r : ℕ} (bits : Fin l → Bool) (i : Fin (l * 2 + r)) : ℝ :=
  match (flashSlots l r).symm i with
  | .inl (.inl j) => (flashMean (bits j) false).1
  | .inl (.inr j) => (flashMean (bits j) false).2
  | .inr _ => 0

noncomputable def flashBlockRelay {l r : ℕ} (i : Fin (l * 2 + r)) (hist : Fin i.val → ℝ) : ℝ :=
  if h : i.val < l * 2 ∧ i.val % 2 = 1 then
    if flashAmplitude + GaussianRelayThresholdGain.threshold < hist ⟨i.val-1, by omega⟩ then
      (3/2) * Real.sqrt flashAmplitude else 0
  else 0

theorem measurable_flashBlockRelay {l r : ℕ} (i : Fin (l * 2 + r)) :
    Measurable (flashBlockRelay i) := by
  unfold flashBlockRelay
  by_cases h : i.val < l * 2 ∧ i.val % 2 = 1
  · simp only [dif_pos h]
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply _))
      measurable_const measurable_const
  · simp only [dif_neg h]
    exact measurable_const

def blockEven {l r : ℕ} (z : Fin (l * 2 + r) → ℝ) (i : Fin l) : ℝ :=
  z (flashSlots l r (.inl (.inl i)))

def blockOdd {l r : ℕ} (z : Fin (l * 2 + r) → ℝ) (i : Fin l) : ℝ :=
  z (flashSlots l r (.inl (.inr i)))

theorem measurable_blockEven {l r : ℕ} :
    Measurable (blockEven : (Fin (l * 2 + r) → ℝ) → (Fin l → ℝ)) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply _

theorem measurable_blockOdd {l r : ℕ} :
    Measurable (blockOdd : (Fin (l * 2 + r) → ℝ) → (Fin l → ℝ)) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply _

/-- The even and odd destination noises are independent Gaussian words. -/
theorem split_awgnNoise (l r : ℕ) :
    (awgnNoise (l * 2 + r) 1).map (fun z => (blockEven z, blockOdd z)) =
      (awgnNoise l 1).prod (awgnNoise l 1) := by
  let μ := gaussianReal 0 1
  let e := MeasurableEquiv.piCongrLeft (fun _ : (Fin l ⊕ Fin l) ⊕ Fin r => ℝ) (flashSlots l r).symm
  let f := MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin l ⊕ Fin l) ⊕ Fin r => ℝ)
  let g := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin l ⊕ Fin l => ℝ)
  have he : (awgnNoise (l * 2 + r) 1).map e =
      Measure.pi (fun _ : (Fin l ⊕ Fin l) ⊕ Fin r => μ) := by
    simpa only [awgnNoise, Real.toNNReal_one] using
      Measure.pi_map_piCongrLeft (flashSlots l r).symm (fun _ => μ)
  have hf : (Measure.pi (fun _ : (Fin l ⊕ Fin l) ⊕ Fin r => μ)).map f =
      (Measure.pi (fun _ : Fin l ⊕ Fin l => μ)).prod (awgnNoise r 1) := by
    simp only [awgnNoise, Real.toNNReal_one]
    exact (measurePreserving_sumPiEquivProdPi (fun _ : (Fin l ⊕ Fin l) ⊕ Fin r => μ)).map_eq
  have hg : (Measure.pi (fun _ : Fin l ⊕ Fin l => μ)).map g =
      (awgnNoise l 1).prod (awgnNoise l 1) := by
    simp only [awgnNoise, Real.toNNReal_one]
    exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin l ⊕ Fin l => μ)).map_eq
  have hv (z : Fin (l * 2 + r) → ℝ) (i : (Fin l ⊕ Fin l) ⊕ Fin r) :
      e z i = z (flashSlots l r i) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (flashSlots l r).symm (β := fun _ => ℝ) z (flashSlots l r i)
    simpa only [Equiv.symm_apply_apply] using h
  have hcomp : (fun z : Fin (l * 2 + r) → ℝ => (blockEven z, blockOdd z)) =
      (((g ∘ Prod.fst) ∘ f) ∘ e) := by
    funext z
    apply Prod.ext
    · funext j
      change z (flashSlots l r (.inl (.inl j))) = e z (.inl (.inl j))
      exact (hv _ _).symm
    · funext j
      change z (flashSlots l r (.inl (.inr j))) = e z (.inl (.inr j))
      exact (hv _ _).symm
  rw [hcomp]
  calc
    _ = (Measure.map e (awgnNoise (l*2+r) 1)).map ((g ∘ Prod.fst) ∘ f) :=
      (Measure.map_map ((g.measurable.comp measurable_fst).comp f.measurable) e.measurable).symm
    _ = (Measure.map f (Measure.pi (fun _ : (Fin l ⊕ Fin l) ⊕ Fin r => μ))).map (g ∘ Prod.fst) := by
      rw [he]
      exact (Measure.map_map (g.measurable.comp measurable_fst) f.measurable).symm
    _ = (awgnNoise l 1).prod (awgnNoise l 1) := by
      rw [hf, ← Measure.map_map g.measurable measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul, hg]

theorem blockEven_awgnNoise (l r : ℕ) :
    (awgnNoise (l * 2 + r) 1).map blockEven = awgnNoise l 1 := by
  change (awgnNoise (l*2+r) 1).map (Prod.fst ∘ fun z => (blockEven z, blockOdd z)) = _
  rw [← Measure.map_map measurable_fst (measurable_blockEven.prodMk measurable_blockOdd),
    split_awgnNoise, Measure.map_fst_prod, measure_univ, one_smul]

/-- One relay observation and two destination noises per block, independently
over all full two-slot blocks. -/
theorem all_flash_noises (l r : ℕ) :
    ((awgnNoise (l * 2 + r) 1).prod (awgnNoise (l * 2 + r) 1)).map
      (fun p (i : Fin l) => (blockEven p.1 i, (blockEven p.2 i, blockOdd p.2 i))) =
      Measure.pi (fun _ : Fin l => (gaussianReal 0 1).prod (normalPair 0)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin l)
  let f := MeasurableEquiv.arrowProdEquivProdArrow ℝ (ℝ × ℝ) (Fin l)
  have he : ((awgnNoise l 1).prod (awgnNoise l 1)).map e.symm =
      Measure.pi (fun _ : Fin l => normalPair 0) := by
    simp only [awgnNoise, Real.toNNReal_one, normalPair, Prod.fst_zero, Prod.snd_zero]
    exact (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin l)
      (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)).symm.map_eq
  have hf : ((awgnNoise l 1).prod (Measure.pi fun _ : Fin l => normalPair 0)).map f.symm =
      Measure.pi (fun _ : Fin l => (gaussianReal 0 1).prod (normalPair 0)) := by
    simp only [awgnNoise, Real.toNNReal_one]
    exact (measurePreserving_arrowProdEquivProdArrow ℝ (ℝ × ℝ) (Fin l)
      (fun _ => gaussianReal 0 1) (fun _ => normalPair 0)).symm.map_eq
  let S : ((Fin (l*2+r) → ℝ) × (Fin (l*2+r) → ℝ)) →
      (Fin l → ℝ) × ((Fin l → ℝ) × (Fin l → ℝ)) :=
    Prod.map blockEven (fun z => (blockEven z, blockOdd z))
  have hS : Measurable S := measurable_blockEven.prodMap (measurable_blockEven.prodMk measurable_blockOdd)
  change _ = _
  have hfun :
      (fun p : (Fin (l*2+r) → ℝ) × (Fin (l*2+r) → ℝ) => fun i : Fin l =>
        (blockEven p.1 i, (blockEven p.2 i, blockOdd p.2 i))) =
      (f.symm ∘ Prod.map id e.symm) ∘ S := rfl
  rw [hfun, ← Measure.map_map (f.symm.measurable.comp (measurable_id.prodMap e.symm.measurable)) hS]
  unfold S
  rw [← Measure.map_prod_map _ _ measurable_blockEven (measurable_blockEven.prodMk measurable_blockOdd),
    blockEven_awgnNoise, split_awgnNoise,
    ← Measure.map_map f.symm.measurable (measurable_id.prodMap e.symm.measurable),
    ← Measure.map_prod_map _ _ measurable_id e.symm.measurable, Measure.map_id, he, hf]

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport
