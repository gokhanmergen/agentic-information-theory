import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.FlashPhysical

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

open InfoTheory.Known.CostConstrainedCoding (msgError)

noncomputable section

def flashGridDMC (k : ℕ) : DMC Bool (GridBin k) :=
  quantizedDMC flashOutput (gridIndex k) (measurable_gridIndex k)

noncomputable def quantizeFlashWord {l r : ℕ} (k : ℕ) (y : Fin (l*2+r) → ℝ) : Fin l → GridBin k :=
  fun i => gridIndex k (blockEven y i, blockOdd y i)

theorem measurable_quantizeFlashWord {l r : ℕ} (k : ℕ) :
    Measurable (quantizeFlashWord (l := l) (r := r) k) :=
  measurable_pi_iff.mpr fun j => (measurable_gridIndex k).comp
    (((measurable_pi_apply j).comp measurable_blockEven).prodMk
      ((measurable_pi_apply j).comp measurable_blockOdd))

private theorem flashWordLaw {l r : ℕ} (k : ℕ) (bits : Fin l → Bool) :
    ((awgnNoise (l*2+r) 1).prod (awgnNoise (l*2+r) 1)).map
      (fun p => quantizeFlashWord k (physicalReceived bits p)) =
      Measure.pi (fun j => (flashOutput (bits j)).map (gridIndex k)) := by
  let f (j : Fin l) := gridIndex k ∘ flashOutputSample (bits j)
  have hf (j : Fin l) : Measurable (f j) :=
    (measurable_gridIndex k).comp (measurable_flashOutputSample (bits j))
  let μ := (gaussianReal 0 1).prod (normalPair 0)
  have hmap (j : Fin l) : μ.map (f j) = (flashOutput (bits j)).map (gridIndex k) := by
    unfold f μ
    rw [← Measure.map_map (measurable_gridIndex k) (measurable_flashOutputSample (bits j)),
      flashOutputSample_law]
  haveI (j : Fin l) : IsProbabilityMeasure (μ.map (f j)) :=
    (Measure.isProbabilityMeasure_map_iff (hf j).aemeasurable).2 inferInstance
  let noiseBlocks (p : (Fin (l*2+r) → ℝ) × (Fin (l*2+r) → ℝ)) (j : Fin l) :=
    (blockEven p.1 j, (blockEven p.2 j, blockOdd p.2 j))
  let quantize (s : Fin l → ℝ × (ℝ × ℝ)) (j : Fin l) := f j (s j)
  have hcomp : (fun p : (Fin (l*2+r) → ℝ) × (Fin (l*2+r) → ℝ) =>
      quantizeFlashWord k (physicalReceived bits p)) = quantize ∘ noiseBlocks := by
    funext p j
    change gridIndex k (blockEven (physicalReceived bits p) j, blockOdd (physicalReceived bits p) j) = _
    rw [physical_received_blocks]
    rfl
  have hmeas : Measurable noiseBlocks := by
    apply measurable_pi_iff.mpr
    intro j
    exact (((measurable_pi_apply j).comp measurable_blockEven).comp measurable_fst).prodMk
      ((((measurable_pi_apply j).comp measurable_blockEven).comp measurable_snd).prodMk
        (((measurable_pi_apply j).comp measurable_blockOdd).comp measurable_snd))
  have hquant : Measurable quantize :=
    measurable_pi_iff.mpr fun j => (hf j).comp (measurable_pi_apply j)
  rw [hcomp, ← Measure.map_map hquant hmeas]
  have hnoise : Measure.map noiseBlocks ((awgnNoise (l*2+r) 1).prod (awgnNoise (l*2+r) 1)) =
      Measure.pi (fun _ : Fin l => μ) := all_flash_noises l r
  rw [hnoise]
  change (Measure.pi (fun _ : Fin l => μ)).map (fun s j => f j (s j)) = _
  rw [Measure.pi_map_pi (μ := fun _ : Fin l => μ) (f := f) (fun j => (hf j).aemeasurable)]
  simp only [hmap]

private theorem flashQuantizedWord_pmf {l : ℕ} (k : ℕ) (bits : Fin l → Bool)
    (word : Fin l → GridBin k) :
    (Measure.pi (fun j => (flashOutput (bits j)).map (gridIndex k))) {word} =
      ENNReal.ofReal (((flashGridDMC k).power l).trans bits word) := by
  have he : ({word} : Set (Fin l → GridBin k)) = Set.univ.pi fun j => {word j} := by
    ext w
    simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun h => by subst w; simp, fun h => funext h⟩
  rw [he, Measure.pi_pi]
  change (∏ j, ((flashOutput (bits j)).map (gridIndex k)) {word j}) =
      ENNReal.ofReal (∏ j, (flashGridDMC k).trans (bits j) (word j))
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => (flashGridDMC k).nonneg (bits j) (word j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  haveI : IsProbabilityMeasure ((flashOutput (bits j)).map (gridIndex k)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_gridIndex k).aemeasurable).2 inferInstance
  change _ = ENNReal.ofReal (((flashOutput (bits j)).map (gridIndex k)).real {word j})
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem measure_finite_event {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) (s : Set α) [DecidablePred (· ∈ s)] :
    ν s = ∑ y, if y ∈ s then ν {y} else 0 := by
  classical
  calc
    _ = ν (⋃ y ∈ Finset.univ.filter (· ∈ s), ({y} : Set α)) := by
      congr 1
      ext y
      simp
    _ = ∑ y ∈ Finset.univ.filter (· ∈ s), ν {y} :=
      measure_biUnion_finset (fun _ _ _ _ h => Set.disjoint_singleton.mpr h)
        (fun y _ => measurableSet_singleton y)
    _ = _ := Finset.sum_filter ..

/-- Exact per-message error identity for the physical block decoder. -/
theorem physical_flash_error {l r M : ℕ} (k : ℕ) (enc : Fin M → Fin l → Bool)
    (dec : (Fin l → GridBin k) → Fin M) (m : Fin M) :
    ((awgnNoise (l*2+r) 1).prod (awgnNoise (l*2+r) 1))
      {p | dec (quantizeFlashWord k (physicalReceived (enc m) p)) ≠ m} =
      ENNReal.ofReal (msgError (flashGridDMC k) enc dec m) := by
  classical
  let q (p : (Fin (l*2+r) → ℝ) × (Fin (l*2+r) → ℝ)) :=
    quantizeFlashWord (r := r) k (physicalReceived (enc m) p)
  let S : Set (Fin l → GridBin k) := {y | dec y ≠ m}
  have hraw : Measurable (physicalReceived (enc m) :
      ((Fin (l*2+r) → ℝ) × (Fin (l*2+r) → ℝ)) → Fin (l*2+r) → ℝ) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (measurable_const.add ((measurable_realizedFlashRelay (enc m) i).comp measurable_fst)).add
      ((measurable_pi_apply i).comp measurable_snd)
  have hq : Measurable q := (measurable_quantizeFlashWord k).comp hraw
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  change ((awgnNoise (l*2+r) 1).prod (awgnNoise (l*2+r) 1)) (q ⁻¹' S) = _
  rw [← Measure.map_apply hq hS]
  change _ = ENNReal.ofReal (∑ y, if dec y ≠ m then ((flashGridDMC k).power l).trans (enc m) y else 0)
  have hmap : ((awgnNoise (l*2+r) 1).prod (awgnNoise (l*2+r) 1)).map q =
      Measure.pi (fun j => (flashOutput (enc m j)).map (gridIndex k)) :=
    flashWordLaw (r := r) k (enc m)
  rw [hmap, measure_finite_event]
  rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => by split_ifs; exacts [((flashGridDMC k).power l).nonneg _ _, le_rfl])]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : y ∈ S
  · have hm : dec y ≠ m := h
    rw [if_pos h, if_pos hm, flashQuantizedWord_pmf]
  · have hm : ¬ dec y ≠ m := h
    rw [if_neg h, if_neg hm, ENNReal.ofReal_zero]

end

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport
