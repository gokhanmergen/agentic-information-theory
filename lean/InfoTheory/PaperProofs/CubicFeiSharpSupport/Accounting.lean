import InfoTheory.PaperProofs.CubicFeiSharpSupport.BlockFactor

open InfoTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev OutsideLow (F : Cube ι → Bit) := Right fun i => influence F i = 1/4

abbrev HighOutsideLow (F : Cube ι → Bit) := {i : OutsideLow F // 3/8 ≤ influence F i.val}

def highOutsideLowEquiv (F : Cube ι → Bit) : HighOutsideLow F ≃ High F where
  toFun i := ⟨i.val.val,i.property⟩
  invFun i := ⟨⟨i.val,fun h => by linarith only [i.property,h]⟩,i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def highInput (F : Cube ι → Bit) (y : Cube (HighOutsideLow F)) :
    Cube (OutsideLow F) :=
  merge (fun i => 3/8 ≤ influence F i.val) y 0

noncomputable def facePhase (F : Cube ι → Bit) (C : Component F)
    (y : Cube (HighOutsideLow F)) (x : Cube (Members F C)) : Bit :=
  F (merge (fun i => influence F i = 1/4)
    (merge (fun i => label F i = C) x 0) (highInput F y))

noncomputable def faceMixture (F : Cube ι → Bit) (C : Component F) :
    ProbDist (Cube (Members F C)) :=
  averageDist (fun y => spectrum (facePhase F C y))

private lemma ignore_unused {F : Cube ι → Bit} (hF : DegreeLE 3 F)
    (x : Cube (Low F)) (y : Cube (OutsideLow F)) :
    restrict (fun i => influence F i = 1/4) F y x =
      restrict (fun i => influence F i = 1/4) F
        (highInput F (fun i => y i.val)) x := by
  apply eq_of_eqOn_of_flip_invariant F
    (fun i => influence F i = 1/4 ∨ 3/8 ≤ influence F i)
  · intro i hn
    have hz : influence F i = 0 := (influence_gap hF i).resolve_right hn
    exact (derivative_zero_iff_invariant F i).mp (zero_influence_derivative hz)
  · intro i hi
    rcases hi with h | h
    · rw [merge_at_left (fun j => influence F j = 1/4) _ _ h,
        merge_at_left (fun j => influence F j = 1/4) _ _ h]
    · have hl : influence F i ≠ 1/4 := fun h' => by linarith only [h,h']
      rw [merge_at_right (fun j => influence F j = 1/4) _ _ hl,
        merge_at_right (fun j => influence F j = 1/4) _ _ hl]
      unfold highInput
      exact (merge_at_left (fun j : OutsideLow F => 3/8 ≤ influence F j.val)
        (fun j => y j.val) 0 (i := ⟨i,hl⟩) h).symm

private lemma avg_projection (p : ι → Prop) [DecidablePred p] (f : Cube (Left p) → ℝ) :
    avg (fun x => f ((splitCube p x).1)) = avg f := by
  rw [avg_split p]
  have h (x : Cube (Left p)) (y : Cube (Right p)) :
      ((splitCube p) (merge p x y)).1 = x :=
    congrArg Prod.fst ((splitCube p).apply_symm_apply (x,y))
  simp_rw [h,avg_const]

set_option maxHeartbeats 800000 in
lemma average_spectrum_high {F : Cube ι → Bit} (hF : DegreeLE 3 F) :
    (reindex (splitCube (fun i => influence F i = 1/4)) (spectrum F)).fst =
      averageDist (fun y : Cube (HighOutsideLow F) =>
        spectrum (restrict (fun i => influence F i = 1/4) F (highInput F y))) := by
  rw [spectrum_restrict_average]
  apply probDist_eq_of_pmf
  intro t
  simp only [averageDist_pmf]
  let g (y : Cube (HighOutsideLow F)) :=
    weight (restrict (fun i => influence F i = 1/4) F (highInput F y)) t
  change (avg fun y : Cube (OutsideLow F) =>
    weight (restrict (fun i => influence F i = 1/4) F y) t) = avg g
  calc
    _ = (avg fun y : Cube (OutsideLow F) => g
        ((splitCube (fun i : OutsideLow F => 3/8 ≤ influence F i.val) y).1)) := by
      apply congrArg (avg (X := Cube (OutsideLow F)))
      funext y
      exact congrArg (fun P : Cube (Low F) → Bit => weight P t)
        (funext fun x => ignore_unused hF x y)
    _ = _ := avg_projection (fun i : OutsideLow F => 3/8 ≤ influence F i.val) g

lemma low_marginal_component {F : Cube ι → Bit} (hF : DegreeLE 3 F)
    (C : Component F) :
    ((reindex (splitCube (fun i => influence F i = 1/4)) (spectrum F)).fst.map
      (fun x (i : Members F C) => x i.val)) = faceMixture F C := by
  rw [average_spectrum_high hF,map_averageDist]
  congr 1
  funext y
  exact component_phase_marginal C (highInput F y)

private lemma map_snd {X Y : Type*} [Fintype X] [Fintype Y]
    (P : ProbDist (X × Y)) : P.map Prod.snd = P.snd := by
  classical
  apply probDist_eq_of_pmf
  intro y
  change (∑ z : X × Y, if z.2 = y then P.pmf z else 0) = ∑ x : X, P.pmf (x,y)
  rw [Fintype.sum_prod_type_right]
  have h (b : Y) : (∑ x : X, if b=y then P.pmf (x,b) else 0) =
      if b=y then ∑ x : X, P.pmf (x,b) else 0 := by
    by_cases hb : b=y <;> simp [hb]
  simp_rw [h]
  rw [Finset.sum_ite_eq' Finset.univ y]
  simp

lemma map_comp {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (P : ProbDist X) (f : X → Y) (g : Y → Z) : (P.map f).map g = P.map (g ∘ f) := by
  classical
  apply probDist_eq_of_pmf
  intro z
  have h := sum_map_mul P f (fun y => if g y = z then 1 else 0)
  simpa only [ProbDist.map,Function.comp_apply,mul_ite,mul_one,mul_zero] using h

private lemma entropy_outsideLow {F : Cube ι → Bit} (hF : DegreeLE 3 F) :
    shannonEntropy (reindex (splitCube (fun i => influence F i = 1/4)) (spectrum F)).snd ≤
      ∑ i : HighOutsideLow F, binaryEntropy (influence F i.val.val) := by
  let e := splitCube (fun i => influence F i = 1/4)
  let Q := reindex e (spectrum F)
  have h := entropy_subadd_pi Q.snd
  have hP (i : OutsideLow F) :
      shannonEntropy (Q.snd.map (fun x => x i)) = binaryEntropy (influence F i.val) := by
    rw [← map_snd,map_comp,map_reindex,binaryEntropy_bit_dist]
    exact congrArg binaryEntropy (spectrum_coordinate_mass F i.val)
  simp_rw [hP] at h
  refine h.trans_eq ?_
  have hr := Finset.sum_subtype (F := (inferInstance : Fintype (HighOutsideLow F))) (Finset.univ.filter (fun i : OutsideLow F => 3/8 ≤ influence F i.val))
    (p := fun i : OutsideLow F => 3/8 ≤ influence F i.val) (by simp)
    (fun i : OutsideLow F => binaryEntropy (influence F i.val))
  rw [← hr]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i _ hi
  have hg : ¬3/8 ≤ influence F i.val := by simpa using hi
  have hzero : influence F i.val = 0 := (influence_gap hF i.val).resolve_right
    (fun h => h.elim i.property hg)
  simp [hzero,binaryEntropy,negPLogP_zero,negPLogP_one]

set_option maxHeartbeats 1600000 in
/-- Global entropy bound obtained by blending marginal and conditional
component entropies. The high-input entropy is paid once. -/
theorem entropy_component_charge {F : Cube ι → Bit} (hF : DegreeLE 3 F) :
    spectralEntropy F ≤
      (∑ C : Component F,
        ((1-blend)*shannonEntropy (faceMixture F C) +
          blend*avg (fun y => spectralEntropy (facePhase F C y)))) +
      ∑ i : HighOutsideLow F, (binaryEntropy (influence F i.val.val) + blend) := by
  let e := splitCube (fun i => influence F i = 1/4)
  let Q := reindex e (spectrum F)
  let P (y : Cube (HighOutsideLow F)) :=
    spectrum (restrict (fun i => influence F i = 1/4) F (highInput F y))
  have hWhole := entropy_subadd_pair Q
  rw [show shannonEntropy Q = spectralEntropy F from entropy_reindex e (spectrum F)] at hWhole
  have hMarg := entropy_subadd_blocks (label F) Q.fst
  simp_rw [show Q = reindex e (spectrum F) from rfl, e, low_marginal_component hF] at hMarg
  have hCond := entropy_averageDist_le P
  rw [← average_spectrum_high hF,card_cube,Nat.cast_pow,Nat.cast_ofNat,log2_natPow_two] at hCond
  have hByFace (y : Cube (HighOutsideLow F)) :
      shannonEntropy (P y) ≤ ∑ C : Component F, spectralEntropy (facePhase F C y) := by
    have h := entropy_subadd_blocks (label F) (P y)
    have he (C : Component F) :
        (P y).map (fun x (i : Members F C) => x i.val) = spectrum (facePhase F C y) :=
      component_phase_marginal C (highInput F y)
    simp_rw [he] at h
    exact h
  have hAvg := avg_mono hByFace
  rw [avg_sum] at hAvg
  have hB : 0 ≤ blend := by norm_num [blend]
  have hB₁ : 0 ≤ 1-blend := by norm_num [blend]
  have hCM := mul_le_mul_of_nonneg_left hMarg hB₁
  have hCC := mul_le_mul_of_nonneg_left (hCond.trans (add_le_add_right hAvg _)) hB
  have hOut := entropy_outsideLow hF
  change shannonEntropy Q.snd ≤ _ at hOut
  change (1-blend) * shannonEntropy Q.fst ≤ _ at hCM
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change blend * shannonEntropy Q.fst ≤ _ at hCC
  have hLow : shannonEntropy Q.fst ≤ _ := calc
    shannonEntropy Q.fst = (1-blend)*shannonEntropy Q.fst + blend*shannonEntropy Q.fst := by ring
    _ ≤ _ := add_le_add hCM hCC
  have hSum := hWhole.trans (add_le_add hLow hOut)
  linarith only [hSum]

end InfoTheory.PaperProofs.CubicFeiSharp
