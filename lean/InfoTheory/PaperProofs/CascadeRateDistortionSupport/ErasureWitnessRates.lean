import InfoTheory.PaperProofs.CascadeRateDistortionSupport.ErasureAveraging
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.Scalar
import InfoTheory.Known.Channels
import InfoTheory.Problems.MultiterminalSourceCoding

open InfoTheory InfoTheory.Bridge InfoTheory.Known
open scoped BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

noncomputable section

private def fairBsc (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) : ProbDist (Bool × Bool) :=
  (bsc q hq₀ hq₁).joint ProbDist.uniform

/-- Joint law of the fair source bit, its independent BSC auxiliary,
and its independently erased observation. -/
def becCornerWitnessLaw (ε q : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) : ProbDist (Bool × Bool × Option Bool) :=
  erasureJoint (fairBsc q hq₀ hq₁) ε he₀ he₁

/-- The reconstruction selects the unerased observation or the BSC
auxiliary when the observation is absent. -/
def becCornerDecode (b : Bool) (y : Option Bool) : Bool := y.getD b

private theorem becCornerWitnessLaw_pmf {ε q : ℝ} (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (x b : Bool) (y : Option Bool) :
    (becCornerWitnessLaw ε q he₀ he₁ hq₀ hq₁).pmf (x,b,y) =
      (1/2 : ℝ) * (bsc q hq₀ hq₁).trans x b * (bec ε he₀ he₁).trans x y := by
  unfold becCornerWitnessLaw erasureJoint
  change ((erasureProjection (fairBsc q hq₀ hq₁) id Prod.fst ε he₀ he₁).map
      (Equiv.prodAssoc Bool Bool (Option Bool))).pmf
      (Equiv.prodAssoc Bool Bool (Option Bool) ((x,b),y)) = _
  rw [map_pmf_apply_of_injective _ (Equiv.injective _) ((x,b),y)]
  cases x <;> cases b <;> rcases y with _ | (_ | _) <;>
    simp [erasureProjection, fairBsc, ProbDist.uniform, DMC.joint, bsc, bec,
      map_pmf_apply, Fintype.sum_prod_type] <;> ring

private theorem fairBsc_output_entropy {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    shannonEntropy (fairBsc q hq₀ hq₁).snd = 1 := by
  rw [corner_bool_entropy]
  exact (congrArg binaryEntropy (bsc_joint_uniform_snd_pmf hq₀ hq₁ true)).trans binaryEntropy_half

private theorem fairBsc_information {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    mutualInfo (fairBsc q hq₀ hq₁) = 1 - binaryEntropy q := by
  change (bsc q hq₀ hq₁).mutualInfo ProbDist.uniform = _
  rw [bsc_mutualInfo hq₀ hq₁]
  change shannonEntropy (fairBsc q hq₀ hq₁).snd - binaryEntropy q = _
  rw [fairBsc_output_entropy hq₀ hq₁]

private theorem witness_source_auxiliary {ε q : ℝ} (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    (becCornerWitnessLaw ε q he₀ he₁ hq₀ hq₁).map (fun t => (t.1,t.2.1)) =
      fairBsc q hq₀ hq₁ := by
  classical
  apply probability_dist_ext
  rintro ⟨_ | _,_ | _⟩ <;>
    simp [map_pmf_apply, Fintype.sum_prod_type, Fintype.sum_option,
      becCornerWitnessLaw_pmf, fairBsc, ProbDist.uniform, DMC.joint, bsc, bec] <;> ring

private theorem witness_relay_bsc {ε q : ℝ} (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    let hr₀ := mul_nonneg (sub_nonneg.mpr he₁) hq₀
    let hr₁ := (mul_le_of_le_one_left hq₀ (by linarith : 1-ε ≤ 1)).trans hq₁
    (becCornerWitnessLaw ε q he₀ he₁ hq₀ hq₁).map
      (fun t => (t.2.1,becCornerDecode t.2.1 t.2.2)) = fairBsc ((1-ε)*q) hr₀ hr₁ := by
  classical
  dsimp only
  apply probability_dist_ext
  intro t
  rcases t with ⟨_ | _,_ | _⟩ <;>
    simp [map_pmf_apply, Fintype.sum_prod_type, Fintype.sum_option,
      becCornerWitnessLaw_pmf, becCornerDecode, fairBsc, ProbDist.uniform, DMC.joint, bsc, bec] <;> ring

private theorem witness_hamming_error {ε q : ℝ} (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    estErrorProb ((becCornerWitnessLaw ε q he₀ he₁ hq₀ hq₁).map
      (fun t => (t.1,becCornerDecode t.2.1 t.2.2))) id = ε*q := by
  classical
  simp [estErrorProb, map_pmf_apply, Fintype.sum_prod_type, Fintype.sum_option,
    becCornerWitnessLaw_pmf, becCornerDecode, bsc, bec]
  ring

private theorem witness_condEntropy_observation {ε q : ℝ} (he₀ : 0 < ε) (he₁ : ε < 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    condEntropy ((becCornerWitnessLaw ε q he₀.le he₁.le hq₀ hq₁).map
      (fun t => (becCornerDecode t.2.1 t.2.2,(t.1,t.2.2)))) = ε * binaryEntropy q := by
  classical
  rw [corner_condEntropy_bool]
  have hⱼ (z x : Bool) (y : Option Bool) :
      ((becCornerWitnessLaw ε q he₀.le he₁.le hq₀ hq₁).map
        (fun t => (becCornerDecode t.2.1 t.2.2,(t.1,t.2.2)))).pmf (z,x,y) =
        (1/2 : ℝ) * (bec ε he₀.le he₁.le).trans x y *
          (if y.isNone then (bsc q hq₀ hq₁).trans x z else if y = some z then 1 else 0) := by
    cases z <;> cases x <;> rcases y with _ | (_ | _) <;>
      simp [map_pmf_apply, Fintype.sum_prod_type, Fintype.sum_option,
        becCornerWitnessLaw_pmf, becCornerDecode, bsc, bec] <;> ring
  have hₘ (x : Bool) (y : Option Bool) :
      ((becCornerWitnessLaw ε q he₀.le he₁.le hq₀ hq₁).map
        (fun t => (becCornerDecode t.2.1 t.2.2,(t.1,t.2.2)))).snd.pmf (x,y) =
        (1/2 : ℝ) * (bec ε he₀.le he₁.le).trans x y := by
    change (∑ z : Bool, ((becCornerWitnessLaw ε q he₀.le he₁.le hq₀ hq₁).map
        (fun t => (becCornerDecode t.2.1 t.2.2,(t.1,t.2.2)))).pmf (z,x,y)) = _
    simp_rw [hⱼ]
    cases x <;> rcases y with _ | (_ | _) <;>
      simp [bec, bsc] <;> ring
  simp only [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool, hⱼ, hₘ, bec, bsc]
  have hε : (1/2 : ℝ) * ε ≠ 0 := by positivity
  have hne : (1/2 : ℝ) * (1-ε) ≠ 0 := (mul_pos (by norm_num) (sub_pos.mpr he₁)).ne'
  have hz : binaryEntropy 0 = 0 := by simp [binaryEntropy, negPLogP, log2]
  have ho : binaryEntropy 1 = 0 := by simp [binaryEntropy, negPLogP, log2]
  simp only [Option.isNone_none, Option.isNone_some, Bool.false_eq_true, Option.some.injEq,
    ite_true, ite_false, mul_zero, mul_one, zero_div, div_self hne,
    mul_div_cancel_left₀ _ hε, hz, ho, ← binaryEntropy_symm q]
  ring

/-- For the manuscript's explicit BSC witness, the first rate, distortion,
outer rate, recompression rate and relaying rate have the stated exact values. -/
theorem bec_corner_witness_rates {ε q : ℝ} (he₀ : 0 < ε) (he₁ : ε < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1/2) :
    let T := becCornerWitnessLaw ε q he₀.le he₁.le hq₀.le (by linarith)
    let z := fun t : Bool × Bool × Option Bool => becCornerDecode t.2.1 t.2.2
    condMutualInfo T = ε*(1-binaryEntropy q) ∧
    estErrorProb (T.map (fun t => (t.1,z t))) id = ε*q ∧
    mutualInfo (T.map (fun t => ((t.1,t.2.2),z t))) = becOuterRate ε q ∧
    mutualInfo (T.map (fun t => ((t.2.1,t.2.2),z t))) = 1 ∧
    mutualInfo (T.map (fun t => (t.1,t.2.1))) +
      condMutualInfo (T.map (fun t => (t.2.2,z t,t.2.1))) = becRelayRate ε q := by
  let hq₁' : q ≤ 1 := by linarith
  let T := becCornerWitnessLaw ε q he₀.le he₁.le hq₀.le hq₁'
  let b : Bool × Bool × Option Bool → Bool := fun t => t.2.1
  let y : Bool × Bool × Option Bool → Option Bool := fun t => t.2.2
  let z : Bool × Bool × Option Bool → Bool := fun t => becCornerDecode (b t) (y t)
  change condMutualInfo T = _ ∧ estErrorProb (T.map (fun t => (t.1,z t))) id = _ ∧
    mutualInfo (T.map (fun t => ((t.1,y t),z t))) = _ ∧
    mutualInfo (T.map (fun t => ((b t,y t),z t))) = _ ∧
    mutualInfo (T.map (fun t => (t.1,b t))) + condMutualInfo (T.map (fun t => (y t,z t,b t))) = _
  have hBSC := fairBsc_information hq₀.le hq₁'
  have hfirst : condMutualInfo T = ε*(1-binaryEntropy q) := by
    unfold T becCornerWitnessLaw
    rw [erasure_conditional_mutualInfo, hBSC]
  have hrelay := witness_relay_bsc he₀.le he₁.le hq₀.le hq₁'
  dsimp only at hrelay
  have hdist := witness_hamming_error he₀.le he₁.le hq₀.le hq₁'
  have hz : shannonEntropy (T.map z) = 1 := by
    rw [show T.map z = (T.map (fun t => (b t,z t))).snd by
      rw [← project_snd, map_comp_eq]; rfl]
    rw [hrelay]
    exact fairBsc_output_entropy _ _
  have haux : mutualInfo (T.map (fun t => (t.1,b t))) = 1-binaryEntropy q := by
    rw [witness_source_auxiliary he₀.le he₁.le hq₀.le hq₁', hBSC]
  have hczb : condEntropy (T.map (fun t => (z t,b t))) = binaryEntropy ((1-ε)*q) := by
    have hs := corner_mutualInfo_eq_entropies T b z
    rw [hz, hrelay, fairBsc_information] at hs
    linarith
  refine ⟨hfirst, hdist, ?_, ?_, ?_⟩
  · rw [corner_mutualInfo_eq_entropies, hz, witness_condEntropy_observation he₀ he₁]
    rfl
  · rw [corner_mutualInfo_eq_entropies, hz]
    change 1 - condEntropy (T.map (fun t => (becCornerDecode (b t) (y t),(b t,y t)))) = 1
    rw [corner_condEntropy_deterministic T (fun t => (b t,y t)) (fun t => becCornerDecode t.1 t.2),
      sub_zero]
  · rw [corner_condMutualInfo_eq_entropies, haux, hczb]
    change 1 - binaryEntropy q + (binaryEntropy ((1-ε)*q) -
      condEntropy (T.map (fun t => (becCornerDecode (b t) (y t),(y t,b t))))) = _
    rw [corner_condEntropy_deterministic T (fun t => (y t,b t)) (fun t => becCornerDecode t.2 t.1),
      sub_zero]
    rfl

private theorem cmi_relabel_second {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (Q : ProbDist (A × B × C)) (e : B ≃ D) :
    condMutualInfo (Q.map (fun t => (t.1,e t.2.1,t.2.2))) = condMutualInfo Q := by
  let e₁ : B × C ≃ D × C := e.prodCongr (Equiv.refl C)
  let e₂ : A × B × C ≃ A × D × C := (Equiv.refl A).prodCongr e₁
  have h₁ : shannonEntropy (Q.map (fun t => (e t.2.1,t.2.2))) =
      shannonEntropy (Q.map Prod.snd) := by
    rw [show Q.map (fun t => (e t.2.1,t.2.2)) = (Q.map Prod.snd).map e₁ from
      (map_comp_eq Q Prod.snd e₁).symm]
    exact shannonEntropy_map_equiv _ _
  have h₂ : shannonEntropy (Q.map (fun t => (t.1,e t.2.1,t.2.2))) = shannonEntropy Q :=
    shannonEntropy_map_equiv e₂ Q
  unfold condMutualInfo
  simp only [map_comp_eq, Function.comp_def, h₂]
  change _ + shannonEntropy (Q.map (fun t => (e t.2.1,t.2.2))) - _ - _ = _
  rw [h₁]

/-- The explicit witness realizes the manuscript's corner point in the
finite-alphabet Cuff--Su--El Gamal outer region. -/
theorem bec_corner_outer_membership {ε q : ℝ} (he₀ : 0 < ε) (he₁ : ε < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1/2) :
    (ε*(1-binaryEntropy q),becOuterRate ε q) ∈
      InfoTheory.Problems.CascadeRateDistortionSideInfo.cascadeOuterBound
        ((bec ε he₀.le he₁.le).joint ProbDist.uniform)
        InfoTheory.Problems.MultiterminalSourceCoding.binHamming (ε*q) := by
  classical
  let hq₁' : q ≤ 1 := by linarith
  let P := (bec ε he₀.le he₁.le).joint ProbDist.uniform
  let T := becCornerWitnessLaw ε q he₀.le he₁.le hq₀.le hq₁'
  let W (x : Bool) : ProbDist (Fin 2) :=
    ⟨fun u => (bsc q hq₀.le hq₁').trans x (finTwoEquiv u),
      fun u => (bsc q hq₀.le hq₁').nonneg x (finTwoEquiv u),
      (Fintype.sum_equiv finTwoEquiv _ _ (fun _ => rfl)).trans ((bsc q hq₀.le hq₁').sum_one x)⟩
  let g (u : Fin 2) (y : Option Bool) := becCornerDecode (finTwoEquiv u) y
  let J := witnessDist P W g
  have hT : J.map (fun a => (a.1,finTwoEquiv a.2.2.1,a.2.1)) = T := by
    apply probability_dist_ext
    rintro ⟨x,b,y⟩
    rw [map_pmf_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single (finTwoEquiv.symm b)]
        · simp only [Equiv.apply_symm_apply, ite_true]
          have hsum : ∑ z, J.pmf (x,y,finTwoEquiv.symm b,z) =
              P.pmf (x,y) * (W x).pmf (finTwoEquiv.symm b) := by
            simp only [J, witnessDist_pmf]
            rw [← Finset.mul_sum]
            simp
          rw [hsum, becCornerWitnessLaw_pmf]
          simp [P, W, DMC.joint, ProbDist.uniform]
          ring
        · intro u _ hu
          apply Finset.sum_eq_zero
          intro z _
          have hf : finTwoEquiv u ≠ b := fun h => hu (finTwoEquiv.injective (h.trans (finTwoEquiv.apply_symm_apply b).symm))
          simp [hf]
        · simp
      · intro y' _ hy
        apply Finset.sum_eq_zero
        intro uz _
        simp [hy]
      · simp
    · intro x' _ hx
      apply Finset.sum_eq_zero
      intro yuz _
      simp [hx]
    · simp
  obtain ⟨hRate, hDist, hOuter, _, _⟩ := bec_corner_witness_rates he₀ he₁ hq₀ hq₁
  change condMutualInfo T = _ at hRate
  change estErrorProb (T.map (fun t => (t.1,becCornerDecode t.2.1 t.2.2))) id = _ at hDist
  change mutualInfo (T.map (fun t => ((t.1,t.2.2),becCornerDecode t.2.1 t.2.2))) = _ at hOuter
  have hRate₁ : condMutualInfo (J.map (fun t => (t.1,t.2.2.1,t.2.1))) = ε*(1-binaryEntropy q) := by
    rw [← hRate, ← hT]
    have h := cmi_relabel_second (J.map (fun t => (t.1,t.2.2.1,t.2.1))) finTwoEquiv
    rw [map_comp_eq] at h
    exact h.symm
  have hJZ : J.map (fun t => ((t.1,t.2.1),t.2.2.2)) =
      T.map (fun t => ((t.1,t.2.2),becCornerDecode t.2.1 t.2.2)) := by
    rw [← hT, map_comp_eq]
    apply probability_dist_ext
    intro a
    simp only [map_pmf_apply]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : t.2.2.2 = g t.2.2.1 t.2.1
    · simp [h, g]
    · have hz : J.pmf t = 0 := by
        rcases t with ⟨x,y,u,z⟩
        simp [J, witnessDist_pmf, h]
      simp [hz]
  have hRate₂ : mutualInfo (J.map (fun t => ((t.1,t.2.1),t.2.2.2))) = becOuterRate ε q := by
    rw [hJZ, hOuter]
  let d := InfoTheory.Problems.MultiterminalSourceCoding.binHamming
  have hxz : J.map (fun t => (t.1,t.2.2.2)) =
      T.map (fun t => (t.1,becCornerDecode t.2.1 t.2.2)) := by
    rw [show J.map (fun t => (t.1,t.2.2.2)) =
        (J.map (fun t => ((t.1,t.2.1),t.2.2.2))).map (fun t => (t.1.1,t.2)) from
      (map_comp_eq J (fun t => ((t.1,t.2.1),t.2.2.2)) (fun t => (t.1.1,t.2))).symm]
    rw [hJZ, map_comp_eq]
    rfl
  have hError : (∑ t, J.pmf t * d.dist t.1 t.2.2.2) =
      estErrorProb (J.map (fun t => (t.1,t.2.2.2))) id := by
    rw [hamming_error_of_projection]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : t.1 = t.2.2.2
    · simp [d, InfoTheory.Problems.MultiterminalSourceCoding.binHamming, h]
    · simp [d, InfoTheory.Problems.MultiterminalSourceCoding.binHamming, h, Ne.symm h]
  refine mem_cascadeOuterBound_of_witness P W g (by norm_num) d ?_ hRate₁.le hRate₂.le
  rw [← witnessDist_distortion, hError, hxz, hDist]

end

end InfoTheory.PaperProofs.CascadeRateDistortion
