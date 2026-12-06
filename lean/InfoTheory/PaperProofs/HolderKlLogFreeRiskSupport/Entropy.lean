import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.PiecewisePolynomials
import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.MultiscaleCover

open MeasureTheory Set Module
open scoped ENNReal BigOperators ContDiff

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

private theorem const_mem_holderDensities (d l : ℕ) (α : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    (fun _ => 1) ∈ holderDensities d l α L := by
  refine ⟨⟨measurable_const,fun _ => zero_le_one,by simp [measureReal_def]⟩,
    fun _ => 1,fun _ => rfl,contDiffOn_const,?_⟩
  intro u x y
  have h (x : UnitCube d) : coordinateDerivative l (fun _ => 1) u x =
      iteratedFDeriv ℝ l (fun _ : Ambient d => (1:ℝ)) 0 (fun k => Pi.single (u k) 1) := by
    unfold coordinateDerivative
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_cube d) contDiffAt_const x.property]
    cases l with
    | zero => simp
    | succ l => simp only [iteratedFDeriv_succ_const, Pi.zero_apply]
  rw [h,h,sub_self,abs_zero]
  positivity

private noncomputable def embedDensity {d l : ℕ} {α L : ℝ}
    (f : holderDensities d l α L) : PartitionFunctions d := by
  letI : CompactSpace (UnitCube d) := isCompact_iff_compactSpace.mp (isCompact_cube d)
  have hB : ∃ B, ∀ x : UnitCube d, ‖f.val x‖ ≤ B := by
    obtain ⟨B,hB⟩ := (isCompact_univ.image (continuous_holderDensity f.property).norm).bddAbove
    exact ⟨B,fun x => hB (mem_image_of_mem _ (mem_univ x))⟩
  exact BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (f.val ∘ partitionEquiv d) hB.choose (fun x => hB.choose_spec _)

private theorem embedDensity_apply {d l : ℕ} {α L : ℝ}
    (f : holderDensities d l α L) (x : UnitCube d) :
    embedDensity f ((partitionEquiv d).symm x) = f.val x := by
  unfold embedDensity
  simp

private theorem chooseScale {β H δ : ℝ} (hβ : 0 < β) (hH : 1 ≤ H)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (d : ℕ) :
    ∃ j : ℕ, H*((2:ℝ)^(-β))^j ≤ δ ∧
      ((2:ℝ)^d)^j ≤ (2:ℝ)^d * H^((d:ℝ)/β) * δ^(-((d:ℝ)/β)) := by
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let τ := β * Real.log 2
  let x := Real.log (H/δ)/τ
  have hτ : 0 < τ := mul_pos hβ hlog
  have hx : 0 ≤ x := div_nonneg (Real.log_nonneg ((le_div_iff₀ hδ).2 (by linarith))) hτ.le
  let j := ⌈x⌉₊
  have hj₁ : x ≤ j := Nat.le_ceil _
  have hj₂ : (j : ℝ) ≤ x+1 := (Nat.ceil_lt_add_one hx).le
  have hτx : τ*x = Real.log (H/δ) := by dsimp [x]; field_simp
  refine ⟨j, ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left hj₁ hτ.le
    have hh' : Real.log H + (j : ℝ)*(-β*Real.log 2) ≤ Real.log δ := by
      rw [hτx, Real.log_div hH₀.ne' hδ.ne'] at hh
      dsimp [τ] at hh
      nlinarith only [hh]
    have ht := Real.exp_monotone hh'
    rw [Real.exp_add, Real.exp_log hH₀, Real.exp_nat_mul, Real.exp_log hδ] at ht
    rw [Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ)), mul_comm (Real.log 2) (-β)]
    exact ht
  · let a := (d : ℝ)/β
    have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hβ.le
    have he : (d : ℝ) * Real.log 2 * (x+1) =
        (d : ℝ)*Real.log 2 + a * (Real.log H - Real.log δ) := by
      rw [show (d : ℝ) * Real.log 2 = a*τ by dsimp [a,τ]; field_simp]
      rw [mul_add, mul_assoc, hτx, Real.log_div hH₀.ne' hδ.ne']
      ring
    have hh := mul_le_mul_of_nonneg_left hj₂ (mul_nonneg (Nat.cast_nonneg d) hlog.le)
    rw [he] at hh
    have ht := Real.exp_monotone hh
    have hTwo : Real.exp ((d : ℝ)*Real.log 2) = (2:ℝ)^d := by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num : 0 < (2:ℝ))]
    rw [mul_comm ((d : ℝ)*Real.log 2), Real.exp_nat_mul, hTwo,
      mul_sub, ← add_sub_assoc, Real.exp_sub, Real.exp_add, hTwo,
      mul_comm a (Real.log H), ← Real.rpow_def_of_pos hH₀, mul_comm a (Real.log δ),
      ← Real.rpow_def_of_pos hδ, div_eq_mul_inv, ← Real.rpow_neg hδ.le] at ht
    exact ht

/-- Proper uniform entropy for the seminorm-only Hölder density class in the
supremum norm, with no bound on lower derivatives assumed. -/
theorem holderDensities_uniformEntropy {d l : ℕ} {α L : ℝ}
    (hd : 0 < d) (hα : 0 < α) (hL : 0 < L) :
    ∃ C > 0, UniformEntropy (holderDensities d l α L) ((d : ℝ)/(l+α)) C := by
  classical
  let β := (l : ℝ)+α
  have hβ : 0 < β := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hα
  let a := (d : ℝ)/β
  have ha : 0 < a := div_pos (Nat.cast_pos.mpr hd) hβ
  let F := Set.range (embedDensity (d := d) (l := l) (α := α) (L := L))
  have hFn : F.Nonempty := ⟨_,⟨⟨_,const_mem_holderDensities d l α hL.le⟩,rfl⟩⟩
  let G (f : F) : holderDensities d l α L := f.property.choose
  have hG (f : F) (x : UnitCube d) : f.val ((partitionEquiv d).symm x) = (G f).val x := by
    rw [← f.property.choose_spec, embedDensity_apply]
  have hExt (f : F) := (G f).property.2
  choose g hg hgC hgH using hExt
  let P (j : ℕ) (f : F) : piecewiseSpace d l j := piecewiseTaylor l j (g f)
  let B := (d : ℝ)^l * L
  have hB : 0 ≤ B := by positivity
  let t := (2:ℝ)^(-β)
  have ht : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have ht₁ : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hβ)
  have hApprox (j : ℕ) (f : F) : ‖(f : PartitionFunctions d)-(P j f : PartitionFunctions d)‖ ≤ B*t^j := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro x
    obtain ⟨x,rfl⟩ := (partitionEquiv d).symm.surjective x
    simp only [BoundedContinuousFunction.sub_apply, Real.norm_eq_abs, hG, ← hg f x]
    exact piecewiseTaylor_error hα hL.le (hgC f) (hgH f) j x
  letI := cubeMeasure_isOpenPos d
  obtain ⟨K₀,hK₀,hInt⟩ := finiteDimensional_norm_le_integral
    (μ := cubeMeasure d) (partitionEquiv d) (piecewiseSpace d l 0) piecewiseTaylor_continuous_zero
  have hBound (f : F) : ‖(f : PartitionFunctions d)‖ ≤ B + K₀*(1+B) := by
    have hf : IsDensity (cubeMeasure d) (G f).val := (G f).property.1
    have hpC := piecewiseTaylor_continuous_zero (P 0 f)
    have hpBound (x : UnitCube d) : |(P 0 f : PartitionFunctions d) ((partitionEquiv d).symm x)| ≤
        (G f).val x+B := by
      have h := ((f : PartitionFunctions d)-(P 0 f : PartitionFunctions d)).norm_coe_le_norm
        ((partitionEquiv d).symm x)
      have h' := h.trans (by simpa only [pow_zero,mul_one] using hApprox 0 f)
      simp only [BoundedContinuousFunction.sub_apply, Real.norm_eq_abs, hG] at h'
      have ht := abs_sub_abs_le_abs_sub
        ((P 0 f : PartitionFunctions d) ((partitionEquiv d).symm x)) ((G f).val x)
      rw [abs_of_nonneg (hf.nonneg x), abs_sub_comm] at ht
      linarith only [h',ht]
    have hpI : Integrable (fun x : UnitCube d => |(P 0 f : PartitionFunctions d) ((partitionEquiv d).symm x)|)
        (cubeMeasure d) :=
      Integrable.of_bound hpC.abs.aestronglyMeasurable ‖P 0 f‖ (ae_of_all _ fun x => by
        simpa [Real.norm_eq_abs] using (P 0 f : PartitionFunctions d).norm_coe_le_norm ((partitionEquiv d).symm x))
    have hI := integral_mono hpI (hf.integrable.add (integrable_const _)) hpBound
    change _ ≤ ∫ x, (G f).val x + B ∂cubeMeasure d at hI
    rw [integral_add hf.integrable (integrable_const _),hf.integral] at hI
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hI
    have hpBound' := (hInt (P 0 f)).trans (mul_le_mul_of_nonneg_left hI hK₀.le)
    have he : (f : PartitionFunctions d) = ((f : PartitionFunctions d)-(P 0 f : PartitionFunctions d)) + P 0 f := by abel
    calc
      _ ≤ ‖(f : PartitionFunctions d)-(P 0 f : PartitionFunctions d)‖ + ‖(P 0 f : PartitionFunctions d)‖ := by
        nth_rw 1 [he]
        exact norm_add_le _ _
      _ ≤ _ := add_le_add (by simpa using hApprox 0 f) hpBound'
  let A := 1 + B + K₀*(1+B)
  have hA : 0 < A := by dsimp [A]; positivity
  have hA₁ : 1 ≤ A := by dsimp [A]; linarith only [hB,mul_nonneg hK₀.le (by linarith : 0 ≤ 1+B)]
  have hD : ∀ f ∈ F, ∀ g ∈ F, dist f g ≤ 4*A := by
    intro f hf g hg
    rw [dist_eq_norm]
    apply (norm_sub_le _ _).trans
    have h₁ := hBound ⟨f,hf⟩
    have h₂ := hBound ⟨g,hg⟩
    change ‖f‖ ≤ _ at h₁
    change ‖g‖ ≤ _ at h₂
    dsimp [A]
    linarith only [h₁,h₂,hA]
  obtain ⟨K,hK,hNet⟩ := geometric_properNets F hFn hA ht ht₁ hD (piecewiseSpace d l) P
    (fun j f => (hApprox j f).trans (mul_le_mul_of_nonneg_right
      (by dsimp only [A]; linarith only [mul_nonneg hK₀.le (by linarith : 0 ≤ 1+B)])
      (by positivity)))
    (show 2 ≤ 2^d by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ d from hd)) (piecewiseSpace_finrank d l)
  let D := Fintype.card (PolynomialTerm d l)
  have hLogK : 0 ≤ Real.log K := Real.log_nonneg hK
  let C := 1 + 2*D*Real.log K * (2:ℝ)^d * (4*A)^a
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro δ hδ hδ₂
  obtain ⟨j,hj,hCost⟩ := chooseScale hβ (by linarith : 1 ≤ 4*A) hδ (by linarith) d
  obtain ⟨s,hs,hsNet,hsCard⟩ := hNet j
  have hcard : 0 < s.card := by
    obtain ⟨f,hf⟩ := hFn
    obtain ⟨g,hg,_⟩ := hsNet f hf
    exact Finset.card_pos.mpr ⟨g,hg⟩
  let e := s.equivFin.symm
  let net (i : Fin s.card) : UnitCube d → ℝ := (G ⟨e i, hs (e i).property⟩).val
  refine ⟨s.card,hcard,net,fun i => (G ⟨e i, hs (e i).property⟩).property,?_,?_⟩
  · have hLog := Real.log_le_log (Nat.cast_pos.mpr hcard) hsCard
    rw [Real.log_pow] at hLog
    push_cast at hLog
    have h' := mul_le_mul_of_nonneg_left hCost (show 0 ≤ (2*(D : ℝ))*Real.log K by positivity)
    have hn := Real.rpow_nonneg hδ.le (-a)
    dsimp only [C]
    nlinarith only [hLog,h',hn]
  · intro f hf
    have hEmb : embedDensity ⟨f,hf⟩ ∈ F := ⟨_,rfl⟩
    obtain ⟨g,hg,hfg⟩ := hsNet _ hEmb
    let z : s := ⟨g,hg⟩
    let i := e.symm z
    refine ⟨i,fun x => ?_⟩
    have he : e i = z := e.apply_symm_apply z
    have he' : net i x = g ((partitionEquiv d).symm x) := by
      unfold net
      simp only [he, ← hG]
      rfl
    have hE : embedDensity ⟨f,hf⟩ ((partitionEquiv d).symm x) = f x :=
      embedDensity_apply ⟨f,hf⟩ x
    rw [he', ← hE]
    change ‖(embedDensity ⟨f,hf⟩-g) ((partitionEquiv d).symm x)‖ ≤ δ
    rw [dist_eq_norm] at hfg
    exact ((embedDensity ⟨f,hf⟩-g).norm_coe_le_norm _).trans (hfg.trans hj)

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
