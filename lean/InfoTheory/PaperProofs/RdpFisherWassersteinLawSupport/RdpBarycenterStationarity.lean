import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianDisplacement
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianWitness
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Stationarity of a finite-distortion RDP Lagrangian minimizer

A deterministic update to the weighted average of the posterior and
the optimal source-return map decreases the quadratic objective by
an explicit square. Data processing then forces that average to be
the actual reproduction at every minimizer.
-/

open MeasureTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

private abbrev Joint (d : ℕ) := Coordinates d × Coordinates d

/-- The extended-valued objective, with the actual information and costs. -/
def rdpLagrangian (lam ν : ℝ) (π : Measure (Joint d)) : ℝ≥0∞ :=
  klDiv π ((π.map Prod.fst).prod (π.map Prod.snd)) +
    ENNReal.ofReal lam * (∫⁻ z, ENNReal.ofReal (squaredError z.1 z.2) ∂π) +
    ENNReal.ofReal ν * squaredWassersteinCost (π.map Prod.fst) (π.map Prod.snd)

/-- The optimization is over all probability joint laws with the fixed source. -/
def IsRdpLagrangianMinimizer (lam ν : ℝ) (ξ : Measure (Coordinates d)) (π : Measure (Joint d)) : Prop :=
  ∀ ρ : Measure (Joint d), IsProbabilityMeasure ρ → ρ.map Prod.fst = ξ →
    rdpLagrangian lam ν π ≤ rdpLagrangian lam ν ρ

private theorem energy_nonnegative (x y : Coordinates d) : 0 ≤ squaredError x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem energy_measurable {Ω : Type*} [MeasurableSpace Ω]
    {u v : Ω → Coordinates d} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun z => squaredError (u z) (v z)) := by
  unfold squaredError
  exact Finset.measurable_sum _ fun i _ =>
    (((measurable_pi_apply i).comp hu).sub ((measurable_pi_apply i).comp hv)).pow_const 2

private theorem energy_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → Coordinates d} (hu : ∀ i, MemLp (fun x => u x i) 2 μ)
    (hv : ∀ i, MemLp (fun x => v x i) 2 μ) :
    Integrable (fun x => squaredError (u x) (v x)) μ :=
  integrable_finsetSum _ fun i _ => ((hu i).sub (hv i)).integrable_sq

/-- The posterior is orthogonal to any measurable deterministic update
of the reproduction. -/
private theorem posterior_energy_split (π : Measure (Joint d)) [IsProbabilityMeasure π]
    (hx : ∀ i, MemLp (fun z : Joint d => z.1 i) 2 π)
    {b : Coordinates d → Coordinates d} (hb : Measurable b)
    (hb₂ : ∀ i, MemLp (fun z : Joint d => b z.2 i) 2 π) :
    let C := reconstructionPosteriorMean π Prod.fst Prod.snd
    (∫ z, squaredError z.1 (b z.2) ∂π) = (∫ z, squaredError z.1 (C z) ∂π) +
      ∫ z, squaredError (C z) (b z.2) ∂π := by
  let C := reconstructionPosteriorMean π Prod.fst Prod.snd
  have hC (i : Fin d) : MemLp (fun z => C z i) 2 π := (hx i).condExp (by norm_num)
  have hbm (i : Fin d) :
      AEStronglyMeasurable[MeasurableSpace.comap Prod.snd inferInstance]
        (fun z : Joint d => b z.2 i) π :=
    (((measurable_pi_apply i).comp hb).comp (comap_measurable Prod.snd)).aestronglyMeasurable
  have h := conditional_distortion_decomposition measurable_snd.comap_le π Prod.fst
    (b ∘ Prod.snd) hx hb₂ hbm
  have h₁ (i : Fin d) : Integrable (fun z : Joint d => (z.1 i - b z.2 i)^2) π :=
    ((hx i).sub (hb₂ i)).integrable_sq
  have h₂ (i : Fin d) : Integrable (fun z : Joint d => (z.1 i - C z i)^2) π :=
    ((hx i).sub (hC i)).integrable_sq
  have h₃ (i : Fin d) : Integrable (fun z : Joint d => (C z i - b z.2 i)^2) π :=
    ((hC i).sub (hb₂ i)).integrable_sq
  change (∫ z, squaredError z.1 (b z.2) ∂π) =
    (∫ z, squaredError z.1 (C z) ∂π) + ∫ z, squaredError (C z) (b z.2) ∂π
  unfold squaredError
  rw [integral_finsetSum _ fun i _ => h₁ i, integral_finsetSum _ fun i _ => h₂ i,
    integral_finsetSum _ fun i _ => h₃ i]
  exact h

private theorem weighted_square_identity {lam ν : ℝ} (h : lam + ν ≠ 0)
    (x m y : Coordinates d) :
    let b := (lam / (lam+ν)) • m + (ν / (lam+ν)) • y
    lam * squaredError m x + ν * squaredError y x =
      lam * squaredError m b + ν * squaredError y b + (lam+ν) * squaredError x b := by
  unfold squaredError
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp
  ring

private theorem lagrangian_finite_of_minimizer {lam ν : ℝ}
    {ξ : Measure (Coordinates d)} [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    {π : Measure (Joint d)} (hopt : IsRdpLagrangianMinimizer lam ν ξ π) :
    rdpLagrangian lam ν π ≠ ⊤ := by
  let π₀ := ξ.prod ξ
  have hf : π₀.map Prod.fst = ξ := by simp [π₀, Measure.map_fst_prod]
  have hs : π₀.map Prod.snd = ξ := by simp [π₀, Measure.map_snd_prod]
  have hi : Integrable (fun z : Joint d => squaredError z.1 z.2) π₀ :=
    energy_integrable (fun i => (hξ i).comp_measurePreserving measurePreserving_fst)
      (fun i => (hξ i).comp_measurePreserving measurePreserving_snd)
  have hf' : rdpLagrangian lam ν π₀ ≠ ⊤ := by
    unfold rdpLagrangian
    rw [hf, hs, klDiv_self, squaredWassersteinCost_self, mul_zero, zero_add, add_zero,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => energy_nonnegative z.1 z.2)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  exact ((hopt π₀ inferInstance hf).trans_lt (lt_top_iff_ne_top.mpr hf')).ne

private theorem toReal_weighted_objective {I W : ℝ≥0∞} (hI : I ≠ ⊤) (hW : W ≠ ⊤)
    {c lam ν : ℝ} (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hν : 0 ≤ ν) :
    (I + ENNReal.ofReal lam * ENNReal.ofReal c + ENNReal.ofReal ν * W).toReal =
      I.toReal + lam * c + ν * W.toReal := by
  have h₀ : ENNReal.ofReal lam * ENNReal.ofReal c ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h₁ : I + ENNReal.ofReal lam * ENNReal.ofReal c ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hI,h₀⟩
  have h₂ : ENNReal.ofReal ν * W ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW
  rw [ENNReal.toReal_add h₁ h₂, ENNReal.toReal_add hI h₀]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam, ENNReal.toReal_ofReal hν,
    ENNReal.toReal_ofReal hc]

private theorem weighted_objective_compare {I₁ I₂ W₁ W₂ : ℝ≥0∞}
    (hI₁ : I₁ ≠ ⊤) (hI₂ : I₂ ≠ ⊤) (hW₁ : W₁ ≠ ⊤) (hW₂ : W₂ ≠ ⊤)
    {c₁ c₂ lam ν : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hlam : 0 ≤ lam) (hν : 0 ≤ ν)
    (h : I₁ + ENNReal.ofReal lam * ENNReal.ofReal c₁ + ENNReal.ofReal ν * W₁ ≤
      I₂ + ENNReal.ofReal lam * ENNReal.ofReal c₂ + ENNReal.ofReal ν * W₂) :
    I₁.toReal + lam * c₁ + ν * W₁.toReal ≤ I₂.toReal + lam * c₂ + ν * W₂.toReal := by
  have h₀ : ENNReal.ofReal lam * ENNReal.ofReal c₂ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h₁ : I₂ + ENNReal.ofReal lam * ENNReal.ofReal c₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hI₂,h₀⟩
  have h₂ : ENNReal.ofReal ν * W₂ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW₂
  have hfin : I₂ + ENNReal.ofReal lam * ENNReal.ofReal c₂ + ENNReal.ofReal ν * W₂ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩
  have hre := ENNReal.toReal_mono hfin h
  rwa [toReal_weighted_objective hI₁ hW₁ hc₁ hlam hν,
    toReal_weighted_objective hI₂ hW₂ hc₂ hlam hν] at hre

set_option maxHeartbeats 700000 in
/-- The Euler–Lagrange identity in the first part of Theorem 4. The
quadratic optimal transport is the one from the reproduction to the
source. The proof uses a deterministic update to the exact weighted
posterior and transport average. -/
theorem rdp_lagrangian_barycenter_stationarity
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (π : Measure (Joint d)) [IsProbabilityMeasure π]
    (hf : π.map Prod.fst = ξ)
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    (hy : ∀ i, MemLp (fun z : Joint d => z.2 i) 2 π)
    {lam ν : ℝ} (hlam : 0 < lam) (hν : 0 ≤ ν)
    (hopt : IsRdpLagrangianMinimizer lam ν ξ π)
    {T : Coordinates d → Coordinates d} (hT : Measurable T)
    (hoptT : IsQuadraticOptimalPlan (π.map Prod.snd) ξ
      ((π.map Prod.snd).map (fun y => (y,T y)))) :
    (fun z : Joint d => z.2) =ᵐ[π] fun z =>
      (lam / (lam+ν)) • reconstructionPosteriorMean π Prod.fst Prod.snd z +
        (ν / (lam+ν)) • T z.2 := by
  let target := π.map Prod.snd
  let C := reconstructionPosteriorMean π Prod.fst Prod.snd
  obtain ⟨m, hm, hC⟩ := reconstructionPosteriorMean_factors π Prod.fst Prod.snd
  let b (y : Coordinates d) := (lam / (lam+ν)) • m y + (ν / (lam+ν)) • T y
  let ρ := π.map (Prod.map (id : Coordinates d → Coordinates d) b)
  have hx (i : Fin d) : MemLp (fun z : Joint d => z.1 i) 2 π :=
    (hξ i).comp_measurePreserving ⟨measurable_fst,hf⟩
  have hm₂ (i : Fin d) : MemLp (fun z : Joint d => m z.2 i) 2 π := by
    have h := (hx i).condExp (m := MeasurableSpace.comap Prod.snd inferInstance) (by norm_num)
    exact h.ae_eq (ae_of_all _ fun z => congrFun (congrFun hC z) i)
  have hTmap := quadraticOptimalPlan_map_targets hT hoptT
  have hT₂ (i : Fin d) : MemLp (fun z : Joint d => T z.2 i) 2 π :=
    (hξ i).comp_measurePreserving (⟨hT,hTmap⟩ : MeasurePreserving T target ξ) |>.comp_of_map
      (measurable_snd.aemeasurable (μ := π))
  have hb : Measurable b := by
    apply measurable_pi_iff.mpr
    intro i
    change Measurable fun y => lam / (lam+ν) * m y i + ν / (lam+ν) * T y i
    exact (((measurable_pi_apply i).comp hm).const_mul _).add
      (((measurable_pi_apply i).comp hT).const_mul _)
  have hb₂ (i : Fin d) : MemLp (fun z : Joint d => b z.2 i) 2 π :=
    ((hm₂ i).const_mul _).add ((hT₂ i).const_mul _)
  have hρm : Measurable (Prod.map (id : Coordinates d → Coordinates d) b) := measurable_id.prodMap hb
  haveI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hρm.aemeasurable).mpr inferInstance
  have hρ₁ : ρ.map Prod.fst = ξ := by
    unfold ρ
    rw [Measure.map_map measurable_fst hρm]
    exact hf
  have hρ₂ : ρ.map Prod.snd = target.map b := by
    unfold ρ target
    rw [Measure.map_map measurable_snd hρm, Measure.map_map hb measurable_snd]
    rfl
  have hfin := lagrangian_finite_of_minimizer hξ hopt
  have hifin : klDiv π ((π.map Prod.fst).prod target) ≠ ⊤ := by
    intro h
    apply hfin
    unfold rdpLagrangian
    change klDiv π ((π.map Prod.fst).prod target) + _ + _ = ⊤
    simp [h]
  have hMap : (((π.map Prod.fst).prod target).map (Prod.map id b)) = (ρ.map Prod.fst).prod (ρ.map Prod.snd) := by
    rw [hρ₁,hρ₂, ← hf]
    simpa only [Measure.map_id] using
      (Measure.map_prod_map (π.map Prod.fst) target measurable_id hb).symm
  have hDP := klDiv_map_le π ((π.map Prod.fst).prod target) hρm
  rw [hMap] at hDP
  have hρifin := (hDP.trans_lt (lt_top_iff_ne_top.mpr hifin)).ne
  have hOldD : Integrable (fun z : Joint d => squaredError z.1 z.2) π := energy_integrable hx hy
  have hNewD : Integrable (fun z : Joint d => squaredError z.1 (b z.2)) π := energy_integrable hx hb₂
  have hOldW : Integrable (fun y => squaredError y (T y)) target := by
    unfold squaredError
    refine integrable_finsetSum _ fun i _ => ?_
    have hTy (i : Fin d) : MemLp (fun y => T y i) 2 target :=
      (hξ i).comp_measurePreserving ⟨hT,hTmap⟩
    have hY (i : Fin d) : MemLp (fun y : Coordinates d => y i) 2 target :=
      (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
        measurable_snd.aemeasurable).mpr (hy i)
    exact ((hY i).sub (hTy i)).integrable_sq
  have hOldW_eq := quadraticOptimalPlan_integral hT hoptT
    (fun i => (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
      measurable_snd.aemeasurable).mpr (hy i)) hξ
  have hNewW : squaredWassersteinCost ξ (ρ.map Prod.snd) ≤
      ENNReal.ofReal (∫ z : Joint d, squaredError (T z.2) (b z.2) ∂π) := by
    let q := π.map (fun z => (T z.2,b z.2))
    have hqM : Measurable (fun z : Joint d => (T z.2,b z.2)) :=
      (hT.comp measurable_snd).prodMk (hb.comp measurable_snd)
    haveI : IsProbabilityMeasure q := (Measure.isProbabilityMeasure_map_iff hqM.aemeasurable).mpr inferInstance
    have hq₁ : q.map Prod.fst = ξ := by
      unfold q
      rw [Measure.map_map measurable_fst hqM]
      change π.map (T ∘ Prod.snd) = ξ
      rw [← Measure.map_map hT measurable_snd]
      exact hTmap
    have hq₂ : q.map Prod.snd = ρ.map Prod.snd := by
      unfold q
      rw [Measure.map_map measurable_snd hqM,hρ₂]
      exact (Measure.map_map hb measurable_snd).symm
    have hqI : Integrable (fun z : Joint d => squaredError z.1 z.2) q := by
      unfold q
      exact ((integrable_map_measure (energy_measurable measurable_fst measurable_snd).aestronglyMeasurable
        hqM.aemeasurable).mpr (energy_integrable hT₂ hb₂))
    have hq := squaredWassersteinCost_le_joint_distortion q hqI
    rw [hq₁,hq₂, show (∫ z : Joint d, squaredError z.1 z.2 ∂q) = _ from
      integral_map hqM.aemeasurable (energy_measurable measurable_fst measurable_snd).aestronglyMeasurable] at hq
    exact hq
  -- Compare the finite objective at the original and the updated joint laws.
  have hTfin : squaredWassersteinCost ξ target ≠ ⊤ := by
    have he := hoptT.2.2.2
    have hI : Measurable (fun z : Joint d => ENNReal.ofReal (squaredError z.1 z.2)) :=
      ENNReal.measurable_ofReal.comp (energy_measurable measurable_fst measurable_snd)
    have hM : Measurable (fun y => (y,T y)) := measurable_id.prodMk hT
    rw [← squaredWassersteinCost_symm target ξ, ← he, lintegral_map hI hM,
      ← ofReal_integral_eq_lintegral_ofReal hOldW (ae_of_all _ fun _ => energy_nonnegative _ _)]
    exact ENNReal.ofReal_ne_top
  have hρWfin : squaredWassersteinCost ξ (ρ.map Prod.snd) ≠ ⊤ :=
    (hNewW.trans_lt ENNReal.ofReal_lt_top).ne
  have hOldD_eq : (∫⁻ z : Joint d, ENNReal.ofReal (squaredError z.1 z.2) ∂π) =
      ENNReal.ofReal (∫ z : Joint d, squaredError z.1 z.2 ∂π) :=
    (ofReal_integral_eq_lintegral_ofReal hOldD (ae_of_all _ fun z => energy_nonnegative z.1 z.2)).symm
  have hρD_eq : (∫⁻ z : Joint d, ENNReal.ofReal (squaredError z.1 z.2) ∂ρ) =
      ENNReal.ofReal (∫ z : Joint d, squaredError z.1 (b z.2) ∂π) := by
    unfold ρ
    have heM : Measurable (fun z : Joint d => ENNReal.ofReal (squaredError z.1 z.2)) :=
      ENNReal.measurable_ofReal.comp (energy_measurable measurable_fst measurable_snd)
    rw [lintegral_map heM hρm]
    exact (ofReal_integral_eq_lintegral_ofReal hNewD
      (ae_of_all _ fun z => energy_nonnegative z.1 (b z.2))).symm
  have hO := hopt ρ inferInstance hρ₁
  unfold rdpLagrangian at hO
  rw [hf,hρ₁,hOldD_eq,hρD_eq] at hO
  have hIold : klDiv π (ξ.prod target) ≠ ⊤ := hf ▸ hifin
  have hInew : klDiv ρ (ξ.prod (ρ.map Prod.snd)) ≠ ⊤ := hρ₁ ▸ hρifin
  have hD₁ : 0 ≤ ∫ z : Joint d, squaredError z.1 z.2 ∂π :=
    integral_nonneg fun z => energy_nonnegative z.1 z.2
  have hD₂ : 0 ≤ ∫ z : Joint d, squaredError z.1 (b z.2) ∂π :=
    integral_nonneg fun z => energy_nonnegative z.1 (b z.2)
  have hO' := weighted_objective_compare hIold hInew hTfin hρWfin hD₁ hD₂ hlam.le hν hO
  have hDP' := ENNReal.toReal_mono hifin hDP
  have hNewW' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNewW
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => energy_nonnegative _ _)] at hNewW'
  have hOldW' : (squaredWassersteinCost ξ target).toReal =
      ∫ z : Joint d, squaredError (T z.2) z.2 ∂π := by
    rw [squaredWassersteinCost_symm ξ target, ← hOldW_eq]
    exact integral_map measurable_snd.aemeasurable
      (energy_measurable hT measurable_id).aestronglyMeasurable
  rw [hf,hρ₁] at hDP'
  rw [hOldW'] at hO'
  have hD0 := posterior_energy_split π hx (b := id) measurable_id hy
  have hD1 := posterior_energy_split π hx hb hb₂
  have hD0' : (∫ z : Joint d, squaredError z.1 z.2 ∂π) =
      (∫ z, squaredError z.1 (C z) ∂π) + ∫ z, squaredError (m z.2) z.2 ∂π := by
    simpa only [C,hC,Function.comp_apply,id_eq] using hD0
  have hD1' : (∫ z : Joint d, squaredError z.1 (b z.2) ∂π) =
      (∫ z, squaredError z.1 (C z) ∂π) + ∫ z, squaredError (m z.2) (b z.2) ∂π := by
    simpa only [C,hC,Function.comp_apply] using hD1
  rw [hD0',hD1'] at hO'
  have hquad (z : Joint d) : lam * squaredError (m z.2) z.2 + ν * squaredError (T z.2) z.2 =
      lam * squaredError (m z.2) (b z.2) + ν * squaredError (T z.2) (b z.2) +
        (lam+ν) * squaredError z.2 (b z.2) :=
    weighted_square_identity (add_pos_of_pos_of_nonneg hlam hν).ne' z.2 (m z.2) (T z.2)
  have ha := integral_congr_ae (ae_of_all π hquad)
  have hi₁ := (energy_integrable hm₂ hy).const_mul lam
  have hi₂ := (energy_integrable hT₂ hy).const_mul ν
  have hi₃ := (energy_integrable hm₂ hb₂).const_mul lam
  have hi₄ := (energy_integrable hT₂ hb₂).const_mul ν
  have hi₅ := energy_integrable hy hb₂
  have hi₆ : Integrable (fun z : Joint d => lam * squaredError (m z.2) (b z.2) +
      ν * squaredError (T z.2) (b z.2)) π := hi₃.add hi₄
  rw [integral_add hi₁ hi₂, integral_add hi₆ (hi₅.const_mul (lam+ν)),
    integral_add hi₃ hi₄] at ha
  simp only [integral_const_mul] at ha
  have hbound := mul_le_mul_of_nonneg_left hNewW' hν
  have hzero : 0 ≤ ∫ z : Joint d, squaredError z.2 (b z.2) ∂π :=
    integral_nonneg fun z => energy_nonnegative z.2 (b z.2)
  have hzero' : (∫ z : Joint d, squaredError z.2 (b z.2) ∂π) = 0 := by
    have hsign : 0 < lam + ν := add_pos_of_pos_of_nonneg hlam hν
    by_contra hh
    have hpos : 0 < lam * (∫ z : Joint d, squaredError z.2 (b z.2) ∂π) +
        ν * (∫ z : Joint d, squaredError z.2 (b z.2) ∂π) := by
      rw [← add_mul]
      exact mul_pos hsign (lt_of_le_of_ne hzero (Ne.symm hh))
    linarith only [hO',ha,hDP',hbound,hpos]
  have hae := (integral_eq_zero_iff_of_nonneg (show 0 ≤ fun z : Joint d => squaredError z.2 (b z.2) from
    fun z => energy_nonnegative z.2 (b z.2)) hi₅).mp hzero'
  filter_upwards [hae] with z hz
  change squaredError z.2 (b z.2) = 0 at hz
  change z.2 = (lam/(lam+ν)) • C z + (ν/(lam+ν)) • T z.2
  rw [show C z = m z.2 from congrFun hC z]
  change z.2 = b z.2
  funext i
  have hi : (z.2 i - b z.2 i)^2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (z.2 j - b z.2 j))).mp hz i (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
