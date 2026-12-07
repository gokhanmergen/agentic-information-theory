import InfoTheory.PaperProofs.HolderKlLogFreeRisk
import InfoTheory.PaperProofs.HolderKlRadiusThresholdSupport.Integration

/-! # One-dimensional profiles of Hölder densities

In dimension one the unit cube `Icc 0 1 ⊆ (Fin 1 → ℝ)` is a copy of `[0,1]`.
This module identifies the Hölder density class `holderDensities 1 l α L` of
the log-free risk suite with one-variable profiles `φ : ℝ → ℝ` that are `C^l`
on `[0,1]`, have an `α`-Hölder `l`-th derivative (within `[0,1]`) of constant
`L`, are nonnegative on `[0,1]`, and integrate to one.
-/

open MeasureTheory Set Metric

namespace InfoTheory.PaperProofs.HolderKlRadiusThreshold

open InfoTheory.PaperProofs.HolderKlLogFreeRisk

/-- The identification of `Fin 1 → ℝ` with `ℝ`. -/
noncomputable abbrev lineEquiv : (Fin 1 → ℝ) ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ

theorem lineEquiv_symm_preimage_cube : lineEquiv.symm ⁻¹' cube 1 = Icc (0 : ℝ) 1 := by
  ext t
  simp [cube, Pi.le_def]

theorem lineEquiv_preimage_Icc : lineEquiv ⁻¹' Icc (0 : ℝ) 1 = cube 1 := by
  ext y
  simp only [mem_preimage, ContinuousLinearEquiv.coe_funUnique, Function.eval, cube, mem_Icc,
    Pi.le_def, Fin.forall_fin_one, Pi.zero_apply, Pi.one_apply]
  rfl

theorem coe_unitCube_eq (x : UnitCube 1) : (x : Ambient 1) = lineEquiv.symm (x.1 0) := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

theorem unitCube_coord_mem (x : UnitCube 1) : x.1 0 ∈ Icc (0 : ℝ) 1 := ⟨x.2.1 0, x.2.2 0⟩

/-- The point of the one-dimensional cube with coordinate `t ∈ [0,1]`. -/
noncomputable def linePoint {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : UnitCube 1 :=
  ⟨lineEquiv.symm t, by rw [← mem_preimage, lineEquiv_symm_preimage_cube]; exact ht⟩

@[simp] theorem linePoint_coord {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (linePoint ht).1 0 = t := rfl

theorem norm_sub_unitCube (x y : UnitCube 1) :
    ‖(x : Ambient 1) - y‖ = |x.1 0 - y.1 0| := by
  rw [coe_unitCube_eq x, coe_unitCube_eq y, ← map_sub]
  simp only [ContinuousLinearEquiv.coe_funUnique_symm]
  exact (pi_norm_const (ι := Fin 1) (x.1 0 - y.1 0)).trans (Real.norm_eq_abs _)

/-- The one-variable profile of a function on the ambient line. -/
noncomputable def profile (g : Ambient 1 → ℝ) : ℝ → ℝ := g ∘ lineEquiv.symm

theorem iteratedDerivWithin_profile (g : Ambient 1 → ℝ) (k : ℕ) (u : Fin k → Fin 1)
    (x : UnitCube 1) :
    coordinateDerivative k g u x = iteratedDerivWithin k (profile g) (Icc 0 1) (x.1 0) := by
  have hx : lineEquiv.symm (x.1 0) ∈ cube 1 := by rw [← coe_unitCube_eq]; exact x.2
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, ← lineEquiv_symm_preimage_cube, profile,
    lineEquiv.symm.iteratedFDerivWithin_comp_right g (uniqueDiffOn_cube 1) hx k,
    coordinateDerivative, coe_unitCube_eq x]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  funext i
  rw [Subsingleton.elim i (u j)]
  simp

/-- Integration over the one-dimensional cube is integration over `[0,1]`. -/
theorem integral_unitCube_one (F : ℝ → ℝ) :
    (∫ x : UnitCube 1, F (x.1 0) ∂cubeMeasure 1) = ∫ t in (0 : ℝ)..1, F t := by
  have hpre : cube 1 = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc 0 1 :=
    lineEquiv_preimage_Icc.symm
  rw [cubeMeasure, integral_subtype_comap (measurableSet_cube 1) (fun y => F (y 0)), hpre]
  have h := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding F (Icc 0 1)
  refine h.trans ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- One-variable Hölder density profile on `[0,1]`. -/
structure IsHolderProfile (l : ℕ) (α L : ℝ) (φ : ℝ → ℝ) : Prop where
  contDiff : ContDiffOn ℝ l φ (Icc 0 1)
  holder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    |iteratedDerivWithin l φ (Icc 0 1) s - iteratedDerivWithin l φ (Icc 0 1) t| ≤
      L * |s - t|^α
  nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ φ t
  integral : (∫ t in (0 : ℝ)..1, φ t) = 1

/-- Every density of the one-dimensional Hölder class has a Hölder profile. -/
theorem exists_profile_of_mem {l : ℕ} {α L : ℝ} {f : UnitCube 1 → ℝ}
    (hf : f ∈ holderDensities 1 l α L) :
    ∃ φ : ℝ → ℝ, (∀ x : UnitCube 1, f x = φ (x.1 0)) ∧ IsHolderProfile l α L φ := by
  obtain ⟨hD, g, hg, hgC, hgH⟩ := hf
  have hval (x : UnitCube 1) : f x = profile g (x.1 0) := by
    rw [← hg x, profile, Function.comp_apply, ← coe_unitCube_eq]
  refine ⟨profile g, hval, ?_, ?_, ?_, ?_⟩
  · refine hgC.comp lineEquiv.symm.contDiff.contDiffOn ?_
    intro t ht
    rw [← mem_preimage, lineEquiv_symm_preimage_cube]
    exact ht
  · intro s hs t ht
    have h := hgH (fun _ => 0) (linePoint hs) (linePoint ht)
    rwa [iteratedDerivWithin_profile, iteratedDerivWithin_profile, norm_sub_unitCube,
      linePoint_coord, linePoint_coord] at h
  · intro t ht
    have := hD.nonneg (linePoint ht)
    rwa [hval, linePoint_coord] at this
  · rw [← integral_unitCube_one]
    rw [← hD.integral]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hval x).symm)

/-- Every Hölder profile defines a density of the one-dimensional Hölder class. -/
theorem mem_of_isHolderProfile {l : ℕ} {α L : ℝ} {φ : ℝ → ℝ} (hφ : IsHolderProfile l α L φ) :
    (fun x : UnitCube 1 => φ (x.1 0)) ∈ holderDensities 1 l α L := by
  have hcont : Continuous fun x : UnitCube 1 => φ (x.1 0) :=
    hφ.contDiff.continuousOn.comp_continuous
      ((continuous_apply 0).comp continuous_subtype_val) unitCube_coord_mem
  have hprof : profile (φ ∘ lineEquiv) = φ := by
    funext t
    simp [profile]
  refine ⟨⟨hcont.measurable, fun x => hφ.nonneg _ (unitCube_coord_mem x), ?_⟩,
    φ ∘ lineEquiv, fun x => ?_, ?_, ?_⟩
  · rw [integral_unitCube_one]
    exact hφ.integral
  · rw [coe_unitCube_eq x]
    simp
  · refine hφ.contDiff.comp lineEquiv.contDiff.contDiffOn ?_
    intro y hy
    rw [← mem_preimage, lineEquiv_preimage_Icc]
    exact hy
  · intro u x y
    rw [iteratedDerivWithin_profile, iteratedDerivWithin_profile, hprof, norm_sub_unitCube]
    exact hφ.holder _ (unitCube_coord_mem x) _ (unitCube_coord_mem y)

run_cmd do
  for result in #[``iteratedDerivWithin_profile, ``integral_unitCube_one, ``exists_profile_of_mem, ``mem_of_isHolderProfile, ``norm_sub_unitCube] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlRadiusThreshold
