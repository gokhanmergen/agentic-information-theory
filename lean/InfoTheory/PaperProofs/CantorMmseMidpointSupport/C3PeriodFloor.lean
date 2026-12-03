import InfoTheory.PaperProofs.CantorMmseMidpointSupport.DimensionTransfer
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.StrictRisk

open MeasureTheory Real Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

noncomputable section

/-- An SNR cell has width in units of 1/2048, coarse depth, fine depth,
and the denominator of the midpoint integration step. -/
structure C3Cell where
  width : ℕ
  m : ℕ
  r : ℕ
  stepDen : ℕ
  deriving DecidableEq

/-- Run-length encoding of the rational period partition. -/
def c3Runs : List (ℕ × C3Cell) :=
  [(19, ⟨128, 2, 4, 32⟩),
   (14, ⟨64, 2, 4, 32⟩),
   (1, ⟨64, 2, 4, 56⟩),
   (14, ⟨32, 2, 4, 32⟩),
   (2, ⟨32, 2, 4, 48⟩),
   (19, ⟨16, 2, 4, 32⟩),
   (4, ⟨16, 2, 4, 48⟩),
   (1, ⟨16, 2, 4, 56⟩),
   (18, ⟨8, 2, 4, 32⟩),
   (14, ⟨8, 2, 4, 48⟩),
   (2, ⟨8, 2, 4, 56⟩),
   (5, ⟨4, 2, 4, 32⟩),
   (40, ⟨4, 2, 4, 48⟩),
   (8, ⟨4, 2, 4, 56⟩),
   (64, ⟨2, 2, 4, 48⟩),
   (39, ⟨2, 2, 4, 56⟩),
   (214, ⟨1, 2, 4, 48⟩),
   (41, ⟨2, 2, 4, 56⟩),
   (61, ⟨2, 2, 4, 48⟩),
   (9, ⟨4, 2, 4, 56⟩),
   (42, ⟨4, 2, 4, 48⟩),
   (3, ⟨8, 2, 4, 56⟩),
   (16, ⟨8, 2, 4, 48⟩),
   (13, ⟨8, 2, 4, 32⟩),
   (1, ⟨16, 2, 4, 56⟩),
   (6, ⟨16, 2, 4, 48⟩),
   (15, ⟨16, 2, 4, 32⟩),
   (3, ⟨32, 2, 4, 48⟩),
   (13, ⟨32, 2, 4, 32⟩),
   (1, ⟨64, 2, 4, 48⟩),
   (10, ⟨64, 2, 4, 32⟩),
   (5, ⟨128, 2, 4, 32⟩),
   (3, ⟨128, 1, 4, 25⟩),
   (2, ⟨256, 2, 4, 32⟩),
   (5, ⟨256, 1, 4, 25⟩),
   (6, ⟨512, 1, 4, 25⟩),
   (3, ⟨1024, 1, 4, 25⟩)]

def c3Cells : List C3Cell :=
  c3Runs.flatMap fun (count, cell) => List.replicate count cell

private def endTick (left : ℕ) (cells : List C3Cell) : ℕ :=
  cells.foldl (fun tick cell => tick + cell.width) left

def c3CellEndpoints (left : ℕ) : List C3Cell → List (ℕ × C3Cell)
  | [] => []
  | cell :: cells => (left, cell) :: c3CellEndpoints (left + cell.width) cells

set_option maxRecDepth 4096 in
theorem c3_partition_size_and_end :
    c3Cells.length = 736 ∧ endTick 2048 c3Cells = 18432 := by decide

theorem c3_partition_cells_valid (cell : C3Cell) (hc : cell ∈ c3Cells) :
    0 < cell.width ∧ 0 < cell.m + cell.r ∧ 0 < cell.stepDen := by
  have h : (∀ run ∈ c3Runs, 0 < run.2.width ∧ 0 < run.2.m + run.2.r ∧
      0 < run.2.stepDen) := by decide
  obtain ⟨⟨n,c⟩, hrun, hmem⟩ := List.mem_flatMap.mp hc
  have heq := List.eq_of_mem_replicate hmem
  subst cell
  exact h (n,c) hrun

private theorem cellCover (left : ℕ) (cells : List C3Cell) {γ : ℝ}
    (hleft : (left : ℝ)/2048 ≤ γ) (hright : γ ≤ (endTick left cells : ℝ)/2048)
    (hne : cells ≠ []) :
    ∃ l c, (l,c) ∈ c3CellEndpoints left cells ∧ left ≤ l ∧ c ∈ cells ∧
      (l : ℝ)/2048 ≤ γ ∧ γ ≤ ((l+c.width : ℕ) : ℝ)/2048 := by
  induction cells generalizing left with
  | nil => contradiction
  | cons c cells ih =>
    by_cases hg : γ ≤ ((left+c.width : ℕ) : ℝ)/2048
    · exact ⟨left, c, by simp [c3CellEndpoints], le_rfl, by simp, hleft, hg⟩
    · have hne' : cells ≠ [] := by
        intro he
        subst cells
        exact hg hright
      obtain ⟨l,c',hl,hl',hc',ha,hb⟩ := ih (left+c.width) (le_of_not_ge hg) hright hne'
      exact ⟨l,c',List.mem_cons_of_mem _ hl, (Nat.le_add_right _ _).trans hl',
        List.mem_cons_of_mem _ hc',ha,hb⟩

/-- Every real SNR in the base-three period belongs to a certified cell.
The shared integer unit makes the no-gaps argument exact. -/
theorem c3_partition_covers {γ : ℝ} (hγ : γ ∈ Icc 1 9) :
    ∃ l c, (l,c) ∈ c3CellEndpoints 2048 c3Cells ∧ 2048 ≤ l ∧ c ∈ c3Cells ∧
      (l : ℝ)/2048 ≤ γ ∧ γ ≤ ((l+c.width : ℕ) : ℝ)/2048 := by
  apply cellCover 2048 c3Cells
  · norm_num
    exact hγ.1
  · rw [c3_partition_size_and_end.2]
    norm_num
    exact hγ.2
  · decide

/-- The rational lower endpoint required to turn the single-crossing
envelope into the printed base-three floor. -/
def c3RequiredValue (l : ℕ) (c : C3Cell) : ℝ :=
  let d : ℝ := 0.621017740525
  let ratio := ((l+c.width : ℕ) : ℝ) / (l : ℝ)
  d * ratio / (1-d+d*ratio)

/-- Each of the 736 finite midpoint comparisons is checked by the
outward-rounded Arb program. Its integer midpoint count is a witness. -/
def C3PeriodMidpointCertificate : Prop :=
  ∀ l c, (l,c) ∈ c3CellEndpoints 2048 c3Cells →
    ∃ K : ℕ, 0 < K ∧ c3RequiredValue l c ≤
      finiteCantorMidpointLower 3 c.m c.r (((l+c.width : ℕ) : ℝ)/2048)
        ((c.stepDen : ℝ)⁻¹) K

private theorem c3_required_value_algebra {r : ℝ} (hr : 0 < r) :
    let d : ℝ := 0.621017740525
    let v := d*r/(1-d+d*r)
    0 < v ∧ v / (v + r*(1-v)) = d := by
  dsimp only
  let d : ℝ := 0.621017740525
  have hd : 0 < d := by norm_num [d]
  have hd' : 0 < 1-d := by norm_num [d]
  have hden : 0 < 1-d+d*r := add_pos hd' (mul_pos hd hr)
  have hv : 0 < d*r/(1-d+d*r) := div_pos (mul_pos hd hr) hden
  have hv' : d*r/(1-d+d*r) < 1 := (div_lt_one hden).mpr (by linarith)
  refine ⟨hv, (div_eq_iff (add_pos hv
    (mul_pos hr (sub_pos.mpr hv'))).ne').mpr ?_⟩
  field_simp
  ring

/-- Transfer the 736 certified finite comparisons through the published
single crossing clause at every SNR in the real period. -/
theorem cantor3_profile_floor (hcert : C3PeriodMidpointCertificate)
    (hcross : ∀ m r, GaussianSingleCrossing (fun γ => (mmse (finiteCantorLaw 3 m r) γ).toReal))
    {γ : ℝ} (hγ : γ ∈ Icc 1 9) :
    ENNReal.ofReal 0.621017740525 ≤ cantorClusterProfile 3 γ := by
  obtain ⟨l,c,hcell,hl,hc,ha,hb⟩ := c3_partition_covers hγ
  obtain ⟨K,_,hpoint⟩ := hcert l c hcell
  obtain ⟨_,hmr,hh⟩ := c3_partition_cells_valid c hc
  let a : ℝ := (l : ℝ)/2048
  let b : ℝ := ((l+c.width : ℕ) : ℝ)/2048
  let v := c3RequiredValue l c
  have hl₀ : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hlc₀ : (0 : ℝ) < (l+c.width : ℕ) := by exact_mod_cast (show 0 < l+c.width by omega)
  have ha₀ : 0 < a := by dsimp [a]; positivity
  have hb₀ : 0 < b := by dsimp [b]; positivity
  have hγ₀ := ha₀.trans_le ha
  have hstep : (0 : ℝ) < (c.stepDen : ℝ)⁻¹ := by positivity
  have hr : b/a = ((l+c.width : ℕ) : ℝ)/(l : ℝ) := by
    dsimp [a,b]
    field_simp
  obtain ⟨hv,heq⟩ := c3_required_value_algebra (div_pos hb₀ ha₀)
  rw [hr] at hv heq
  change 0 < v at hv
  rw [← hr] at heq
  have heq' : v / (v + b/a*(1-v)) = 0.621017740525 := by
    unfold v c3RequiredValue
    rw [← hr]
    exact heq
  have hq := (cantorClusterProfile_midpoint_enclosure (by decide : 3 ≤ 3)
    c.m c.r b hb₀ hstep K).2.1
  change finiteCantorMidpointLower 3 c.m c.r b (c.stepDen : ℝ)⁻¹ K ≤
    b * (mmse (finiteCantorLaw 3 c.m c.r) b).toReal at hq
  have hvb := hpoint.trans hq
  obtain ⟨_,hsc₁,hsc₂⟩ := finiteCantorLaw_single_crossing_interval
    (by decide : 2 ≤ 3) hmr (hcross c.m c.r) ha₀ ha hb hv hvb
  have hbound := ENNReal.ofReal_le_ofReal ((heq'.symm.le.trans hsc₂).trans hsc₁)
  haveI : IsProbabilityMeasure (finiteCantorLaw 3 c.m c.r) := ⟨by
    simp only [finiteCantorLaw, finiteAtomicLaw, sum_apply,
      smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (finiteCantorMass_pos c.m c.r i).le),
      finiteCantorMass_sum, ENNReal.ofReal_one]⟩
  have hfin : mmse (finiteCantorLaw 3 c.m c.r) γ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mmse_le_inv _ hγ₀)
  rw [ENNReal.ofReal_mul hγ₀.le, ENNReal.ofReal_toReal hfin] at hbound
  exact hbound.trans (scaled_finiteCantorLaw_le_clusterProfile (by decide : 2 ≤ 3)
    c.m c.r γ hγ₀)

/-- Convert a positive-SNR floor on one full period to the defining
lower MMSE dimension, using the audited Wu–Verdú profile. -/
theorem floor_le_lowerMmseDim {M : ℕ} (hM : 2 ≤ M) {ψ : ℝ → ℝ}
    (hp : WuVerduGaussianProfile M (fun γ => (mmse (cantorLaw M) γ).toReal)
      (lowerMmseDim (cantorLaw M)) (upperMmseDim (cantorLaw M)) ψ)
    {c : ℝ}
    (hfloor : ∀ γ ∈ Icc 1 ((M : ℝ)^2), ENNReal.ofReal c ≤ cantorClusterProfile M γ) :
    ENNReal.ofReal c ≤ lowerMmseDim (cantorLaw M) := by
  have hm : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hperiod : 0 ≤ 2*Real.log (M : ℝ) := by positivity
  have hlo := hp.2.2.2.2.1
  rw [hlo]
  apply ENNReal.ofReal_le_ofReal
  apply le_csInf (s := ψ '' Icc 0 (2 * Real.log (M : ℝ)))
    ⟨ψ 0, mem_image_of_mem _ ⟨le_rfl,hperiod⟩⟩
  rintro _ ⟨u,hu,rfl⟩
  have he : Real.exp u ∈ Icc 1 ((M : ℝ)^2) := by
    refine ⟨by simpa using Real.exp_le_exp.mpr hu.1, ?_⟩
    have hh := Real.exp_le_exp.mpr hu.2
    have hm₀ : (0 : ℝ) < M := zero_lt_one.trans hm
    have hid : Real.exp (2*Real.log (M : ℝ)) = (M : ℝ)^2 := by
      rw [show 2*Real.log (M : ℝ) = Real.log ((M : ℝ)^2) by rw [Real.log_pow]; norm_num,
        Real.exp_log (pow_pos hm₀ _)]
    exact hh.trans_eq hid
  have hh := hfloor _ he
  rw [cantorClusterProfile_eq_wuVerdu hM hp _ (Real.exp_pos _), Real.log_exp] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (hp.2.1 u).1).mp hh

theorem cantor3_lower_dimension_floor {ψ : ℝ → ℝ}
    (hp : WuVerduGaussianProfile 3 (fun γ => (mmse (cantorLaw 3) γ).toReal)
      (lowerMmseDim (cantorLaw 3)) (upperMmseDim (cantorLaw 3)) ψ)
    (hcert : C3PeriodMidpointCertificate)
    (hcross : ∀ m r, GaussianSingleCrossing (fun γ => (mmse (finiteCantorLaw 3 m r) γ).toReal)) :
    ENNReal.ofReal 0.621017740525 ≤ lowerMmseDim (cantorLaw 3) := by
  refine floor_le_lowerMmseDim (by decide : 2 ≤ 3) hp fun γ hγ => ?_
  exact cantor3_profile_floor hcert hcross (by norm_num at hγ ⊢; exact hγ)

end
end InfoTheory.PaperProofs.CantorMmseMidpoint
