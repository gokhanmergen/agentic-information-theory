import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.HolderTaylor
import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.BumpGrid
import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.NormByIntegral

open MeasureTheory Set Metric Module
open scoped ENNReal BigOperators ContDiff BoundedContinuousFunction

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

private abbrev Grid (d j : ℕ) := Fin d → Fin (2^j)

private noncomputable def midpoint (d : ℕ) : Ambient d := fun _ => 1/2

private noncomputable def point {d j : ℕ} (i : Grid d j) : UnitCube d :=
  ⟨gridCenter (midpoint d) (1/2) i, cube_midpoint_ball_subset d (gridCell_subset
    (by positivity) (by norm_num) _ i (mem_ball_self (by positivity)))⟩

private noncomputable def cellIndex {d : ℕ} (j : ℕ) (x : UnitCube d) : Grid d j :=
  fun i => ⟨min ⌊x.val i * (2^j : ℕ)⌋₊ (2^j-1), (min_le_right _ _).trans_lt
    (Nat.sub_lt (by positivity) (by decide))⟩

private theorem dist_point_cellIndex {d : ℕ} (j : ℕ) (x : UnitCube d) :
    ‖(x : Ambient d) - (point (cellIndex j x) : Ambient d)‖ ≤ ((2 : ℝ)⁻¹)^j := by
  have hm : (0 : ℝ) < (2^j : ℕ) := Nat.cast_pos.mpr (by positivity)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  let X := x.val i
  let M : ℕ := 2^j
  let a := min ⌊X*M⌋₊ (M-1)
  have hm₀ : 0 < M := by dsimp [M]; positivity
  have hmR : (0 : ℝ) < M := hm
  have hX₀ : 0 ≤ X := x.property.1 i
  have hX₁ : X ≤ 1 := x.property.2 i
  have ha : (a : ℝ) ≤ X*M :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))
  have ha' : X*M ≤ (a : ℝ)+1 := by
    by_cases ha' : ⌊X*M⌋₊ ≤ M-1
    · simp only [a,min_eq_left ha']
      exact (Nat.lt_floor_add_one _).le
    · simp only [a,min_eq_right (le_of_not_ge ha'),Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hm₀.ne'),
        Nat.cast_one,sub_add_cancel]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hX₁ hmR.le
  have hpt : ((point (cellIndex j x) : UnitCube d) : Ambient d) i =
      ((a : ℝ)+1/2)/M := by
    change (1/2 : ℝ)-1/2 + (2*(a : ℝ)+1)*((1/2)/(M : ℝ)) = _
    ring
  change |X - ((point (cellIndex j x) : UnitCube d) : Ambient d) i| ≤ _
  rw [hpt, inv_pow, ← Nat.cast_ofNat, ← Nat.cast_pow]
  change |X-((a : ℝ)+1/2)/M| ≤ (M : ℝ)⁻¹
  rw [← one_div, abs_le]
  constructor
  · have h₁ := (div_le_iff₀ hmR).mpr ha
    have h₂ : (a : ℝ)/M - ((a : ℝ)+1/2)/M = -(1/2)/M := by ring
    have h₃ : -(1/(M : ℝ)) ≤ -(1/2)/M := by rw [neg_div]; gcongr; norm_num
    linarith only [h₁,h₂,h₃]
  · have h₁ := (le_div_iff₀ hmR).mpr ha'
    have h₂ : ((a : ℝ)+1)/M - ((a : ℝ)+1/2)/M = (1/2)/M := by ring
    have h₃ : (1/2)/(M : ℝ) ≤ 1/M := by gcongr; norm_num
    linarith only [h₁,h₂,h₃]

/-- The finer discrete topology admits piecewise polynomial approximants
while keeping the same supremum norm. -/
def PartitionDomain (d : ℕ) := UnitCube d

instance (d : ℕ) : TopologicalSpace (PartitionDomain d) := ⊥

instance (d : ℕ) : DiscreteTopology (PartitionDomain d) := ⟨rfl⟩

def partitionEquiv (d : ℕ) : PartitionDomain d ≃ UnitCube d := Equiv.refl _

abbrev PartitionFunctions (d : ℕ) := PartitionDomain d →ᵇ ℝ

abbrev PolynomialTerm (d l : ℕ) := (k : Fin (l+1)) × (Fin k → Fin d)

private abbrev Coeff (d l j : ℕ) := Grid d j × PolynomialTerm d l

private noncomputable def basisValue {d l j : ℕ} (i : Coeff d l j) (x : UnitCube d) : ℝ :=
  if cellIndex j x = i.1 then
    ∏ h, ((x : Ambient d) - (point i.1 : Ambient d)) (i.2.2 h)
  else 0

private theorem basisValue_bound {d l j : ℕ} (i : Coeff d l j) (x : UnitCube d) :
    ‖basisValue i x‖ ≤ 1 := by
  unfold basisValue
  split_ifs with h
  · rw [Real.norm_eq_abs, Finset.abs_prod]
    apply Finset.prod_le_one₀
    · exact fun _ _ => abs_nonneg _
    · intro k _
      let q := i.2.2 k
      change |x.val q - (point i.1).val q| ≤ 1
      have hx₀ : (0 : ℝ) ≤ x.val q := x.property.1 q
      have hx₁ : x.val q ≤ (1 : ℝ) := x.property.2 q
      have hy₀ : (0 : ℝ) ≤ (point i.1).val q := (point i.1).property.1 q
      have hy₁ : (point i.1).val q ≤ (1 : ℝ) := (point i.1).property.2 q
      exact abs_le.mpr ⟨by linarith only [hx₀,hy₁],by linarith only [hx₁,hy₀]⟩
  · simp

private noncomputable def piecewiseBasis {d l j : ℕ} (i : Coeff d l j) : PartitionFunctions d :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (basisValue i ∘ partitionEquiv d) 1 (fun x => basisValue_bound i (partitionEquiv d x))

private noncomputable def piecewiseMap (d l j : ℕ) :
    (Coeff d l j → ℝ) →ₗ[ℝ] PartitionFunctions d where
  toFun c := ∑ i, c i • piecewiseBasis i
  map_add' c c' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [smul_smul, Finset.smul_sum]

noncomputable def piecewiseSpace (d l j : ℕ) : Submodule ℝ (PartitionFunctions d) :=
  (piecewiseMap d l j).range

instance piecewiseSpace_finiteDimensional (d l j : ℕ) : FiniteDimensional ℝ (piecewiseSpace d l j) :=
  LinearMap.finiteDimensional_range _

theorem piecewiseSpace_finrank (d l j : ℕ) :
    finrank ℝ (piecewiseSpace d l j) ≤ Fintype.card (PolynomialTerm d l) * (2^d)^j := by
  refine (piecewiseMap d l j).finrank_range_le.trans_eq ?_
  rw [finrank_pi, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,Fintype.card_fin]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm j d, mul_comm]

private noncomputable def coefficients {d : ℕ} (l j : ℕ) (f : Ambient d → ℝ) (i : Coeff d l j) : ℝ :=
  ((i.2.1.val.factorial : ℝ)⁻¹) *
    iteratedFDerivWithin ℝ i.2.1.val f (cube d) (point i.1) (fun k => Pi.single (i.2.2 k) 1)

noncomputable def piecewiseTaylor {d : ℕ} (l j : ℕ) (f : Ambient d → ℝ) : piecewiseSpace d l j :=
  ⟨piecewiseMap d l j (coefficients l j f), ⟨_,rfl⟩⟩

theorem piecewiseTaylor_apply {d : ℕ} (l j : ℕ) (f : Ambient d → ℝ) (x : UnitCube d) :
    (piecewiseTaylor l j f : PartitionFunctions d) ((partitionEquiv d).symm x) =
      holderTaylor l f (point (cellIndex j x)) x := by
  classical
  unfold piecewiseTaylor holderTaylor
  simp only [piecewiseMap, LinearMap.coe_mk, AddHom.coe_mk, BoundedContinuousFunction.sum_apply,
    BoundedContinuousFunction.smul_apply, smul_eq_mul, piecewiseBasis,
    BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete, Function.comp_apply, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (cellIndex j x)]
  · rw [← Fin.sum_univ_eq_sum_range]
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro k _
    rw [multilinear_diagonal_expand, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    simp only [basisValue, coefficients, ite_true, eq_self]
    ring
  · intro i _ hi
    exact Finset.sum_eq_zero fun _ _ => by simp [basisValue,Ne.symm hi]
  · simp

theorem piecewiseTaylor_continuous_zero {d l : ℕ} (u : piecewiseSpace d l 0) :
    Continuous (fun x : UnitCube d => (u : PartitionFunctions d) ((partitionEquiv d).symm x)) := by
  rcases u.property with ⟨c,hc⟩
  simp_rw [← hc]
  have hb (i : Coeff d l 0) (x : UnitCube d) : cellIndex 0 x = i.1 := by
    funext q
    apply Fin.ext
    have hz (z : Fin (2^0)) : z.val = 0 := by
      have hz := z.isLt
      omega
    exact (hz _).trans (hz _).symm
  have hBV (i : Coeff d l 0) (x : UnitCube d) : basisValue i x =
      ∏ k, ((x : Ambient d)-(point i.1 : Ambient d)) (i.2.2 k) := by
    unfold basisValue
    rw [if_pos (hb i x)]
  simp only [piecewiseMap, LinearMap.coe_mk, AddHom.coe_mk, BoundedContinuousFunction.sum_apply,
    BoundedContinuousFunction.smul_apply, smul_eq_mul, piecewiseBasis,
    BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete, Function.comp_apply, Equiv.apply_symm_apply,
    hBV]
  apply continuous_finsetSum
  intro i _
  apply continuous_const.mul
  exact continuous_finsetProd (f := fun k (x : UnitCube d) =>
    ((x : Ambient d) - (point i.1 : Ambient d)) (i.2.2 k)) Finset.univ
    (fun k _ => (continuous_apply (i.2.2 k)).comp
      (continuous_subtype_val.sub (continuous_const (y := (point i.1 : Ambient d)))))

theorem piecewiseTaylor_error {d l : ℕ} {α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L)
    {f : Ambient d → ℝ} (hf : ContDiffOn ℝ l f (cube d))
    (hH : ∀ u (x y : UnitCube d), |coordinateDerivative l f u x - coordinateDerivative l f u y| ≤
      L * ‖(x : Ambient d)-y‖^α) (j : ℕ) (x : UnitCube d) :
    |f x - (piecewiseTaylor l j f : PartitionFunctions d) ((partitionEquiv d).symm x)| ≤
      ((d : ℝ)^l * L) * ((2 : ℝ)^(-((l : ℝ)+α)))^j := by
  rw [piecewiseTaylor_apply]
  have hs : 0 < (l : ℝ)+α := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hα
  refine (holderTaylor_error hα hL hf hH _ _).trans ?_
  refine mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow (norm_nonneg _) (dist_point_cellIndex j x) hs.le).trans_eq ?_) (by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)⁻¹),
    ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
  congr 1
  ring

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
