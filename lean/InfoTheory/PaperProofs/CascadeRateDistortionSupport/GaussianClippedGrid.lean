import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# Nearest-neighbor quantization on the clipped uniform grid

The grid is indexed from zero with real values ((i-M)Delta).
Rounding upward at midpoints implements the manuscript's tie rule.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- The bounded signed index of the nearest grid point, with upward ties. -/
noncomputable def cascadeClippedGridInteger (Δ : ℝ) (M : ℕ) (x : ℝ) : ℤ :=
  max (-(M : ℤ)) (min (M : ℤ) ⌊x/Δ+1/2⌋)

/-- The clipped quantizer taking values in an alphabet of cardinality
(2M+1). -/
noncomputable def cascadeClippedGrid (Δ : ℝ) (M : ℕ) (x : ℝ) : Fin (2*M+1) :=
  ⟨(cascadeClippedGridInteger Δ M x+M).toNat, by
    have hL : -(M : ℤ) ≤ cascadeClippedGridInteger Δ M x := le_max_left _ _
    have hU : cascadeClippedGridInteger Δ M x ≤ M := max_le (by omega) (min_le_left _ _)
    omega⟩

/-- The real value of a clipped grid letter. -/
def cascadeGridValue (Δ : ℝ) (M : ℕ) (i : Fin (2*M+1)) : ℝ :=
  ((i.val : ℝ)-(M : ℝ))*Δ

theorem cascade_clipped_grid_value (Δ : ℝ) (M : ℕ) (x : ℝ) :
    cascadeGridValue Δ M (cascadeClippedGrid Δ M x) =
      (cascadeClippedGridInteger Δ M x : ℝ)*Δ := by
  have hL : -(M : ℤ) ≤ cascadeClippedGridInteger Δ M x := le_max_left _ _
  have h0 : 0 ≤ cascadeClippedGridInteger Δ M x+(M : ℤ) := by omega
  have hn := Int.toNat_of_nonneg h0
  unfold cascadeGridValue cascadeClippedGrid
  simp only
  have hr : ((cascadeClippedGridInteger Δ M x+(M : ℤ)).toNat : ℝ) =
      (cascadeClippedGridInteger Δ M x : ℝ)+(M : ℝ) := by exact_mod_cast hn
  rw [hr,add_sub_cancel_right]

/-- Borel measurability of the labeled grid quantizer. -/
theorem cascade_clipped_grid_measurable (Δ : ℝ) (M : ℕ) :
    Measurable (cascadeClippedGrid Δ M) := by
  let f : ℤ → Fin (2*M+1) := fun z =>
    ⟨(max (-(M : ℤ)) (min (M : ℤ) z)+M).toNat, by
      have hL : (- (M : ℤ)) ≤ max (-(M : ℤ)) (min (M : ℤ) z) := le_max_left _ _
      have hU : max (-(M : ℤ)) (min (M : ℤ) z) ≤ (M : ℤ) :=
        max_le (by omega) (min_le_left _ _)
      omega⟩
  change Measurable (f ∘ (fun x : ℝ => ⌊x/Δ+1/2⌋))
  exact (measurable_of_countable f).comp (Int.measurable_floor.comp (by fun_prop))

/-- Grid values stay within the prescribed clipping radius. -/
theorem cascade_grid_value_abs_le {Δ : ℝ} (hΔ : 0 ≤ Δ) (M : ℕ) (i : Fin (2*M+1)) :
    |cascadeGridValue Δ M i| ≤ (M : ℝ)*Δ := by
  have hi : (i.val : ℝ) ≤ 2*(M : ℝ) := by exact_mod_cast (show i.val ≤ 2*M by omega)
  have hi₀ : 0 ≤ (i.val : ℝ) := by positivity
  rw [cascadeGridValue,abs_mul,abs_of_nonneg hΔ]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith,by linarith⟩) hΔ

/-- Inside the clipping radius the rounding error is at most half a
grid spacing. Outside it the quantizer lies at the boundary and the
error is the overshoot. -/
theorem cascade_clipped_grid_error {Δ : ℝ} (hΔ : 0 < Δ) (M : ℕ) (x : ℝ) :
    (|x| ≤ (M : ℝ)*Δ → |x-cascadeGridValue Δ M (cascadeClippedGrid Δ M x)| ≤ Δ/2) ∧
      ((M : ℝ)*Δ < |x| → |x-cascadeGridValue Δ M (cascadeClippedGrid Δ M x)| = |x|-(M : ℝ)*Δ) := by
  rw [cascade_clipped_grid_value]
  let K : ℤ := ⌊x/Δ+1/2⌋
  let L : ℝ := (M : ℝ)*Δ
  have hLow {x₀ : ℝ} (hx : -L ≤ x₀) : -(M : ℤ) ≤ ⌊x₀/Δ+1/2⌋ := by
    apply Int.le_floor.2
    push_cast
    have h := (le_div_iff₀ hΔ).2 (show -(M : ℝ)*Δ ≤ x₀ by simpa [L] using hx)
    linarith
  have hUp {x₀ : ℝ} (hx : x₀ ≤ L) : ⌊x₀/Δ+1/2⌋ ≤ (M : ℤ) := by
    apply Int.floor_le_iff.2
    push_cast
    have h := (div_le_iff₀ hΔ).2 (show x₀ ≤ (M : ℝ)*Δ from hx)
    linarith
  constructor
  · intro hx
    obtain ⟨hl,hu⟩ := abs_le.1 hx
    have hkL : -(M : ℤ) ≤ K := hLow hl
    have hkU : K ≤ (M : ℤ) := hUp hu
    have hk : cascadeClippedGridInteger Δ M x = K := by
      unfold cascadeClippedGridInteger
      exact (congrArg (max (-(M : ℤ))) (min_eq_right hkU)).trans (max_eq_right hkL)
    rw [hk,abs_le]
    have h₁ : (K : ℝ) ≤ x/Δ+1/2 := Int.floor_le _
    have h₂ : x/Δ+1/2 < (K : ℝ)+1 := Int.lt_floor_add_one _
    have hD : (x/Δ)*Δ = x := div_mul_cancel₀ _ hΔ.ne'
    constructor
    · have h := mul_le_mul_of_nonneg_right h₁ hΔ.le
      nlinarith only [h,hD]
    · have h := mul_lt_mul_of_pos_right h₂ hΔ
      nlinarith only [h,hD]
  · intro hx
    rcases (lt_abs.mp hx).symm with h | h
    · have hx' : x < -L := by linarith [show L < -x from h]
      have hk : K ≤ -(M : ℤ) := by
        apply Int.floor_le_iff.2
        push_cast
        have h := (div_lt_iff₀ hΔ).2 (show x < -(M : ℝ)*Δ by simpa [L] using hx')
        linarith
      have hk' : cascadeClippedGridInteger Δ M x = -(M : ℤ) := by
        unfold cascadeClippedGridInteger
        exact max_eq_left ((min_le_right _ _).trans hk)
      have hX : x < 0 := hx'.trans_le (neg_nonpos.mpr (by unfold L; positivity))
      rw [hk',Int.cast_neg,Int.cast_natCast,neg_mul,abs_of_neg hX,
        abs_of_neg (sub_neg.mpr hx')]
      ring
    · have hx' : L < x := h
      have hk : (M : ℤ) ≤ K := by
        apply Int.le_floor.2
        push_cast
        have h := (lt_div_iff₀ hΔ).2 hx'
        linarith
      have hk' : cascadeClippedGridInteger Δ M x = (M : ℤ) := by
        unfold cascadeClippedGridInteger
        rw [min_eq_left hk,max_eq_right (by omega)]
      have hX : 0 < x := (show 0 ≤ L by unfold L; positivity).trans_lt hx'
      rw [hk',Int.cast_natCast,abs_of_pos hX,abs_of_pos (sub_pos.mpr hx')]

/-- Each fixed real input is recovered in the limit of vanishing grid
spacing and diverging clipping radius under a common filter. -/
theorem cascade_clipped_grid_tendsto {ι : Type*} {l : Filter ι}
    (δ : ι → ℝ) (M : ι → ℕ) (hδ₀ : ∀ᶠ i in l, 0 < δ i)
    (hδ : Tendsto δ l (𝓝 0)) (hM : Tendsto (fun i => (M i : ℝ)*δ i) l atTop) (x : ℝ) :
    Tendsto (fun i => cascadeGridValue (δ i) (M i) (cascadeClippedGrid (δ i) (M i) x))
      l (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hs : ∀ᶠ i in l, δ i < 2*ε := hδ.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hδ₀,hs,(tendsto_atTop.1 hM) |x|] with i hpos hsmall hbound
  rw [Real.dist_eq,abs_sub_comm]
  exact ((cascade_clipped_grid_error hpos (M i) x).1 hbound).trans_lt (by linarith)

/-- The rounding map is locally constant away from the countable set
of grid midpoints. The clipped map has only finitely many of these
as actual discontinuities. -/
theorem cascade_clipped_grid_eventual_eq {ι : Type*} {l : Filter ι}
    {Δ : ℝ} (hΔ : 0 < Δ) (M : ℕ) {f : ι → ℝ} {x : ℝ}
    (hf : Tendsto f l (𝓝 x))
    (hx : ∀ k : ℤ, x ≠ ((k : ℝ) - 1/2)*Δ) :
    ∀ᶠ i in l, cascadeClippedGrid Δ M (f i) = cascadeClippedGrid Δ M x := by
  let K : ℤ := ⌊x/Δ+1/2⌋
  have hL : (K : ℝ) < x/Δ+1/2 := by
    apply lt_of_le_of_ne (Int.floor_le _)
    intro he
    apply hx K
    have h : x/Δ = (K : ℝ)-1/2 := by linarith
    exact (div_eq_iff hΔ.ne').1 h
  have hU : x/Δ+1/2 < (K : ℝ)+1 := Int.lt_floor_add_one _
  have hG : Tendsto (fun i => f i/Δ+1/2) l (𝓝 (x/Δ+1/2)) :=
    (hf.div_const Δ).add_const _
  filter_upwards [hG.eventually (isOpen_Ioo.mem_nhds ⟨hL,hU⟩)] with i hi
  have hK : ⌊f i/Δ+1/2⌋ = K :=
    Int.floor_eq_iff.2 ⟨(show (K : ℝ) < f i/Δ+1/2 from hi.1).le,hi.2⟩
  apply Fin.ext
  simp only [cascadeClippedGrid,cascadeClippedGridInteger,hK,K]

end InfoTheory.PaperProofs.CascadeRateDistortion
