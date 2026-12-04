import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringTangent
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Strong derivatives and operator-norm bounds for interleaved isometric controls. -/

open Filter ContinuousLinearMap
open scoped Topology InnerProductSpace InnerProduct

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℂ E] [NormedSpace ℂ F]

/-- A strongly differentiable path of isometries admits the product rule
on a differentiable vector path. Only per-vector derivatives of the
isometries are needed. -/
theorem strongIsometry_hasDerivAt_apply (V : ℝ → E →ₗᵢ[ℂ] F) (W : E →L[ℂ] F)
    (t₀ : ℝ) (x : ℝ → E) (dx : E)
    (hV : ∀ v, HasDerivAt (fun t => V t v) (W v) t₀)
    (hx : HasDerivAt x dx t₀) :
    HasDerivAt (fun t => V t (x t)) (V t₀ dx + W (x t₀)) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hx' := hx.tendsto_slope
  have he : Tendsto (fun t => V t (slope x t₀ t - dx)) (𝓝[≠] t₀) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [LinearIsometry.norm_map, sub_self, norm_zero] using (hx'.sub_const dx).norm
  have hc : Tendsto (fun t => V t dx) (𝓝[≠] t₀) (𝓝 (V t₀ dx)) :=
    (hV dx).continuousAt.continuousWithinAt
  have hfirst : Tendsto (fun t => V t (slope x t₀ t)) (𝓝[≠] t₀) (𝓝 (V t₀ dx)) := by
    simpa only [← LinearIsometry.map_add, sub_add_cancel, zero_add] using he.add hc
  have hsum := hfirst.add (hV (x t₀)).tendsto_slope
  refine hsum.congr fun t => ?_
  have hmap : V t (((t - t₀)⁻¹ : ℝ) • (x t - x t₀)) =
      ((t - t₀)⁻¹ : ℝ) • (V t (x t) - V t (x t₀)) := by
    calc
      _ = ((t - t₀)⁻¹ : ℝ) • (V t (x t - x t₀)) :=
        ((V t).toLinearMap.restrictScalars ℝ).map_smul _ _
      _ = _ := by rw [LinearIsometry.map_sub]
  simp only [slope_def_module, hmap, ← smul_add]
  congr 1
  abel

section Protocol

variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
  [∀ n, InnerProductSpace ℂ (H n)]

/-- The vector after a finite prefix of the isometric protocol. -/
def isometricProtocolState (V : ∀ n, H n →ₗᵢ[ℂ] H (n+1)) (x : H 0) :
    (n : ℕ) → H n
  | 0 => x
  | n+1 => V n (isometricProtocolState V x n)

theorem norm_isometricProtocolState (V : ∀ n, H n →ₗᵢ[ℂ] H (n+1)) (x : H 0) (n : ℕ) :
    ‖isometricProtocolState V x n‖ = ‖x‖ := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [isometricProtocolState, LinearIsometry.norm_map] using ih

/-- Sum of single tangent insertions propagated through the later isometries. -/
def isometricProtocolInsertions (V : ∀ n, H n →ₗᵢ[ℂ] H (n+1))
    (W : ∀ n, H n →L[ℂ] H (n+1)) (x : H 0) : (n : ℕ) → H n
  | 0 => 0
  | n+1 => V n (isometricProtocolInsertions V W x n) + W n (isometricProtocolState V x n)

/-- The derivative of a finite interleaved isometric path is the sum of the
single tangent insertions. Each phase may include a fixed isometric control. -/
theorem isometricProtocolState_hasDerivAt
    (V : ℝ → ∀ n, H n →ₗᵢ[ℂ] H (n+1)) (W : ∀ n, H n →L[ℂ] H (n+1))
    (ω : ℝ) (hV : ∀ n x, HasDerivAt (fun t => V t n x) (W n x) ω) (x : H 0) (n : ℕ) :
    HasDerivAt (fun t => isometricProtocolState (V t) x n)
      (isometricProtocolInsertions (V ω) W x n) ω := by
  induction n with
  | zero => exact hasDerivAt_const ω x
  | succ n ih => exact strongIsometry_hasDerivAt_apply (fun t => V t n) (W n) ω _ _ (hV n) ih

theorem isometricProtocolInsertions_add (V : ∀ n, H n →ₗᵢ[ℂ] H (n+1))
    (A B : ∀ n, H n →L[ℂ] H (n+1)) (x : H 0) (n : ℕ) :
    isometricProtocolInsertions V (fun k => A k + B k) x n =
      isometricProtocolInsertions V A x n + isometricProtocolInsertions V B x n := by
  induction n with
  | zero => simp [isometricProtocolInsertions]
  | succ n ih =>
    simp only [isometricProtocolInsertions, ih, map_add, add_apply]
    abel

private theorem sq_norm_add_of_complex_orthogonal {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] (x y : G) (h : ⟪x, y⟫_ℂ = 0) :
    ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  have hh : ⟪y, x⟫_ℂ = 0 := by rw [← inner_conj_symm, h, map_zero]
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ), inner_add_left, inner_add_right,
    h, hh, zero_add, add_zero, map_add]

/-- The sum of perpendicular insertions obeys the Pythagorean bound. -/
theorem isometricProtocolInsertions_perp_sq_le
    (V : ∀ n, H n →ₗᵢ[ℂ] H (n+1)) (A : ∀ n, H n →L[ℂ] H (n+1))
    (x : H 0) (hx : ‖x‖ = 1) (a : ℝ)
    (horth : ∀ n v w, ⟪V n v, A n w⟫_ℂ = 0)
    (ha : ∀ n v, ‖A n v‖^2 ≤ a * ‖v‖^2) (n : ℕ) :
    ‖isometricProtocolInsertions V A x n‖^2 ≤ n * a := by
  induction n with
  | zero => simp [isometricProtocolInsertions]
  | succ n ih =>
    rw [isometricProtocolInsertions, sq_norm_add_of_complex_orthogonal _ _ (horth n _ _),
      LinearIsometry.norm_map, Nat.cast_succ, add_mul, one_mul]
    have hh := ha n (isometricProtocolState V x n)
    rw [norm_isometricProtocolState, hx, one_pow, mul_one] at hh
    exact add_le_add ih hh

/-- The sum of parallel insertions obeys the linear norm bound. -/
theorem isometricProtocolInsertions_parallel_norm_le
    (V : ∀ n, H n →ₗᵢ[ℂ] H (n+1)) (B : ∀ n, H n →L[ℂ] H (n+1))
    (x : H 0) (hx : ‖x‖ = 1) (b : ℝ)
    (hb : ∀ n v, ‖B n v‖ ≤ b * ‖v‖) (n : ℕ) :
    ‖isometricProtocolInsertions V B x n‖ ≤ n * b := by
  induction n with
  | zero => simp [isometricProtocolInsertions]
  | succ n ih =>
    rw [isometricProtocolInsertions, Nat.cast_succ, add_mul, one_mul]
    have hh := hb n (isometricProtocolState V x n)
    rw [norm_isometricProtocolState, hx, mul_one] at hh
    apply (norm_add_le _ _).trans
    rw [LinearIsometry.norm_map]
    exact add_le_add ih hh

/-- The adaptive purified tangent norm with the exact perpendicular and
parallel coefficients from the Stinespring proof. -/
theorem isometricProtocolInsertions_norm_le
    (V : ∀ n, H n →ₗᵢ[ℂ] H (n+1)) (A B : ∀ n, H n →L[ℂ] H (n+1))
    (x : H 0) (hx : ‖x‖ = 1) (a b : ℝ)
    (horth : ∀ n v w, ⟪V n v, A n w⟫_ℂ = 0)
    (ha : ∀ n v, ‖A n v‖^2 ≤ a * ‖v‖^2)
    (hb : ∀ n v, ‖B n v‖ ≤ b * ‖v‖) (n : ℕ) :
    ‖isometricProtocolInsertions V (fun k => A k+B k) x n‖ ≤ √(n*a) + n*b := by
  rw [isometricProtocolInsertions_add]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · have h := Real.sqrt_le_sqrt (isometricProtocolInsertions_perp_sq_le V A x hx a horth ha n)
    rwa [Real.sqrt_sq (norm_nonneg _)] at h
  · exact isometricProtocolInsertions_parallel_norm_le V B x hx b hb n

end Protocol

section Stage

variable {P Q : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

/-- The stagewise Stinespring connection, with the manuscript's `i W† V` sign. -/
def stinespringConnection (V : P →ₗᵢ[ℂ] Q) (W : P →L[ℂ] Q) : P →L[ℂ] P :=
  Complex.I • (W† ∘L V.toContinuousLinearMap)

/-- The stagewise Gram difference of a Stinespring tangent. -/
def stinespringGramDifference (V : P →ₗᵢ[ℂ] Q) (W : P →L[ℂ] Q) : P →L[ℂ] P :=
  W† ∘L W - stinespringConnection V W ∘L stinespringConnection V W

end Stage

section Adaptive

variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
  [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)]

/-- With uniform local Gram and connection bounds, arbitrary interleaved
isometric stages have the exact adaptive purified tangent bound. -/
theorem adaptiveStinespring_derivative_norm_le
    (V : ℝ → ∀ n, H n →ₗᵢ[ℂ] H (n+1)) (W : ∀ n, H n →L[ℂ] H (n+1))
    (ω : ℝ) (hV : ∀ n x, HasDerivAt (fun t => V t n x) (W n x) ω)
    (a b : ℝ) (ha : ∀ n, ‖stinespringGramDifference (V ω n) (W n)‖ ≤ a)
    (hb : ∀ n, ‖stinespringConnection (V ω n) (W n)‖ ≤ b)
    (x : H 0) (hx : ‖x‖ = 1) (m : ℕ) :
    ∃ dx, HasDerivAt (fun t => isometricProtocolState (V t) x m) dx ω ∧
      ‖dx‖ ≤ Real.sqrt (m*a) + m*b := by
  let B (n : ℕ) := (V ω n).toContinuousLinearMap ∘L
    (Complex.I • stinespringConnection (V ω n) (W n))
  let A (n : ℕ) := W n-B n
  have localSplit (n : ℕ) :
      ((V ω n).toContinuousLinearMap)† ∘L A n = 0 ∧
        (A n)† ∘L A n = stinespringGramDifference (V ω n) (W n) := by
    have hi (t : ℝ) := (V t n).adjoint_comp_self
    have ht := stinespring_tangent_skew (fun t => (V t n).toContinuousLinearMap)
      (W n) ω hi (hV n)
    have hs := stinespring_tangent_split (V ω n).toContinuousLinearMap (W n) (hi ω) ht
    exact ⟨hs.2.2.1, hs.2.2.2.1⟩
  have horth (n : ℕ) (v w : H n) : ⟪V ω n v, A n w⟫_ℂ = 0 := by
    change ⟪(V ω n).toContinuousLinearMap v, A n w⟫_ℂ = 0
    rw [← adjoint_inner_right (V ω n).toContinuousLinearMap]
    change ⟪v, ((((V ω n).toContinuousLinearMap)† ∘L A n) w)⟫_ℂ = 0
    rw [(localSplit n).1, zero_apply, inner_zero_right]
  have hA (n : ℕ) (v : H n) : ‖A n v‖^2 ≤ a * ‖v‖^2 := by
    rw [apply_norm_sq_eq_inner_adjoint_right, (localSplit n).2]
    let G := stinespringGramDifference (V ω n) (W n)
    change Complex.re ⟪v, G v⟫_ℂ ≤ _
    calc
      _ ≤ ‖⟪v, G v⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖v‖ * ‖G v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖G‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (G.le_opNorm v) (norm_nonneg _)
      _ ≤ ‖v‖ * (a * ‖v‖) := by
        gcongr
        exact ha n
      _ = _ := by ring
  have hB (n : ℕ) (v : H n) : ‖B n v‖ ≤ b * ‖v‖ := by
    change ‖V ω n (Complex.I • stinespringConnection (V ω n) (W n) v)‖ ≤ _
    rw [LinearIsometry.norm_map, norm_smul, Complex.norm_I, one_mul]
    exact ((stinespringConnection (V ω n) (W n)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _))
  refine ⟨isometricProtocolInsertions (V ω) W x m,
    isometricProtocolState_hasDerivAt V W ω hV x m, ?_⟩
  have hdecomp : W = fun n => A n + B n := by
    funext n
    dsimp [A]
    abel
  rw [hdecomp]
  exact isometricProtocolInsertions_norm_le (V ω) A B x hx a b horth hA hB m


/-- The purified information expression of the adaptive protocol is bounded
by the exact quadratic coefficient before tracing any register out. -/
theorem adaptiveStinespring_purified_information_le
    (V : ℝ → ∀ n, H n →ₗᵢ[ℂ] H (n+1)) (W : ∀ n, H n →L[ℂ] H (n+1))
    (ω : ℝ) (hV : ∀ n x, HasDerivAt (fun t => V t n x) (W n x) ω)
    (a b : ℝ) (ha : ∀ n, ‖stinespringGramDifference (V ω n) (W n)‖ ≤ a)
    (hb : ∀ n, ‖stinespringConnection (V ω n) (W n)‖ ≤ b)
    (x : H 0) (hx : ‖x‖ = 1) (m : ℕ) :
    ∃ dx, HasDerivAt (fun t => isometricProtocolState (V t) x m) dx ω ∧
      4 * (‖dx‖^2 - ‖⟪isometricProtocolState (V ω) x m, dx⟫_ℂ‖^2) ≤
        4 * (Real.sqrt (m*a) + m*b)^2 := by
  obtain ⟨dx, hdx, hnorm⟩ := adaptiveStinespring_derivative_norm_le V W ω hV a b ha hb x hx m
  refine ⟨dx, hdx, ?_⟩
  have hs := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  linarith [sq_nonneg ‖⟪isometricProtocolState (V ω) x m, dx⟫_ℂ‖]

end Adaptive

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
