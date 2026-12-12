import InfoTheory.Core
import Mathlib.Analysis.Matrix.PosDef

/-!
# Log-determinant inequalities for `2 × 2` Gaussian channel outputs

Reusable support for Gaussian MIMO rate expressions `½ log₂ det(I + G A Gᵀ)` when the receiver
has **two** antennas (`G : Matrix (Fin 2) (Fin t) ℝ`, any number `t` of transmit antennas).
Everything is proved by explicit `2 × 2` algebra (no spectral theory).

Scalar layer (entries of real symmetric `2 × 2` matrices):

* `quad_nonneg_of_psd2` : `y₁ a² + 2 y₂ a b + y₃ b² ≥ 0` for a PSD `[[y₁, y₂], [y₂, y₃]]`;
* `trace_mul_nonneg_of_psd2` : `tr(A Z) ≥ 0` for PSD `A`, `Z`;
* `det_add_submodular_scalar` : `det(D+Y+Z) det D ≤ det(D+Y) det(D+Z)` for PSD `D`, `Y`, `Z`,
  via the identity
  `det(D+Y)det(D+Z) − det(D+Y+Z)det D = det Y det Z + det Y·tr(adj D Z) + det Z·tr(adj D Y)
     + tr(adj D · Y · adj D · Z)`.

Matrix layer:

* `psd2_entries` : entry facts of a PSD `2 × 2` real matrix;
* `det_one_add_fin_two`, `one_le_det_one_add` : `det(1 + X) ≥ 1` for PSD `X`;
* `det_one_add_mono` : `det(1 + X) ≤ det(1 + X + Y)` for PSD `X`, `Y` (Loewner monotonicity);
* `det_one_add_submodular` : `det(1+X+Y+Z) det(1+X) ≤ det(1+X+Y) det(1+X+Z)` for PSD `X, Y, Z`;
* `posSemidef_mul_mul_transpose` : `G A Gᵀ` is PSD for PSD `A`.

Log layer (`ψ_G(A) := log₂ det(1 + G A Gᵀ)`, two receive antennas, any `t`):

* `one_le_det_one_add_gram`, `logDet_gram_nonneg` : `ψ_G(A) ≥ 0`;
* `logDet_gram_mono` : `ψ_G(A) ≤ ψ_G(A + B)` (more covariance never hurts);
* `logDet_gram_submodular` :
  `ψ_G(A+B+E) − ψ_G(A+E) ≤ ψ_G(A+B) − ψ_G(A)` (extra Gaussian noise `E` never helps a layer
  `B` decoded on top of `A`; the case `A = 0` is `ψ_G(B+E) ≤ ψ_G(B) + ψ_G(E)`, subadditivity).
-/

open Matrix

namespace InfoTheory.PaperProofs.GaussianLogDetSupport

/-! ### Scalar layer -/

/-- Quadratic form of a PSD `2 × 2` matrix `[[y₁, y₂], [y₂, y₃]]` is nonnegative. -/
theorem quad_nonneg_of_psd2 {y₁ y₂ y₃ : ℝ} (h₁ : 0 ≤ y₁) (h₃ : 0 ≤ y₃) (hd : y₂ ^ 2 ≤ y₁ * y₃)
    (a b : ℝ) : 0 ≤ y₁ * a ^ 2 + 2 * y₂ * a * b + y₃ * b ^ 2 := by
  rcases h₁.lt_or_eq with h₁ | h₁
  · have key : y₁ * (y₁ * a ^ 2 + 2 * y₂ * a * b + y₃ * b ^ 2) =
        (y₁ * a + y₂ * b) ^ 2 + (y₁ * y₃ - y₂ ^ 2) * b ^ 2 := by ring
    have : 0 ≤ y₁ * (y₁ * a ^ 2 + 2 * y₂ * a * b + y₃ * b ^ 2) := by
      rw [key]; have := sq_nonneg b; have := sq_nonneg (y₁ * a + y₂ * b); nlinarith
    exact (mul_nonneg_iff_of_pos_left h₁).mp this
  · subst h₁
    have : y₂ = 0 := by nlinarith [sq_nonneg y₂]
    subst this; nlinarith [sq_nonneg b]

/-- `tr(A Z) = a₁ z₁ + 2 a₂ z₂ + a₃ z₃ ≥ 0` for PSD `A = [[a₁,a₂],[a₂,a₃]]`, `Z = [[z₁,z₂],[z₂,z₃]]`. -/
theorem trace_mul_nonneg_of_psd2 {a₁ a₂ a₃ z₁ z₂ z₃ : ℝ} (ha₁ : 0 ≤ a₁) (ha₃ : 0 ≤ a₃)
    (had : a₂ ^ 2 ≤ a₁ * a₃) (hz₁ : 0 ≤ z₁) (hz₃ : 0 ≤ z₃) (hzd : z₂ ^ 2 ≤ z₁ * z₃) :
    0 ≤ a₁ * z₁ + 2 * a₂ * z₂ + a₃ * z₃ := by
  by_contra hc
  push Not at hc
  have h1 : 0 ≤ a₁ * z₁ := mul_nonneg ha₁ hz₁
  have h3 : 0 ≤ a₃ * z₃ := mul_nonneg ha₃ hz₃
  -- `(a₂ z₂)² ≤ (a₁ z₁)(a₃ z₃)` while `-2 a₂ z₂ > a₁ z₁ + a₃ z₃ ≥ 0`.
  have hp : (a₂ * z₂) ^ 2 ≤ (a₁ * z₁) * (a₃ * z₃) := by
    have := mul_le_mul had hzd (sq_nonneg _) (mul_nonneg ha₁ ha₃)
    nlinarith
  nlinarith [sq_nonneg (a₁ * z₁ - a₃ * z₃)]

/-- **`2 × 2` determinant submodularity (scalar form).** For PSD `D = [[d₁,d₂],[d₂,d₃]]`,
    `Y`, `Z`: `det(D+Y+Z)·det D ≤ det(D+Y)·det(D+Z)`. -/
theorem det_add_submodular_scalar {d₁ d₂ d₃ y₁ y₂ y₃ z₁ z₂ z₃ : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₃ : 0 ≤ d₃) (hdd : d₂ ^ 2 ≤ d₁ * d₃)
    (hy₁ : 0 ≤ y₁) (hy₃ : 0 ≤ y₃) (hyd : y₂ ^ 2 ≤ y₁ * y₃)
    (hz₁ : 0 ≤ z₁) (hz₃ : 0 ≤ z₃) (hzd : z₂ ^ 2 ≤ z₁ * z₃) :
    ((d₁ + y₁ + z₁) * (d₃ + y₃ + z₃) - (d₂ + y₂ + z₂) ^ 2) * (d₁ * d₃ - d₂ ^ 2) ≤
      ((d₁ + y₁) * (d₃ + y₃) - (d₂ + y₂) ^ 2) * ((d₁ + z₁) * (d₃ + z₃) - (d₂ + z₂) ^ 2) := by
  -- `A = adj D · Y · adj D`
  set a₁ := d₃ ^ 2 * y₁ - 2 * d₂ * d₃ * y₂ + d₂ ^ 2 * y₃ with ha₁
  set a₂ := -d₂ * d₃ * y₁ + d₂ ^ 2 * y₂ + d₁ * d₃ * y₂ - d₁ * d₂ * y₃ with ha₂
  set a₃ := d₂ ^ 2 * y₁ - 2 * d₁ * d₂ * y₂ + d₁ ^ 2 * y₃ with ha₃
  have hA₁ : 0 ≤ a₁ := by
    have := quad_nonneg_of_psd2 hy₁ hy₃ hyd d₃ (-d₂); rw [ha₁]; nlinarith
  have hA₃ : 0 ≤ a₃ := by
    have := quad_nonneg_of_psd2 hy₁ hy₃ hyd (-d₂) d₁; rw [ha₃]; nlinarith
  have hAd : a₂ ^ 2 ≤ a₁ * a₃ := by
    have key : a₁ * a₃ - a₂ ^ 2 = (d₁ * d₃ - d₂ ^ 2) ^ 2 * (y₁ * y₃ - y₂ ^ 2) := by
      rw [ha₁, ha₂, ha₃]; ring
    have : 0 ≤ (d₁ * d₃ - d₂ ^ 2) ^ 2 * (y₁ * y₃ - y₂ ^ 2) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hT := trace_mul_nonneg_of_psd2 hA₁ hA₃ hAd hz₁ hz₃ hzd
  have hbZ := trace_mul_nonneg_of_psd2 (a₂ := -d₂) hd₃ hd₁ (by nlinarith) hz₁ hz₃ hzd
  have hbY := trace_mul_nonneg_of_psd2 (a₂ := -d₂) hd₃ hd₁ (by nlinarith) hy₁ hy₃ hyd
  have hdY : 0 ≤ y₁ * y₃ - y₂ ^ 2 := by linarith
  have hdZ : 0 ≤ z₁ * z₃ - z₂ ^ 2 := by linarith
  have key :
      ((d₁ + y₁) * (d₃ + y₃) - (d₂ + y₂) ^ 2) * ((d₁ + z₁) * (d₃ + z₃) - (d₂ + z₂) ^ 2) -
        ((d₁ + y₁ + z₁) * (d₃ + y₃ + z₃) - (d₂ + y₂ + z₂) ^ 2) * (d₁ * d₃ - d₂ ^ 2) =
      (y₁ * y₃ - y₂ ^ 2) * (z₁ * z₃ - z₂ ^ 2) +
        (y₁ * y₃ - y₂ ^ 2) * (d₃ * z₁ + 2 * (-d₂) * z₂ + d₁ * z₃) +
        (z₁ * z₃ - z₂ ^ 2) * (d₃ * y₁ + 2 * (-d₂) * y₂ + d₁ * y₃) +
        (a₁ * z₁ + 2 * a₂ * z₂ + a₃ * z₃) := by
    rw [ha₁, ha₂, ha₃]; ring
  have := mul_nonneg hdY hdZ
  have := mul_nonneg hdY hbZ
  have := mul_nonneg hdZ hbY
  linarith

/-! ### Matrix layer -/

/-- Entry facts of a PSD real `2 × 2` matrix. -/
theorem psd2_entries {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosSemidef) :
    0 ≤ A 0 0 ∧ 0 ≤ A 1 1 ∧ A 1 0 = A 0 1 ∧ A 0 1 ^ 2 ≤ A 0 0 * A 1 1 := by
  have h00 : 0 ≤ A 0 0 := hA.diag_nonneg
  have h11 : 0 ≤ A 1 1 := hA.diag_nonneg
  have hsym : A 1 0 = A 0 1 := by
    have := hA.1.apply 1 0
    simpa using this.symm
  have hdet := hA.det_nonneg
  rw [Matrix.det_fin_two, hsym] at hdet
  exact ⟨h00, h11, hsym, by nlinarith⟩

theorem det_one_add_fin_two (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (1 + X).det = (1 + X 0 0) * (1 + X 1 1) - X 0 1 * X 1 0 := by
  rw [Matrix.det_fin_two]
  simp [Matrix.add_apply]

/-- `det(1 + X) ≥ 1` for PSD `X`. -/
theorem one_le_det_one_add {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.PosSemidef) :
    1 ≤ (1 + X).det := by
  obtain ⟨h0, h1, hs, hd⟩ := psd2_entries hX
  rw [det_one_add_fin_two, hs]
  nlinarith [mul_nonneg h0 h1]

/-- **Determinant submodularity** for `2 × 2` PSD matrices:
    `det(1+X+Y+Z)·det(1+X) ≤ det(1+X+Y)·det(1+X+Z)`. -/
theorem det_one_add_submodular {X Y Z : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) (hZ : Z.PosSemidef) :
    (1 + X + Y + Z).det * (1 + X).det ≤ (1 + X + Y).det * (1 + X + Z).det := by
  obtain ⟨x0, x1, xs, xd⟩ := psd2_entries hX
  obtain ⟨y0, y1, ys, yd⟩ := psd2_entries hY
  obtain ⟨z0, z1, zs, zd⟩ := psd2_entries hZ
  have h := det_add_submodular_scalar (d₁ := 1 + X 0 0) (d₂ := X 0 1) (d₃ := 1 + X 1 1)
    (by linarith) (by linarith) (by nlinarith) y0 y1 yd z0 z1 zd
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), xs, ys, zs]
  nlinarith [h]

/-- **Loewner monotonicity** of `det(1 + ·)` for `2 × 2` PSD matrices. -/
theorem det_one_add_mono {X Y : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) : (1 + X).det ≤ (1 + X + Y).det := by
  obtain ⟨x0, x1, xs, xd⟩ := psd2_entries hX
  obtain ⟨y0, y1, ys, yd⟩ := psd2_entries hY
  have hb := trace_mul_nonneg_of_psd2 (a₁ := 1 + X 1 1) (a₂ := -X 0 1) (a₃ := 1 + X 0 0)
    (by linarith) (by linarith) (by nlinarith) y0 y1 yd
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), xs, ys]
  nlinarith

/-- `G A Gᵀ` is PSD when `A` is (real matrices). -/
theorem posSemidef_mul_mul_transpose {r t : Type*} [Fintype r] [Fintype t]
    {A : Matrix t t ℝ} (hA : A.PosSemidef) (G : Matrix r t ℝ) : (G * A * Gᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.mul_mul_conjTranspose_same G

/-! ### Log layer: two receive antennas, any number of transmit antennas -/

variable {t : ℕ}

theorem one_le_det_one_add_gram (G : Matrix (Fin 2) (Fin t) ℝ) {A : Matrix (Fin t) (Fin t) ℝ}
    (hA : A.PosSemidef) : 1 ≤ (1 + G * A * Gᵀ).det :=
  one_le_det_one_add (posSemidef_mul_mul_transpose hA G)

theorem logDet_gram_nonneg (G : Matrix (Fin 2) (Fin t) ℝ) {A : Matrix (Fin t) (Fin t) ℝ}
    (hA : A.PosSemidef) : 0 ≤ log2 (1 + G * A * Gᵀ).det :=
  div_nonneg (Real.log_nonneg (one_le_det_one_add_gram G hA)) (Real.log_pos one_lt_two).le

theorem gram_add (G : Matrix (Fin 2) (Fin t) ℝ) (A B : Matrix (Fin t) (Fin t) ℝ) :
    G * (A + B) * Gᵀ = G * A * Gᵀ + G * B * Gᵀ := by
  rw [Matrix.mul_add, Matrix.add_mul]

private theorem log2_mul' {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x * y) = log2 x + log2 y := by
  unfold log2; rw [Real.log_mul hx.ne' hy.ne', add_div]

private theorem log2_le_log2' {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_pos one_lt_two).le

/-- `ψ_G(A) ≤ ψ_G(A + B)` for PSD `A`, `B`. -/
theorem logDet_gram_mono (G : Matrix (Fin 2) (Fin t) ℝ) {A B : Matrix (Fin t) (Fin t) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    log2 (1 + G * A * Gᵀ).det ≤ log2 (1 + G * (A + B) * Gᵀ).det := by
  have h := det_one_add_mono (posSemidef_mul_mul_transpose hA G)
    (posSemidef_mul_mul_transpose hB G)
  rw [gram_add, ← add_assoc]
  exact log2_le_log2' (by linarith [one_le_det_one_add_gram G hA]) h

/-- **Submodularity of `ψ_G(A) = log₂ det(1 + G A Gᵀ)`** (two receive antennas):
    `ψ_G(A+B+E) − ψ_G(A+E) ≤ ψ_G(A+B) − ψ_G(A)` for PSD `A`, `B`, `E`. -/
theorem logDet_gram_submodular (G : Matrix (Fin 2) (Fin t) ℝ) {A B E : Matrix (Fin t) (Fin t) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hE : E.PosSemidef) :
    log2 (1 + G * (A + B + E) * Gᵀ).det - log2 (1 + G * (A + E) * Gᵀ).det ≤
      log2 (1 + G * (A + B) * Gᵀ).det - log2 (1 + G * A * Gᵀ).det := by
  have hX := posSemidef_mul_mul_transpose hA G
  have hY := posSemidef_mul_mul_transpose hB G
  have hZ := posSemidef_mul_mul_transpose hE G
  have h := det_one_add_submodular hX hY hZ
  have p0 := one_le_det_one_add hX
  have p1 : 1 ≤ (1 + G * A * Gᵀ + G * B * Gᵀ).det := by
    have := one_le_det_one_add (hX.add hY); rwa [← add_assoc] at this
  have p2 : 1 ≤ (1 + G * A * Gᵀ + G * E * Gᵀ).det := by
    have := one_le_det_one_add (hX.add hZ); rwa [← add_assoc] at this
  have p3 : 1 ≤ (1 + G * A * Gᵀ + G * B * Gᵀ + G * E * Gᵀ).det := by
    have := one_le_det_one_add ((hX.add hY).add hZ); rwa [← add_assoc, ← add_assoc] at this
  simp only [gram_add, ← add_assoc]
  have hl := log2_le_log2' (by positivity) h
  rw [log2_mul' (by linarith) (by linarith), log2_mul' (by linarith) (by linarith)] at hl
  linarith

/-- Subadditivity (the case `A = 0` of submodularity): `ψ_G(B+E) ≤ ψ_G(B) + ψ_G(E)`. -/
theorem logDet_gram_subadditive (G : Matrix (Fin 2) (Fin t) ℝ) {B E : Matrix (Fin t) (Fin t) ℝ}
    (hB : B.PosSemidef) (hE : E.PosSemidef) :
    log2 (1 + G * (B + E) * Gᵀ).det ≤ log2 (1 + G * B * Gᵀ).det + log2 (1 + G * E * Gᵀ).det := by
  have h := logDet_gram_submodular G PosSemidef.zero hB hE
  simp only [zero_add, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.det_one] at h
  have : log2 1 = 0 := by simp [log2]
  linarith

run_cmd do
  for decl in #[``quad_nonneg_of_psd2, ``trace_mul_nonneg_of_psd2, ``det_add_submodular_scalar,
      ``psd2_entries, ``det_one_add_fin_two, ``one_le_det_one_add, ``det_one_add_submodular,
      ``det_one_add_mono, ``posSemidef_mul_mul_transpose, ``one_le_det_one_add_gram,
      ``logDet_gram_nonneg, ``gram_add, ``logDet_gram_mono, ``logDet_gram_submodular,
      ``logDet_gram_subadditive] do
    let axs ← Lean.collectAxioms decl
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on nonstandard axioms: {extra}"

end InfoTheory.PaperProofs.GaussianLogDetSupport
