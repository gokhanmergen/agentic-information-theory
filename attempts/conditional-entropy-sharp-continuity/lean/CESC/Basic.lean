import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.Matrix.Order

/-!
# CESC.Basic: matrix-analytic toolkit

Part of a Lean formalization of the proof of Theorem 1.1 of Berta, Costa Rico, Kossmann,
Lami, Zeiss, *Sharp continuity of quantum conditional entropy* (arXiv:2607.24687v2).

Generic finite index type `n`. Everything is phrased with the continuous functional calculus
(`cfc`) on `Matrix n n ℂ`, with the Löwner order from `open scoped MatrixOrder`.

* `mlog`, `ent`, `relEnt`, `tnorm`: matrix log, natural-log von Neumann entropy,
  Umegaki relative entropy, trace norm.
* `trace_cfc`, `re_trace_cfc`: `Tr f(X) = ∑ f(λᵢ)`.
* `trace_mul_nonneg`, `re_trace_mul_mono`: `Tr(AB) ≥ 0` for `A, B ≥ 0`; trace monotonicity.
* `re_trace_mul_le`: the Jordan-decomposition bound
  `Re Tr(Δ G) ≤ ½‖Δ‖₁ (c₂ - c₁)` for `Tr Δ = 0`, `c₁ ≤ G ≤ c₂`.
* `ent_cfc`, `tendsto_ent_affine`: entropy of `g(X)` and continuity along `(1-s)X + cs·1`.
-/

open scoped Matrix ComplexOrder MatrixOrder

namespace CESC

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix logarithm via the CFC (`Real.log 0 = 0`, so it is total). -/
noncomputable def mlog (X : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.log X

/-- Natural-log von Neumann entropy `-Re Tr (X log X)`. -/
noncomputable def ent (X : Matrix n n ℂ) : ℝ := -((X * mlog X).trace.re)

/-- Umegaki relative entropy `Re Tr X (log X - log Y)` (natural log). -/
noncomputable def relEnt (X Y : Matrix n n ℂ) : ℝ := (X * (mlog X - mlog Y)).trace.re

/-- Trace norm `‖X‖₁ = Re Tr |X|`. -/
noncomputable def tnorm (X : Matrix n n ℂ) : ℝ := (cfc (fun x : ℝ => |x|) X).trace.re

lemma contOn (f : ℝ → ℝ) (X : Matrix n n ℂ) : ContinuousOn f (spectrum ℝ X) :=
  X.finite_real_spectrum.continuousOn f

lemma contOn_image (g f : ℝ → ℝ) (X : Matrix n n ℂ) : ContinuousOn g (f '' spectrum ℝ X) :=
  (X.finite_real_spectrum.image f).continuousOn g

/-! ### Traces of functional calculus -/

lemma trace_cfc {X : Matrix n n ℂ} (hX : X.IsHermitian) (f : ℝ → ℝ) :
    (cfc f X).trace = ∑ i, ((f (hX.eigenvalues i) : ℝ) : ℂ) := by
  rw [hX.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  rfl

lemma re_trace_cfc {X : Matrix n n ℂ} (hX : X.IsHermitian) (f : ℝ → ℝ) :
    (cfc f X).trace.re = ∑ i, f (hX.eigenvalues i) := by
  rw [trace_cfc hX f, Complex.re_sum]
  simp

lemma mul_mlog {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    X * mlog X = cfc (fun x => x * Real.log x) X := by
  rw [mlog, cfc_mul (fun x => x) Real.log X (contOn _ X) (contOn _ X)]
  congr 1
  exact (cfc_id' ℝ X hX.isSelfAdjoint).symm

lemma ent_eq_sum {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    ent X = -∑ i, hX.eigenvalues i * Real.log (hX.eigenvalues i) := by
  rw [ent, mul_mlog hX, re_trace_cfc hX]

lemma tnorm_eq_sum {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    tnorm X = ∑ i, |hX.eigenvalues i| := by
  rw [tnorm, re_trace_cfc hX]

/-! ### Positivity of traces and the Löwner order -/

lemma trace_mul_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  have hB0 : (0 : Matrix n n ℂ) ≤ B := hB.nonneg
  set S := CFC.sqrt B with hSdef
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB0
  have hSsa : Sᴴ = S := (CFC.sqrt_nonneg B).isSelfAdjoint
  rw [← hSS, ← Matrix.mul_assoc, trace_mul_cycle]
  have := (hA.conjTranspose_mul_mul_same S).trace_nonneg
  rwa [hSsa] at this

lemma re_trace_mul_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re :=
  (Complex.le_def.mp (trace_mul_nonneg hA hB)).1

lemma re_trace_mul_mono {A Y Z : Matrix n n ℂ} (hA : A.PosSemidef) (h : Y ≤ Z) :
    (A * Y).trace.re ≤ (A * Z).trace.re := by
  have := re_trace_mul_nonneg hA (Matrix.le_iff.mp h)
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at this
  linarith

lemma re_trace_mul_smul_one (A : Matrix n n ℂ) (c : ℝ) :
    (A * (c • (1 : Matrix n n ℂ))).trace.re = c * A.trace.re := by
  rw [Matrix.mul_smul, Matrix.mul_one, trace_smul, Complex.smul_re, smul_eq_mul]


omit [DecidableEq n] in
lemma le_of_quad {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ v : n → ℂ, (star v ⬝ᵥ (A *ᵥ v)).re ≤ (star v ⬝ᵥ (B *ᵥ v)).re) : A ≤ B := by
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hB.sub hA) fun v => ?_
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.le_def]
  refine ⟨?_, ?_⟩
  · simp only [Complex.zero_re, Complex.sub_re]; linarith [h v]
  · have h1 := hA.im_star_dotProduct_mulVec_self v
    have h2 := hB.im_star_dotProduct_mulVec_self v
    simp only [RCLike.im_to_complex] at h1 h2
    simp [Complex.sub_im, h1, h2]

/-! ### Trace norm and the Jordan decomposition bound -/

lemma re_trace_mul_le {Δ G : Matrix n n ℂ} (hΔ : Δ.IsHermitian) (htr : Δ.trace = 0)
    {c₁ c₂ : ℝ} (h1 : c₁ • (1 : Matrix n n ℂ) ≤ G) (h2 : G ≤ c₂ • (1 : Matrix n n ℂ)) :
    (Δ * G).trace.re ≤ tnorm Δ / 2 * (c₂ - c₁) := by
  set P := cfc (fun x : ℝ => max x 0) Δ with hPdef
  set N := cfc (fun x : ℝ => max (-x) 0) Δ with hNdef
  have hPN : Δ = P - N := by
    rw [hPdef, hNdef, ← cfc_sub (fun x : ℝ => max x 0) (fun x : ℝ => max (-x) 0) Δ
      (contOn _ Δ) (contOn _ Δ)]
    conv_lhs => rw [← cfc_id' ℝ Δ hΔ.isSelfAdjoint]
    refine cfc_congr fun x _ => ?_
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
  have hP : P.PosSemidef := (cfc_nonneg fun x _ => le_max_right x 0).posSemidef
  have hN : N.PosSemidef := (cfc_nonneg fun x _ => le_max_right (-x) 0).posSemidef
  have htP : P.trace.re = ∑ i, max (hΔ.eigenvalues i) 0 := re_trace_cfc hΔ _
  have htN : N.trace.re = ∑ i, max (-hΔ.eigenvalues i) 0 := re_trace_cfc hΔ _
  have hsum : tnorm Δ = P.trace.re + N.trace.re := by
    rw [tnorm_eq_sum hΔ, htP, htN, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (hΔ.eigenvalues i) 0 with hx | hx
    · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (by linarith)]; ring
  have hdiff : P.trace.re = N.trace.re := by
    have := congrArg Complex.re htr
    rw [hPN, trace_sub, Complex.sub_re, Complex.zero_re] at this
    linarith
  have e1 : (P * G).trace.re ≤ c₂ * P.trace.re := by
    have := re_trace_mul_mono hP h2
    rwa [re_trace_mul_smul_one] at this
  have e2 : c₁ * N.trace.re ≤ (N * G).trace.re := by
    have := re_trace_mul_mono hN h1
    rwa [re_trace_mul_smul_one] at this
  have hsplit : (Δ * G).trace.re = (P * G).trace.re - (N * G).trace.re := by
    conv_lhs => rw [hPN]
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re]
  rw [hsplit]
  have hPt : P.trace.re = tnorm Δ / 2 := by linarith
  have hNt : N.trace.re = tnorm Δ / 2 := by linarith
  rw [hPt] at e1
  rw [hNt] at e2
  nlinarith

lemma tnorm_neg {X : Matrix n n ℂ} (hX : X.IsHermitian) : tnorm (-X) = tnorm X := by
  rw [tnorm, tnorm, ← cfc_comp_neg (fun x : ℝ => |x|) X (contOn_image _ _ X) hX.isSelfAdjoint]
  simp only [abs_neg]

lemma tnorm_smul {c : ℝ} (hc : 0 ≤ c) {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    tnorm (c • X) = c * tnorm X := by
  rw [tnorm, tnorm, ← cfc_comp_smul c (fun x : ℝ => |x|) X (contOn_image _ _ X) hX.isSelfAdjoint]
  have : (fun x : ℝ => |c • x|) = fun x => c * |x| := by
    funext x; rw [smul_eq_mul, abs_mul, abs_of_nonneg hc]
  rw [this, cfc_const_mul c (fun x : ℝ => |x|) X (contOn _ X), trace_smul, Complex.smul_re,
    smul_eq_mul]

lemma eq_zero_of_tnorm_eq_zero {X : Matrix n n ℂ} (hX : X.IsHermitian) (h : tnorm X = 0) :
    X = 0 := by
  rw [tnorm_eq_sum hX, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg _)] at h
  rw [← hX.eigenvalues_eq_zero_iff]
  funext i
  simpa using h i (Finset.mem_univ i)

/-! ### Entropy of a function of a matrix, and continuity along affine paths -/

lemma ent_cfc {X : Matrix n n ℂ} (hX : X.IsHermitian) (g : ℝ → ℝ) :
    ent (cfc g X) = -∑ i, g (hX.eigenvalues i) * Real.log (g (hX.eigenvalues i)) := by
  have hg : (cfc g X).IsHermitian := (cfc_predicate g X : IsSelfAdjoint (cfc g X))
  rw [ent, mul_mlog hg, ← cfc_comp (fun x => x * Real.log x) g X hX.isSelfAdjoint
    (contOn_image _ _ X) (contOn _ X), re_trace_cfc hX]
  rfl

lemma affine_eq_cfc {X : Matrix n n ℂ} (hX : X.IsHermitian) (p c : ℝ) :
    p • X + c • (1 : Matrix n n ℂ) = cfc (fun x => p * x + c) X := by
  rw [cfc_add (a := X) (fun x => p * x) (fun _ => c) (contOn _ X) (contOn _ X),
    cfc_const_mul p (fun x => x) X (contOn _ X), cfc_id' ℝ X hX.isSelfAdjoint,
    cfc_const c X hX.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

lemma ent_affine {X : Matrix n n ℂ} (hX : X.IsHermitian) (p c : ℝ) :
    ent (p • X + c • (1 : Matrix n n ℂ)) =
      -∑ i, (p * hX.eigenvalues i + c) * Real.log (p * hX.eigenvalues i + c) := by
  rw [affine_eq_cfc hX, ent_cfc hX]

lemma tendsto_ent_affine {X : Matrix n n ℂ} (hX : X.IsHermitian) (c : ℝ) :
    Filter.Tendsto (fun s : ℝ => ent ((1 - s) • X + (c * s) • (1 : Matrix n n ℂ)))
      (nhds 0) (nhds (ent X)) := by
  simp_rw [ent_affine hX]
  have hcont : Continuous fun s : ℝ =>
      -∑ i, ((1 - s) * hX.eigenvalues i + c * s) * Real.log ((1 - s) * hX.eigenvalues i + c * s) := by
    refine Continuous.neg (continuous_finsetSum _ fun i _ => ?_)
    exact Real.continuous_mul_log.comp (by fun_prop)
  have := hcont.tendsto 0
  simp only [sub_zero, one_mul, mul_zero, add_zero] at this
  rwa [ent_eq_sum hX]

end CESC
