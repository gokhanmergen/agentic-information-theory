import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.SmoothBump
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.Multilinear.Basic

open Set Metric
open scoped ContDiff Pointwise BigOperators
open ContinuousLinearMap

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

private theorem sum_basisCoordinates {d : ℕ} (x : Ambient d) :
    (∑ j : Fin d, x j • Pi.single j (1 : ℝ)) = x := by
  ext i
  simp [Pi.single_apply, Finset.sum_ite_eq']

/-- Evaluation of a multilinear form on the diagonal by its ordered
coordinate coefficients. -/
theorem multilinear_diagonal_expand {d k : ℕ}
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin k => Ambient d) ℝ) (v : Ambient d) :
    F (fun _ => v) = ∑ u : Fin k → Fin d,
      (∏ j, v (u j)) * F (fun j => Pi.single (u j) 1) := by
  classical
  calc
    _ = F (fun _ => ∑ j : Fin d, v j • Pi.single j (1 : ℝ)) := by rw [sum_basisCoordinates]
    _ = ∑ u : Fin k → Fin d, F (fun j => v (u j) • Pi.single (u j) (1 : ℝ)) :=
      F.toMultilinearMap.map_sum _
    _ = _ := by simp only [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

private theorem segment_in_cube {d : ℕ} (x y : UnitCube d) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (x : Ambient d) + t • ((y : Ambient d)-x) ∈ cube d := by
  have he : (x : Ambient d) + t • ((y : Ambient d)-x) =
      (1-t) • (x : Ambient d) + t • (y : Ambient d) := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he]
  exact (convex_Icc (𝕜 := ℝ) _ _) x.property y.property (sub_nonneg.mpr ht.2) ht.1 (by ring)

/-- The scalar derivative of the restriction to a chord is the corresponding
multivariate derivative evaluated repeatedly on the chord direction. -/
private theorem chord_iteratedDeriv {d l : ℕ} {f : Ambient d → ℝ}
    (hf : ContDiffOn ℝ l f (cube d)) (x y : UnitCube d) :
    let g := fun t : ℝ => f ((x : Ambient d)+t • ((y : Ambient d)-x))
    ContDiffOn ℝ l g (Icc 0 1) ∧ ∀ k ≤ l, ∀ t ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin k g (Icc 0 1) t =
        iteratedFDerivWithin ℝ k f (cube d) ((x : Ambient d)+t • ((y : Ambient d)-x))
          (fun _ => (y : Ambient d)-x) := by
  dsimp
  let v := (y : Ambient d)-x
  let A : ℝ →L[ℝ] Ambient d := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let W := (fun z : Ambient d => (x : Ambient d)+z) ⁻¹' cube d
  let T := A ⁻¹' W
  let F := fun z : Ambient d => f ((x : Ambient d)+z)
  have H : ContDiffOn ℝ l F W :=
    hf.comp ((contDiff_const.add contDiff_id).contDiffOn) (fun _ hz => hz)
  have hW : W = (-(x : Ambient d)) +ᵥ cube d := by
    ext z
    constructor
    · intro hz
      exact ⟨(x : Ambient d)+z,hz,by simp [vadd_eq_add, ← add_assoc]⟩
    · rintro ⟨q,hq,rfl⟩
      change (x : Ambient d)+ (-(x : Ambient d)+q) ∈ cube d
      simpa [← add_assoc] using hq
  have hWT : (x : Ambient d) +ᵥ W = cube d := by
    rw [hW, ← add_vadd, add_neg_cancel, zero_vadd]
  have hWS : Convex ℝ W := (convex_Icc _ _).translate_preimage_right _
  have hWD : UniqueDiffOn ℝ W := by
    apply uniqueDiffOn_convex hWS
    obtain ⟨z,hz⟩ := cube_interior_nonempty d
    let O := (fun v : Ambient d => (x : Ambient d)+v) ⁻¹' interior (cube d)
    have hOpen : IsOpen O := isOpen_interior.preimage (continuous_const.add continuous_id)
    refine ⟨z-(x : Ambient d), interior_maximal (preimage_mono interior_subset) hOpen ?_⟩
    change (x : Ambient d)+(z-(x : Ambient d)) ∈ interior (cube d)
    convert hz using 1 <;> abel
  have hTS : Icc (0 : ℝ) 1 ⊆ T := fun t ht => segment_in_cube x y ht
  have hTD : UniqueDiffOn ℝ T := uniqueDiffOn_convex (hWS.linear_preimage A.toLinearMap)
    ⟨1/2, interior_maximal (Ioo_subset_Icc_self.trans hTS) isOpen_Ioo (by norm_num)⟩
  have hc : ContDiffOn ℝ l (F ∘ A) T :=
    H.comp A.contDiff.contDiffOn (fun _ ht => ht)
  refine ⟨hc.mono hTS,?_⟩
  intro k hk t ht
  change iteratedDerivWithin k (F ∘ A) (Icc 0 1) t = _
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hTS uniqueDiffOn_Icc_zero_one hTD (hc.of_le (Nat.cast_le.mpr hk)) ht,
    A.iteratedFDerivWithin_comp_right H hWD hTD (hTS ht) (Nat.cast_le.mpr hk)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, smulRight_apply, id_apply,
    one_smul, A]
  rw [show iteratedFDerivWithin ℝ k F W (t • v) =
      iteratedFDerivWithin ℝ k f (cube d) ((x : Ambient d)+t • v) by
    unfold F
    rw [iteratedFDerivWithin_comp_add_left, hWT]]

/-- Multivariate Taylor polynomial defined using derivatives within the cube. -/
noncomputable def holderTaylor {d : ℕ} (l : ℕ) (f : Ambient d → ℝ) (x y : UnitCube d) : ℝ :=
  ∑ k ∈ Finset.range (l+1), ((k.factorial : ℝ)⁻¹ *
    iteratedFDerivWithin ℝ k f (cube d) x (fun _ => (y : Ambient d)-x))

/-- Taylor error for Hölder top derivatives, with the coordinate convention
used by the density class. The same bound applies at cube faces. -/
theorem holderTaylor_error {d l : ℕ} {α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L)
    {f : Ambient d → ℝ} (hf : ContDiffOn ℝ l f (cube d))
    (hH : ∀ u (x y : UnitCube d), |coordinateDerivative l f u x - coordinateDerivative l f u y| ≤
      L * ‖(x : Ambient d)-y‖^α) (x y : UnitCube d) :
    |f y - holderTaylor l f x y| ≤ ((d : ℝ)^l * L) * ‖(y : Ambient d)-x‖^((l : ℝ)+α) := by
  let v := (y : Ambient d)-x
  let g := fun t : ℝ => f ((x : Ambient d)+t • v)
  let I := Icc (0 : ℝ) 1
  obtain ⟨hg,hEq⟩ := chord_iteratedDeriv hf x y
  have hEnd : g 1 = f y := by simp [g,v]
  have hStart : g 0 = f x := by simp [g]
  have hTaylor : taylorWithinEval g l I 0 1 = holderTaylor l f x y := by
    rw [taylor_within_apply]
    unfold holderTaylor
    apply Finset.sum_congr rfl
    intro k hk
    have h := hEq k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) 0 (by simp)
    simp only [zero_smul, add_zero] at h
    simp only [sub_zero, one_pow, mul_one, smul_eq_mul]
    congr 1
  rw [← hTaylor, ← hEnd]
  cases l with
  | zero =>
    rw [taylor_within_zero_eval, hEnd, hStart]
    simpa only [coordinateDerivative, iteratedFDerivWithin_zero_apply, pow_zero, one_mul,
      Nat.cast_zero, zero_add] using hH (fun j => Fin.elim0 j) y x
  | succ l =>
    have hu : uIcc (0 : ℝ) 1 = I := uIcc_of_le zero_le_one
    have hgu : ContDiffOn ℝ (l+1) g (uIcc 0 1) := hu ▸ hg
    have hder := hgu.differentiableOn_iteratedDerivWithin (m := l) (by exact_mod_cast l.lt_succ_self)
      (uniqueDiffOn_uIcc (by norm_num))
    obtain ⟨t,ht,hRem⟩ := taylor_mean_remainder_lagrange (by norm_num : (0 : ℝ) ≠ 1)
      hgu.of_succ (hder.mono Ioo_subset_Icc_self)
    rw [uIoo_of_le zero_le_one] at ht
    have htI : t ∈ I := ⟨ht.1.le,ht.2.le⟩
    rw [hu, sub_zero, one_pow, mul_one] at hRem
    rw [taylorWithinEval_succ]
    have hFct : (0 : ℝ) < (l+1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hFct₁ : (1 : ℝ) ≤ (l+1).factorial := Nat.one_le_cast.mpr (Nat.factorial_pos _)
    simp only [sub_zero, one_pow, mul_one, smul_eq_mul, ← Nat.cast_succ,
      ← Nat.cast_mul, ← Nat.factorial_succ]
    rw [sub_add_eq_sub_sub, hRem, div_eq_mul_inv, mul_comm ((↑(l+1).factorial : ℝ)⁻¹),
      ← sub_mul, abs_mul, abs_inv, abs_of_pos hFct]
    let z : UnitCube d := ⟨(x : Ambient d)+t • v,segment_in_cube x y htI⟩
    have hNorm : ‖(z : Ambient d)-x‖ ≤ ‖v‖ := by
      change ‖(x : Ambient d)+t • v-(x : Ambient d)‖ ≤ ‖v‖
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
    rw [hEq (l+1) le_rfl t htI, hEq (l+1) le_rfl 0 (by simp)]
    simp only [zero_smul, add_zero]
    let M := iteratedFDerivWithin ℝ (l+1) f (cube d) z -
      iteratedFDerivWithin ℝ (l+1) f (cube d) x
    change |M (fun _ => v)| * ((↑(l+1).factorial : ℝ)⁻¹) ≤ _
    have hAbs (u : Fin (l+1) → Fin d) : |M (fun j => Pi.single (u j) 1)| ≤ L*‖v‖^α :=
      (hH u z x).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hNorm hα.le) hL)
    have hCoord (i : Fin d) : |v i| ≤ ‖v‖ := norm_le_pi_norm v i
    have hDiag : |M (fun _ => v)| ≤ (d : ℝ)^(l+1)* (L*‖v‖^α)*‖v‖^(l+1) := by
      rw [multilinear_diagonal_expand]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _u : Fin (l+1) → Fin d, (‖v‖^(l+1)*(L*‖v‖^α)) := by
          apply Finset.sum_le_sum
          intro u _
          rw [abs_mul, Finset.abs_prod]
          have hp : (∏ j, |v (u j)|) ≤ ‖v‖^(l+1) := by
            simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
              Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => abs_nonneg _) (fun j _ => hCoord (u j))
          exact mul_le_mul hp (hAbs u) (abs_nonneg _) (pow_nonneg (norm_nonneg _) _)
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]
          ring
    refine (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ hFct₁)).trans (hDiag.trans_eq ?_)
    rw [← mul_assoc, mul_assoc ((d : ℝ)^(l+1)*L), ← Real.rpow_natCast ‖v‖ (l+1),
      ← Real.rpow_add_of_nonneg (norm_nonneg _) hα.le (by positivity)]
    congr 2
    push_cast
    ring

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
