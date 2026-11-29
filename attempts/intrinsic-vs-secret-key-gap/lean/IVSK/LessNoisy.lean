import IVSK.Witness
import IVSK.Convex

/-!
# IVSK.LessNoisy — single-letter less-noisy comparison for the PGR channels

For every nonnegative `P : K → (X × Y) → ℝ` (an unnormalized joint law of an auxiliary `U` and
the source letter), `H(U | Z) ≤ H(U | J)`, in `colEnt` form. Both channels factor through the
latent bit `L`, so this is `ivsk_bec_bsc` with `v_l = Σ_s P(·, s) P(L = l | s)`.
-/

open scoped BigOperators

namespace InfoTheory.Attempts.IVSK

open InfoTheory InfoTheory.Bridge

theorem ivsk_less_noisy {K : Type*} [Fintype K] (P : K → Fin 2 × Fin 2 → ℝ)
    (hP : ∀ k s, 0 ≤ P k s) :
    ∑ a : Fin 3, colEnt (fun k => ∑ s, P k s * ivskWZ.trans s a) ≤
      ∑ a : Fin 3, colEnt (fun k => ∑ s, P k s * ivskWJ.trans s a) := by
  have hv0 : ∀ k, 0 ≤ ∑ s, P k s * (1 - ivskPL s) := fun k =>
    Finset.sum_nonneg fun s _ => mul_nonneg (hP k s) (by linarith [ivskPL_le_one s])
  have hv1 : ∀ k, 0 ≤ ∑ s, P k s * ivskPL s := fun k =>
    Finset.sum_nonneg fun s _ => mul_nonneg (hP k s) (ivskPL_nonneg s)
  have hv01 : ∀ k, 0 ≤ ∑ s, P k s * (1 - ivskPL s) + ∑ s, P k s * ivskPL s :=
    fun k => add_nonneg (hv0 k) (hv1 k)
  have z0 : ∀ k, ∑ s, P k s * ivskWZ.trans s 0 = 1 / 2 * ∑ s, P k s * (1 - ivskPL s) :=
    fun k => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [ivskWZ]; ring
  have z1 : ∀ k, ∑ s, P k s * ivskWZ.trans s 1 = 1 / 2 * ∑ s, P k s * ivskPL s :=
    fun k => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [ivskWZ]; ring
  have z2 : ∀ k, ∑ s, P k s * ivskWZ.trans s 2 =
      1 / 2 * (∑ s, P k s * (1 - ivskPL s) + ∑ s, P k s * ivskPL s) := fun k => by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [ivskWZ]; ring
  have j0 : ∀ k, ∑ s, P k s * ivskWJ.trans s 0 =
      4 / 5 * ∑ s, P k s * (1 - ivskPL s) + 1 / 5 * ∑ s, P k s * ivskPL s := fun k => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [ivskWJ]; ring
  have j1 : ∀ k, ∑ s, P k s * ivskWJ.trans s 1 =
      1 / 5 * ∑ s, P k s * (1 - ivskPL s) + 4 / 5 * ∑ s, P k s * ivskPL s := fun k => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [ivskWJ]; ring
  have j2 : ∀ k : K, ∑ s, P k s * ivskWJ.trans s 2 = 0 := fun k => by
    simp [ivskWJ]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, colEnt_congr z0, colEnt_congr z1, colEnt_congr z2,
    colEnt_congr j0, colEnt_congr j1, colEnt_congr j2, colEnt_zero,
    colEnt_smul (by norm_num) _ hv0, colEnt_smul (by norm_num) _ hv1,
    colEnt_smul (by norm_num) _ hv01]
  have := ivsk_bec_bsc _ _ hv0 hv1
  linarith

end InfoTheory.Attempts.IVSK
