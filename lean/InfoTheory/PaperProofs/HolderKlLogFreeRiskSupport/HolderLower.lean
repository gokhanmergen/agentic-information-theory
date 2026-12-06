import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.BumpGrid
import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.BumpSeminorm

open MeasureTheory Set Metric
open scoped ENNReal Function ContDiff

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

private theorem rescaledBump_cube_integral {d : ℕ} {β A h : ℝ}
    (hA : 0 < A) (hh : 0 < h) (z : Ambient d) (hz : ball z h ⊆ cube d) :
    (∫ x : UnitCube d, rescaledBump β A h z x ∂cubeMeasure d) = A * h^(β+d) * bumpIntegral d := by
  rw [cubeMeasure, integral_subtype_comap (measurableSet_cube d), ← rescaledBump_integral hh z,
    ← integral_indicator (measurableSet_cube d)]
  congr 1
  exact Set.indicator_eq_self.mpr (rescaledBump_support hA hh z ▸ hz)

private theorem rescaledBump_cube_integrable {d : ℕ} {β A h : ℝ} (hA : 0 < A)
    (hh : 0 < h) (z : Ambient d) :
    Integrable (fun x : UnitCube d => rescaledBump β A h z x) (cubeMeasure d) := by
  change Integrable (rescaledBump β A h z ∘ Subtype.val) (Measure.comap Subtype.val volume)
  rw [← integrableOn_iff_comap_subtypeVal (measurableSet_cube d)]
  exact ((rescaledBump_smooth β A h z).continuous.integrable_of_hasCompactSupport
    (by
      change IsCompact (tsupport (rescaledBump β A h z))
      rw [rescaledBump_tsupport hA hh]
      exact isCompact_closedBall _ _)).integrableOn

/-- On a class with a zero cube and slack in its smoothness radius, the
disjoint smooth bump construction witnesses the matching minimax rate. -/
theorem holderRisk_lower_of_zeroCube {d l : ℕ} {α L L₀ : ℝ} (hd : 0 < d)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hL₀ : 0 ≤ L₀) (hL : L₀ < L)
    (base : UnitCube d → ℝ) (hbase : IsHolderDensity l α L₀ base)
    (a : Ambient d) {s : ℝ} (hs : 0 < s) (ha : ball a s ⊆ cube d)
    (hz : ∀ x : UnitCube d, (x : Ambient d) ∈ ball a s → base x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      ENNReal.ofReal (c * (n : ℝ)^(-((l+α)/(l+α+d)))) ≤
        minimaxForwardRisk (cubeMeasure d) (holderDensities d l α L) n := by
  classical
  let β : ℝ := l+α
  have hβ : 0 < β := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hα
  obtain ⟨C,hC,hCbound⟩ := rescaledBump_holder (d := d) (l := l) hα hα₁
  let mass := (s/4)^(β+d) * bumpIntegral d
  have hmPos : 0 < mass := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (bumpIntegral_pos d)
  let A := min ((L-L₀)/(2*C)) (1/(2*mass))
  have hA : 0 < A := lt_min (div_pos (sub_pos.mpr hL) (by positivity)) (by positivity)
  have hSlack : L₀+2*(A*C) ≤ L := by
    have hh : A ≤ (L-L₀)/(2*C) := min_le_left _ _
    have h' := (le_div_iff₀ (show 0 < 2*C by positivity)).mp hh
    linarith only [h']
  let k := A * mass
  have hk : 0 < k := mul_pos hA hmPos
  have hk₂ : k ≤ 1/2 := by
    have hh : A ≤ 1/(2*mass) := min_le_right _ _
    have h' := (le_div_iff₀ (show 0 < 2*mass by positivity)).mp hh
    linarith only [h']
  refine ⟨k * (2 : ℝ)^(-β) * (Real.log 2 / 2),
    mul_pos (mul_pos hk (Real.rpow_pos_of_pos (by norm_num) _))
      (div_pos (Real.log_pos (by norm_num)) (by norm_num)), fun n hn => ?_⟩
  apply minimaxRisk_ge_of_scaledCells hβ hk hk₂ _ hn
  intro m hm
  let e : Fin (m^d) ≃ (Fin d → Fin m) := (Fintype.equivFinOfCardEq (by simp)).symm
  let r := s/(m : ℝ)
  let h := r/4
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr : 0 < r := div_pos hs hmR
  have hh : 0 < h := by dsimp [h]; positivity
  let loc (i : Fin (m^d)) := gridCenter a s (e i)
  let cell (i : Fin (m^d)) : Set (UnitCube d) := Subtype.val ⁻¹' ball (loc i) r
  let z (i : Fin (m^d)) (b : Bool) := bumpCenter ⟨0,hd⟩ (loc i) r b
  let u (i : Fin (m^d)) (b : Bool) := rescaledBump β A h (z i b)
  let v (i : Fin (m^d)) (b : Bool) (x : UnitCube d) := u i b x
  let p := k * (m : ℝ)^(-(β+d))
  have hν : 0 ≤ p := mul_nonneg hk.le (Real.rpow_nonneg hmR.le _)
  have hscale : ((m^d : ℕ) : ℝ)*p ≤ 1 := by
    have hEq : ((m^d : ℕ) : ℝ)*p = k*(m : ℝ)^(-β) := by
      dsimp [p]
      rw [Nat.cast_pow, mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hmR]
      congr 2
      ring
    rw [hEq]
    exact (mul_le_of_le_one_right hk.le (Real.rpow_le_one_of_one_le_of_nonpos
      (Nat.one_le_cast.mpr hm) (neg_nonpos.mpr hβ.le))).trans (hk₂.trans (by norm_num))
  have hball (i : Fin (m^d)) : ball (loc i) r ⊆ ball a s := gridCell_subset hm hs a (e i)
  have hsub (i : Fin (m^d)) (b : Bool) : closedBall (z i b) h ⊆ ball (loc i) r :=
    bump_closedBall_subset ⟨0,hd⟩ (loc i) hr b
  have hU (i : Fin (m^d)) (b : Bool) : Function.support (u i b) = ball (z i b) h :=
    rescaledBump_support hA hh _
  have hUT (i : Fin (m^d)) (b : Bool) : tsupport (u i b) = closedBall (z i b) h :=
    rescaledBump_tsupport hA hh _
  have hz0 (i : Fin (m^d)) : EqOn base 0 (cell i) := fun _ hx => hz _ (hball i hx)
  have hD (i j : Fin (m^d)) (hij : i ≠ j) : Disjoint (ball (loc i) r) (ball (loc j) r) :=
    gridCell_disjoint hm hs a (e.injective.ne hij)
  have hvS (i : Fin (m^d)) (b : Bool) : Function.support (v i b) ⊆ cell i := by
    intro x hx
    have hx' : (x : Ambient d) ∈ Function.support (u i b) := hx
    rw [hU] at hx'
    exact hsub i b (ball_subset_closedBall hx')
  have hvPair (i : Fin (m^d)) : Disjoint (Function.support (v i false)) (Function.support (v i true)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    apply Set.disjoint_left.mp (bump_closedBalls_disjoint ⟨0,hd⟩ (loc i) hr)
    · exact ball_subset_closedBall (hU i false ▸ (show (x : Ambient d) ∈ Function.support (u i false) from hx))
    · exact ball_subset_closedBall (hU i true ▸ (show (x : Ambient d) ∈ Function.support (u i true) from hy))
  have hmass (i : Fin (m^d)) (b : Bool) : (∫ x, v i b x ∂cubeMeasure d) = p := by
    change (∫ x : UnitCube d, rescaledBump β A h (z i b) x ∂cubeMeasure d) = _
    rw [rescaledBump_cube_integral hA hh _ ((ball_subset_closedBall.trans (hsub i b)).trans
      ((hball i).trans ha))]
    dsimp [p,k,mass,h,r]
    rw [show s/(m : ℝ)/4 = (s/4)*(m : ℝ)⁻¹ by ring,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hmR.le), ← Real.rpow_neg_eq_inv_rpow]
    ring
  have hvM (i : Fin (m^d)) (b : Bool) : Measurable (v i b) :=
    (rescaledBump_smooth β A h (z i b)).continuous.measurable.comp measurable_subtype_coe
  let H := cells_of_bumps v cell hbase.1 hscale
    (fun _ => measurableSet_ball.preimage measurable_subtype_coe)
    (fun i j hij => ((hD i j hij).preimage Subtype.val)) hz0 hvS hvPair hvM
    (fun i b => rescaledBump_cube_integrable hA hh (z i b))
    (fun i b x => rescaledBump_nonneg hA.le hh.le _ _) hmass
  refine ⟨H,fun b => ?_⟩
  apply holderDensity_add_smoothBumps hbase hL₀ (mul_nonneg hA.le hC.le)
    ⟨mul_nonneg (Nat.cast_nonneg _) hν,hscale⟩ hSlack u
    (fun i b => rescaledBump_smooth β A h (z i b)) ?_
    (fun i b x y => hCbound hA hh (z i b) x y) b (H.density b)
  intro b i j hij
  change Disjoint (tsupport (u i (b i))) (tsupport (u j (b j)))
  rw [hUT, hUT]
  exact (hD i j hij).mono (hsub i (b i)) (hsub j (b j))

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
