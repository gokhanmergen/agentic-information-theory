import InfoTheory.PaperProofs.HolderKlFastRateSupport.AffinityLower
import InfoTheory.PaperProofs.HolderKlLogFreeRisk

/-! # Fast-rate lower bound from bump perturbations of the uniform density

On the unit cube `[0,1]^d`, the densities

  `f_b = (1 - m^d p) + ∑_i u_{i, b_i}`,   `b ∈ {0,1}^(m^d)`,

carry, in each of `m^d` grid cells, one smooth bump of height `A h^β` and width
`h ≍ 1/m` at one of two disjoint positions selected by `b_i`. They are bounded
below by `1/2`, lie in the Hölder class of order `l`, exponent `α` and radius
`L` for a small amplitude `A` (`holderDensity_add_smoothBumps` with the constant
base), and neighbours differ on one cell by `± u` with `∫ u² ≍ h^(2β+d)`.
The affinity hypercube bound (`minimaxRisk_ge_affinityCells`) with
`m ≍ n^(1/(2β+d))` gives

  `minimaxForwardRisk ≥ c n^(-2β/(2β+d))`   for every radius `L > 0`.

This is the classical fast lower bound; it needs no zero of any density.
-/

open MeasureTheory Set Metric
open scoped ENNReal BigOperators Function ContDiff

namespace InfoTheory.PaperProofs.HolderKlFastRate

open InfoTheory.PaperProofs.HolderKlLogFreeRisk

/-- The constant density lies in every Hölder class. -/
theorem one_mem_holderDensities (d l : ℕ) (α : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    (fun _ => 1) ∈ holderDensities d l α L := by
  refine ⟨⟨measurable_const, fun _ => zero_le_one, by simp [measureReal_def]⟩,
    fun _ => 1, fun _ => rfl, contDiffOn_const, ?_⟩
  intro u x y
  have h (x : UnitCube d) : coordinateDerivative l (fun _ => 1) u x =
      iteratedFDeriv ℝ l (fun _ : Ambient d => (1:ℝ)) 0 (fun k => Pi.single (u k) 1) := by
    unfold coordinateDerivative
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_cube d) contDiffAt_const x.property]
    cases l with
    | zero => simp
    | succ l => simp only [iteratedFDeriv_succ_const, Pi.zero_apply]
  rw [h, h, sub_self, abs_zero]
  positivity

/-- Integrals over the cube of functions supported in the cube. -/
theorem cube_integral_eq {d : ℕ} {F : Ambient d → ℝ} (hF : Function.support F ⊆ cube d) :
    (∫ x : UnitCube d, F x ∂cubeMeasure d) = ∫ y, F y := by
  rw [cubeMeasure, integral_subtype_comap (measurableSet_cube d),
    ← integral_indicator (measurableSet_cube d)]
  congr 1
  exact Set.indicator_eq_self.mpr hF

/-- The standard bump, as a rescaled bump of unit amplitude and radius. -/
noncomputable def stdBump (d : ℕ) : Ambient d → ℝ := rescaledBump 0 1 1 0

theorem rescaledBump_eq_stdBump {d : ℕ} (β A h : ℝ) (z x : Ambient d) :
    rescaledBump β A h z x = A * h^β * stdBump d (h⁻¹ • (x - z)) := by
  simp [stdBump, rescaledBump]

theorem rescaledBump_le {d : ℕ} {β A h : ℝ} (hA : 0 ≤ A) (hh : 0 ≤ h) (z x : Ambient d) :
    rescaledBump β A h z x ≤ A * h^β := by
  unfold rescaledBump
  exact mul_le_of_le_one_right (by positivity) (ExistsContDiffBumpBase.u_le_one _)

/-- The squared mass of the standard bump. -/
noncomputable def bumpSqIntegral (d : ℕ) : ℝ := ∫ y, stdBump d y ^ 2

theorem continuous_stdBump (d : ℕ) : Continuous (stdBump d) :=
  (rescaledBump_smooth 0 1 1 0).continuous

theorem hasCompactSupport_stdBump (d : ℕ) : HasCompactSupport (stdBump d) := by
  change IsCompact (tsupport (rescaledBump 0 1 1 (0 : Ambient d)))
  rw [rescaledBump_tsupport one_pos one_pos]
  exact isCompact_closedBall _ _

theorem integrable_stdBump_sq (d : ℕ) : Integrable (fun y => stdBump d y ^ 2) := by
  have h : HasCompactSupport (fun y => stdBump d y ^ 2) :=
    (hasCompactSupport_stdBump d).comp_left (g := fun t : ℝ => t^2) (by norm_num)
  exact ((continuous_stdBump d).pow 2).integrable_of_hasCompactSupport h

theorem bumpSqIntegral_pos (d : ℕ) : 0 < bumpSqIntegral d := by
  refine (integral_pos_iff_support_of_nonneg (fun y => sq_nonneg _)
    (integrable_stdBump_sq d)).mpr ?_
  have hs : Function.support (fun y => stdBump d y ^ 2) = ball 0 1 := by
    rw [← rescaledBump_support (d := d) (β := 0) one_pos one_pos 0]
    ext y
    simp [stdBump]
  rw [hs]
  exact measure_ball_pos _ _ zero_lt_one

theorem rescaledBump_sq_integral {d : ℕ} {β A h : ℝ} (hh : 0 < h) (z : Ambient d) :
    (∫ x, rescaledBump β A h z x ^ 2) = A^2 * h^(2*β+d) * bumpSqIntegral d := by
  simp_rw [rescaledBump_eq_stdBump, mul_pow]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun x => stdBump d (h⁻¹ • x) ^ 2) z,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun y => stdBump d y ^ 2) hh.le]
  simp only [Module.finrank_pi, Fintype.card_fin, smul_eq_mul, bumpSqIntegral]
  rw [Real.rpow_add_natCast hh.ne', ← Real.rpow_natCast (h^β) 2, ← Real.rpow_mul hh.le]
  push_cast
  ring_nf

/-- `(a - a')²/8 ≤ (√a - √a')²` on `[0, 2]`. -/
theorem sq_sub_le_eight_sq_sqrt_sub {a a' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (ha2 : a ≤ 2) (ha2' : a' ≤ 2) : (a - a')^2 / 8 ≤ (√a - √a')^2 := by
  have e : a - a' = (√a - √a') * (√a + √a') := by
    linear_combination (-1 : ℝ) * Real.sq_sqrt ha + Real.sq_sqrt ha'
  have hs : (√a + √a')^2 ≤ 8 := by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt ha', sq_nonneg (√a - √a')]
  rw [e, mul_pow]
  have := sq_nonneg (√a - √a')
  nlinarith

/-- `√(a a') ≥ (a + a')/2 - (a - a')²/2` when `a + a' ≥ 1`. -/
theorem avg_sub_le_sqrt_mul {a a' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (h1 : 1 ≤ a + a') :
    (a + a')/2 - (a - a')^2/2 ≤ √(a * a') := by
  have e : a - a' = (√a - √a') * (√a + √a') := by
    linear_combination (-1 : ℝ) * Real.sq_sqrt ha + Real.sq_sqrt ha'
  have hsq : √(a * a') = √a * √a' := Real.sqrt_mul ha a'
  have hs : 1 ≤ (√a + √a')^2 := by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt ha', Real.sqrt_nonneg a, Real.sqrt_nonneg a']
  have h2 : (√a - √a')^2 ≤ (a - a')^2 := by
    rw [e, mul_pow]
    nlinarith [sq_nonneg (√a - √a')]
  rw [hsq]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt ha']

set_option maxHeartbeats 1600000 in
/-- **The perturbation family.** For each `m ≥ 1`, bumps of amplitude `A` on the
`m^d` grid cells of width `h = 1/(8m)` give a hypercube of densities in
`holderDensities d l α L` with separation `A² h^(2β+d) J/32` and affinity defect
`A² h^(2β+d) J`, where `J = ∫ stdBump²`. -/
theorem exists_perturbationFamily {d l : ℕ} {α L A C : ℝ} (hd : 0 < d) (hα : 0 < α)
    (hC : 0 < C)
    (hCbound : ∀ {amplitude h : ℝ}, 0 < amplitude → 0 < h → ∀ z x y : Ambient d,
      ‖iteratedFDeriv ℝ l (rescaledBump ((l : ℝ)+α) amplitude h z) x -
        iteratedFDeriv ℝ l (rescaledBump ((l : ℝ)+α) amplitude h z) y‖ ≤ amplitude*C*‖x-y‖^α)
    (hA : 0 < A) (hA1 : A ≤ 1) (hAC : 2*(A*C) ≤ L) (hAI : A * bumpIntegral d ≤ 1/2)
    {m : ℕ} (hm : 0 < m) :
    ∃ H : AffinityCellFamily (cubeMeasure d) (m^d)
        (A^2 * ((1/2)/(m:ℝ)/4)^(2*((l : ℝ)+α)+d) * bumpSqIntegral d / 32)
        (A^2 * ((1/2)/(m:ℝ)/4)^(2*((l : ℝ)+α)+d) * bumpSqIntegral d),
      ∀ b, H.f b ∈ holderDensities d l α L := by
  classical
  set β : ℝ := (l : ℝ) + α with hβdef
  have hβ : 0 < β := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hα
  obtain ⟨a, hadef⟩ : ∃ a : Ambient d, a = fun _ => 1/2 := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = 1/2 := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; norm_num
  have ha : ball a s ⊆ cube d := by rw [hadef, hsdef]; exact cube_midpoint_ball_subset d
  let e : Fin (m^d) ≃ (Fin d → Fin m) := (Fintype.equivFinOfCardEq (by simp)).symm
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  set r := s/(m : ℝ) with hrdef
  set h := r/4 with hhdef
  have hr : 0 < r := div_pos hs hmR
  have hh : 0 < h := by positivity
  have hmh : (m : ℝ) * h = 1/8 := by
    rw [hhdef, hrdef, hsdef]
    field_simp
    ring
  have hh1 : h ≤ 1 := by
    have : h ≤ (m : ℝ) * h := le_mul_of_one_le_left hh.le hm1
    linarith
  have hhβ1 : h^β ≤ 1 := Real.rpow_le_one hh.le hh1 hβ.le
  have hI := bumpIntegral_pos d
  have hJ := bumpSqIntegral_pos d
  let loc (i : Fin (m^d)) := gridCenter a s (e i)
  let cell (i : Fin (m^d)) : Set (UnitCube d) := Subtype.val ⁻¹' ball (loc i) r
  let z (i : Fin (m^d)) (b : Bool) := bumpCenter ⟨0,hd⟩ (loc i) r b
  let u (i : Fin (m^d)) (b : Bool) := rescaledBump β A h (z i b)
  let v (i : Fin (m^d)) (b : Bool) (x : UnitCube d) := u i b x
  set p := A * h^(β+d) * bumpIntegral d with hpdef
  have hp : 0 ≤ p := by positivity
  have hscale : ((m^d : ℕ) : ℝ)*p ≤ 1/2 := by
    have e1 : ((m^d : ℕ) : ℝ)*p = A * bumpIntegral d * h^β * ((m : ℝ)*h)^d := by
      rw [hpdef, Real.rpow_add_natCast hh.ne', mul_pow]
      push_cast
      ring
    rw [e1, hmh]
    have h8 : ((1:ℝ)/8)^d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hAI0 : 0 ≤ A * bumpIntegral d := by positivity
    calc A * bumpIntegral d * h^β * (1/8)^d ≤ A * bumpIntegral d * 1 * 1 := by gcongr
      _ ≤ 1/2 := by linarith
  have hmp0 : 0 ≤ ((m^d : ℕ) : ℝ)*p := mul_nonneg (Nat.cast_nonneg _) hp
  have hball (i : Fin (m^d)) : ball (loc i) r ⊆ ball a s := gridCell_subset hm hs a (e i)
  have hsub (i : Fin (m^d)) (b : Bool) : closedBall (z i b) h ⊆ ball (loc i) r :=
    bump_closedBall_subset ⟨0,hd⟩ (loc i) hr b
  have hU (i : Fin (m^d)) (b : Bool) : Function.support (u i b) = ball (z i b) h :=
    rescaledBump_support hA hh _
  have hUT (i : Fin (m^d)) (b : Bool) : tsupport (u i b) = closedBall (z i b) h :=
    rescaledBump_tsupport hA hh _
  have hUcube (i : Fin (m^d)) (b : Bool) : Function.support (u i b) ⊆ cube d := by
    rw [hU]
    exact (ball_subset_closedBall.trans (hsub i b)).trans ((hball i).trans ha)
  have hD (i j : Fin (m^d)) (hij : i ≠ j) : Disjoint (ball (loc i) r) (ball (loc j) r) :=
    gridCell_disjoint hm hs a (e.injective.ne hij)
  have hvS (i : Fin (m^d)) (b : Bool) : Function.support (v i b) ⊆ cell i := by
    intro x hx
    have hx' : (x : Ambient d) ∈ Function.support (u i b) := hx
    rw [hU] at hx'
    exact hsub i b (ball_subset_closedBall hx')
  have hvPair (i : Fin (m^d)) (x : UnitCube d) : v i false x = 0 ∨ v i true x = 0 := by
    by_contra! hc
    apply Set.disjoint_left.mp (bump_closedBalls_disjoint ⟨0,hd⟩ (loc i) hr)
    · exact ball_subset_closedBall (hU i false ▸ (show (x : Ambient d) ∈
        Function.support (u i false) from hc.1))
    · exact ball_subset_closedBall (hU i true ▸ (show (x : Ambient d) ∈
        Function.support (u i true) from hc.2))
  have hmass (i : Fin (m^d)) (b : Bool) : (∫ x, v i b x ∂cubeMeasure d) = p := by
    change (∫ x : UnitCube d, rescaledBump β A h (z i b) x ∂cubeMeasure d) = _
    rw [cube_integral_eq (hUcube i b), rescaledBump_integral hh]
  have hvM (i : Fin (m^d)) (b : Bool) : Measurable (v i b) :=
    (rescaledBump_smooth β A h (z i b)).continuous.measurable.comp measurable_subtype_coe
  have hv0 (i : Fin (m^d)) (b : Bool) (x : UnitCube d) : 0 ≤ v i b x :=
    rescaledBump_nonneg hA.le hh.le _ _
  have hv1 (i : Fin (m^d)) (b : Bool) (x : UnitCube d) : v i b x ≤ 1 :=
    (rescaledBump_le hA.le hh.le _ _).trans (by nlinarith)
  have hvI (i : Fin (m^d)) (b : Bool) : Integrable (v i b) (cubeMeasure d) :=
    Integrable.of_bound (hvM i b).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hv0 i b x)]; exact hv1 i b x)
  have hvsqI (i : Fin (m^d)) (b : Bool) :
      Integrable (fun x => v i b x ^ 2) (cubeMeasure d) :=
    Integrable.of_bound ((hvM i b).pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [hv0 i b x, hv1 i b x])
  have hvsq (i : Fin (m^d)) (b : Bool) : (∫ x, v i b x ^ 2 ∂cubeMeasure d) =
      A^2 * h^(2*β+d) * bumpSqIntegral d := by
    have hsupp2 : Function.support (fun y => rescaledBump β A h (z i b) y ^ 2) ⊆ cube d := by
      intro y hy
      apply hUcube i b
      intro h0
      apply hy
      show rescaledBump β A h (z i b) y ^ 2 = 0
      rw [show rescaledBump β A h (z i b) y = 0 from h0]
      ring
    exact (cube_integral_eq hsupp2).trans (rescaledBump_sq_integral hh _)
  have hcellD (i j : Fin (m^d)) (hij : i ≠ j) : Disjoint (cell i) (cell j) :=
    (hD i j hij).preimage Subtype.val
  set f := addBumps p (fun _ : UnitCube d => (1 : ℝ)) v with hfdef
  have hbase := one_mem_holderDensities d l α (le_refl (0 : ℝ))
  have hdens (b : Mask (m^d)) : IsDensity (cubeMeasure d) (f b) :=
    addBumps_density hbase.1 (by linarith) hvM hvI hv0 hmass b
  have hsum_cell (c : Mask (m^d)) (j : Fin (m^d)) (x : UnitCube d) (hx : x ∈ cell j) :
      (∑ i, v i (c i) x) = v j (c j) x := by
    refine Finset.sum_eq_single j (fun i _ hi => ?_) (by simp)
    by_contra hne
    exact Set.disjoint_left.mp (hcellD i j hi) (hvS i (c i) hne) hx
  have hf_cell (c : Mask (m^d)) (j : Fin (m^d)) (x : UnitCube d) (hx : x ∈ cell j) :
      f c x = (1 - ((m^d : ℕ) : ℝ)*p) + v j (c j) x := by
    simp only [hfdef, addBumps, mul_one]
    rw [hsum_cell c j x hx]
  have hf_low (c : Mask (m^d)) (x : UnitCube d) : 1/2 ≤ f c x := by
    simp only [hfdef, addBumps, mul_one]
    have : 0 ≤ ∑ i, v i (c i) x := Finset.sum_nonneg fun i _ => hv0 i (c i) x
    linarith
  have hf_diff (b : Mask (m^d)) (j : Fin (m^d)) (x : UnitCube d) :
      f b x - f (HolderKlLogFreeRisk.flip j b) x = v j (b j) x - v j (!b j) x := by
    simp only [hfdef, addBumps, mul_one]
    have hs' : (∑ i, v i (b i) x) - (∑ i, v i (HolderKlLogFreeRisk.flip j b i) x) =
        v j (b j) x - v j (!b j) x := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
      · simp [HolderKlLogFreeRisk.flip]
      · intro i _ hi
        simp [HolderKlLogFreeRisk.flip, Function.update_of_ne hi]
      · simp
    linarith
  have hsep (b : Mask (m^d)) (j : Fin (m^d)) :
      ENNReal.ofReal (A^2 * h^(2*β+d) * bumpSqIntegral d / 32) ≤
        ∫⁻ x in cell j, ENNReal.ofReal
          ((√(f b x) - √(f (HolderKlLogFreeRisk.flip j b) x))^2 / 4) ∂cubeMeasure d := by
    set b' := HolderKlLogFreeRisk.flip j b
    have hpt : ∀ x ∈ cell j, ENNReal.ofReal (v j (b j) x ^ 2 / 32) ≤
        ENNReal.ofReal ((√(f b x) - √(f b' x))^2 / 4) := by
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      have hbj : b' j = !b j := by simp [b', HolderKlLogFreeRisk.flip]
      have h1 := hf_cell b j x hx
      have h2 := hf_cell b' j x hx
      rw [hbj] at h2
      have hk := sq_sub_le_eight_sq_sqrt_sub (hdens b |>.nonneg x) (hdens b' |>.nonneg x)
        (by rw [h1]; linarith [hv1 j (b j) x, hmp0]) (by rw [h2]; linarith [hv1 j (!b j) x, hmp0])
      have hd' := hf_diff b j x
      have hsq : v j (b j) x ^ 2 ≤ (f b x - f b' x)^2 := by
        rw [hd']
        rcases hvPair j x with h0 | h0 <;> cases hb : b j <;> simp_all
      nlinarith
    have hsupp : (Function.support fun x => ENNReal.ofReal (v j (b j) x ^ 2 / 32)) ⊆ cell j := by
      intro x hx
      apply hvS j (b j)
      intro h0
      exact hx (by simp [h0])
    calc ENNReal.ofReal (A^2 * h^(2*β+d) * bumpSqIntegral d / 32)
        = ENNReal.ofReal (∫ x, v j (b j) x ^ 2 / 32 ∂cubeMeasure d) := by
          rw [integral_div, hvsq]
      _ = ∫⁻ x, ENNReal.ofReal (v j (b j) x ^ 2 / 32) ∂cubeMeasure d :=
          ofReal_integral_eq_lintegral_ofReal ((hvsqI j (b j)).div_const _)
            (Filter.Eventually.of_forall fun x => by positivity)
      _ = ∫⁻ x in cell j, ENNReal.ofReal (v j (b j) x ^ 2 / 32) ∂cubeMeasure d :=
          (setLIntegral_eq_of_support_subset hsupp).symm
      _ ≤ _ := setLIntegral_mono' (measurableSet_ball.preimage measurable_subtype_coe) hpt
  have haff (b : Mask (m^d)) (j : Fin (m^d)) :
      1 - A^2 * h^(2*β+d) * bumpSqIntegral d ≤
        ∫ x, √(f b x * f (HolderKlLogFreeRisk.flip j b) x) ∂cubeMeasure d := by
    set b' := HolderKlLogFreeRisk.flip j b
    have hfb := hdens b
    have hfb' := hdens b'
    have hpt : ∀ x, (f b x + f b' x)/2 - (v j false x ^ 2 + v j true x ^ 2)/2 ≤
        √(f b x * f b' x) := by
      intro x
      have h1 := avg_sub_le_sqrt_mul (hfb.nonneg x) (hfb'.nonneg x)
        (by linarith [hf_low b x, hf_low b' x])
      have hd' := hf_diff b j x
      have hsq : (f b x - f b' x)^2 ≤ v j false x ^ 2 + v j true x ^ 2 := by
        rw [hd']
        have h0 := hv0 j false x
        have h0' := hv0 j true x
        cases b j <;> simp <;> nlinarith
      linarith
    have hint : Integrable (fun x => (f b x + f b' x)/2 - (v j false x ^ 2 + v j true x ^ 2)/2)
        (cubeMeasure d) :=
      ((hfb.integrable.add hfb'.integrable).div_const 2).sub
        (((hvsqI j false).add (hvsqI j true)).div_const 2)
    have hsqrtI : Integrable (fun x => √(f b x * f b' x)) (cubeMeasure d) := by
      refine ((hfb.integrable.add hfb'.integrable).div_const 2).mono'
        ((hfb.measurable.mul hfb'.measurable).sqrt.aestronglyMeasurable) ?_
      refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact sqrt_mul_le_avg (hfb.nonneg x) (hfb'.nonneg x)
    have hI2 := integral_mono hint hsqrtI hpt
    have e1 : (∫ x, ((f b x + f b' x)/2 - (v j false x ^ 2 + v j true x ^ 2)/2)
        ∂cubeMeasure d) = 1 - A^2 * h^(2*β+d) * bumpSqIntegral d := by
      have hA' : Integrable (fun x => (f b x + f b' x)/2) (cubeMeasure d) :=
        (hfb.integrable.add hfb'.integrable).div_const 2
      have hB' : Integrable (fun x => (v j false x ^ 2 + v j true x ^ 2)/2) (cubeMeasure d) :=
        ((hvsqI j false).add (hvsqI j true)).div_const 2
      rw [integral_sub hA' hB', integral_div, integral_div,
        integral_add hfb.integrable hfb'.integrable, integral_add (hvsqI j false) (hvsqI j true),
        hfb.integral, hfb'.integral, hvsq, hvsq]
      ring
    linarith
  let H : AffinityCellFamily (cubeMeasure d) (m^d)
      (A^2 * h^(2*β+d) * bumpSqIntegral d / 32) (A^2 * h^(2*β+d) * bumpSqIntegral d) :=
    { cell := cell
      measurable_cell := fun _ => measurableSet_ball.preimage measurable_subtype_coe
      disjoint := fun i j hij => hcellD i j hij
      f := f
      density := hdens
      separated := hsep
      affinity := haff }
  have hhval : (1/2 : ℝ)/(m : ℝ)/4 = h := by rw [hhdef, hrdef, hsdef]
  rw [hhval]
  refine ⟨H, fun b => ?_⟩
  apply holderDensity_add_smoothBumps hbase le_rfl (mul_nonneg hA.le hC.le)
    ⟨mul_nonneg (Nat.cast_nonneg _) hp, by linarith⟩ (by linarith) u
    (fun i b => rescaledBump_smooth β A h (z i b)) ?_
    (fun i b x y => hCbound hA hh (z i b) x y) b (H.density b)
  intro b i j hij
  change Disjoint (tsupport (u i (b i))) (tsupport (u j (b j)))
  rw [hUT, hUT]
  exact (hD i j hij).mono (hsub i (b i)) (hsub j (b j))

set_option maxHeartbeats 1600000 in
/-- **Fast-rate lower bound.** For every dimension `d ≥ 1`, order `l`, exponent
`0 < α ≤ 1` and radius `L > 0`, with `β = l + α`,
`minimaxForwardRisk ≥ c n^(-2β/(2β+d))`. -/
theorem holderRisk_lower_fast {d l : ℕ} {α L : ℝ} (hd : 0 < d) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hL : 0 < L) :
    ∃ c > 0, ∀ n : ℕ, 0 < n →
      ENNReal.ofReal (c * (n : ℝ)^(-(2*((l : ℝ)+α)/(2*((l : ℝ)+α)+d)))) ≤
        minimaxForwardRisk (cubeMeasure d) (holderDensities d l α L) n := by
  set β : ℝ := (l : ℝ) + α with hβdef
  have hβ : 0 < β := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hα
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  set q : ℝ := 2*β + d with hqdef
  have hq : 1 ≤ q := by rw [hqdef]; linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨C, hC, hCbound⟩ := rescaledBump_holder (d := d) (l := l) hα hα₁
  have hI := bumpIntegral_pos d
  have hJ := bumpSqIntegral_pos d
  set I := bumpIntegral d with hIdef
  set J := bumpSqIntegral d with hJdef
  set A := min (min 1 (L/(2*C))) (min (1/(2*I)) (1/(J+1))) with hAdef
  have hA : 0 < A := lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity))
  have hA1 : A ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hAC : 2*(A*C) ≤ L := by
    have h1 : A ≤ L/(2*C) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hAI : A * I ≤ 1/2 := by
    have h1 : A ≤ 1/(2*I) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hAJ : A^2 * J ≤ 1 := by
    have h1 : A ≤ 1/(J+1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have : A * J ≤ 1 := by nlinarith
    nlinarith
  set c := A^2 * J * (1/8 : ℝ)^q * (2 : ℝ)^(-(2*β)) / 128 with hcdef
  refine ⟨c, by positivity, fun n hn => ?_⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  set x := (n : ℝ) ^ q⁻¹ with hxdef
  have hx : 1 ≤ x := Real.one_le_rpow hn1 (inv_nonneg.mpr hq0.le)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  set m : ℕ := ⌈x⌉₊ with hmdef
  have hm : x ≤ m := Nat.le_ceil x
  have hmR : (0 : ℝ) < m := hx₀.trans_le hm
  have hm₀ : 0 < m := Nat.cast_pos.mp hmR
  have hm₂ : (m : ℝ) ≤ 2*x := (Nat.ceil_lt_add_one hx₀.le).le.trans (by linarith)
  obtain ⟨H, hF⟩ := exists_perturbationFamily hd hα hC hCbound hA hA1 hAC hAI hm₀
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = ((1/2 : ℝ)/(m : ℝ)/4)^(2*β+d) := ⟨_, rfl⟩
  have ht : t = (1/8 : ℝ)^q * (m : ℝ)^(-q) := by
    rw [htdef, show (1/2 : ℝ)/(m : ℝ)/4 = (1/8) * (m : ℝ)⁻¹ by ring,
      Real.mul_rpow (by norm_num) (inv_nonneg.mpr hmR.le), Real.inv_rpow hmR.le,
      ← Real.rpow_neg hmR.le]
  have ht0 : 0 ≤ t := by rw [htdef]; positivity
  have hxq : x ^ q = n := by
    rw [hxdef, ← Real.rpow_mul hnR.le, inv_mul_cancel₀ hq0.ne', Real.rpow_one]
  have hnt : (n : ℝ) * t ≤ 1/8 := by
    have hpow : (n : ℝ) ≤ (m : ℝ) ^ q := hxq ▸ Real.rpow_le_rpow hx₀.le hm hq0.le
    have hmq := Real.rpow_pos_of_pos hmR q
    have h8 : (1/8 : ℝ)^q ≤ 1/8 := by
      have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/8) (by norm_num) hq
      rwa [Real.rpow_one] at this
    rw [ht, Real.rpow_neg hmR.le]
    have : (n : ℝ) * ((m : ℝ)^q)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hmq]; exact hpow
    calc (n : ℝ) * ((1/8 : ℝ)^q * ((m : ℝ)^q)⁻¹) = (1/8 : ℝ)^q * ((n : ℝ) * ((m : ℝ)^q)⁻¹) := by
          ring
      _ ≤ (1/8 : ℝ)^q * 1 := by gcongr
      _ ≤ 1/8 := by linarith
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = A^2 * t * J := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by rw [hηdef]; positivity
  have hη1 : η ≤ 1 := by
    have htt : t ≤ 1 := by
      have : (n : ℝ) * t ≥ t := le_mul_of_one_le_left ht0 hn1
      linarith
    calc η = (A^2 * J) * t := by rw [hηdef]; ring
      _ ≤ 1 * 1 := mul_le_mul hAJ htt ht0 zero_le_one
      _ = 1 := by ring
  have hnη : (n : ℝ) * η ≤ 1/8 := by
    calc (n : ℝ) * η = (A^2 * J) * ((n : ℝ) * t) := by rw [hηdef]; ring
      _ ≤ 1 * (1/8) := mul_le_mul hAJ hnt (by positivity) zero_le_one
      _ = 1/8 := by ring
  have hBern : 3/4 ≤ 2 * (1 - η)^n - 1 := by
    have h := one_add_mul_le_pow (a := -η) (by linarith) n
    rw [← sub_eq_add_neg] at h
    nlinarith
  have hΔ : 0 ≤ A^2 * t * J / 32 := by positivity
  have key : ((m^d : ℕ) : ℝ≥0∞) * ENNReal.ofReal (A^2 * t * J / 32 * (2 * (1 - η)^n - 1) / 3) ≤
      minimaxForwardRisk (cubeMeasure d) (holderDensities d l α L) n := by
    rw [htdef] at hΔ
    rw [hηdef, htdef] at hη1
    have h := minimaxRisk_ge_affinityCells H hF hΔ hη1 n
    rw [hηdef, htdef]
    exact h
  refine le_trans ?_ key
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hmdt : ((m^d : ℕ) : ℝ) * t = (1/8 : ℝ)^q * (m : ℝ)^(-(2*β)) := by
    rw [ht, Nat.cast_pow, ← Real.rpow_natCast]
    rw [show (m : ℝ)^(d : ℝ) * ((1/8 : ℝ)^q * (m : ℝ)^(-q)) =
      (1/8 : ℝ)^q * ((m : ℝ)^(d : ℝ) * (m : ℝ)^(-q)) by ring, ← Real.rpow_add hmR]
    congr 2
    rw [hqdef]
    ring
  have hpower : (2 : ℝ)^(-(2*β)) * (n : ℝ)^(-(2*β/q)) ≤ (m : ℝ)^(-(2*β)) := by
    have hr := Real.rpow_le_rpow_of_nonpos hmR hm₂ (neg_nonpos.mpr (by positivity : (0:ℝ) ≤ 2*β))
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hx₀.le, hxdef, ← Real.rpow_mul hnR.le] at hr
    convert hr using 3
    ring
  have hfac : 0 ≤ A^2 * J * (1/8 : ℝ)^q / 128 := by positivity
  calc c * (n : ℝ)^(-(2*β/q))
      = A^2 * J * (1/8 : ℝ)^q / 128 * ((2 : ℝ)^(-(2*β)) * (n : ℝ)^(-(2*β/q))) := by
        rw [hcdef]; ring
    _ ≤ A^2 * J * (1/8 : ℝ)^q / 128 * (m : ℝ)^(-(2*β)) := mul_le_mul_of_nonneg_left hpower hfac
    _ = ((m^d : ℕ) : ℝ) * (A^2 * t * J / 32) * (3/4) / 3 := by
        rw [show ((m^d : ℕ) : ℝ) * (A^2 * t * J / 32) * (3/4) / 3 =
          (((m^d : ℕ) : ℝ) * t) * (A^2 * J / 128) by ring, hmdt]
        ring
    _ ≤ ((m^d : ℕ) : ℝ) * (A^2 * t * J / 32 * (2 * (1 - η)^n - 1) / 3) := by
        have h0 : 0 ≤ ((m^d : ℕ) : ℝ) * (A^2 * t * J / 32) := by positivity
        have := mul_le_mul_of_nonneg_left hBern h0
        linarith

run_cmd do
  for result in #[``one_mem_holderDensities, ``cube_integral_eq, ``rescaledBump_le,
      ``bumpSqIntegral_pos, ``rescaledBump_sq_integral, ``sq_sub_le_eight_sq_sqrt_sub,
      ``avg_sub_le_sqrt_mul, ``exists_perturbationFamily, ``holderRisk_lower_fast] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlFastRate
