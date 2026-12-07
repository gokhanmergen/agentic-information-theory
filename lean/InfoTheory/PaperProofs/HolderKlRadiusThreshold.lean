import InfoTheory.PaperProofs.HolderKlRadiusThresholdSupport.Extremal
import InfoTheory.PaperProofs.HolderKlRadiusThresholdSupport.ZeroSet

/-! # The one-dimensional radius threshold for the slow forward-KL rate

On `[0,1]` write `β = ℓ + α` with `ℓ = ⌈β⌉ - 1` and `α ∈ (0,1]`, and put
`L₀(β) = (β+1)(α+1)⋯(α+ℓ) = Γ(β+2)/Γ(α+1)` (`criticalRadius`).

* **Mass inequality at a flat point.** If a density of the class
  `holderClass 1 β L` has all derivatives of order at most `ℓ` equal to zero at
  `x₀ ∈ [0,1]`, then `L₀(β) ≤ L (x₀^(β+1) + (1-x₀)^(β+1))`. Hence no density of
  radius `L ≤ L₀(β)` vanishes on an open interval, and its zero set is null
  (Cantor–Bendixson applied to the closed zero set).
* **Extremal family.** `g_a(x) = (β+1)(x-a)₊^β/(1-a)^(β+1)` lies in the class of
  radius `L₀(β)/(1-a)^(β+1)` and vanishes on `[0,a]`.
* **Threshold.** The open-zero hypothesis of the suite's lower bound
  `minimax_forwardKL_lower` can be met at radius `L` (with radius slack) if and
  only if `L > L₀(β)`; for every such `L` the minimax forward-KL risk is of exact
  order `n^(-β/(β+1))`.

All statements use the definitions of `InfoTheory.PaperProofs.HolderKlLogFreeRisk`.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace InfoTheory.PaperProofs.HolderKlRadiusThreshold

open InfoTheory.PaperProofs.HolderKlLogFreeRisk

theorem ambient_one_eq (a : Ambient 1) : a = lineEquiv.symm (a 0) := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

theorem mem_ball_line {a : Ambient 1} {s t : ℝ} :
    lineEquiv.symm t ∈ ball a s ↔ |t - a 0| < s := by
  have h : lineEquiv.symm t - a = fun _ => t - a 0 := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [mem_ball, dist_eq_norm, h, (pi_norm_const (ι := Fin 1) (t - a 0)).trans (Real.norm_eq_abs _)]

theorem mass_lt_one {β x₀ : ℝ} (hβ : 0 < β) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    x₀^(β+1) + (1-x₀)^(β+1) < 1 := by
  have h1 : x₀^(β+1) < x₀^(1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt hx₀.1 hx₀.2 (by linarith)
  have h2 : (1-x₀)^(β+1) < (1-x₀)^(1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt (by linarith [hx₀.2]) (by linarith [hx₀.1]) (by linarith)
  rw [Real.rpow_one] at h1 h2
  linarith

/-- **Mass inequality at a fully degenerate point.** If the profile of a
density of smoothness `β` and radius `L` has all derivatives of order at most
`ℓ` (within `[0,1]`) equal to zero at `x₀`, then
`L₀(β) ≤ L (x₀^(β+1) + (1-x₀)^(β+1))`. -/
theorem criticalRadius_le_of_flat {β L : ℝ} (hβ : 0 < β) {φ : ℝ → ℝ}
    (hφ : IsHolderProfile (holderOrder β) (holderFraction β) L φ)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hz : ∀ j ≤ holderOrder β, iteratedDerivWithin j φ (Icc 0 1) x₀ = 0) :
    criticalRadius β ≤ L * (x₀^(β+1) + (1-x₀)^(β+1)) := by
  set ℓ := holderOrder β
  set α := holderFraction β
  have hα := holderFraction_pos' hβ
  have hsum : α + (ℓ : ℝ) = β := by linarith [holderOrder_add_fraction' β]
  have hR := risingFrom_pos hα ℓ
  have hb := flat_taylor_bound hα hφ.contDiff hφ.holder hx₀ hz
  rw [hsum] at hb
  have hcont : Continuous fun x : ℝ => |x - x₀|^β :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
      (fun _ => Or.inr hβ.le)
  have hle : (∫ x in (0 : ℝ)..1, φ x) ≤ ∫ x in (0 : ℝ)..1, (L / risingFrom α ℓ) * |x - x₀|^β := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hφ.contDiff.continuousOn).intervalIntegrable_of_Icc zero_le_one)
      ((continuous_const.mul hcont).intervalIntegrable _ _) fun x hx => ?_
    refine (le_abs_self _).trans ((hb x hx).trans (le_of_eq ?_))
    ring
  rw [hφ.integral, intervalIntegral.integral_const_mul, integral_abs_sub_rpow hβ hx₀] at hle
  have hβ1 : 0 < β + 1 := by linarith
  have hL0 : criticalRadius β = (β + 1) * risingFrom α ℓ := rfl
  rw [hL0]
  rw [div_mul_div_comm, le_div_iff₀ (by positivity), one_mul] at hle
  linarith

/-- A flat point in the interior forces the radius strictly above `L₀(β)`. -/
theorem criticalRadius_lt_of_flat_interior {β L : ℝ} (hβ : 0 < β) {φ : ℝ → ℝ}
    (hφ : IsHolderProfile (holderOrder β) (holderFraction β) L φ)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (hz : ∀ j ≤ holderOrder β, iteratedDerivWithin j φ (Icc 0 1) x₀ = 0) :
    criticalRadius β < L := by
  have h := criticalRadius_le_of_flat hβ hφ (Ioo_subset_Icc_self hx₀) hz
  have hm := mass_lt_one hβ hx₀
  have hm0 : 0 ≤ x₀^(β+1) + (1-x₀)^(β+1) :=
    add_nonneg (Real.rpow_nonneg hx₀.1.le _) (Real.rpow_nonneg (by linarith [hx₀.2]) _)
  have hpos := criticalRadius_pos hβ
  have hL : 0 < L := by
    by_contra hL
    push Not at hL
    nlinarith
  nlinarith

/-- **No open zero at or below the critical radius.** For `L ≤ L₀(β)`, no
density of `holderClass 1 β L` vanishes on an open ball contained in the cube. -/
theorem no_open_zero_of_le_criticalRadius {β L : ℝ} (hβ : 0 < β) (hL : L ≤ criticalRadius β)
    {f : UnitCube 1 → ℝ} (hf : f ∈ holderClass 1 β L) (a : Ambient 1) {s : ℝ} (hs : 0 < s)
    (ha : ball a s ⊆ cube 1) :
    ¬ ∀ x : UnitCube 1, (x : Ambient 1) ∈ ball a s → f x = 0 := by
  intro hz
  obtain ⟨φ, hval, hφ⟩ := exists_profile_of_mem hf
  set x₀ := a 0
  have hmemI : ∀ t, |t - x₀| < s → t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    have := ha (mem_ball_line.mpr ht)
    rw [← mem_preimage, lineEquiv_symm_preimage_cube] at this
    exact this
  have hx₀ : x₀ ∈ Ioo (0 : ℝ) 1 := by
    have h1 := hmemI (x₀ - s/2) (by rw [abs_of_neg (by linarith)]; linarith)
    have h2 := hmemI (x₀ + s/2) (by rw [abs_of_pos (by linarith)]; linarith)
    exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
  have hφz : ∀ t, |t - x₀| < s → φ t = 0 := by
    intro t ht
    have h := hz (linePoint (hmemI t ht)) (mem_ball_line.mpr ht)
    rwa [hval, linePoint_coord] at h
  have hev : φ =ᶠ[nhdsWithin x₀ (Icc 0 1)] fun _ => 0 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [Metric.ball_mem_nhds x₀ hs] with t ht
    exact hφz t (by rwa [mem_ball, Real.dist_eq] at ht)
  have hflat : ∀ j ≤ holderOrder β, iteratedDerivWithin j φ (Icc 0 1) x₀ = 0 := by
    intro j _
    rw [hev.iteratedDerivWithin_eq (hφz x₀ (by simpa using hs)), iteratedDerivWithin_const]
    split_ifs <;> rfl
  exact absurd (criticalRadius_lt_of_flat_interior hβ hφ hx₀ hflat) (not_lt.mpr hL)

/-- **Null zero set at or below the critical radius.** For `L ≤ L₀(β)`, every
density of `holderClass 1 β L` vanishes only on a null set of the cube. -/
theorem zeroSet_null_of_le_criticalRadius {β L : ℝ} (hβ : 0 < β) (hL : L ≤ criticalRadius β)
    {f : UnitCube 1 → ℝ} (hf : f ∈ holderClass 1 β L) :
    cubeMeasure 1 {x | f x = 0} = 0 := by
  obtain ⟨φ, hval, hφ⟩ := exists_profile_of_mem hf
  have hclosed : IsClosed (Icc (0 : ℝ) 1 ∩ φ ⁻¹' {0}) :=
    hφ.contDiff.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have himg : Subtype.val '' {x : UnitCube 1 | f x = 0} =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' (Icc (0 : ℝ) 1 ∩ φ ⁻¹' {0}) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨unitCube_coord_mem x, ?_⟩
      have h0 : f x = 0 := hx
      rw [hval] at h0
      exact h0
    · intro hy
      have hyc : y ∈ cube 1 := by rw [← lineEquiv_preimage_Icc]; exact hy.1
      refine ⟨⟨y, hyc⟩, ?_, rfl⟩
      show f ⟨y, hyc⟩ = 0
      rw [hval]
      exact hy.2
  rw [cubeMeasure, (MeasurableEmbedding.subtype_coe (measurableSet_cube 1)).comap_apply, himg]
  have hpres := (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage
    hclosed.measurableSet.nullMeasurableSet
  by_contra hne
  have hne' : volume (Icc (0 : ℝ) 1 ∩ φ ⁻¹' {0}) ≠ 0 := fun h0 => hne (hpres.trans h0)
  obtain ⟨x₀, hx₀, hflat⟩ := exists_flat_of_volume_ne_zero hφ.contDiff hne'
  exact absurd (criticalRadius_lt_of_flat_interior hβ hφ hx₀ hflat) (not_lt.mpr hL)

/-- Above the critical radius, some extremal density has radius slack. -/
theorem exists_extremal_slack {β L : ℝ} (hβ : 0 < β) (hL : criticalRadius β < L) :
    ∃ a ∈ Ioo (0 : ℝ) 1, criticalRadius β / (1 - a)^(β+1) < L := by
  have hL0 := criticalRadius_pos hβ
  have hLpos : 0 < L := hL0.trans hL
  set r := criticalRadius β / L
  have hr0 : 0 < r := div_pos hL0 hLpos
  have hr1 : r < 1 := (div_lt_one hLpos).mpr hL
  set a := (1 - r) / (2 * (β + 1))
  have ha0 : 0 < a := div_pos (by linarith) (by linarith)
  have ha1 : a ≤ 1/2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨a, ⟨ha0, by linarith⟩, ?_⟩
  have hbern := one_add_mul_self_le_rpow_one_add (s := -a) (by linarith) (p := β + 1)
    (by linarith)
  have hval : 1 + (β + 1) * -a = (1 + r) / 2 := by
    simp only [a]
    field_simp
    ring
  rw [hval, ← sub_eq_add_neg] at hbern
  have hpow : r < (1 - a)^(β+1) := by linarith
  rw [div_lt_iff₀ (hr0.trans hpow)]
  have : criticalRadius β = r * L := by simp only [r]; field_simp
  rw [this]
  nlinarith

/-- **Open-zero threshold.** The hypothesis of `minimax_forwardKL_lower` in
dimension one — a density of some radius `L' < L` that vanishes on an open ball
in the cube — can be met if and only if `L > L₀(β)`. -/
theorem exists_open_zero_iff {β L : ℝ} (hβ : 0 < β) :
    (∃ L' : ℝ, 0 ≤ L' ∧ L' < L ∧ ∃ base ∈ holderClass 1 β L', ∃ (a : Ambient 1) (s : ℝ),
      0 < s ∧ ball a s ⊆ cube 1 ∧ ∀ x : UnitCube 1, (x : Ambient 1) ∈ ball a s → base x = 0) ↔
    criticalRadius β < L := by
  constructor
  · rintro ⟨L', _, hL', base, hbase, a, s, hs, ha, hz⟩
    by_contra h
    push Not at h
    by_cases hc : L' ≤ criticalRadius β
    · exact no_open_zero_of_le_criticalRadius hβ hc hbase a hs ha hz
    · linarith
  · intro hL
    obtain ⟨a, ha, hslack⟩ := exists_extremal_slack hβ hL
    refine ⟨criticalRadius β / (1 - a)^(β+1),
      div_nonneg (criticalRadius_pos hβ).le (Real.rpow_nonneg (by linarith [ha.2]) _), hslack,
      extremalDensity β a, extremalDensity_mem hβ ⟨ha.1.le, ha.2⟩,
      lineEquiv.symm (a/2), a/2, by linarith [ha.1], ?_, ?_⟩
    · intro y hy
      rw [ambient_one_eq y, mem_ball_line] at hy
      simp only [ContinuousLinearEquiv.coe_funUnique_symm, Function.const_apply] at hy
      rw [ambient_one_eq y, ← mem_preimage, lineEquiv_symm_preimage_cube]
      rw [abs_lt] at hy
      exact ⟨by linarith, by linarith [ha.2]⟩
    · intro x hx
      rw [coe_unitCube_eq, mem_ball_line] at hx
      simp only [ContinuousLinearEquiv.coe_funUnique_symm, Function.const_apply, abs_lt] at hx
      exact extremalDensity_eq_zero hβ x (by linarith)

/-- **Slow regime above the critical radius.** For every `β > 0` and every
radius `L > L₀(β) = Γ(β+2)/Γ(α+1)`, the one-dimensional minimax forward-KL risk
is of exact order `n^(-β/(β+1))`, without logarithmic factors. -/
theorem minimax_forwardKL_slow_rate_one_dim {β L : ℝ} (hβ : 0 < β)
    (hL : criticalRadius β < L) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 0 < n →
      ENNReal.ofReal (c * (n : ℝ)^(-(β/(β+1)))) ≤
        minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ∧
      minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ≤
        ENNReal.ofReal (C * (n : ℝ)^(-(β/(β+1)))) := by
  obtain ⟨L', hL'0, hL', base, hbase, a, s, hs, ha, hz⟩ := (exists_open_zero_iff hβ).mpr hL
  have hLpos : 0 < L := (criticalRadius_pos hβ).trans hL
  obtain ⟨c, hc, hlow⟩ := minimax_forwardKL_lower (d := 1) one_pos hβ hL'0 hL' base hbase a hs ha hz
  obtain ⟨C, hC, hup⟩ := minimax_forwardKL_upper (d := 1) one_pos hβ hLpos
  refine ⟨c, hc, C, hC, fun n hn => ⟨?_, ?_⟩⟩
  · simpa only [Nat.cast_one] using hlow n hn
  · simpa only [Nat.cast_one] using hup n hn

run_cmd do
  for result in #[``flat_taylor_bound, ``integral_abs_sub_rpow, ``exists_profile_of_mem,
      ``mem_of_isHolderProfile, ``criticalRadius_eq_gamma, ``criticalRadius_of_le_one,
      ``criticalRadius_of_le_two, ``extremalDensity_mem, ``extremalDensity_eq_zero,
      ``criticalRadius_le_of_flat, ``criticalRadius_lt_of_flat_interior,
      ``no_open_zero_of_le_criticalRadius, ``zeroSet_null_of_le_criticalRadius,
      ``exists_extremal_slack, ``exists_open_zero_iff,
      ``minimax_forwardKL_slow_rate_one_dim] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlRadiusThreshold
