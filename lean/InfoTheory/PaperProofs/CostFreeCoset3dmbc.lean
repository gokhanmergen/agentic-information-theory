import InfoTheory.Solutions.BroadcastChannelThreeReceivers

/-!
# Lean statements for "Suboptimality of the Unstructured Marton Region for a Cost-Free
# Three-Receiver Broadcast Channel" (`paper/cost-free-coset-3dmbc/main.tex`)

Every theorem, proposition and lemma of the manuscript is stated at the fixed parameters
`(δ₁, δ₂, τ, M) = (3/100, 13/100, 1/10, 10)` (except Lemma 2, which holds for every
`δ ∈ (0, 1/2)`). This file restates each one, as printed, on top of the kernel-checked disproof
`InfoTheory.Solutions.BroadcastChannelThreeReceivers.disproof` and its support modules, and adds
the few numerical constants that the manuscript prints but the disproof does not export
(`J(R*) > 11.04033`, `5.760`, `13.471`, `1.2374 < 1.2412`, `c₀ ≤ 7.0563·10⁻⁵`, ...).
The paper's channel `W_{3/100,13/100}` on `{0,1}²` is `W3` on `Fin 4` (`x ↦ (bit2 x, bit3 x)`),
`J` is `sepFun`, `𝒞₃` is `bc3CapacityRegion`, `ℛ_UM` is `umRegion`, `Φ_M` is `PhiM`.

| paper | Lean |
|---|---|
| Thm 1 (1)–(2) and consequence | `theorem1` (`theorem1_capacity_ne_um`) |
| Thm 2 (a) interior rates, (b) the corner point | `theorem2_interior`, `theorem2_corner` |
| Thm 3 (dual reduction, `M = 10`) | `theorem3` |
| Lemma 1 (common `Y₂` bound, any `M ≥ 0`) | `lemma1` (parts `lemma1_HY2_le`, `lemma1_condHY2_ge`) |
| Thm 4 (`Φ₁₀ ≤ min(B₁, B₂A)`) | `theorem4` (parts `phiM_le_B1`, `phiM_le_B2A`) |
| Lemma 2, eqs. (deriv-contraction), (ent-contraction) | `lemma2_deriv`, `lemma2_entropy` |
| properties of `ψ̂` stated before Prop. 1 | `psiHat_properties` |
| Prop 1 (1), (2), (3) | `prop1_part1`, `prop1_part2`, `prop1_part3` |
| Prop 2 (1) | `prop2_part1` |
| Prop 2 (2) | `prop2_part2` |
| Prop 2 (3) | `prop2_part3` |
| Prop 2 (4) | `prop2_part4` |
| Prop 2 (5) | `prop2_part5` |
| eq. (atanh-enc) | `atanh_enclosure` |

Not formalized: the four-decimal entries of Table I (informational; only "each entry is at most
2.035" is used, and that is `prop2_part4`), the remarks on general parameters, and the
comparison of the region with the strict-inequality form of the source.
-/

open scoped BigOperators Classical
open Set InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.BroadcastChannelThreeReceivers
open InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport

namespace InfoTheory.PaperProofs.CostFreeCoset3dmbc

/-! ### Rational enclosures not exported by the support modules

These repeat four `private` enclosures of `NumericCertificate.lean` (same proof terms). -/

private lemma enc_h_31_250 : (2163 / 4000 : ℝ) ≤ binaryEntropy (31 / 250 : ℝ) ∧
    binaryEntropy (31 / 250 : ℝ) ≤ (33797 / 62500 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (31 / 250 : ℝ)) (u := (1 / 249 : ℝ)) (lo := (-1043737 / 500000 : ℝ)) (hi := (-2087473 / 1000000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (31 / 250 : ℝ)) (u := (31 / 469 : ℝ)) (lo := (-13239 / 100000 : ℝ)) (hi := (-132389 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma enc_h_51_250 : (11404 / 15625 : ℝ) ≤ binaryEntropy (51 / 250 : ℝ) ∧
    binaryEntropy (51 / 250 : ℝ) ≤ (364929 / 500000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_neg (r := (51 / 250 : ℝ)) (u := (23 / 227 : ℝ)) (lo := (-397409 / 250000 : ℝ)) (hi := (-317927 / 200000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (51 / 250 : ℝ)) (u := (51 / 449 : ℝ)) (lo := (-228157 / 1000000 : ℝ)) (hi := (-57039 / 250000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma enc_h_1261_10000 : (136661 / 250000 : ℝ) ≤ binaryEntropy (1261 / 10000 : ℝ) ∧
    binaryEntropy (1261 / 10000 : ℝ) ≤ (273323 / 500000 : ℝ) :=
  binaryEntropy_bounds_of_logs (by norm_num) (by norm_num)
    (log_bounds_dyadic_pos (r := (1261 / 10000 : ℝ)) (u := (11 / 2511 : ℝ)) (lo := (-2070681 / 1000000 : ℝ)) (hi := (-51767 / 25000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_bounds_dyadic_neg (r := 1 - (1261 / 10000 : ℝ)) (u := (1261 / 18739 : ℝ)) (lo := (-13479 / 100000 : ℝ)) (hi := (-134789 / 1000000 : ℝ)) (0 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma enc_lr_1261_10000 :
    (1396449 / 500000 : ℝ) ≤ log2 ((1 - (1261 / 10000 : ℝ)) / (1261 / 10000 : ℝ)) ∧
    log2 ((1 - (1261 / 10000 : ℝ)) / (1261 / 10000 : ℝ)) ≤ (2792901 / 1000000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (1261 / 10000 : ℝ)) (log_bounds_dyadic_neg (r := (1 - (1261 / 10000 : ℝ)) / (1261 / 10000 : ℝ)) (u := (1349 / 18827 : ℝ)) (lo := (193589 / 100000 : ℝ)) (hi := (1935891 / 1000000 : ℝ)) (3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma enc_lr_13_100 :
    (1371251 / 500000 : ℝ) ≤ log2 ((1 - (13 / 100 : ℝ)) / (13 / 100 : ℝ)) ∧
    log2 ((1 - (13 / 100 : ℝ)) / (13 / 100 : ℝ)) ≤ (548501 / 200000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (13 / 100 : ℝ)) (log_bounds_dyadic_neg (r := (1 - (13 / 100 : ℝ)) / (13 / 100 : ℝ)) (u := (17 / 191 : ℝ)) (lo := (950479 / 500000 : ℝ)) (hi := (1900959 / 1000000 : ℝ)) (3 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma enc_lr_3_100 :
    (5014949 / 1000000 : ℝ) ≤ log2 ((1 - (3 / 100 : ℝ)) / (3 / 100 : ℝ)) ∧
    log2 ((1 - (3 / 100 : ℝ)) / (3 / 100 : ℝ)) ≤ (5014951 / 1000000 : ℝ) :=
  log2_ratio_bounds_of_log (q := (3 / 100 : ℝ)) (log_bounds_dyadic_pos (r := (1 - (3 / 100 : ℝ)) / (3 / 100 : ℝ)) (u := (1 / 193 : ℝ)) (lo := (1738049 / 500000 : ℝ)) (hi := (3476099 / 1000000 : ℝ)) (5 : ℤ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Proposition 2 -/

/-- **Prop. 2(1).** Channel parameters, capacities, and the constants `c₀`, `η₁`. -/
theorem prop2_part1 :
    binaryConv τ δ₁ = 31 / 250 ∧ binaryConv τ δ₁ < δ₂ ∧ binaryConv τ δ₂ = 51 / 250 ∧
    ((194391 / 1000000 : ℝ) ≤ binaryEntropy δ₁ ∧ binaryEntropy δ₁ ≤ 194393 / 1000000) ∧
    ((805607 / 1000000 : ℝ) ≤ C₁ ∧ C₁ ≤ 805609 / 1000000) ∧
    ((557437 / 1000000 : ℝ) ≤ binaryEntropy δ₂ ∧ binaryEntropy δ₂ ≤ 557440 / 1000000) ∧
    ((442560 / 1000000 : ℝ) ≤ C₂ ∧ C₂ ≤ 442563 / 1000000) ∧
    C₂ < C₁ ∧ C₁ < 2 * C₂ ∧
    (1 - 2 * δ₂) ^ 2 / C₂ < 12374 / 10000 ∧ (12374 / 10000 : ℝ) < 12412 / 10000 ∧
    (12412 / 10000 : ℝ) < 1 / C₁ ∧
    0 ≤ c₀ ∧ c₀ ≤ 70563 / 1000000000 ∧ c₀ / C₁ < 876 / 10000000 ∧
    (876 / 10000000 : ℝ) ≤ η₁ := by
  have hC1 := C1_bounds
  have hC2 := C2_bounds
  have hd2 := hd2_bounds
  have hc0_hi : c₀ ≤ (352811 / 5000000000 : ℝ) := by
    unfold c₀ L₁
    have ht := enc_h_1261_10000
    have hl := enc_lr_1261_10000
    have hd := hd1_bounds
    unfold t₀ at *
    linarith
  have hc0_lo := c0_nonneg
  refine ⟨by unfold binaryConv τ δ₁; norm_num, tau_star_d1_lt_d2,
    by unfold binaryConv τ δ₂; norm_num, hd1_bounds, hC1, ⟨hd2.1, by linarith [hd2.2]⟩,
    ⟨by linarith [hC2.1], hC2.2⟩, C2_lt_C1, C1_lt_two_C2, ?_, by norm_num, ?_, hc0_lo,
    by linarith, ?_, by unfold η₁; norm_num⟩
  · -- `(1 - 2 δ₂)² / C₂ ≤ 0.5476 / 0.44256 < 1.2374`
    have hpos : (0 : ℝ) < C₂ := C2_pos
    rw [div_lt_iff₀ hpos]
    unfold δ₂
    nlinarith [hC2.1]
  · have hpos : (0 : ℝ) < C₁ := C1_pos
    rw [lt_div_iff₀ hpos]
    nlinarith [hC1.2]
  · have hpos : (0 : ℝ) < C₁ := C1_pos
    rw [div_lt_iff₀ hpos]
    nlinarith [hC1.1]

/-- **Prop. 2(2).** Lipschitz constants and the two `M`-domination conditions at `M = 10`. -/
theorem prop2_part2 :
    L₁ ≤ 2792901 / 1000000 ∧ L₂ ≤ 2029454 / 1000000 ∧ L₁'' ≤ 4714054 / 1000000 ∧
    L₁ / C₁ + L₂ / (2 * C₂) < 5760 / 1000 ∧ (5760 / 1000 : ℝ) < 2 * M_wt ∧
    (1 / C₁ + 1 / (2 * C₂)) * L₁'' + L₂ / (2 * C₂) < 13471 / 1000 ∧
    (13471 / 1000 : ℝ) < 2 * M_wt := by
  have hC1 := C1_bounds
  have hC2 := C2_bounds
  have hC1p : (0 : ℝ) < C₁ := C1_pos
  have hC2p : (0 : ℝ) < C₂ := C2_pos
  have hL1 : L₁ ≤ (2792901 / 1000000 : ℝ) := by unfold L₁ t₀; exact enc_lr_1261_10000.2
  have hL1_nn : 0 ≤ L₁ := L₁_pos.le
  have hL2 : L₂ ≤ (2029454 / 1000000 : ℝ) := by
    unfold L₂ δ₂
    have h := enc_lr_13_100.2
    nlinarith
  have hL2_nn : 0 ≤ L₂ := by
    unfold L₂ δ₂
    have h := enc_lr_13_100.1
    nlinarith
  have hL1pp : L₁'' ≤ (4714054 / 1000000 : ℝ) := by
    unfold L₁'' δ₁
    have h := enc_lr_3_100.2
    nlinarith
  have hL1pp_nn : 0 ≤ L₁'' := by
    unfold L₁'' δ₁
    have h := enc_lr_3_100.1
    nlinarith
  -- reciprocal bounds
  have hr1 : 1 / C₁ ≤ 1000000 / 805607 := by
    rw [div_le_div_iff₀ hC1p (by norm_num)]; linarith [hC1.1]
  have hr2 : 1 / (2 * C₂) ≤ 3125 / 2766 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith [hC2.1]
  have hq1 : L₁ / C₁ ≤ (2792901 / 1000000) * (1000000 / 805607) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hL1 hr1 (by positivity) (by norm_num)
  have hq2 : L₂ / (2 * C₂) ≤ (2029454 / 1000000) * (3125 / 2766) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hL2 hr2 (by positivity) (by norm_num)
  have hq3 : (1 / C₁ + 1 / (2 * C₂)) * L₁'' ≤
      (1000000 / 805607 + 3125 / 2766) * (4714054 / 1000000) :=
    mul_le_mul (add_le_add hr1 hr2) hL1pp hL1pp_nn (by norm_num)
  refine ⟨hL1, hL2, hL1pp, ?_, by unfold M_wt; norm_num, ?_, by unfold M_wt; norm_num⟩
  · have : (2792901 / 1000000 : ℝ) * (1000000 / 805607) + (2029454 / 1000000) * (3125 / 2766) <
        5760 / 1000 := by norm_num
    linarith
  · have : (1000000 / 805607 + 3125 / 2766 : ℝ) * (4714054 / 1000000) +
        (2029454 / 1000000) * (3125 / 2766) < 13471 / 1000 := by norm_num
    linarith

/-- **Prop. 2(3).** The two-line envelope: `f(t) ≤ F_env(t)` on `[0, 1/2]`. -/
theorem prop2_part3 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) : fFun t ≤ F_env t :=
  le_min (fFun_le_line0 ht0 ht1) (fFun_le_line1 ht0 ht1)

/-- **Prop. 2(4).** The twelve-strip certificate: `min(B₁, B₂A) ≤ 2.035` on `[0, 1/2]²`. -/
theorem prop2_part4 {a x₃ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hx0 : 0 ≤ x₃)
    (hx1 : x₃ ≤ 1 / 2) : min (B1 a x₃) (B2A a x₃) ≤ 2035 / 1000 :=
  min_B1_B2A_le ha0 ha1 hx0 hx1

/-- `R₁* ≥ 0.346357`. -/
theorem R1star_ge : (346357 / 1000000 : ℝ) ≤ R₁star := by
  unfold R₁star
  have hts : binaryConv τ δ₁ = (31 / 250 : ℝ) := by unfold binaryConv τ δ₁; norm_num
  rw [hts]
  linarith [enc_h_31_250.1, hd1_bounds.2]

/-- `R₃* ≥ 0.270142`. -/
theorem R3star_ge : (270142 / 1000000 : ℝ) ≤ R₃star := by
  unfold R₃star
  have hts : binaryConv τ δ₂ = (51 / 250 : ℝ) := by unfold binaryConv τ δ₂; norm_num
  rw [hts]
  linarith [enc_h_51_250.2]

/-- **Prop. 2(5).** `R₁* ≥ 0.346357`, `R₂* = C₂`, `R₃* ≥ 0.270142`, and
    `J(R*) ≥ 0.346357/0.805609 + 10 + 0.270142/0.442563 > 11.04033 > 11.035`. -/
theorem prop2_part5 :
    (346357 / 1000000 : ℝ) ≤ R₁star ∧ R₂star = C₂ ∧ (270142 / 1000000 : ℝ) ≤ R₃star ∧
    (346357 / 1000000 : ℝ) / (805609 / 1000000) + 10 + (270142 / 1000000) / (442563 / 1000000) ≤
      sepFun (R₁star, R₂star, R₃star) ∧
    (1104033 / 100000 : ℝ) <
      (346357 / 1000000 : ℝ) / (805609 / 1000000) + 10 + (270142 / 1000000) / (442563 / 1000000) ∧
    (11035 / 1000 : ℝ) < 1104033 / 100000 := by
  have hC1 := C1_bounds
  have hC2 := C2_bounds
  have hC1p : (0 : ℝ) < C₁ := C1_pos
  have hC2p : (0 : ℝ) < C₂ := C2_pos
  have hR1 := R1star_ge
  have hR3 := R3star_ge
  have hq1 : (346357 / 1000000 : ℝ) / (805609 / 1000000) ≤ R₁star / C₁ :=
    le_trans (div_le_div_of_nonneg_left (by norm_num) hC1p hC1.2)
      (div_le_div_of_nonneg_right hR1 hC1p.le)
  have hq3 : (270142 / 1000000 : ℝ) / (442563 / 1000000) ≤ R₃star / C₂ :=
    le_trans (div_le_div_of_nonneg_left (by norm_num) hC2p hC2.2)
      (div_le_div_of_nonneg_right hR3 hC2p.le)
  have hq2 : R₂star / C₂ = 1 := div_self hC2p.ne'
  refine ⟨hR1, rfl, hR3, ?_, by norm_num, by norm_num⟩
  unfold sepFun M_wt
  simp only
  rw [hq2]
  linarith

/-- `J(R₁*, R₂*, R₃*) > 11.04033`. -/
theorem sepFun_coset_gt : (1104033 / 100000 : ℝ) < sepFun (R₁star, R₂star, R₃star) := by
  obtain ⟨-, -, -, h1, h2, -⟩ := prop2_part5
  linarith

/-! ### Theorem 1 -/

/-- Every rate triple of the UM region satisfies `J ≤ 11.035`. -/
theorem sepFun_le_of_mem_umRegion {r : ℝ × ℝ × ℝ} (hr : r ∈ umRegion W3) :
    sepFun r ≤ 11035 / 1000 := by
  have h := sepFun_le_of_umRegion (fun _ P₃ => phiM_le_cert P₃) hr
  unfold M_wt at h
  linarith

/-- **Theorem 1.** (1) `R* ∈ 𝒞₃(W)` and `J(R*) > 11.04033`; (2) `J ≤ 11.035` on `ℛ_UM(W)`;
    consequently `R* ∈ 𝒞₃(W) \ ℛ_UM(W)` and `ℛ_UM(W) ≠ 𝒞₃(W)`. -/
theorem theorem1 :
    ((R₁star, R₂star, R₃star) ∈ bc3CapacityRegion W3 ∧
      (1104033 / 100000 : ℝ) < sepFun (R₁star, R₂star, R₃star)) ∧
    (∀ r ∈ umRegion W3, sepFun r ≤ 11035 / 1000) ∧
    (R₁star, R₂star, R₃star) ∈ bc3CapacityRegion W3 \ umRegion W3 ∧
    umRegion W3 ≠ bc3CapacityRegion W3 := by
  have hmem := coset_point_mem_bc3CapacityRegion
  have hgt := sepFun_coset_gt
  have hnot : (R₁star, R₂star, R₃star) ∉ umRegion W3 := fun h => by
    have := sepFun_le_of_mem_umRegion h
    linarith
  refine ⟨⟨hmem, hgt⟩, fun r hr => sepFun_le_of_mem_umRegion hr, ⟨hmem, hnot⟩, ?_⟩
  intro heq
  exact hnot (heq ▸ hmem)

/-- The consequence of Theorem 1 in the form `𝒞₃(W) ≠ ℛ_UM(W)`. -/
theorem theorem1_capacity_ne_um : bc3CapacityRegion W3 ≠ umRegion W3 :=
  fun h => theorem1.2.2.2 h.symm

/-! ### Theorem 2 -/

/-- **Theorem 2(a).** Interior rate triples of the coset scheme are achievable on `W3`. -/
theorem theorem2_interior {R₁ R₂ R₃ : ℝ}
    (hR1_pos : 0 < R₁) (hR1_lt : R₁ < R₁star)
    (hR3_pos : 0 < R₃) (hR3_lt : R₃ < R₃star)
    (hR3_le_R2 : R₃ ≤ R₂) (hR2_lt : R₂ < R₂star)
    (hcoset : binaryEntropy (binaryConv τ δ₁) < 1 - R₂) :
    IsBC3Achievable W3 R₁ R₂ R₃ :=
  isBC3Achievable_coset hR1_pos hR1_lt hR3_pos hR3_lt hR3_le_R2 hR2_lt hcoset

/-- **Theorem 2(b).** `(R₁*, R₂*, R₃*) ∈ 𝒞₃(W)`. -/
theorem theorem2_corner : (R₁star, R₂star, R₃star) ∈ bc3CapacityRegion W3 :=
  coset_point_mem_bc3CapacityRegion

/-! ### Theorem 3 -/

/-- **Theorem 3 (dual reduction, `M = 10`).** If `Φ₁₀(P₃) ≤ U` for every finite-alphabet
    three-auxiliary law `P₃`, then `J(r) ≤ 9 + U` on `ℛ_UM(W)`. (Lean's hypothesis only
    quantifies over alphabets `Fin k`, so this is at least as strong as the printed form.) -/
theorem theorem3 {U : ℝ}
    (hPhi : ∀ (k : ℕ) (P₃ : ProbDist (Fin k × Fin k × Fin k × Fin 4)), PhiM P₃ ≤ U)
    {r : ℝ × ℝ × ℝ} (hr : r ∈ umRegion W3) :
    sepFun r ≤ 9 + U := by
  have h := sepFun_le_of_umRegion hPhi hr
  unfold M_wt at h
  linarith

/-! ### Lemma 1 and Theorem 4 -/

section SingleLetter

variable {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]

/-- **Lemma 1, first estimate.** `H(Y₂) ≤ h(a ⋆ δ₂) + L₂ q₂`. -/
theorem lemma1_HY2_le (P₃ : ProbDist (V₁ × V₂ × V₃ × Fin 4)) :
    let X₂ := fun t : V₁ × V₂ × V₃ × Fin 4 => bit2 t.2.2.2
    let A := fun t : V₁ × V₂ × V₃ × Fin 4 => mapEst P₃ X₂ (fun u => u.2.1) t.2.1
    let J := jointW3 P₃ (fun t => t.2.2.2)
    shannonEntropy (J.map fun z => z.2.2.1) ≤
      binaryEntropy (binaryConv (minProb P₃ A) δ₂) + L₂ * probNe P₃ X₂ A := by
  intro X₂ A J
  have h1 : shannonEntropy (J.map fun z => z.2.2.1) =
      binaryEntropy (binaryConv (probTrue P₃ X₂) δ₂) :=
    shannonEntropy_bsc_of_pmf P₃ X₂ δ₂ _ (jointW3_y2_pmf P₃ (fun t => t.2.2.2))
  have h2 : binaryEntropy (binaryConv (minProb P₃ A) δ₂) =
      binaryEntropy (binaryConv (probTrue P₃ A) δ₂) :=
    binaryEntropy_conv_minProb P₃ A δ₂
  have hlip := binaryEntropy_conv_lipschitz (probTrue_nonneg P₃ X₂) (probTrue_le_one P₃ X₂)
    (probTrue_nonneg P₃ A) (probTrue_le_one P₃ A) δ₂_pos δ₂_lt_half
  have habs := abs_probTrue_sub_le_probNe P₃ X₂ A
  have hL2_nn : 0 ≤ L₂ := by
    unfold L₂ log2
    have h12 : 0 ≤ 1 - 2 * δ₂ := by linarith [δ₂_lt_half]
    have hlog : 0 ≤ Real.log ((1 - δ₂) / δ₂) :=
      Real.log_nonneg ((one_le_div δ₂_pos).mpr (by linarith [δ₂_lt_half]))
    exact mul_nonneg h12 (div_nonneg hlog (Real.log_pos one_lt_two).le)
  have hle : binaryEntropy (binaryConv (probTrue P₃ X₂) δ₂) -
      binaryEntropy (binaryConv (probTrue P₃ A) δ₂) ≤ L₂ * probNe P₃ X₂ A := by
    calc _ ≤ |binaryEntropy (binaryConv (probTrue P₃ X₂) δ₂) -
              binaryEntropy (binaryConv (probTrue P₃ A) δ₂)| := le_abs_self _
      _ ≤ L₂ * |probTrue P₃ X₂ - probTrue P₃ A| := hlip
      _ ≤ L₂ * probNe P₃ X₂ A := mul_le_mul_of_nonneg_left habs hL2_nn
  linarith

/-- **Lemma 1, second estimate.** `H(Y₂ | V₂) - h(δ₂) ≥ 2 C₂ q₂`. -/
theorem lemma1_condHY2_ge (P₃ : ProbDist (V₁ × V₂ × V₃ × Fin 4)) :
    let X₂ := fun t : V₁ × V₂ × V₃ × Fin 4 => bit2 t.2.2.2
    let A := fun t : V₁ × V₂ × V₃ × Fin 4 => mapEst P₃ X₂ (fun u => u.2.1) t.2.1
    let J := jointW3 P₃ (fun t => t.2.2.2)
    2 * C₂ * probNe P₃ X₂ A ≤
      condEntropy (J.map fun z => (z.2.2.1, z.1.2.1)) - binaryEntropy δ₂ := by
  intro X₂ A J
  set v₂ : V₁ × V₂ × V₃ × Fin 4 → V₂ := fun t => t.2.1
  have hce : condEntropy (J.map fun z => (z.2.2.1, z.1.2.1)) =
      ∑ u : V₂, (P₃.map v₂).pmf u *
        binaryEntropy (binaryConv (minProb (condDist (P₃.map fun t => (t, v₂ t)) u) X₂) δ₂) :=
    condEntropy_bsc_given P₃ X₂ v₂ δ₂ _ (jointW3_y2_given_pmf P₃ (fun t => t.2.2.2) v₂)
  rw [hce, ← one_mul (binaryEntropy δ₂), ← (P₃.map v₂).sum_one, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  have hq2_eq : probNe P₃ X₂ A =
      ∑ u : V₂, (P₃.map v₂).pmf u * minProb (condDist (P₃.map fun t => (t, v₂ t)) u) X₂ :=
    (sum_probNe_condDist_mapEst P₃ X₂ v₂).symm
  rw [hq2_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  have hch := binaryEntropy_conv_chord_ge
    (minProb_nonneg (condDist (P₃.map fun t => (t, v₂ t)) u) X₂)
    (minProb_le_half (condDist (P₃.map fun t => (t, v₂ t)) u) X₂)
    δ₂_pos.le δ₂_lt_half.le
  have hpmf := (P₃.map v₂).nonneg u
  have hmul := mul_le_mul_of_nonneg_left hch hpmf
  have hC2_def : 1 - binaryEntropy δ₂ = C₂ := rfl
  rw [hC2_def] at hmul
  linarith [show 2 * C₂ * ((P₃.map v₂).pmf u * minProb (condDist (P₃.map fun t => (t, v₂ t)) u) X₂) =
      (P₃.map v₂).pmf u * (2 * C₂ * minProb (condDist (P₃.map fun t => (t, v₂ t)) u) X₂) by ring,
    show (P₃.map v₂).pmf u * binaryEntropy (binaryConv (minProb (condDist (P₃.map fun t => (t, v₂ t)) u) X₂) δ₂) -
      (P₃.map v₂).pmf u * binaryEntropy δ₂ =
      (P₃.map v₂).pmf u * (binaryEntropy (binaryConv (minProb (condDist (P₃.map fun t => (t, v₂ t)) u) X₂) δ₂) -
        binaryEntropy δ₂) by ring]

/-- **Lemma 1 (common `Y₂` bound), for every `M ≥ 0`:**
    `(H(Y₂) - h(δ₂))/(2C₂) - (M/C₂)(H(Y₂|V₂) - h(δ₂))
       ≤ (h(a ⋆ δ₂) - h(δ₂))/(2C₂) + (L₂/(2C₂) - 2M) q₂`. -/
theorem lemma1 (P₃ : ProbDist (V₁ × V₂ × V₃ × Fin 4)) {M : ℝ} (hM : 0 ≤ M) :
    let X₂ := fun t : V₁ × V₂ × V₃ × Fin 4 => bit2 t.2.2.2
    let A := fun t : V₁ × V₂ × V₃ × Fin 4 => mapEst P₃ X₂ (fun u => u.2.1) t.2.1
    let J := jointW3 P₃ (fun t => t.2.2.2)
    (shannonEntropy (J.map fun z => z.2.2.1) - binaryEntropy δ₂) / (2 * C₂) -
        (M / C₂) * (condEntropy (J.map fun z => (z.2.2.1, z.1.2.1)) - binaryEntropy δ₂) ≤
      (binaryEntropy (binaryConv (minProb P₃ A) δ₂) - binaryEntropy δ₂) / (2 * C₂) +
        (L₂ / (2 * C₂) - 2 * M) * probNe P₃ X₂ A := by
  have h1 := lemma1_HY2_le P₃
  have h2 := lemma1_condHY2_ge P₃
  simp only at h1 h2 ⊢
  have hC2 : (0 : ℝ) < C₂ := C2_pos
  set q := probNe P₃ (fun t : V₁ × V₂ × V₃ × Fin 4 => bit2 t.2.2.2)
    (fun t => mapEst P₃ (fun t : V₁ × V₂ × V₃ × Fin 4 => bit2 t.2.2.2) (fun u => u.2.1) t.2.1)
  set HY := shannonEntropy ((jointW3 P₃ (fun t => t.2.2.2)).map fun z => z.2.2.1)
  set HYc := condEntropy ((jointW3 P₃ (fun t => t.2.2.2)).map fun z => (z.2.2.1, z.1.2.1))
  set ha := binaryEntropy (binaryConv (minProb P₃
    (fun t => mapEst P₃ (fun t : V₁ × V₂ × V₃ × Fin 4 => bit2 t.2.2.2) (fun u => u.2.1) t.2.1)) δ₂)
  have e1 : (HY - binaryEntropy δ₂) / (2 * C₂) ≤
      (ha - binaryEntropy δ₂) / (2 * C₂) + L₂ / (2 * C₂) * q := by
    rw [div_mul_eq_mul_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e2 : (M / C₂) * (2 * C₂ * q) ≤ (M / C₂) * (HYc - binaryEntropy δ₂) :=
    mul_le_mul_of_nonneg_left h2 (div_nonneg hM hC2.le)
  have e3 : (M / C₂) * (2 * C₂ * q) = 2 * M * q := by field_simp
  have e4 : (L₂ / (2 * C₂) - 2 * M) * q = L₂ / (2 * C₂) * q - 2 * M * q := by ring
  linarith

/-- **Theorem 4 (`M = 10`).** For every finite-alphabet `P₃`,
    `Φ₁₀(P₃) ≤ min(B₁(a, x₃), B₂A(a, x₃))`, where `A = x̂₂(V₂)` is the MAP estimate of `X₂`
    (ties broken towards `1`), `a = min(P(A = 0), P(A = 1))` and `x₃ = min(P(X₃ = 0), P(X₃ = 1))`.
    `B₁` uses `η₁ = 10⁻⁴`; `B₂A` uses `F_env = min(ℓ₀, ℓ₁)`. -/
theorem theorem4 (P₃ : ProbDist (V₁ × V₂ × V₃ × Fin 4)) :
    let X₂ := fun t : V₁ × V₂ × V₃ × Fin 4 => bit2 t.2.2.2
    let X₃ := fun t : V₁ × V₂ × V₃ × Fin 4 => bit3 t.2.2.2
    let A := fun t : V₁ × V₂ × V₃ × Fin 4 => mapEst P₃ X₂ (fun u => u.2.1) t.2.1
    PhiM P₃ ≤ min (B1 (minProb P₃ A) (minProb P₃ X₃)) (B2A (minProb P₃ A) (minProb P₃ X₃)) :=
  le_min (phiM_le_B1 P₃) (phiM_le_B2A P₃)

end SingleLetter

/-! ### Lemma 2, `ψ̂`, Proposition 1, and the `atanh` enclosure -/

/-- **Lemma 2, eq. (deriv-contraction)**, for all `δ, t ∈ (0, 1/2)`. -/
theorem lemma2_deriv {t δ : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) (hd0 : 0 < δ) (hd1 : δ < 1 / 2) :
    (1 - 2 * δ) * log2 ((1 - binaryConv t δ) / binaryConv t δ) ≤
      (1 - 2 * δ) ^ 2 * log2 ((1 - t) / t) :=
  deriv_binaryEntropy_conv_le ht0 ht1 hd0 hd1

/-- **Lemma 2, eq. (ent-contraction)**, for all `δ ∈ (0, 1/2)`, `t ∈ [0, 1/2]`. -/
theorem lemma2_entropy {t δ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) (hd0 : 0 < δ) (hd1 : δ < 1 / 2) :
    1 - binaryEntropy (binaryConv t δ) ≤ (1 - 2 * δ) ^ 2 * (1 - binaryEntropy t) :=
  one_sub_binaryEntropy_conv_le ht0 ht1 hd0 hd1

/-- Properties of `ψ̂` stated before Prop. 1: it is differentiable on `(0, ∞)` with a
    nonnegative, nonincreasing derivative bounded by `L₁`; concave and nondecreasing on
    `[0, ∞)`; and `ψ̂(x + y) ≤ ψ̂(x) + L₁ y` for `x, y ≥ 0`. -/
theorem psiHat_properties :
    (∀ x : ℝ, 0 < x → HasDerivAt psiHat (psiHatDeriv x) x) ∧
    (∀ r : ℝ, 0 ≤ psiHatDeriv r ∧ psiHatDeriv r ≤ L₁) ∧
    AntitoneOn psiHatDeriv (Ici 0) ∧
    ConcaveOn ℝ (Ici 0) psiHat ∧ MonotoneOn psiHat (Ici 0) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → psiHat (x + y) ≤ psiHat x + L₁ * y) :=
  ⟨fun _ hx => hasDerivAt_psiHat hx, fun _ => ⟨psiHatDeriv_nonneg, psiHatDeriv_le_L₁⟩,
    psiHatDeriv_antitone, psiHat_concaveOn, psiHat_monoOn, fun _ _ hx hy => psiHat_add_le hx hy⟩

/-- **Prop. 1(1).** If `c₀ ≥ 0`, then `h(min(1/2, p + r)) - h(p ⋆ δ₁) ≤ ψ̂(r)` on `[0, 1/2]²`. -/
theorem prop1_part1 (hc0 : 0 ≤ c₀) {p r : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    binaryEntropy (min (1 / 2) (p + r)) - binaryEntropy (binaryConv p δ₁) ≤ psiHat r :=
  psiHat_dirty_paper hc0 hp0 hp1 hr0 hr1

/-- **Prop. 1(2).** If `(1 - 2δ₂)²/C₂ ≤ 1/C₁` and `c₀/C₁ ≤ η₁`, then
    `ψ̂(t)/C₁ + (1 - h(t ⋆ δ₂))/C₂ - 1 ≤ η₁` on `[0, 1/2]`. -/
theorem prop1_part2 (hrat : (1 - 2 * δ₂) ^ 2 / C₂ ≤ 1 / C₁) (hc0_le : c₀ / C₁ ≤ η₁)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    psiHat t / C₁ + (1 - binaryEntropy (binaryConv t δ₂)) / C₂ - 1 ≤ η₁ :=
  psiHat_eta1_bound C1_pos C2_pos hrat hc0_le ht0 ht1

/-- **Prop. 1(3).** If `(1 - 2δ₂)²/C₂ ≤ 1/C₁`, then `B₁,ₐ` is antitone on `[0, 1/2]`. -/
theorem prop1_part3 (hrat : (1 - 2 * δ₂) ^ 2 / C₂ ≤ 1 / C₁) :
    AntitoneOn B1_a (Icc 0 (1 / 2)) :=
  B1_a_antitone C1_pos C2_pos hrat

/-- Eq. (atanh-enc): the three-term `atanh` enclosure, for every `u ∈ [0, 1)`. -/
theorem atanh_enclosure {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5) ≤ Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤ 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / (7 * (1 - u ^ 2))) :=
  ⟨log_one_add_div_one_sub_ge hu0 hu1, log_one_add_div_one_sub_le hu0 hu1⟩

end InfoTheory.PaperProofs.CostFreeCoset3dmbc

-- Fail the build if any headline result depends on a non-standard axiom.
run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.theorem1,
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.theorem1_capacity_ne_um,
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.theorem2_interior,
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.theorem2_corner,
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.theorem3,
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.lemma1,
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.lemma1_HY2_le,
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.lemma1_condHY2_ge,
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.theorem4,
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.lemma2_deriv,
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.lemma2_entropy,
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.psiHat_properties,
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.prop1_part1,
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.prop1_part2,
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.prop1_part3,
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.prop2_part1,
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.prop2_part2,
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.prop2_part3,
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.prop2_part4,
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.prop2_part5,
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.sepFun_coset_gt,
      ``InfoTheory.PaperProofs.CostFreeCoset3dmbc.atanh_enclosure] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
