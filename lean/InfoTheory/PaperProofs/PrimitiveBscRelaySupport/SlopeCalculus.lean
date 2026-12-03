import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.SymmetricCfSlope

/-! Analytic limit of the parameterized operational slope lower bound. -/

open InfoTheory InfoTheory.Problems.PrimitiveRelayChannelBsc
open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

/-- Binary relative entropy in bits, with the argument order of the manuscript. -/
noncomputable def binaryRelativeEntropy (q p : ℝ) : ℝ :=
  q * log2 (q/p) + (1-q) * log2 ((1-q)/(1-p))

/-- The binary relative entropy has zero first derivative at its diagonal. -/
theorem binaryRelativeEntropy_hasDerivAt_diagonal {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun q => binaryRelativeEntropy q p) 0 p := by
  have h0 : p ≠ 0 := hp0.ne'
  have h1 : 1-p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  have hd := hasDerivAt_id p
  have hd' := hd.const_sub 1
  have ha := (hd.div_const p).log (div_ne_zero h0 h0)
  have hb := (hd'.div_const (1-p)).log (div_ne_zero h1 h1)
  have h := ((hd.mul (ha.div_const (Real.log 2))).add
    (hd'.mul (hb.div_const (Real.log 2))))
  convert h using 1
  · funext q
    rfl
  · simp only [id_eq, div_self h0, div_self h1, Real.log_one, zero_div, mul_zero,
      div_one, zero_add, add_zero]
    field_simp [h0, h1, (Real.log_pos one_lt_two).ne'] <;> ring

set_option maxHeartbeats 800000 in
/-- The parameterized lower bound in Theorem 2 tends to one as the positive
threshold shift tends to zero. Here c is the manuscript's positive log-odds. -/
theorem operationalSlope_ratio_limit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1/2) :
    let c := log2 ((1-p)/p)
    Tendsto (fun δ => δ / (δ + binaryRelativeEntropy (p-δ/c) p))
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  dsimp only
  let c := log2 ((1-p)/p)
  have hc : 0 < c := by
    unfold c log2
    exact div_pos (Real.log_pos ((lt_div_iff₀ hp0).mpr (by linarith)))
      (Real.log_pos one_lt_two)
  let D (q : ℝ) := binaryRelativeEntropy q p
  let shift (δ : ℝ) := p - δ/c
  have hD : HasDerivAt D 0 p :=
    binaryRelativeEntropy_hasDerivAt_diagonal hp0 (show p < 1 by linarith)
  have hshift : HasDerivAt shift (-(1/c)) 0 :=
    ((hasDerivAt_id (0:ℝ)).div_const c).const_sub p
  have hshift0 : p = shift 0 := by simp [shift]
  have hD0' : HasDerivAt (D ∘ shift) (0 * (-(1/c))) 0 :=
    HasDerivAt.comp_of_eq (0:ℝ) hD hshift hshift0
  have hD0 : HasDerivAt (fun δ : ℝ => binaryRelativeEntropy (p-δ/c) p) 0 0 := by
    rw [zero_mul] at hD0'
    exact hD0'
  have hzero : binaryRelativeEntropy p p = 0 := by
    simp [binaryRelativeEntropy, log2, div_self hp0.ne',
      div_self (show 1-p ≠ 0 by linarith)]
  have hsmall : Tendsto (fun δ => binaryRelativeEntropy (p-δ/c) p / δ)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hsub : Ioi (0:ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hx => ne_of_gt hx
    have h := hD0.tendsto_slope_zero.mono_left (nhdsWithin_mono _ hsub)
    simpa only [zero_div, sub_zero, zero_add, hzero, smul_eq_mul, div_eq_inv_mul, mul_zero] using h
  have hinv : Tendsto (fun δ => (1 + binaryRelativeEntropy (p-δ/c) p/δ)⁻¹)
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have ha : Tendsto (fun δ => 1 + binaryRelativeEntropy (p-δ/c) p/δ)
        (𝓝[>] (0:ℝ)) (𝓝 (1+0)) := tendsto_const_nhds.add hsmall
    simpa only [add_zero, inv_one] using ha.inv₀ (show (1:ℝ)+0 ≠ 0 by norm_num)
  apply hinv.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with δ hδ
  have hne : δ ≠ 0 := ne_of_gt (show 0 < δ from hδ)
  change (1 + binaryRelativeEntropy (p-δ/c) p / δ)⁻¹ =
    δ / (δ + binaryRelativeEntropy (p-δ/c) p)
  calc
    _ = (δ/δ + binaryRelativeEntropy (p-δ/c) p / δ)⁻¹ := by rw [div_self hne]
    _ = _ := by rw [← add_div, inv_div]


/-- The strict small-budget separation follows from the unit operational slope
and the unconditional CF ceiling. This lemma supplies the last implication of
Theorem 2 once the operational limit has been proved. -/
theorem strict_cf_gap_of_operational_slope {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1/2)
    (hlimit : Tendsto (fun r => (primitiveBscRelayCapacity p p hp0.le (by linarith)
      hp0.le (by linarith) r - (1-binaryEntropy p))/r) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    ∃ ε > 0, ∀ r, 0 < r → r < ε →
      primitiveBscCFRateConcave p p hp0.le (by linarith) hp0.le (by linarith) r <
        primitiveBscRelayCapacity p p hp0.le (by linarith) hp0.le (by linarith) r := by
  have hp : p ≤ 1 := by linarith
  let cap := primitiveBscRelayCapacity p p hp0.le hp hp0.le hp
  let shared := primitiveBscCFRateConcave p p hp0.le hp hp0.le hp
  let c := 1-binaryEntropy p
  let s := cfSlope p
  have hs : s < 1 := by
    dsimp [s, cfSlope]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hlimit' : Tendsto (fun r => (cap r-c)/r) (𝓝[>] (0:ℝ)) (𝓝 1) := hlimit
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hlimit'.eventually (eventually_gt_nhds hs))
  refine ⟨ε, hε, fun r hr hrε => ?_⟩
  have hmem : r ∈ Metric.ball (0:ℝ) ε ∩ Ioi (0:ℝ) := by
    refine ⟨?_, hr⟩
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr]
  have hlo : s < (cap r-c)/r := hsub hmem
  have hhi : shared r ≤ c+s*r := (cf_rates_universal_ceiling hp0 hp1 hr.le).2
  have hstrict := (lt_div_iff₀ hr).mp hlo
  change shared r < cap r
  linarith only [hhi, hstrict]

end InfoTheory.PaperProofs.PrimitiveBscRelay
