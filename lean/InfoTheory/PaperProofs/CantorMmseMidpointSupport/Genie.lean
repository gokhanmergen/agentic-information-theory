import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Rademacher

/-!
# Genie lower bound for the Cantor MMSE (paper Thm 1, Part 2, `D̄(C_M) ≥ c_*` half)

* `genie_pair` (L3 + L4, pointwise in the genie value): for a two-point input `w ± a`
  (equiprobable) and any estimator, the MSE is at least `a² · mmse(R, γ a²)`
  (shift invariance and scaling of the MMSE).
* `infinitePi_coin_update` (L5): re-sampling coordinate `j` of an i.i.d. fair-coin sequence by an
  independent fair coin preserves the product law. This is the digit split
  `C_M = (M-1) B_{j+1} M^{-(j+1)} + (rest)` with `B_{j+1}` independent of the rest.
* `mmse_cantor_ge`: `mmse(C_M, γ) ≥ a_j² · mmse(R, γ a_j²)`, `a_j = (M-1)/(2 M^{j+1})`
  (conditioning on all digits except `B_{j+1}` cannot increase the MMSE).
* `upperMmseDim_cantor_ge` (L6): `D̄(C_M) ≥ s · mmse(R, s)` for every `s > 0`, along the SNRs
  `γ_j = s / a_j² → ∞`. This is the direct version of the paper's eq. `(phi-rad-lb)` route,
  without `Φ_M`.
-/

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal Topology

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

/-- **L3 + L4** (shift/scale + genie at one genie value): for any measurable `f`, `w : ℝ`,
`a > 0`, `γ ≥ 0`, the MSE of `f` on the equiprobable two-point input `{w - a, w + a}` is at least
`a² · mmse(R, γ a²)`. -/
lemma genie_pair {f : ℝ → ℝ} (hf : Measurable f) (w a γ : ℝ) (ha : 0 < a) (hγ : 0 ≤ γ) :
    ENNReal.ofReal (a ^ 2) * mmse rademacher (γ * a ^ 2) ≤
      2⁻¹ * (∫⁻ z, ENNReal.ofReal ((w + a - f (√γ * (w + a) + z)) ^ 2) ∂(gaussianReal 0 1) +
        ∫⁻ z, ENNReal.ofReal ((w - a - f (√γ * (w - a) + z)) ^ 2) ∂(gaussianReal 0 1)) := by
  set g : ℝ → ℝ := fun y => (f (y + √γ * w) - w) / a with hg
  have hgm : Measurable g := by fun_prop
  have hsq : √(γ * a ^ 2) = √γ * a := by
    rw [Real.sqrt_mul hγ, Real.sqrt_sq ha.le]
  have hF : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal ((p.1 - g (√(γ * a ^ 2) * p.1 + p.2)) ^ 2) := by fun_prop
  calc ENNReal.ofReal (a ^ 2) * mmse rademacher (γ * a ^ 2)
      ≤ ENNReal.ofReal (a ^ 2) * ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal ((p.1 - g (√(γ * a ^ 2) * p.1 + p.2)) ^ 2)
            ∂(rademacher.prod (gaussianReal 0 1)) :=
        by gcongr; exact mmse_le_lintegral _ _ hgm
    _ = _ := by
        rw [lintegral_rademacher_prod hF, mul_left_comm, mul_add,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 2
        · refine lintegral_congr fun z => ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
          congr 2
          rw [hg, hsq]
          field_simp
          ring_nf
        · refine lintegral_congr fun z => ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
          congr 2
          rw [hg, hsq]
          field_simp
          ring_nf

/-! ### L5: the digit split of the i.i.d. coin sequence -/

/-- The re-sampling map `(c, b) ↦ b[j := c]`. -/
def resample (j : ℕ) (q : Bool × (ℕ → Bool)) : ℕ → Bool := Function.update q.2 j q.1

lemma measurable_resample (j : ℕ) : Measurable (resample j) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases hij : i = j
  · subst hij
    simpa [resample] using measurable_fst
  · simp only [resample, Function.update_of_ne hij]
    exact (measurable_pi_apply i).comp measurable_snd

/-- **L5**: `b[j := c]` with `c ~ coin` independent of `b ~ coin^ℕ` is again `coin^ℕ`. -/
lemma infinitePi_coin_update (j : ℕ) :
    (coin.prod (Measure.infinitePi fun _ : ℕ => coin)).map (resample j) =
      Measure.infinitePi fun _ : ℕ => coin := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (measurable_resample j) (.pi s.countable_toSet fun i _ => ht i)]
  have hpre : resample j ⁻¹' (Set.pi (↑s) t) =
      (if j ∈ s then t j else Set.univ) ×ˢ Set.pi (↑(s.erase j)) t := by
    ext ⟨c, b⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, resample, Set.mem_prod,
      Finset.mem_erase]
    constructor
    · intro h
      refine ⟨?_, fun i ⟨hij, his⟩ => ?_⟩
      · split_ifs with hj
        · simpa using h j hj
        · trivial
      · simpa [Function.update_of_ne hij] using h i his
    · rintro ⟨h1, h2⟩ i his
      by_cases hij : i = j
      · subst hij
        simpa [his] using h1
      · simpa [Function.update_of_ne hij] using h2 i ⟨hij, his⟩
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i)]
  split_ifs with hj
  · exact Finset.mul_prod_erase s (fun i => coin (t i)) hj
  · rw [measure_univ, one_mul, Finset.erase_eq_of_notMem hj]

/-! ### The Cantor digit identity -/

lemma cantorTerm_update_true (M : ℕ) (b : ℕ → Bool) (j k : ℕ) :
    cantorTerm M (Function.update b j true) k =
      cantorTerm M (Function.update b j false) k +
        if k = j then ((M : ℝ) - 1) / (M : ℝ) ^ (j + 1) else 0 := by
  by_cases hk : k = j
  · subst hk; simp [cantorTerm]
  · simp [cantorTerm, hk]

lemma cantorMap_update_true {M : ℕ} (hM : 2 ≤ M) (b : ℕ → Bool) (j : ℕ) :
    cantorMap M (Function.update b j true) =
      cantorMap M (Function.update b j false) + ((M : ℝ) - 1) / (M : ℝ) ^ (j + 1) := by
  unfold cantorMap
  simp_rw [cantorTerm_update_true]
  rw [Summable.tsum_add (summable_cantorTerm hM _)
    (summable_of_ne_finset_zero (s := {j}) fun k hk => by simp_all), tsum_ite_eq]

/-! ### Genie bound for the Cantor law -/

/-- The genie half-gap at digit `j`: `a_j = (M - 1) / (2 M^{j+1})`. -/
noncomputable def halfGap (M j : ℕ) : ℝ := ((M : ℝ) - 1) / (2 * (M : ℝ) ^ (j + 1))

lemma halfGap_pos {M : ℕ} (hM : 2 ≤ M) (j : ℕ) : 0 < halfGap M j := by
  have h2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  unfold halfGap
  apply div_pos (by linarith)
  have : (0 : ℝ) < M := by linarith
  positivity

/-- **Genie bound** (conditioning on all digits but `B_{j+1}`):
`mmse(C_M, γ) ≥ a_j² · mmse(R, γ a_j²)`. -/
theorem mmse_cantor_ge {M : ℕ} (hM : 2 ≤ M) (j : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ENNReal.ofReal (halfGap M j ^ 2) * mmse rademacher (γ * halfGap M j ^ 2) ≤
      mmse (cantorLaw M) γ := by
  set P := Measure.infinitePi fun _ : ℕ => coin
  set a := halfGap M j
  set K := ENNReal.ofReal (a ^ 2) * mmse rademacher (γ * a ^ 2)
  refine le_iInf₂ fun f hf => ?_
  set F : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal ((p.1 - f (√γ * p.1 + p.2)) ^ 2) with hFdef
  have hF : Measurable F := by fun_prop
  set H : ℝ → ℝ≥0∞ := fun x => ∫⁻ z, F (x, z) ∂(gaussianReal 0 1) with hHdef
  have hH : Measurable H := hF.lintegral_prod_right'
  have hC := measurable_cantorMap hM
  have hHC : Measurable fun b => H (cantorMap M b) := hH.comp hC
  rw [lintegral_prod F hF.aemeasurable, cantorLaw, lintegral_map hH hC,
    ← infinitePi_coin_update j, lintegral_map hHC (measurable_resample j),
    lintegral_prod_symm (fun q => H (cantorMap M (resample j q))) (hHC.comp (measurable_resample j)).aemeasurable]
  calc K = ∫⁻ _b, K ∂P := by simp [P]
    _ ≤ _ := by
      refine lintegral_mono fun b => ?_
      rw [coin, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac,
        lintegral_dirac, smul_eq_mul]
      simp only [resample]
      rw [cantorMap_update_true hM]
      set v := cantorMap M (Function.update b j false)
      have h2a : ((M : ℝ) - 1) / (M : ℝ) ^ (j + 1) = 2 * a := by
        simp only [a, halfGap]; field_simp
      have := genie_pair hf (v + a) a γ (halfGap_pos hM j) hγ
      rw [show v + a + a = v + ((M : ℝ) - 1) / (M : ℝ) ^ (j + 1) by rw [h2a]; ring,
        show v + a - a = v by ring] at this
      exact this

/-- **L6 / Theorem 1, Part 2 (first half, `D̄(C_M) ≥ c_*`)**, before taking the supremum over
`s`: for every `M ≥ 2` and `s > 0`, `D̄(C_M) ≥ s · mmse(R, s)`. Taking `sup_s` gives the paper's
`D̄(C_M) ≥ c_*` (eq. `(phi-rad-lb)` and the sentence after it). -/
theorem upperMmseDim_cantor_ge {M : ℕ} (hM : 2 ≤ M) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal s * mmse rademacher s ≤ upperMmseDim (cantorLaw M) := by
  have h2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  set γs : ℕ → ℝ := fun j => s / halfGap M j ^ 2 with hγs
  have hval : ∀ j, ENNReal.ofReal s * mmse rademacher s ≤
      ENNReal.ofReal (γs j) * mmse (cantorLaw M) (γs j) := by
    intro j
    have ha := halfGap_pos hM j
    have hγ0 : 0 ≤ γs j := by positivity
    have hprod : γs j * halfGap M j ^ 2 = s := by
      simp only [γs]; field_simp
    calc ENNReal.ofReal s * mmse rademacher s
        = ENNReal.ofReal (γs j) *
            (ENNReal.ofReal (halfGap M j ^ 2) * mmse rademacher (γs j * halfGap M j ^ 2)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hγ0, hprod]
      _ ≤ _ := by gcongr; exact mmse_cantor_ge hM j hγ0
  have htend : Tendsto γs atTop atTop := by
    have hform : γs = fun j : ℕ => (4 * s * (M : ℝ) ^ 2 / ((M : ℝ) - 1) ^ 2) * ((M : ℝ) ^ 2) ^ j := by
      funext j
      have : (M : ℝ) - 1 ≠ 0 := by linarith
      simp only [γs, halfGap]
      field_simp
      ring
    rw [hform]
    refine Tendsto.const_mul_atTop (by
      have : (0 : ℝ) < (M : ℝ) - 1 := by linarith
      positivity) (tendsto_pow_atTop_atTop_of_one_lt (by nlinarith))
  unfold upperMmseDim
  refine le_limsup_of_frequently_le ?_
  exact htend.frequently_map _ (fun j _ => hval j) (Frequently.of_forall fun _ => trivial)

end InfoTheory.PaperProofs.CantorMmseMidpoint
