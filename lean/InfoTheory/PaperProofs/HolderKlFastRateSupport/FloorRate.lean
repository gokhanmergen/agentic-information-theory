import InfoTheory.PaperProofs.HolderKlFastRateSupport.ExpectedRisk

/-! # Fast forward-KL rate for classes with a density floor

If a class of densities has a proper sup-norm cover with
`log T(δ) ≤ C δ^(-a)`, is uniformly bounded, and has a uniform floor `ρ > 0`,
then the Cesàro mixture over the cover centres has forward KL risk
`O(n^(-2/(2+a)))`. The proof combines the expected-redundancy bound with the
chi-square bound `D(f ‖ g) ≤ ∫ (f-g)²/g ≤ δ²/ρ`.
-/

open MeasureTheory
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.HolderKlFastRate

open InfoTheory.PaperProofs.HolderKlLogFreeRisk

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Minimax risk is monotone in the class. -/
theorem minimaxForwardRisk_mono {F G : Set (X → ℝ)} (hFG : F ⊆ G) (n : ℕ) :
    minimaxForwardRisk μ F n ≤ minimaxForwardRisk μ G n := by
  unfold minimaxForwardRisk
  refine iInf_mono fun e => iInf_mono fun _ => iSup_le fun f => ?_
  exact le_iSup_of_le (⟨f.1, hFG f.2⟩ : G) le_rfl

/-- The accuracy scale balancing entropy and squared accuracy. -/
theorem floorScale {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 0 < N) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ δ ^ (-a) = 2 ^ a * (N : ℝ) ^ (a/(2+a)) ∧
      δ ^ 2 = (N : ℝ) ^ (-(2/(2+a))) / 4 ∧
      (N : ℝ) ^ (a/(2+a)) / N = (N : ℝ) ^ (-(2/(2+a))) := by
  have hnr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hn1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have han : 0 < 2+a := by positivity
  let δ := (2 : ℝ)⁻¹ * (N : ℝ) ^ (-(1/(2+a)))
  refine ⟨δ, mul_pos (by norm_num) (Real.rpow_pos_of_pos hnr _), ?_, ?_, ?_, ?_⟩
  · have hz : (N : ℝ) ^ (-(1/(2+a))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1
      (neg_nonpos.mpr (div_nonneg zero_le_one han.le))
    dsimp [δ]
    linarith only [mul_le_mul_of_nonneg_left hz (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
  · dsimp [δ]
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (Real.rpow_nonneg hnr.le _),
      Real.inv_rpow (by norm_num : 0 ≤ (2 : ℝ)),
      ← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), neg_neg, ← Real.rpow_mul hnr.le]
    congr 2
    ring
  · dsimp [δ]
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hnr.le]
    have he : -(1/(2+a)) * ((2:ℕ):ℝ) = -(2/(2+a)) := by push_cast; ring
    rw [he]
    ring
  · rw [div_eq_iff hnr.ne', ← Real.rpow_add_one hnr.ne']
    congr 1
    field_simp
    ring

/-- **Fast rate under a floor.** A uniformly bounded class with a proper
uniform-entropy bound of exponent `a` and a uniform floor `ρ > 0` has minimax
forward KL risk at most `(C 2^a + 1/(4ρ)) (n+1)^(-2/(2+a))`. -/
theorem minimaxRisk_of_uniformEntropy_floor {F : Set (X → ℝ)} {a C ρ B : ℝ}
    (ha : 0 < a) (hρ : 0 < ρ) (hCover : UniformEntropy F a C)
    (hd : ∀ f ∈ F, IsDensity μ f) (hB : ∀ f ∈ F, ∀ x, f x ≤ B)
    (hfloor : ∀ f ∈ F, ∀ x, ρ ≤ f x) (n : ℕ) :
    minimaxForwardRisk μ F n ≤
      ENNReal.ofReal ((C * 2^a + 1/(4*ρ)) * ((n+1 : ℕ) : ℝ) ^ (-(2/(2+a)))) := by
  obtain ⟨δ, hδ, hδ₂, hδpow, hδsq, hratio⟩ := floorScale ha (Nat.succ_pos n)
  obtain ⟨T, hT, g, hg, hlog, hnet⟩ := hCover δ hδ hδ₂
  letI : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hq (i : Fin T) : IsDensity μ (g i) := hd _ (hg i)
  have hqu (i : Fin T) (x : X) : ρ ≤ g i x ∧ g i x ≤ B := ⟨hfloor _ (hg i) x, hB _ (hg i) x⟩
  have hest : IsEstimator μ n (prefixAverage g n) := ⟨measurable_prefixAverage hq n,
    prefixAverage_density hq (fun i x => hρ.trans_le (hqu i x).1) n⟩
  unfold minimaxForwardRisk
  refine iInf_le_of_le (prefixAverage g n) (iInf_le_of_le hest ?_)
  refine iSup_le fun f => ?_
  obtain ⟨i, hi⟩ := hnet f f.property
  have hfd := hd f f.property
  refine (forwardRisk_le_log_card_add_kl hfd (hB f f.property) hq hρ hqu n i).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hchi := kl_le_chiSq hfd (hB f f.property) (hq i) hρ (hqu i)
  have hpt : ∀ x, (f.1 x - g i x)^2 / g i x ≤ δ^2 / ρ := fun x => by
    have h1 : (f.1 x - g i x)^2 ≤ δ^2 := by
      have := abs_le.mp (hi x)
      nlinarith
    calc (f.1 x - g i x)^2 / g i x ≤ δ^2 / g i x :=
          div_le_div_of_nonneg_right h1 (hρ.trans_le (hqu i x).1).le
      _ ≤ δ^2 / ρ := div_le_div_of_nonneg_left (sq_nonneg _) hρ (hqu i x).1
  have hint : (∫ x, (f.1 x - g i x)^2 / g i x ∂μ) ≤ δ^2 / ρ := by
    have h := integral_mono_of_nonneg (ae_of_all _ fun x =>
      div_nonneg (sq_nonneg (f.1 x - g i x)) (hρ.trans_le (hqu i x).1).le)
      (integrable_const (μ := μ) (δ^2/ρ)) (ae_of_all _ hpt)
    simpa [measureReal_def] using h
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlogT : Real.log (Fintype.card (Fin T)) / ((n : ℝ)+1) ≤
      C * 2^a * ((n+1 : ℕ) : ℝ) ^ (-(2/(2+a))) := by
    rw [Fintype.card_fin, div_le_iff₀ hN, ← hratio]
    rw [hδpow] at hlog
    have hNc : ((n+1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hNc] at hlog ⊢
    have : C * 2 ^ a * ((↑n + 1) ^ (a / (2 + a)) / (↑n + 1)) * (↑n + 1) =
        C * (2 ^ a * (↑n + 1) ^ (a / (2 + a))) := by
      field_simp
    rw [this]
    exact hlog
  have hsq : δ^2 / ρ = 1/(4*ρ) * ((n+1 : ℕ) : ℝ) ^ (-(2/(2+a))) := by
    rw [hδsq]
    field_simp
  calc Real.log (Fintype.card (Fin T)) / ((n : ℝ)+1) +
        ∫ x, f.1 x * (Real.log (f.1 x) - Real.log (g i x)) ∂μ
      ≤ C * 2^a * ((n+1 : ℕ) : ℝ) ^ (-(2/(2+a))) + δ^2 / ρ :=
        add_le_add hlogT (hchi.trans hint)
    _ = _ := by rw [hsq]; ring

run_cmd do
  for result in #[``minimaxForwardRisk_mono, ``floorScale, ``minimaxRisk_of_uniformEntropy_floor] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlFastRate
