import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.PrefixExponential
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.SuffixDomination
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.ConverseRates
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.IndexedRates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Exponential strong converse for one-read shuffled deletion
-/

open Filter
open scoped Topology BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

open Problems.DnaStorageUnorderedChannel

private theorem coverParameters_eventually {C β η u : ℝ} (hC : 0 ≤ C)
    (hβ : 0 < β) (hη : 0 < η) (hu : 0 < u) (k₀ : ℕ) :
    ∀ᶠ M : ℕ in atTop, 2 ≤ M ∧ k₀ ≤ shufflingPrefixLength C β η M ∧
      (prefixCoverSamples C η (shufflingPrefixLength C β η M) : ℝ) ≤ u * M := by
  let D := C + 3 * η
  have hD : 0 < D := by dsimp [D]; linarith
  let v := (C + 2 * η) / D
  have hv : v < 1 := (div_lt_iff₀ hD).2 (by dsimp [D]; linarith)
  have hlogs : Tendsto (fun M : ℕ => log2 (M : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun M : ℕ => (M : ℝ) ^ (v - 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, show -(1 - v) = v - 1 by ring] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hv)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hlogs.eventually_ge_atTop ((k₀ : ℝ) / β),
    hlogs.eventually_ge_atTop ((k₀ : ℝ) * D),
    (tendsto_order.1 hratio).2 (u / 2) (by positivity),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 / u)]
    with M hM hl₁ hl₂ hr₁ hr₂
  let k := shufflingPrefixLength C β η M
  have hκ : k₀ ≤ k := by
    apply le_min
    · exact Nat.le_floor (by rw [mul_comm]; exact (div_le_iff₀ hβ).mp hl₁)
    · exact Nat.le_floor ((le_div_iff₀ hD).2 hl₂)
  refine ⟨hM, hκ, ?_⟩
  have hM' : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hk : (k : ℝ) ≤ log2 (M : ℝ) / D := by
    have hfloor : k ≤ Nat.floor (log2 (M : ℝ) / D) := min_le_right _ _
    have hlog : 0 ≤ log2 (M : ℝ) := by
      unfold log2
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega)))
        (Real.log_pos (by norm_num)).le
    exact (Nat.cast_le.mpr hfloor).trans (Nat.floor_le (div_nonneg hlog hD.le))
  have hE : Real.exp ((k : ℝ) * (C + 2 * η) * Real.log 2) ≤ (M : ℝ) ^ v := by
    rw [Real.rpow_def_of_pos hM']
    apply Real.exp_le_exp.mpr
    have he : log2 (M : ℝ) / D * ((C + 2 * η) * Real.log 2) = Real.log M * v := by
      dsimp [log2, v]
      field_simp
    have hh := mul_le_mul_of_nonneg_right hk
      (mul_nonneg (by linarith) (Real.log_pos (by norm_num)).le :
        0 ≤ (C + 2 * η) * Real.log 2)
    rw [he] at hh
    simpa only [mul_assoc] using hh
  have hJ : (prefixCoverSamples C η k : ℝ) ≤ (M : ℝ) ^ v + 1 :=
    (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans (add_le_add hE le_rfl)
  have he : (M : ℝ) ^ v = (M : ℝ) ^ (v - 1) * M := by
    calc
      _ = (M : ℝ) ^ ((v - 1) + 1) := by ring_nf
      _ = _ := by rw [Real.rpow_add hM', Real.rpow_one]
  have hz : 1 ≤ u / 2 * (M : ℝ) := by
    have hh := (div_le_iff₀ hu).mp hr₂
    linarith
  change (prefixCoverSamples C η k : ℝ) ≤ u * M
  apply hJ.trans
  rw [he]
  linarith [mul_le_mul_of_nonneg_right hr₁.le hM'.le]

/-- Above the positive-part shuffling capacity formula, frozen-channel
success decays exponentially in the total number of stored bits. -/
theorem shuffledDeletion_strongConverse (d β R : ℝ) (hd₀ : 0 < d) (hd₁ : d < 1)
    (hβ : 1 < β) (hR : max 0 (binaryDeletionCapacity d - 1 / β) < R) :
    ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 2 ≤ M →
      let L := Nat.floor (β * log2 (M : ℝ))
      ∀ (K : ℕ) (enc : Fin K → Fin M → Fin L → Bool) (dec : (Fin M → Trace L) → Fin K),
        (∀ σ : Fin M ≃ Fin M, ∀ y, dec (y ∘ σ) = dec y) →
        (2 : ℝ) ^ (((M * L : ℕ) : ℝ) * R) ≤ K →
        shuffledSuccess d enc dec ≤ Real.exp (-c * ((M * L : ℕ) : ℝ)) := by
  let C := binaryDeletionCapacity d
  have hC : 0 ≤ C := Known.binaryDeletionCapacity_nonneg d
  let R₀ := max 0 (C - 1 / β)
  let g := R - R₀
  have hg : 0 < g := sub_pos.mpr hR
  let ell := Real.log 2
  have hell : 0 < ell := Real.log_pos (by norm_num)
  let η := g / 16
  let ξ := g * ell / 16
  have hη : 0 < η := by dsimp [η]; positivity
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  obtain ⟨cp, k₀, L₀, hcp, hprefix⟩ := exists_exponential_prefix_restriction d hd₀ hd₁ hη hξ
  obtain ⟨b, cs, _, hcs, hsuffix⟩ := exists_suffixRows_restriction d hd₀ hd₁ hη hξ
  let c' := min cp (min cs (g * ell / 2))
  have hc' : 0 < c' := lt_min hcp (lt_min hcs (by positivity))
  obtain ⟨L₁, hL₁⟩ := exists_nat_ge (((C + 3 * η) + b) / (g / 16))
  obtain ⟨L₂, hL₂⟩ := exists_nat_ge (Real.log 3 / (c' / 2))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1
    (coverParameters_eventually hC (by linarith : 0 < β) hη (by positivity : 0 < ξ / (4 * ell)) k₀)
  let U := max L₀ (max L₁ L₂)
  refine ⟨c' / 2, by positivity, max M₁ (2 ^ U), fun M hM hM₂ => ?_⟩
  intro L K enc dec hdec hK
  have hU : U ≤ L := strandLength_eventually_ge hβ.le U M ((le_max_right _ _).trans hM)
  have hL₀' : L₀ ≤ L := (le_max_left _ _).trans hU
  have hL₁' : (L₁ : ℝ) ≤ L := by exact_mod_cast (show L₁ ≤ L by dsimp [U] at hU; omega)
  have hL₂' : (L₂ : ℝ) ≤ L := by exact_mod_cast (show L₂ ≤ L by dsimp [U] at hU; omega)
  let k := shufflingPrefixLength C β η M
  let m := L - k
  let N : ℝ := ((M * L : ℕ) : ℝ)
  have hkL : k ≤ L := shufflingPrefixLength_le _ _ _ _
  have hkm : k + m = L := Nat.add_sub_of_le hkL
  have hmL : m ≤ L := Nat.sub_le _ _
  have hNsmall : ((M * m : ℕ) : ℝ) ≤ N := by
    change ((M * m : ℕ) : ℝ) ≤ ((M * L : ℕ) : ℝ)
    exact_mod_cast Nat.mul_le_mul_left M hmL
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hMpos : 0 < M := by omega
  obtain ⟨_, hk, hJ⟩ := hM₁ M ((le_max_left _ _).trans hM)
  obtain ⟨Q, hQ⟩ := hprefix M L k hMpos hk hkL hL₀' hJ
  obtain ⟨V, hV⟩ := hsuffix M m N hNsmall
  have hV' (x : Fin M → Fin m → Bool) :
      ∃ G : (Fin M → Trace m) → ℝ,
        (∀ y, 0 ≤ G y ∧ G y ≤ (deletionRows d hd₀.le hd₁.le x).pmf y ∧
          G y ≤ Real.exp (((M * m : ℕ) : ℝ) * (C + η) * ell +
            ((M * b : ℕ) : ℝ) * ell + ξ * N) * V.pmf y) ∧
        (∑ y, ((deletionRows d hd₀.le hd₁.le x).pmf y - G y)) ≤ Real.exp (-cs * N) := by
    obtain ⟨G, hG, hdom, hmass⟩ := hV x
    exact ⟨G, fun y => ⟨(hG y).1, (hG y).2, hdom y⟩, hmass⟩
  have hKpos : 0 < K := by exact_mod_cast (Real.rpow_pos_of_pos (by norm_num) _).trans_le hK
  have hfinite := shuffledSuccess_le_prefix_suffix_atLength hkm hKpos hd₀.le hd₁.le enc dec hdec Q V hQ hV'
  have hrate := shufflingSuffix_rate_le hC (by linarith : 0 < β) hη (show 1 ≤ M by omega)
  change (C + η) * (m : ℝ) ≤ (R₀ + 3 * η) * (L : ℝ) + (C + 3 * η) at hrate
  have hrem := (div_le_iff₀ (by positivity : 0 < g / 16)).mp (hL₁.trans hL₁')
  have htotal : ξ * N + (((M * m : ℕ) : ℝ) * (C + η) * ell +
        ((M * b : ℕ) : ℝ) * ell + ξ * N) ≤ (R - g / 2) * ell * N := by
    have h1 := mul_le_mul_of_nonneg_right hrate
      (show 0 ≤ (M : ℝ) * ell by positivity)
    have h2 := mul_le_mul_of_nonneg_right hrem
      (show 0 ≤ (M : ℝ) * ell by positivity)
    have h3 := mul_nonneg (mul_nonneg hg.le hell.le) hN0
    dsimp only [N, η, ξ] at h1 h2 h3 ⊢
    push_cast at h1 h2 h3 ⊢
    have h4 := congrArg (fun z : ℝ => z * ell * (M : ℝ) * (L : ℝ)) (show R = g + R₀ by dsimp [g]; ring)
    nlinarith only [h1, h2, h3, h4]
  have hratio :
      (Real.exp (ξ * N) * Real.exp (((M * m : ℕ) : ℝ) * (C + η) * ell +
        ((M * b : ℕ) : ℝ) * ell + ξ * N)) / (K : ℝ) ≤ Real.exp (-(g * ell / 2) * N) := by
    calc
      _ ≤ (Real.exp (ξ * N) * Real.exp (((M * m : ℕ) : ℝ) * (C + η) * ell +
          ((M * b : ℕ) : ℝ) * ell + ξ * N)) / ((2 : ℝ) ^ (N * R)) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by norm_num) _) hK
      _ ≤ _ := by
        rw [← Real.exp_add, Real.rpow_def_of_pos (by norm_num), ← Real.exp_sub]
        apply Real.exp_le_exp.mpr
        change _ - ell * (N * R) ≤ _
        linarith only [htotal]
  have hdecay (z : ℝ) (hz : c' ≤ z) : Real.exp (-z * N) ≤ Real.exp (-c' * N) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hz) hN0)
  have htotal' : shuffledSuccess d enc dec ≤ 3 * Real.exp (-c' * N) := by
    change shuffledSuccess d enc dec ≤ Real.exp (-cp * N) + Real.exp (-cs * N) +
      (Real.exp (ξ * N) * Real.exp (((M * m : ℕ) : ℝ) * (C + η) * ell +
        ((M * b : ℕ) : ℝ) * ell + ξ * N)) / (K : ℝ) at hfinite
    have hp := hdecay cp (min_le_left _ _)
    have hs := hdecay cs ((min_le_right _ _).trans (min_le_left _ _))
    have hr := hratio.trans (hdecay _ ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [hfinite, hp, hs, hr]
  apply htotal'.trans
  have hLN : (L : ℝ) ≤ N := by
    change (L : ℝ) ≤ ((M * L : ℕ) : ℝ)
    exact_mod_cast Nat.le_mul_of_pos_left L hMpos
  have h3 := (div_le_iff₀ (by positivity : 0 < c' / 2)).mp (hL₂.trans (hL₂'.trans hLN))
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [h3])

/-- The capacity upper bound, without a positivity assumption on (C). -/
theorem shuffledDeletionCapacity_le (d β : ℝ) (hd₀ : 0 < d) (hd₁ : d < 1) (hβ : 1 < β) :
    shuffledDeletionCapacity d β ≤ max 0 (binaryDeletionCapacity d - 1 / β) := by
  apply csSup_le ⟨0, Known.Certificates.DnaStorageUnorderedChannel.zero_achievable d β⟩
  intro R hR
  exact shuffledAchievable_le_of_strongConverse d β _ hβ (le_max_left _ _)
    (fun r hr => shuffledDeletion_strongConverse d β r hd₀ hd₁ hβ hr) hR

run_cmd do
  for decl in [``shuffledDeletion_strongConverse, ``shuffledDeletionCapacity_le] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
