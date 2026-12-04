import InfoTheory.Bridge.NetworkIT
import InfoTheory.Known.Operational
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.FiniteBlockLaws

/-!
# The two compression steps for the operational cascade

The first link uses side information at the relay. The second uses ordinary
lossless compression, obtained from the same verified binning theorem with
constant side information. Both statements use exact message counts.
-/

open scoped BigOperators Classical
open InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- The operational number of messages at blocklength k and rate R. -/
noncomputable def cascadeMessageCount (k : ℕ) (R : ℝ) : ℕ :=
  max 1 (Nat.floor ((2 : ℝ) ^ ((k : ℝ) * R)))

theorem cascadeMessageCount_pos (k : ℕ) (R : ℝ) : 0 < cascadeMessageCount k R := by
  change 0 < max 1 _
  exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem cascadeMessageCount_le {k l : ℕ} {R S : ℝ}
    (h : (k : ℝ) * R ≤ (l : ℝ) * S) :
    cascadeMessageCount k R ≤ cascadeMessageCount l S :=
  max_le_max_left _ (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num) h))

/-- Compress a coordinatewise function of an iid source when the decoder
knows the coordinatewise side-information word. Error is measured under the
original iid source, with only the compressed word required to be recovered. -/
theorem cascade_compress_with_side_information {S A B : Type*}
    [Fintype S] [Fintype A] [Fintype B]
    (P : ProbDist S) (a : S → A) (b : S → B) {R : ℝ}
    (hR : condEntropy (P.map fun s => (a s,b s)) < R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k ≥ K, ∃ (enc : (Fin k → A) → Fin (cascadeMessageCount k R))
      (dec : Fin (cascadeMessageCount k R) → (Fin k → B) → (Fin k → A)),
      cascadeExpectation (iidDist P k) (fun w =>
        cascadeDecodeFailure (dec (enc (fun i => a (w i))) (fun i => b (w i)))
          (fun i => a (w i))) ≤ δ := by
  classical
  let Q := P.map fun s => (a s,b s)
  let Srate := shannonEntropy Q.snd + 1
  have hswap : (Q.map Prod.swap).fst = Q.snd := by
    rw [← map_fst_eq_fst, map_comp_eq, ← map_snd_eq_snd]
    rfl
  have h₂ : condEntropy (Q.map Prod.swap) < Srate := by
    have hc := condEntropy_le_entropy_fst (Q.map Prod.swap)
    rw [hswap] at hc
    dsimp [Srate]
    linarith
  have h₁₂ : shannonEntropy Q < R + Srate := by
    change shannonEntropy Q - shannonEntropy Q.snd < R at hR
    dsimp [Srate]
    linarith
  obtain ⟨K, hK⟩ := (slepian_wolf_achievability Q hR h₂ h₁₂).2.2 δ hδ
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨enc, side, decoder, herr⟩ := hK k hk
  let φ : (Fin k → A) × (Fin k → B) → ℝ := fun w =>
    cascadeDecodeFailure (decoder (enc w.1) (side w.2)).1 w.1
  have hφ : cascadeExpectation (jointIidDist Q k) φ ≤
      slepianWolfError Q k (cascadeMessageCount k R) (cascadeMessageCount k Srate)
        enc side decoder := by
    unfold cascadeExpectation slepianWolfError
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases h : decoder (enc w.1) (side w.2) = w
    · simp [φ, cascadeDecodeFailure, h]
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
      by_cases h₁ : (decoder (enc w.1) (side w.2)).1 = w.1
      · simpa [φ, cascadeDecodeFailure, h₁] using (jointIidDist Q k).nonneg w
      · simp [φ, cascadeDecodeFailure, h₁]
  have hw :
      cascadeExpectation (iidDist P k) (fun w =>
        φ ((fun i => a (w i)), (fun i => b (w i)))) =
        cascadeExpectation (jointIidDist Q k) φ := by
    rw [← cascade_iid_unzip Q k, cascadeExpectation_map]
    rw [← cascade_iid_map P (fun s => (a s,b s)) k, cascadeExpectation_map]
    rfl
  exact ⟨enc, fun m w => (decoder m (side w)).1, hw.le.trans (hφ.trans herr)⟩

/-- Compress a coordinatewise function without side information, at any rate
strictly above the entropy of the induced single-letter law. -/
theorem cascade_compress_without_side_information {S A : Type*}
    [Fintype S] [Fintype A] (P : ProbDist S) (a : S → A) {R : ℝ}
    (hR : shannonEntropy (P.map a) < R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k ≥ K, ∃ (enc : (Fin k → A) → Fin (cascadeMessageCount k R))
      (dec : Fin (cascadeMessageCount k R) → (Fin k → A)),
      cascadeExpectation (iidDist P k) (fun w =>
        cascadeDecodeFailure (dec (enc (fun i => a (w i)))) (fun i => a (w i))) ≤ δ := by
  classical
  let Q := P.map fun s => (a s, ())
  have hQ : Q = (P.map a).map (fun z => (z, ())) := by
    rw [map_comp_eq]
    rfl
  have hQH : shannonEntropy Q = shannonEntropy (P.map a) := by
    rw [hQ, shannonEntropy_map_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  have hQs : shannonEntropy Q.snd = 0 := by
    rw [← map_snd_eq_snd, show Q = P.map (fun s => (a s, ())) from rfl, map_comp_eq]
    exact shannonEntropy_map_const P ()
  have hcond : condEntropy Q < R := by simpa [condEntropy, hQH, hQs] using hR
  obtain ⟨K, hK⟩ := cascade_compress_with_side_information P a (fun _ => ()) hcond hδ
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨enc, dec, h⟩ := hK k hk
  exact ⟨enc, fun m => dec m (fun _ => ()), h⟩

end InfoTheory.PaperProofs.CascadeRateDistortion
