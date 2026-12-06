import InfoTheory.Solutions.MacWithFeedbackSupport.FeedbackSuperchannel
import InfoTheory.Known.Certificates.MacWithFeedback

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open FeedbackCode
open InfoTheory.Known.Certificates.MacWithFeedback (natMax_one_floor_ge)

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

private theorem blockCount_eventually {B : ℕ} {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (h : R = 0 ∨ ((B + 1 : ℕ) : ℝ) * R < (B : ℝ) * S) :
    ∃ K : ℕ, ∀ n ≥ K, ∀ N : ℕ, N < (n + 1) * (B + 1) →
      messageCount N R ≤ (messageCount n S) ^ B := by
  rcases h with rfl | hlt
  · refine ⟨0, fun n _ N _ => ?_⟩
    have h := pow_le_pow_left' (Nat.succ_le_of_lt (messageCount_pos n S)) B
    simpa [messageCount] using h
  let gap := (B : ℝ) * S - ((B + 1 : ℕ) : ℝ) * R
  have hgap : 0 < gap := sub_pos.mpr hlt
  obtain ⟨K, hK⟩ := exists_nat_gt (((B : ℝ) + ((B + 1 : ℕ) : ℝ) * R) / gap)
  refine ⟨K, fun n hn N hN => ?_⟩
  have hnR : (K : ℝ) ≤ n := by exact_mod_cast hn
  have hscale : ((B : ℝ) + ((B + 1 : ℕ) : ℝ) * R) ≤ (n : ℝ) * gap :=
    ((div_lt_iff₀ hgap).mp hK).le.trans (mul_le_mul_of_nonneg_right hnR hgap.le)
  have hlen : (N : ℝ) < ((n : ℝ) + 1) * ((B + 1 : ℕ) : ℝ) := by exact_mod_cast hN
  have hExp : (N : ℝ) * R ≤ (((n : ℝ) * S) - 1) * B := by
    have hh := mul_le_mul_of_nonneg_right hlen.le hR
    dsimp [gap] at hscale
    nlinarith only [hh, hscale]
  have hfloor : (2 : ℝ) ^ (((n : ℝ) * S) - 1) ≤ (messageCount n S : ℝ) := by
    rw [Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]
    exact natMax_one_floor_ge n hS
  have hexp :
      (2 : ℝ) ^ ((N : ℝ) * R) ≤ (((messageCount n S) ^ B : ℕ) : ℝ) := calc
    _ ≤ (2 : ℝ) ^ ((((n : ℝ) * S) - 1) * B) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp
    _ = ((2 : ℝ) ^ (((n : ℝ) * S) - 1)) ^ B :=
      Real.rpow_mul_natCast (by norm_num) _ _
    _ ≤ _ := by exact_mod_cast (pow_le_pow_left₀ (by positivity) hfloor B)
  unfold messageCount
  apply max_le
  · exact one_le_pow₀ (Nat.succ_le_of_lt (messageCount_pos n S))
  · exact (Nat.floor_mono hexp).trans_eq (Nat.floor_natCast _)

private theorem changeLength_error {n m M₁ M₂ : ℕ} (h : n = m)
    (c : FeedbackCode n M₁ M₂ X₁ X₂ Y) (W : MACChannel X₁ X₂ Y) :
    (h ▸ c).avgError W = c.avgError W := by subst m; rfl

/-- The block-Markov payload counts and one termination block give the prescribed
physical rate pair at every sufficiently large length with exact message counts. -/
theorem achievable_of_repeated_payloads [Nonempty X₁] [Nonempty X₂]
    (W : MACChannel X₁ X₂ Y) (B : ℕ) {R₁ R₂ S₁ S₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂)
    (h₁ : R₁ = 0 ∨ ((B + 1 : ℕ) : ℝ) * R₁ < (B : ℝ) * S₁)
    (h₂ : R₂ = 0 ∨ ((B + 1 : ℕ) : ℝ) * R₂ < (B : ℝ) * S₂)
    (hcode : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∃ c : FeedbackCode ((B + 1) * n) ((messageCount n S₁) ^ B) ((messageCount n S₂) ^ B) X₁ X₂ Y,
        c.avgError W ≤ ε) :
    IsMACFeedbackAchievable W R₁ R₂ := by
  rw [achievable_iff]
  refine ⟨hR₁, hR₂, ?_⟩
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := hcode ε hε
  obtain ⟨K₁, hK₁⟩ := blockCount_eventually hR₁ hS₁ h₁
  obtain ⟨K₂, hK₂⟩ := blockCount_eventually hR₂ hS₂ h₂
  let K := max n₀ (max K₁ K₂)
  refine ⟨K * (B + 1), fun N hN => ?_⟩
  let n := N / (B + 1)
  have hB : 0 < B + 1 := Nat.succ_pos _
  have hn : K ≤ n := (Nat.le_div_iff_mul_le hB).2 hN
  have hNlt : N < (n + 1) * (B + 1) := (Nat.div_lt_iff_lt_mul hB).1 (Nat.lt_succ_self n)
  have hn₁ : K₁ ≤ n := ((le_max_left _ _).trans (le_max_right n₀ _)).trans hn
  have hn₂ : K₂ ≤ n := ((le_max_right _ _).trans (le_max_right n₀ _)).trans hn
  obtain ⟨c, hc⟩ := hn₀ n ((le_max_left _ _).trans hn)
  have hlen : (B + 1) * n ≤ N := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self N (B + 1)
  let d := c.pad (N - (B + 1) * n)
  let e := (show (B + 1) * n + (N - (B + 1) * n) = N by omega) ▸ d
  have he : e.avgError W ≤ ε := by
    dsimp only [e, d]
    rwa [changeLength_error, pad_avgError]
  obtain ⟨c', hc'⟩ := exists_restrict_avgError_le (messageCount_pos N R₁) (messageCount_pos N R₂)
    (hK₁ n hn₁ N hNlt) (hK₂ n hn₂ N hNlt) e W
  exact ⟨c', hc'.trans he⟩

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.achievable_of_repeated_payloads
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
