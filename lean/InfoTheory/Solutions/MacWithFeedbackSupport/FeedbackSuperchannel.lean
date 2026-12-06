import InfoTheory.Solutions.MacWithFeedbackSupport.FeedbackSubcodes
import InfoTheory.Solutions.MacWithFeedbackSupport.StrategyLaw

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open Set
open InfoTheory.Problems.MacWithFeedback (coverLeungKLetterRegion)

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

namespace FeedbackCode

/-- Append a prescribed number of idle uses. -/
noncomputable def pad [Nonempty X₁] [Nonempty X₂] {n M₁ M₂ : ℕ}
    (c : FeedbackCode n M₁ M₂ X₁ X₂ Y) (extra : ℕ) :
    FeedbackCode (n + extra) M₁ M₂ X₁ X₂ Y :=
  match extra with
  | 0 => c
  | j + 1 => (c.pad j).padOne

theorem pad_avgError [Nonempty X₁] [Nonempty X₂] {n M₁ M₂ : ℕ}
    (c : FeedbackCode n M₁ M₂ X₁ X₂ Y) (W : MACChannel X₁ X₂ Y) (extra : ℕ) :
    (c.pad extra).avgError W = c.avgError W := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
    change (c.pad extra).padOne.avgError W = _
    rwa [padOne_avgError]

theorem messageCount_le {n m : ℕ} {R S : ℝ} (h : (n : ℝ) * R ≤ (m : ℝ) * S) :
    messageCount n R ≤ messageCount m S :=
  max_le_max le_rfl (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num) h))

private theorem avgError_cast_length {n m M₁ M₂ : ℕ} (h : n = m)
    (c : FeedbackCode n M₁ M₂ X₁ X₂ Y) (W : MACChannel X₁ X₂ Y) :
    (h ▸ c).avgError W = c.avgError W := by
  subst m
  rfl

end FeedbackCode

open Classical in
/-- Any rate strictly inside a uniform contraction of an achievable superchannel
rate pair can be transmitted at every sufficiently large physical blocklength. -/
theorem achievable_strategy_contraction [Nonempty X₁] [Nonempty X₂]
    {k : ℕ} (hk : 0 < k) (W : MACChannel X₁ X₂ Y) {r₁ r₂ σ : ℝ}
    (hσ : σ ∈ Ioo 0 1) (hr : IsMACFeedbackAchievable (strategyChannel W k) r₁ r₂) :
    IsMACFeedbackAchievable W (σ * (r₁ / k)) (σ * (r₂ / k)) := by
  rw [FeedbackCode.achievable_iff] at hr ⊢
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hσ' : 0 < 1 - σ := sub_pos.mpr hσ.2
  obtain ⟨B, hB⟩ := exists_nat_gt (σ / (1 - σ))
  refine ⟨mul_nonneg hσ.1.le (div_nonneg hr.1 hkR.le), mul_nonneg hσ.1.le (div_nonneg hr.2.1 hkR.le), ?_⟩
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := hr.2.2 ε hε
  refine ⟨max n₀ B * k, fun N hN => ?_⟩
  let n := N / k
  have hn : max n₀ B ≤ n := (Nat.le_div_iff_mul_le hk).2 hN
  obtain ⟨c, hc⟩ := hn₀ n ((le_max_left _ _).trans hn)
  have hB' : (B : ℝ) ≤ n := by exact_mod_cast (le_max_right n₀ B).trans hn
  have hcontract : σ * ((n : ℝ) + 1) ≤ n := by
    have h₁ := (div_lt_iff₀ hσ').1 hB
    have h₂ := mul_le_mul_of_nonneg_right hB' hσ'.le
    linarith
  have hNlt : N < (n + 1) * k := by
    rw [← Nat.div_lt_iff_lt_mul hk]
    exact Nat.lt_succ_self _
  have hscaled : (N : ℝ) * (σ / k) ≤ n := by
    have h := (div_lt_iff₀ hkR).2 (by
      exact_mod_cast hNlt : (N : ℝ) < ((n : ℝ) + 1) * k)
    calc
      _ = σ * ((N : ℝ) / k) := by ring
      _ ≤ σ * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left h.le hσ.1.le
      _ ≤ _ := hcontract
  have hcount (r : ℝ) (hr : 0 ≤ r) :
      FeedbackCode.messageCount N (σ * (r / k)) ≤ FeedbackCode.messageCount n r := by
    apply FeedbackCode.messageCount_le
    calc
      _ = ((N : ℝ) * (σ / k)) * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hscaled hr
  have hnk : n * k ≤ N := Nat.div_mul_le_self N k
  let cp := c.flatten.pad (N - n * k)
  let d := (show n * k + (N - n * k) = N by omega) ▸ cp
  have hd : d.avgError W ≤ ε := by
    dsimp only [d, cp]
    rw [FeedbackCode.avgError_cast_length, FeedbackCode.pad_avgError, FeedbackCode.flatten_avgError]
    exact hc
  obtain ⟨e, he⟩ := FeedbackCode.exists_restrict_avgError_le
    (FeedbackCode.messageCount_pos _ _) (FeedbackCode.messageCount_pos _ _)
    (hcount r₁ hr.1) (hcount r₂ hr.2.1) d W
  exact ⟨e, he.trans hd⟩

open Classical in
/-- Scaling an operational rate pair of a strategy superchannel by its blocklength
gives an operational rate pair of the original channel. -/
theorem strategy_capacity_scaled [Nonempty X₁] [Nonempty X₂] {k : ℕ} (hk : 0 < k)
    (W : MACChannel X₁ X₂ Y) {r : ℝ × ℝ}
    (hr : r ∈ macFeedbackCapacityRegion (strategyChannel W k)) :
    (r.1 / k, r.2 / k) ∈ macFeedbackCapacityRegion W := by
  let f : ℝ × ℝ → ℝ × ℝ := fun r => (r.1 / k, r.2 / k)
  have hf : Continuous f := (continuous_fst.div_const _).prodMk (continuous_snd.div_const _)
  apply closure_minimal (t := f ⁻¹' macFeedbackCapacityRegion W) _ (isClosed_closure.preimage hf) hr
  intro p hp
  let g : ℝ → ℝ × ℝ := fun σ => (σ * (p.1 / k), σ * (p.2 / k))
  have hg : Continuous g := (continuous_id.mul_const _).prodMk (continuous_id.mul_const _)
  have hσ : (1 : ℝ) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo (by norm_num)]
    exact ⟨by norm_num, le_rfl⟩
  have hsub : Ioo (0 : ℝ) 1 ⊆ g ⁻¹' macFeedbackCapacityRegion W := by
    intro σ h
    exact subset_closure (achievable_strategy_contraction hk W h hp)
  have hmem : (1 : ℝ) ∈ g ⁻¹' macFeedbackCapacityRegion W :=
    closure_minimal hsub (isClosed_closure.preimage hg) hσ
  simpa [g, f] using hmem

open Classical in
/-- Before the operational lifting step, a strategy rate pair becomes a Cover–Leung
rate pair of the strategy channel by measuring rates per super-symbol. -/
theorem strategy_region_scaled {k : ℕ} (hk : 0 < k) (W : MACChannel X₁ X₂ Y)
    {r : ℝ × ℝ} (hr : r ∈ coverLeungKLetterRegion k W) :
    ((k : ℝ) * r.1, (k : ℝ) * r.2) ∈ coverLeungRegion (strategyChannel W k) := by
  rw [region_eq_strategyLaw] at hr
  let f : ℝ × ℝ → ℝ × ℝ := fun r => ((k : ℝ) * r.1, (k : ℝ) * r.2)
  have hf : Continuous f := (continuous_fst.const_mul _).prodMk (continuous_snd.const_mul _)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  apply closure_minimal (t := f ⁻¹' coverLeungRegion (strategyChannel W k)) _
    (isClosed_closure.preimage hf) hr
  rintro p ⟨h₁, h₂, u, P, P₁, P₂, b₁, b₂, b₁₂⟩
  apply subset_closure
  refine ⟨mul_nonneg hkR.le h₁, mul_nonneg hkR.le h₂, u, P, P₁, P₂, ?_, ?_, ?_⟩
  all_goals
    try rw [← mul_add]
    have scaled {a b : ℝ} (h : a ≤ (1 / (k : ℝ)) * b) : (k : ℝ) * a ≤ b := by
      rw [mul_comm]
      exact (le_div_iff₀ hkR).mp (by simpa [one_div, div_eq_mul_inv, mul_comm] using h)
  · exact scaled b₁
  · exact scaled b₂
  · exact scaled b₁₂

open Classical in
/-- One-letter Cover–Leung achievability on a strategy superchannel yields the
operational inclusion at that horizon for the original channel. -/
theorem strategy_region_achievable_of_superchannel [Nonempty X₁] [Nonempty X₂]
    {k : ℕ} (hk : 0 < k) (W : MACChannel X₁ X₂ Y)
    (h : coverLeungRegion (strategyChannel W k) ⊆ macFeedbackCapacityRegion (strategyChannel W k)) :
    coverLeungKLetterRegion k W ⊆ macFeedbackCapacityRegion W := by
  intro r hr
  have hm := strategy_capacity_scaled hk W (h (strategy_region_scaled hk W hr))
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simpa only [mul_comm (k : ℝ), mul_div_cancel_right₀ _ hk', Prod.eta] using hm


end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.strategy_capacity_scaled,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.strategy_region_scaled,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.strategy_region_achievable_of_superchannel] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
