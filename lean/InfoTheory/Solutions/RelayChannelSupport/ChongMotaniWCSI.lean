import InfoTheory.Solutions.RelayChannelSupport.ChongMotaniDefs
import InfoTheory.Solutions.RelayChannelSupport.ChongMotaniInequalities
import InfoTheory.Solutions.RelayChannelSupport.ChongMotaniChannelK
import InfoTheory.Problems.RelayWithoutDelay
import InfoTheory.Bridge.ChannelAchievability

/-!
# Unconditional Strict Suboptimality of Chong–Motani (2011) Theorem 2 via `W_CSI(ε, 6)`

We formalize a complete, kernel-checked, unconditional proof that the Chong–Motani (2011)
Theorem 2 single-letter rate is strictly smaller than operational relay capacity — even on a
strictly causal discrete memoryless relay channel **with zero relay self-feedback** — using
ONLY Shannon's 1948 point-to-point random coding bound (`InfoTheory.Bridge.dmc_random_coding_bound`)
and elementary calculus (zero branch-and-bound, zero interval arithmetic, zero Chong–Motani
achievability axiom):

1. **Exact operational equivalence** (`rwdCapacity_eq_relayCapacity_lift`):
   for every factorized DM-RC without delay `(W₁, W₂)`, lifting to the strictly causal Shannon-strategy
   relay channel `liftRWD W₁ W₂` preserves operational achievability identically (`rwdCapacity W₁ W₂ =
   relayCapacity (liftRWD W₁ W₂)`) and has zero relay self-feedback (`liftRWD_zero_self_feedback`).
2. **General 2-use deterministic relay achievability** (`twoUseDMC_mutualInfo_div_two_le_relayCapacity`):
   fixing any deterministic 2-use causal relay `(f₁, f₂)` turns 2 uses of `(W₁, W₂)` into a
   memoryless point-to-point DMC `twoUseDMC W₁ W₂ f₁ f₂`; by `dmc_random_coding_bound`,
   `(twoUseDMC W₁ W₂ f₁ f₂).mutualInfo P / 2 ≤ rwdCapacity W₁ W₂ = relayCapacity (liftRWD W₁ W₂)`
   for every input distribution `P`.
3. **Exact symbolic Chong–Motani upper bound on `W_CSI(ε, k)`** (`chongMotaniRate_liftWCSI_le`):
   for every `ε ∈ [4/5, 1]` and `k > 0`, using our universal independent-Bernoulli sum-entropy bound
   `indep_bernoulli_sum_entropy_le`,
   `chongMotaniRate (liftWCSI ε hε0 hε1 k hk) ≤ (1 - ε) * log2 3 + (3 / 2) * ε`.
4. **Analytic perturbation on `W_CSI(ε, 6)`** (`chongMotaniRate_lt_relayCapacity_liftWCSI`):
   the 1-line deterministic 2-use override `(overrideF1, overrideF2)` with anti-correlated source bits
   `P_B(δ)` yields exact per-use rate `R_override ε δ` satisfying
   `R_override ε 0 = (1 - ε) * log2 3 + (3 / 2) * ε` and
   `HasDerivAt (R_override ε) (ε * (1 - ε) / 3) 0`.
   For every `ε ∈ [4/5, 1)`, this gives `δ ∈ (0, 1/4)` with
   `chongMotaniRate (liftWCSI ε ...) < R_override ε δ ≤ relayCapacity (liftWCSI ε ...)`.
5. **Unconditional strict suboptimality on standard `Fin`-indexed DM relay channels**
   (`exists_chongMotaniRate_lt_relayCapacity`, `not_forall_relayCapacity_eq_chongMotaniRate`,
   and the identical theorems for `chongMotaniOrigRate`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.RelayChannel
open InfoTheory.Problems.RelayWithoutDelay
open InfoTheory.Solutions.RelayChannelSupport.ChongMotani

namespace InfoTheory.Solutions.RelayChannelSupport.ChongMotani

/-! ### 1. Lifting Factorized DM-RCs Without Delay & Exact Operational Equivalence -/

/-- Shannon-strategy lifting of a factorized DM-RC without delay `(W₁, W₂)` to a strictly causal
    DM relay channel with relay input alphabet `Y₁ → X₁`. -/
noncomputable def liftRWD {X X₁ Y₁ Y : Type*}
    [Fintype X] [Fintype X₁] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y]
    (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y) :
    RelayChannel X (Y₁ → X₁) Y Y₁ where
  trans xf yy₁ := W₁.trans xf.1 yy₁.2 * W₂.trans (xf.1, xf.2 yy₁.2, yy₁.2) yy₁.1
  nonneg xf yy₁ := mul_nonneg (W₁.nonneg _ _) (W₂.nonneg _ _)
  sum_one xf := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, W₂.sum_one, mul_one]
    exact W₁.sum_one xf.1

/-- Zero relay self-feedback: the relay observation marginal `p(y₁ | x, t)` of `liftRWD W₁ W₂`
    equals `W₁(y₁ | x)`, strictly independent of the relay strategy `t`. -/
theorem liftRWD_zero_self_feedback {X X₁ Y₁ Y : Type*}
    [Fintype X] [Fintype X₁] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y]
    (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y)
    (x : X) (t : Y₁ → X₁) (y₁ : Y₁) :
    (∑ y : Y, (liftRWD W₁ W₂).trans (x, t) (y, y₁)) = W₁.trans x y₁ := by
  simp only [liftRWD, ← Finset.mul_sum, W₂.sum_one, mul_one]

/-- Convert an instantaneous `RwdRelay` into a strictly causal Shannon-strategy relay. -/
def rwdToCausal {n : ℕ} {Y₁ X₁ : Type*} (relay : RwdRelay n Y₁ X₁) :
    ∀ i : Fin n, (Fin i.1 → Y₁) → (Y₁ → X₁) :=
  fun i past y₁ => relay i (fun j => if h : j.1 < i.1 then past ⟨j.1, h⟩ else y₁)

/-- Convert a strictly causal Shannon-strategy relay into an instantaneous `RwdRelay`. -/
def causalToRwd {n : ℕ} {Y₁ X₁ : Type*}
    (relay : ∀ i : Fin n, (Fin i.1 → Y₁) → (Y₁ → X₁)) :
    RwdRelay n Y₁ X₁ :=
  fun i hist =>
    relay i (fun j => hist ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self i.1)⟩)
      (hist ⟨i.1, Nat.lt_succ_self i.1⟩)

private lemma rwdJointProb_eq_liftProd {X X₁ Y₁ Y : Type*}
    [Fintype X] [Fintype X₁] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y]
    (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y) {n : ℕ}
    (x : Fin n → X) (relay : RwdRelay n Y₁ X₁)
    (y₁ : Fin n → Y₁) (y : Fin n → Y) :
    rwdJointProb W₁ W₂ x relay y₁ y =
      ∏ i : Fin n,
        (liftRWD W₁ W₂).trans (x i, rwdToCausal relay i (fun j => y₁ ⟨j.1, Nat.lt_trans j.2 i.2⟩))
          (y i, y₁ i) := by
  unfold rwdJointProb liftRWD rwdToCausal
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only
  congr 3
  congr 1
  congr 1
  funext j
  by_cases h : j.1 < i.1
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]
    have hEq : (⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩ : Fin n) = i := by
      ext; dsimp only; omega
    rw [hEq]

/-- Exact operational equivalence between a factorized DM-RC without delay `(W₁, W₂)` and its
    strictly causal Shannon-strategy lift `liftRWD W₁ W₂`. -/
theorem isRwdAchievable_iff_isRelayAchievable_lift {X X₁ Y₁ Y : Type*}
    [Fintype X] [Fintype X₁] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y]
    (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y) (R : ℝ) :
    IsRwdAchievable W₁ W₂ R ↔ IsRelayAchievable (liftRWD W₁ W₂) R := by
  constructor
  · rintro ⟨hR0, hach⟩
    refine ⟨hR0, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hach ε hε
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨enc, relay, dec, herr⟩ := hN n hn
    refine ⟨enc, rwdToCausal relay, dec, ?_⟩
    have hM : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) ≠ 0 :=
      Nat.ne_of_gt (lt_of_lt_of_le Nat.one_pos (Nat.le_max_left 1 _))
    unfold rwdAvgError at herr
    rw [ite_eq_right hM] at herr
    refine le_trans ?_ herr
    apply le_of_eq
    congr 1
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun yr _ =>
      Finset.sum_congr rfl fun y _ => ?_
    exact if_congr Iff.rfl (rwdJointProb_eq_liftProd W₁ W₂ (enc m) relay yr y).symm rfl
  · rintro ⟨hR0, hach⟩
    refine ⟨hR0, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hach ε hε
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨enc, relay, dec, herr⟩ := hN n hn
    refine ⟨enc, causalToRwd relay, dec, ?_⟩
    have hM : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) ≠ 0 :=
      Nat.ne_of_gt (lt_of_lt_of_le Nat.one_pos (Nat.le_max_left 1 _))
    unfold rwdAvgError
    rw [ite_eq_right hM]
    exact herr

/-- Exact capacity identity `rwdCapacity W₁ W₂ = relayCapacity (liftRWD W₁ W₂)`. -/
theorem rwdCapacity_eq_relayCapacity_lift {X X₁ Y₁ Y : Type*}
    [Fintype X] [Fintype X₁] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y]
    (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y) :
    rwdCapacity W₁ W₂ = relayCapacity (liftRWD W₁ W₂) := by
  unfold rwdCapacity relayCapacity
  congr 1
  ext R
  exact isRwdAchievable_iff_isRelayAchievable_lift W₁ W₂ R

/-! ### 2. General 2-Use Deterministic Relay Strategy → Effective DMC & Shannon Achievability -/

/-- Effective memoryless point-to-point DMC induced by two consecutive uses of `(W₁, W₂)` under
    the deterministic causal instantaneous relay `(f₁, f₂)`. -/
noncomputable def twoUseDMC {X X₁ Y₁ Y : Type*}
    [Fintype X] [Fintype X₁] [Fintype Y₁] [Fintype Y]
    (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y)
    (f₁ : Y₁ → X₁) (f₂ : Y₁ → Y₁ → X₁) : DMC (X × X) (Y × Y) where
  trans xx yy :=
    ∑ s₁ : Y₁, ∑ s₂ : Y₁,
      (W₁.trans xx.1 s₁ * W₂.trans (xx.1, f₁ s₁, s₁) yy.1) *
      (W₁.trans xx.2 s₂ * W₂.trans (xx.2, f₂ s₁ s₂, s₂) yy.2)
  nonneg xx yy := Finset.sum_nonneg fun s₁ _ => Finset.sum_nonneg fun s₂ _ =>
    mul_nonneg (mul_nonneg (W₁.nonneg _ _) (W₂.nonneg _ _))
               (mul_nonneg (W₁.nonneg _ _) (W₂.nonneg _ _))
  sum_one xx := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ y₁ : Y, (∑ y₂ : Y, ∑ s₁ : Y₁, ∑ s₂ : Y₁,
        (W₁.trans xx.1 s₁ * W₂.trans (xx.1, f₁ s₁, s₁) y₁) *
        (W₁.trans xx.2 s₂ * W₂.trans (xx.2, f₂ s₁ s₂, s₂) y₂)) =
        ∑ s₁ : Y₁, ∑ s₂ : Y₁, (W₁.trans xx.1 s₁ * W₂.trans (xx.1, f₁ s₁, s₁) y₁) * W₁.trans xx.2 s₂ := by
      intro y₁
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      simp_rw [← mul_assoc, ← Finset.mul_sum, W₂.sum_one, mul_one]
    simp_rw [h1]
    rw [Finset.sum_comm]
    trans ∑ s₁ : Y₁, W₁.trans xx.1 s₁
    · refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.sum_comm]
      trans ∑ s₂ : Y₁, (W₁.trans xx.1 s₁ * ∑ y₁ : Y, W₂.trans (xx.1, f₁ s₁, s₁) y₁) * W₁.trans xx.2 s₂
      · refine Finset.sum_congr rfl fun s₂ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      · simp_rw [W₂.sum_one, mul_one, ← Finset.mul_sum, W₁.sum_one, mul_one]
    · exact W₁.sum_one xx.1

/-- Split `Fin n` (with `2 * k ≤ n`) into `Fin k × Fin 2` plus tail `Fin (n - 2 * k)`. -/
private def splitBlocks2Equiv (n k : ℕ) (h : 2 * k ≤ n) :
    Fin n ≃ (Fin k × Fin 2) ⊕ Fin (n - 2 * k) where
  toFun i :=
    if hi : i.val < 2 * k then
      Sum.inl (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
    else
      Sum.inr ⟨i.val - 2 * k, by omega⟩
  invFun s := match s with
    | Sum.inl (t, j) => ⟨2 * t.val + j.val, by omega⟩
    | Sum.inr r => ⟨2 * k + r.val, by omega⟩
  left_inv i := by
    by_cases hi : i.val < 2 * k
    · simp only [hi, ↓reduceDIte]; ext; dsimp only; omega
    · simp only [hi, ↓reduceDIte]; ext; dsimp only; omega
  right_inv s := by
    cases s with
    | inl tj =>
      rcases tj with ⟨t, j⟩
      have hlt : 2 * t.val + j.val < 2 * k := by omega
      simp only [hlt, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq]
      constructor <;> (ext; dsimp only; omega)
    | inr r =>
      have hge : ¬ (2 * k + r.val < 2 * k) := by omega
      simp only [hge, ↓reduceDIte, Sum.inr.injEq]
      ext; dsimp only; omega

private def fin2ProdEquiv (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun f := (f 0, f 1)
  invFun p j := if j.val = 0 then p.1 else p.2
  left_inv f := funext fun j => by fin_cases j <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; rfl

private def splitFun2Equiv (n k : ℕ) (h : 2 * k ≤ n) (α : Type*) :
    (Fin n → α) ≃ (Fin k → α × α) × (Fin (n - 2 * k) → α) :=
  ((Equiv.arrowCongr (splitBlocks2Equiv n k h) (Equiv.refl α)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (Equiv.prodCongr
      ((Equiv.curry (Fin k) (Fin 2) α).trans (Equiv.arrowCongr (Equiv.refl _) (fin2ProdEquiv α)))
      (Equiv.refl _))

/-- Lifting any blocklength-`k` point-to-point code on `twoUseDMC W₁ W₂ f₁ f₂` to a blocklength-`n`
    instantaneous relay code on `(W₁, W₂)` whenever `2 * k ≤ n`, preserving average error exactly. -/
lemma lift_twoUse_code {X X₁ Y₁ Y : Type*}
    [Fintype X] [Fintype X₁] [Fintype Y₁] [Fintype Y] [DecidableEq Y]
    [Nonempty X] [Nonempty X₁]
    (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y)
    (f₁ : Y₁ → X₁) (f₂ : Y₁ → Y₁ → X₁)
    {n k M : ℕ} (hkn : 2 * k ≤ n) (hM : 0 < M)
    (enc' : Fin M → Fin k → X × X) (dec' : (Fin k → Y × Y) → Fin M) :
    ∃ (enc : Fin M → Fin n → X) (relay : RwdRelay n Y₁ X₁) (dec : (Fin n → Y) → Fin M),
      rwdAvgError W₁ W₂ enc relay dec = dmcAvgError (twoUseDMC W₁ W₂ f₁ f₂) k M enc' dec' := by
  classical
  let x₀ : X := Classical.arbitrary X
  let r₀ : X₁ := Classical.arbitrary X₁
  let enc : Fin M → Fin n → X := fun m i =>
    if hi : i.val < 2 * k then
      if i.val % 2 = 0 then (enc' m ⟨i.val / 2, by omega⟩).1
      else (enc' m ⟨i.val / 2, by omega⟩).2
    else x₀
  let relay : RwdRelay n Y₁ X₁ := fun i hist =>
    if hi : i.val < 2 * k then
      if hmod : i.val % 2 = 0 then
        f₁ (hist ⟨i.val, Nat.lt_succ_self i.val⟩)
      else
        f₂ (hist ⟨i.val - 1, by omega⟩) (hist ⟨i.val, Nat.lt_succ_self i.val⟩)
    else r₀
  let dec : (Fin n → Y) → Fin M := fun y =>
    dec' (fun t : Fin k => (y ⟨2 * t.val, by omega⟩, y ⟨2 * t.val + 1, by omega⟩))
  refine ⟨enc, relay, dec, ?_⟩
  unfold rwdAvgError dmcAvgError
  rw [ite_eq_right hM.ne', ite_eq_right hM.ne']
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  -- Reindex `(y₁, y)` via `splitFun2Equiv`!
  have hfact : ∀ (y₁ : Fin n → Y₁) (y : Fin n → Y),
      let s := splitFun2Equiv n k hkn Y₁ y₁
      let u := splitFun2Equiv n k hkn Y y
      rwdJointProb W₁ W₂ (enc m) relay y₁ y =
        (∏ t : Fin k,
          (W₁.trans (enc' m t).1 (s.1 t).1 * W₂.trans ((enc' m t).1, f₁ (s.1 t).1, (s.1 t).1) (u.1 t).1) *
          (W₁.trans (enc' m t).2 (s.1 t).2 * W₂.trans ((enc' m t).2, f₂ (s.1 t).1 (s.1 t).2, (s.1 t).2) (u.1 t).2)) *
        (∏ r : Fin (n - 2 * k),
          W₁.trans x₀ (s.2 r) * W₂.trans (x₀, r₀, s.2 r) (u.2 r)) := by
    intro y₁ y
    dsimp only
    unfold rwdJointProb
    rw [← Equiv.prod_comp (splitBlocks2Equiv n k hkn).symm]
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
    congr 1
    · refine Finset.prod_congr rfl fun t _ => ?_
      rw [Fin.prod_univ_two]
      have h0 : 2 * t.val + 0 < 2 * k := by omega
      have h1 : 2 * t.val + 1 < 2 * k := by omega
      have hdiv0 : (⟨(2 * t.val + 0) / 2, by omega⟩ : Fin k) = t := by ext; dsimp only; omega
      have hdiv1 : (⟨(2 * t.val + 1) / 2, by omega⟩ : Fin k) = t := by ext; dsimp only; omega
      have hmod0 : (2 * t.val + 0) % 2 = 0 := by omega
      have hmod1 : (2 * t.val + 1) % 2 ≠ 0 := by omega
      have henc0 : enc m ⟨2 * t.val + 0, by omega⟩ = (enc' m t).1 := by
        dsimp only [enc]; rw [dite_eq_left h0, ite_eq_left hmod0, hdiv0]
      have henc1 : enc m ⟨2 * t.val + 1, by omega⟩ = (enc' m t).2 := by
        dsimp only [enc]; rw [dite_eq_left h1, ite_eq_right hmod1, hdiv1]
      have hrel0 : relay ⟨2 * t.val + 0, by omega⟩
          (fun j => y₁ ⟨j.val, Nat.lt_of_lt_of_le j.2 (by omega)⟩) =
          f₁ ((splitFun2Equiv n k hkn Y₁ y₁).1 t).1 := by
        dsimp only [relay]; rw [dite_eq_left h0, dite_eq_left hmod0]; rfl
      have hrel1 : relay ⟨2 * t.val + 1, by omega⟩
          (fun j => y₁ ⟨j.val, Nat.lt_of_lt_of_le j.2 (by omega)⟩) =
          f₂ ((splitFun2Equiv n k hkn Y₁ y₁).1 t).1 ((splitFun2Equiv n k hkn Y₁ y₁).1 t).2 := by
        dsimp only [relay]; rw [dite_eq_left h1, dite_eq_right hmod1]
        rfl
      change (W₁.trans (enc m ⟨2 * t.val + 0, by omega⟩) (y₁ ⟨2 * t.val + 0, by omega⟩) *
          W₂.trans (enc m ⟨2 * t.val + 0, by omega⟩,
            relay ⟨2 * t.val + 0, by omega⟩ (fun j => y₁ ⟨j.val, Nat.lt_of_lt_of_le j.2 (by omega)⟩),
            y₁ ⟨2 * t.val + 0, by omega⟩) (y ⟨2 * t.val + 0, by omega⟩)) *
        (W₁.trans (enc m ⟨2 * t.val + 1, by omega⟩) (y₁ ⟨2 * t.val + 1, by omega⟩) *
          W₂.trans (enc m ⟨2 * t.val + 1, by omega⟩,
            relay ⟨2 * t.val + 1, by omega⟩ (fun j => y₁ ⟨j.val, Nat.lt_of_lt_of_le j.2 (by omega)⟩),
            y₁ ⟨2 * t.val + 1, by omega⟩) (y ⟨2 * t.val + 1, by omega⟩)) = _
      rw [henc0, henc1, hrel0, hrel1]
      rfl
    · refine Finset.prod_congr rfl fun r _ => ?_
      have hge : ¬ (2 * k + r.val < 2 * k) := by omega
      have hencr : enc m ⟨2 * k + r.val, by omega⟩ = x₀ := by
        dsimp only [enc]; rw [dite_eq_right hge]
      have hrelr : relay ⟨2 * k + r.val, by omega⟩
          (fun j => y₁ ⟨j.val, Nat.lt_of_lt_of_le j.2 (by omega)⟩) = r₀ := by
        dsimp only [relay]; rw [dite_eq_right hge]
      change W₁.trans (enc m ⟨2 * k + r.val, by omega⟩) (y₁ ⟨2 * k + r.val, by omega⟩) *
        W₂.trans (enc m ⟨2 * k + r.val, by omega⟩,
          relay ⟨2 * k + r.val, by omega⟩ (fun j => y₁ ⟨j.val, Nat.lt_of_lt_of_le j.2 (by omega)⟩),
          y₁ ⟨2 * k + r.val, by omega⟩) (y ⟨2 * k + r.val, by omega⟩) = _
      rw [hencr, hrelr]
      rfl
  -- Swap sums and apply `splitFun2Equiv`.
  rw [Finset.sum_comm]
  rw [← Equiv.sum_comp (splitFun2Equiv n k hkn Y).symm]
  simp_rw [← Equiv.sum_comp (splitFun2Equiv n k hkn Y₁).symm]
  have hrew : ∀ (u : (Fin k → Y × Y) × (Fin (n - 2 * k) → Y))
      (s : (Fin k → Y₁ × Y₁) × (Fin (n - 2 * k) → Y₁)),
      (if dec ((splitFun2Equiv n k hkn Y).symm u) ≠ m then
        rwdJointProb W₁ W₂ (enc m) relay ((splitFun2Equiv n k hkn Y₁).symm s) ((splitFun2Equiv n k hkn Y).symm u)
       else 0) =
      if dec' u.1 ≠ m then
        (∏ t : Fin k,
          (W₁.trans (enc' m t).1 (s.1 t).1 * W₂.trans ((enc' m t).1, f₁ (s.1 t).1, (s.1 t).1) (u.1 t).1) *
          (W₁.trans (enc' m t).2 (s.1 t).2 * W₂.trans ((enc' m t).2, f₂ (s.1 t).1 (s.1 t).2, (s.1 t).2) (u.1 t).2)) *
        (∏ r : Fin (n - 2 * k),
          W₁.trans x₀ (s.2 r) * W₂.trans (x₀, r₀, s.2 r) (u.2 r))
      else 0 := fun u s => by
    have hdec : dec ((splitFun2Equiv n k hkn Y).symm u) = dec' u.1 := by
      change dec' ((splitFun2Equiv n k hkn Y) ((splitFun2Equiv n k hkn Y).symm u)).1 = dec' u.1
      rw [Equiv.apply_symm_apply]
    have hf := hfact ((splitFun2Equiv n k hkn Y₁).symm s) ((splitFun2Equiv n k hkn Y).symm u)
    dsimp only at hf
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hf
    rw [hdec, hf]
  simp_rw [hrew]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  -- Collapse the tail sums `∑ ut, ∑ st, ∏ r, W₁ x₀ (st r) * W₂ (x₀, r₀, st r) (ut r) = 1`!
  have htail : ∀ (ub : Fin k → Y × Y) (sb : Fin k → Y₁ × Y₁),
      (∑ ut : Fin (n - 2 * k) → Y, ∑ st : Fin (n - 2 * k) → Y₁,
        (if dec' ub ≠ m then
          (∏ t : Fin k,
            (W₁.trans (enc' m t).1 (sb t).1 * W₂.trans ((enc' m t).1, f₁ (sb t).1, (sb t).1) (ub t).1) *
            (W₁.trans (enc' m t).2 (sb t).2 * W₂.trans ((enc' m t).2, f₂ (sb t).1 (sb t).2, (sb t).2) (ub t).2)) *
          (∏ r : Fin (n - 2 * k), W₁.trans x₀ (st r) * W₂.trans (x₀, r₀, st r) (ut r))
         else 0)) =
      if dec' ub ≠ m then
        ∏ t : Fin k,
          (W₁.trans (enc' m t).1 (sb t).1 * W₂.trans ((enc' m t).1, f₁ (sb t).1, (sb t).1) (ub t).1) *
          (W₁.trans (enc' m t).2 (sb t).2 * W₂.trans ((enc' m t).2, f₂ (sb t).1 (sb t).2, (sb t).2) (ub t).2)
      else 0 := by
    intro ub sb
    by_cases hne : dec' ub ≠ m
    · simp only [ite_eq_left hne, ← Finset.mul_sum]
      have htail1 : ∑ ut : Fin (n - 2 * k) → Y, ∑ st : Fin (n - 2 * k) → Y₁,
          ∏ r : Fin (n - 2 * k), W₁.trans x₀ (st r) * W₂.trans (x₀, r₀, st r) (ut r) = 1 := by
        rw [Finset.sum_comm]
        have h1 : ∀ st : Fin (n - 2 * k) → Y₁,
            (∑ ut : Fin (n - 2 * k) → Y,
              ∏ r : Fin (n - 2 * k), W₁.trans x₀ (st r) * W₂.trans (x₀, r₀, st r) (ut r)) =
            ∏ r : Fin (n - 2 * k), W₁.trans x₀ (st r) := fun st => by
          rw [← Fintype.prod_sum (fun r y => W₁.trans x₀ (st r) * W₂.trans (x₀, r₀, st r) y)]
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [← Finset.mul_sum, W₂.sum_one, mul_one]
        simp_rw [h1]
        rw [← Fintype.prod_sum (fun (_ : Fin (n - 2 * k)) y₁ => W₁.trans x₀ y₁)]
        exact Finset.prod_eq_one fun _ _ => W₁.sum_one x₀
      rw [htail1, mul_one]
    · simp only [ite_eq_right hne, Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun ub _ => ?_
  trans ∑ sb : Fin k → Y₁ × Y₁, ∑ ut : Fin (n - 2 * k) → Y, ∑ st : Fin (n - 2 * k) → Y₁,
      if dec' ub ≠ m then
        (∏ t : Fin k,
          (W₁.trans (enc' m t).1 (sb t).1 * W₂.trans ((enc' m t).1, f₁ (sb t).1, (sb t).1) (ub t).1) *
          (W₁.trans (enc' m t).2 (sb t).2 * W₂.trans ((enc' m t).2, f₂ (sb t).1 (sb t).2, (sb t).2) (ub t).2)) *
        (∏ r : Fin (n - 2 * k), W₁.trans x₀ (st r) * W₂.trans (x₀, r₀, st r) (ut r))
      else 0
  · exact Finset.sum_comm
  simp_rw [htail]
  by_cases hne : dec' ub ≠ m
  · simp only [ite_eq_left hne]
    rw [← Fintype.prod_sum (fun t (p : Y₁ × Y₁) =>
      (W₁.trans (enc' m t).1 p.1 * W₂.trans ((enc' m t).1, f₁ p.1, p.1) (ub t).1) *
      (W₁.trans (enc' m t).2 p.2 * W₂.trans ((enc' m t).2, f₂ p.1 p.2, p.2) (ub t).2))]
    unfold DMC.power twoUseDMC
    refine Finset.prod_congr rfl fun t _ => ?_
    exact Fintype.sum_prod_type _
  · simp only [ite_eq_right hne, Finset.sum_const_zero]

/-- Any rate `0 ≤ R < (twoUseDMC W₁ W₂ f₁ f₂).mutualInfo P / 2` is operationally achievable on
    `(W₁, W₂)` (via `InfoTheory.Bridge.dmc_random_coding_bound` alone!). -/
theorem isRwdAchievable_twoUseDMC {X X₁ Y₁ Y : Type*}
    [Fintype X] [Fintype X₁] [Fintype Y₁] [Fintype Y]
    [Nonempty X] [Nonempty X₁]
    (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y)
    (f₁ : Y₁ → X₁) (f₂ : Y₁ → Y₁ → X₁)
    (P : ProbDist (X × X)) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < (twoUseDMC W₁ W₂ f₁ f₂).mutualInfo P / 2) :
    IsRwdAchievable W₁ W₂ R := by
  classical
  set W_eff := twoUseDMC W₁ W₂ f₁ f₂
  refine ⟨hR0, fun δ hδ => ?_⟩
  let ε : ℝ := (W_eff.mutualInfo P - 2 * R) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hδ2 : 0 < δ / 2 := by linarith
  obtain ⟨K₁, hK₁⟩ := joint_aep_prob_tendsto_one (W_eff.joint P) hε hδ2
  let C : ℝ := (2 : ℝ) ^ R * (2 / δ)
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)
  obtain ⟨K₂, hK₂⟩ := exists_nat_ge (log2 C / ε)
  refine ⟨2 * max K₁ K₂, fun n hn => ?_⟩
  dsimp only
  let k : ℕ := n / 2
  have hk_ge_K₁ : K₁ ≤ k := le_trans (le_max_left K₁ K₂) (by dsimp [k]; omega)
  have hk_ge_K₂ : K₂ ≤ k := le_trans (le_max_right K₁ K₂) (by dsimp [k]; omega)
  have h2k_le : 2 * k ≤ n := by dsimp [k]; omega
  have hn_le_2k1 : n ≤ 2 * k + 1 := by dsimp [k]; omega
  let M : ℕ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
  have hM : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  obtain ⟨enc', dec', hbound⟩ := dmc_random_coding_bound W_eff P k M hM ε
  obtain ⟨enc, relay, dec, herr_eq⟩ := lift_twoUse_code W₁ W₂ f₁ f₂ h2k_le hM enc' dec'
  refine ⟨enc, relay, dec, ?_⟩
  rw [herr_eq]
  refine le_trans hbound ?_
  have hterm1 :
      1 - ∑ xy ∈ jointTypicalSet (W_eff.joint P) k ε,
        (jointIidDist (W_eff.joint P) k).pmf xy ≤ δ / 2 := by
    have hprob := hK₁ k hk_ge_K₁; linarith
  have hMsub : ((M - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
    by_cases h1 : M ≤ 1
    · rw [Nat.sub_eq_zero_of_le h1, Nat.cast_zero]
      exact le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
    · push Not at h1
      have hMeq : M = Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) := by
        change max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) = Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))
        rw [max_eq_right]
        by_contra hlt; push Not at hlt
        have hM1 : max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) = 1 :=
          max_eq_left (Nat.le_of_lt_succ (Nat.lt_succ_of_lt hlt))
        change M = 1 at hM1; omega
      have hle_M : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.sub_le M 1)
      have hfloor_le : (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
        rw [hMeq]; exact Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
      linarith
  have hterm2 :
      ((M - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (W_eff.mutualInfo P - 3 * ε))) ≤ δ / 2 := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-((k : ℝ) * (W_eff.mutualInfo P - 3 * ε))) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hnR_le : (n : ℝ) * R ≤ (k : ℝ) * (2 * R) + R := by
      have hn_r : (n : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hn_le_2k1
      nlinarith
    have h2nR : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (2 : ℝ) ^ R * (2 : ℝ) ^ ((k : ℝ) * (2 * R)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hprod :
        (2 : ℝ) ^ ((k : ℝ) * (2 * R)) *
          (2 : ℝ) ^ (-((k : ℝ) * (W_eff.mutualInfo P - 3 * ε))) =
        (2 : ℝ) ^ (-((k : ℝ) * ε)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; dsimp only [ε]; ring
    have hk2 : log2 C / ε ≤ (k : ℝ) := le_trans hK₂ (by exact_mod_cast hk_ge_K₂)
    have hlog_le : Real.log C ≤ (k : ℝ) * ε * Real.log 2 := by
      have h1 : log2 C ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp hk2
      unfold log2 at h1
      exact (div_le_iff₀ (Real.log_pos one_lt_two)).mp h1
    have hexp_le : C ≤ (2 : ℝ) ^ ((k : ℝ) * ε) := by
      calc C = Real.exp (Real.log C) := (Real.exp_log hC).symm
        _ ≤ Real.exp ((k : ℝ) * ε * Real.log 2) := Real.exp_le_exp.mpr hlog_le
        _ = Real.exp (Real.log 2 * ((k : ℝ) * ε)) := by ring_nf
        _ = (2 : ℝ) ^ ((k : ℝ) * ε) := (Real.rpow_def_of_pos (by norm_num) _).symm
    have hneg_le : (2 : ℝ) ^ R * (2 : ℝ) ^ (-((k : ℝ) * ε)) ≤ δ / 2 := by
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (-((k : ℝ) * ε)) := Real.rpow_pos_of_pos (by norm_num) _
      have hmul1 : (2 : ℝ) ^ (-((k : ℝ) * ε)) * (2 : ℝ) ^ ((k : ℝ) * ε) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
      have hmul2 : C * (2 : ℝ) ^ (-((k : ℝ) * ε)) ≤ 1 := by
        calc C * (2 : ℝ) ^ (-((k : ℝ) * ε))
          _ ≤ (2 : ℝ) ^ ((k : ℝ) * ε) * (2 : ℝ) ^ (-((k : ℝ) * ε)) :=
              mul_le_mul_of_nonneg_right hexp_le hpos1.le
          _ = 1 := by rw [mul_comm, hmul1]
      have hmul3 := mul_le_mul_of_nonneg_left hmul2 hδ2.le
      have hsimp : δ / 2 * (C * (2 : ℝ) ^ (-((k : ℝ) * ε))) =
          (2 : ℝ) ^ R * (2 : ℝ) ^ (-((k : ℝ) * ε)) := by
        dsimp only [C]; field_simp [hδ.ne']
      linarith
    calc ((M - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (W_eff.mutualInfo P - 3 * ε)))
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * R) * (2 : ℝ) ^ (-((k : ℝ) * (W_eff.mutualInfo P - 3 * ε))) :=
          mul_le_mul_of_nonneg_right hMsub hpow_pos.le
      _ ≤ ((2 : ℝ) ^ R * (2 : ℝ) ^ ((k : ℝ) * (2 * R))) *
          (2 : ℝ) ^ (-((k : ℝ) * (W_eff.mutualInfo P - 3 * ε))) :=
          mul_le_mul_of_nonneg_right h2nR hpow_pos.le
      _ = (2 : ℝ) ^ R * (2 : ℝ) ^ (-((k : ℝ) * ε)) := by rw [mul_assoc, hprod]
      _ ≤ δ / 2 := hneg_le
  linarith

private lemma isRelayAchievable_zero_of_nonempty {X Xr Y Yr : Type*}
    [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr]
    [Nonempty X] [Nonempty Xr] (W : RelayChannel X Xr Y Yr) :
    IsRelayAchievable W 0 := by
  refine ⟨le_rfl, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  dsimp only
  have hM1 : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0))) = 1 := by simp
  refine ⟨fun _ _ => Classical.arbitrary X, fun _ _ => Classical.arbitrary Xr,
    fun _ => ⟨0, by rw [hM1]; omega⟩, ?_⟩
  have hzero : ∀ m : Fin (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0)))),
      (⟨0, by rw [hM1]; omega⟩ : Fin (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0))))) = m := by
    intro m; ext; dsimp only; have := m.2; omega
  have hsum0 : ∑ m : Fin (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0)))),
      ∑ yr : Fin n → Yr, ∑ y : Fin n → Y,
        (if (⟨0, by rw [hM1]; omega⟩ : Fin _) ≠ m then
          ∏ i : Fin n, W.trans (Classical.arbitrary X, Classical.arbitrary Xr) (y i, yr i)
         else 0) = 0 := by
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun yr _ =>
      Finset.sum_eq_zero fun y _ => by simp [hzero m]
  dsimp only
  rw [hsum0, mul_zero]
  exact hε.le

/-- **General 2-use deterministic relay lower bound on `relayCapacity (liftRWD W₁ W₂)`**. -/
theorem twoUseDMC_mutualInfo_div_two_le_relayCapacity {X X₁ Y₁ Y : Type*}
    [Fintype X] [Fintype X₁] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y]
    [Nonempty X] [Nonempty X₁]
    (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y)
    (f₁ : Y₁ → X₁) (f₂ : Y₁ → Y₁ → X₁)
    (P : ProbDist (X × X)) :
    (twoUseDMC W₁ W₂ f₁ f₂).mutualInfo P / 2 ≤ relayCapacity (liftRWD W₁ W₂) := by
  have : Nonempty (Y₁ → X₁) := ⟨fun _ => Classical.arbitrary X₁⟩
  have hbdd : BddAbove { R : ℝ | IsRelayAchievable (liftRWD W₁ W₂) R } :=
    ⟨relayCutsetBound (liftRWD W₁ W₂), fun R hR => isRelayAchievable_le_cutsetBound _ hR⟩
  have hzero : 0 ≤ relayCapacity (liftRWD W₁ W₂) :=
    le_csSup hbdd (isRelayAchievable_zero_of_nonempty (liftRWD W₁ W₂))
  by_contra hlt
  push Not at hlt
  set R : ℝ := (relayCapacity (liftRWD W₁ W₂) + (twoUseDMC W₁ W₂ f₁ f₂).mutualInfo P / 2) / 2 with hR_def
  have hR0 : 0 ≤ R := by linarith
  have hRlt : R < (twoUseDMC W₁ W₂ f₁ f₂).mutualInfo P / 2 := by linarith
  have hRle : R ≤ relayCapacity (liftRWD W₁ W₂) :=
    le_csSup hbdd ((isRwdAchievable_iff_isRelayAchievable_lift W₁ W₂ R).mp
      (isRwdAchievable_twoUseDMC W₁ W₂ f₁ f₂ P hR0 hRlt))
  linarith

/-- **General 2-use deterministic relay lower bound on `rwdCapacity W₁ W₂`**. -/
theorem twoUseDMC_mutualInfo_div_two_le_rwdCapacity {X X₁ Y₁ Y : Type*}
    [Fintype X] [Fintype X₁] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y]
    [Nonempty X] [Nonempty X₁]
    (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y)
    (f₁ : Y₁ → X₁) (f₂ : Y₁ → Y₁ → X₁)
    (P : ProbDist (X × X)) :
    (twoUseDMC W₁ W₂ f₁ f₂).mutualInfo P / 2 ≤ rwdCapacity W₁ W₂ := by
  rw [rwdCapacity_eq_relayCapacity_lift]
  exact twoUseDMC_mutualInfo_div_two_le_relayCapacity W₁ W₂ f₁ f₂ P

/-! ### 3. The Channel `W_CSI(ε, k)` and Symbolic Chong–Motani Upper Bound -/

/-- Modular addition on `Fin k` (for `0 < k`). -/
def finAdd {k : ℕ} (hk : 0 < k) (a b : Fin k) : Fin k :=
  ⟨(a.1 + b.1) % k, Nat.mod_lt _ hk⟩

/-- Modular subtraction on `Fin k`: unique `n` with `finAdd hk m n = z`. -/
def finSub {k : ℕ} (hk : 0 < k) (m z : Fin k) : Fin k :=
  ⟨(z.1 + k - m.1) % k, Nat.mod_lt _ hk⟩

lemma finAdd_finSub {k : ℕ} (hk : 0 < k) (m z : Fin k) :
    finAdd hk m (finSub hk m z) = z := by
  ext
  simp only [finAdd, finSub]
  have hm := m.2; have hz := z.2
  have h1 : (m.1 + (z.1 + k - m.1) % k) % k = (m.1 + (z.1 + k - m.1)) % k := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, show m.1 + (z.1 + k - m.1) = z.1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hz]

lemma finAdd_inj_right {k : ℕ} (hk : 0 < k) (a : Fin k) : Function.Injective (finAdd hk a) := by
  intro b₁ b₂ h
  have hv : (a.1 + b₁.1) % k = (a.1 + b₂.1) % k := congrArg Fin.val h
  have h1 := b₁.2; have h2 := b₂.2; have ha := a.2
  ext
  have hmod : (a.1 + b₁.1) % k = if a.1 + b₁.1 < k then a.1 + b₁.1 else a.1 + b₁.1 - k := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hmod2 : (a.1 + b₂.1) % k = if a.1 + b₂.1 < k then a.1 + b₂.1 else a.1 + b₂.1 - k := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmod, hmod2] at hv
  split_ifs at hv <;> omega

lemma finAdd_inj_left {k : ℕ} (hk : 0 < k) (b : Fin k) : Function.Injective (fun a => finAdd hk a b) := by
  intro a₁ a₂ h
  dsimp only at h
  have hc : ∀ x y : Fin k, finAdd hk x y = finAdd hk y x := fun x y => by
    ext; simp [finAdd, Nat.add_comm]
  rw [hc a₁ b, hc a₂ b] at h
  exact finAdd_inj_right hk b h

/-- Relay observation channel `W₁(btil, n | b, m)` of `W_CSI(ε, k)`:
    `btil = BEC_ε(b) ∈ Option Bool` (`none` = erasure with probability `ε`, `some b` with probability `1 - ε`),
    and independent uniform mask noise `n ∈ Fin k`. -/
noncomputable def wcsiW1 (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (k : ℕ) (hk : 0 < k) :
    DMC (Bool × Fin k) (Option Bool × Fin k) where
  trans x y₁ :=
    (match y₁.1 with
     | none => ε
     | some b' => if b' = x.1 then 1 - ε else 0) / (k : ℝ)
  nonneg x y₁ := div_nonneg (by
    cases y₁.1 with
    | none => exact hε0
    | some b' => dsimp only; split_ifs <;> linarith) (Nat.cast_nonneg k)
  sum_one x := by
    rw [Fintype.sum_prod_type]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hk_pos.ne']
    rw [Fintype.sum_option, Fintype.sum_bool]
    cases x.1 <;> simp

/-- Destination channel `W₂((b, m), r, (btil, n) ↦ (b + r, m + n mod k, btil.isNone))` of `W_CSI(ε, k)`. -/
noncomputable def wcsiW2 {k : ℕ} (hk : 0 < k) :
    DMC ((Bool × Fin k) × Bool × (Option Bool × Fin k)) (Fin 3 × Fin k × Bool) where
  trans t y :=
    if y.1 = boolSum t.1.1 t.2.1 ∧ y.2.1 = finAdd hk t.1.2 t.2.2.2 ∧ y.2.2 = t.2.2.1.isNone
    then 1 else 0
  nonneg _ _ := by split_ifs <;> norm_num
  sum_one t := by
    rw [Finset.sum_eq_single (boolSum t.1.1 t.2.1, finAdd hk t.1.2 t.2.2.2, t.2.2.1.isNone)]
    · simp
    · intro y _ hy
      rw [ite_eq_right]; intro h
      apply hy
      rcases y with ⟨y1, y2, y3⟩
      simp only [Prod.mk.injEq]
      exact h
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Lifted strictly causal DM relay channel `Lift(W_CSI(ε, k))` (with zero relay self-feedback). -/
noncomputable def liftWCSI (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (k : ℕ) (hk : 0 < k) :
    RelayChannel (Bool × Fin k) (Option Bool × Fin k → Bool) (Fin 3 × Fin k × Bool) (Option Bool × Fin k) :=
  liftRWD (wcsiW1 ε hε0 hε1 k hk) (wcsiW2 hk)

private lemma cEnt_erased_bit {Ω α : Type*} [Fintype Ω] [Fintype α]
    (P : ProbDist Ω) (B : Ω → Bool) (Z : Ω → α)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let PE : ProbDist Bool :=
      ⟨fun e => if e then ε else 1 - ε,
       fun e => by cases e <;> simp <;> linarith,
       by rw [Fintype.sum_bool]; simp⟩
    let Q := P.prod PE
    cEnt Q (fun ω => if ω.2 then (none : Option Bool) else some (B ω.1)) (fun ω => Z ω.1) =
      binaryEntropy ε + (1 - ε) * cEnt P B Z := by
  classical
  intro PE Q
  -- `H(btil | Z) = H(E, btil | Z) = H(E | Z) + H(btil | E, Z) = H(E) + (1 - ε) * H(B | Z)`.
  have hHE : shannonEntropy PE = binaryEntropy ε := by
    unfold shannonEntropy binaryEntropy
    rw [Fintype.sum_bool]; simp [PE]
  have hdetE : cEnt Q (fun ω => if ω.2 then (none : Option Bool) else some (B ω.1)) (fun ω => Z ω.1) =
      cEnt Q (fun ω => (ω.2, if ω.2 then (none : Option Bool) else some (B ω.1))) (fun ω => Z ω.1) := by
    refine cEnt_congr_left Q _ _ _ fun ω₁ ω₂ => ?_
    constructor
    · intro h
      have he : ω₁.2 = ω₂.2 := by
        cases h1 : ω₁.2 <;> cases h2 : ω₂.2 <;> simp_all
      exact Prod.ext he h
    · intro h; exact (Prod.mk.inj h).2
  rw [hdetE, cEnt_chain]
  -- Term 1: `cEnt Q Prod.snd (Z ∘ Prod.fst) = H(E) = binaryEntropy ε`.
  have ht1 : cEnt Q (fun ω => ω.2) (fun ω => Z ω.1) = binaryEntropy ε := by
    unfold cEnt
    have hprod : (Q.map fun ω => (ω.2, Z ω.1)) = PE.prod (P.map Z) := by
      refine probDist_ext fun ⟨e, z⟩ => ?_
      simp only [ProbDist.map, Q, ProbDist.prod]
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single e]
      · by_cases hz : Z ω = z <;> simp [hz, mul_comm]
      · intro e' _ he'; simp [Prod.mk.injEq, he']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hZ : (Q.map fun ω => Z ω.1) = P.map Z := by
      refine probDist_ext fun z => ?_
      simp only [ProbDist.map, Q, ProbDist.prod]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hz : Z ω = z
      · simp only [hz, ↓reduceIte, ← Finset.mul_sum, PE.sum_one, mul_one]
      · simp [hz]
    rw [hprod, hZ, shannonEntropy_prod, hHE]; ring
  -- Term 2: `cEnt Q btil (E, Z) = (1 - ε) * cEnt P B Z`.
  have ht2 : cEnt Q (fun ω => if ω.2 then (none : Option Bool) else some (B ω.1))
      (fun ω => (ω.2, Z ω.1)) = (1 - ε) * cEnt P B Z := by
    -- Express both `H(btil, (E, Z)) - H(E)` and `H(E, Z) - H(E)` via kernel from `E : Bool`!
    let K1 : DMC Bool (Option Bool × α) :=
      ⟨fun e p => (P.map fun ω => (if e then (none : Option Bool) else some (B ω), Z ω)).pmf p,
       fun _ _ => (P.map _).nonneg _, fun _ => (P.map _).sum_one⟩
    have hK1 : ∀ e p, (Q.map fun ω => (ω.2, (if ω.2 then (none : Option Bool) else some (B ω.1), Z ω.1))).pmf (e, p) =
        (Q.map Prod.snd).pmf e * K1.trans e p := by
      intro e p
      have hsnd : (Q.map Prod.snd).pmf e = PE.pmf e := by
        simp only [ProbDist.map, Q, ProbDist.prod]
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single e]
        · simp only [↓reduceIte, ← Finset.sum_mul, P.sum_one, one_mul]
        · intro e' _ he'; exact Finset.sum_eq_zero fun _ _ => by simp [he']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsnd]
      simp only [ProbDist.map, Q, ProbDist.prod, K1]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single e]
      · simp only [Prod.mk.injEq, true_and]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
      · intro e' _ he'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, he']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsnd : ∀ e, (Q.map Prod.snd).pmf e = PE.pmf e := fun e => by
      simp only [ProbDist.map, Q, ProbDist.prod]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single e]
      · simp only [↓reduceIte, ← Finset.sum_mul, P.sum_one, one_mul]
      · intro e' _ he'; exact Finset.sum_eq_zero fun _ _ => by simp [he']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hH1 : shannonEntropy (Q.map fun ω =>
        ((if ω.2 then (none : Option Bool) else some (B ω.1)), (ω.2, Z ω.1))) -
        shannonEntropy (Q.map Prod.snd) =
        ε * shannonEntropy (P.map Z) + (1 - ε) * shannonEntropy (P.map fun ω => (B ω, Z ω)) := by
      have hre : shannonEntropy (Q.map fun ω =>
          ((if ω.2 then (none : Option Bool) else some (B ω.1)), (ω.2, Z ω.1))) =
          shannonEntropy (Q.map fun ω => (ω.2, (if ω.2 then (none : Option Bool) else some (B ω.1), Z ω.1))) :=
        shannonEntropy_map_eq_of_iff Q _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
      rw [hre, shannonEntropy_pair_sub_fst_of_kernel Q Prod.snd _ K1 hK1, Fintype.sum_bool]
      simp_rw [hsnd]
      have htrue : shannonEntropy ⟨K1.trans true, K1.nonneg true, K1.sum_one true⟩ =
          shannonEntropy (P.map Z) := by
        change shannonEntropy (P.map fun ω => ((none : Option Bool), Z ω)) = shannonEntropy (P.map Z)
        exact shannonEntropy_map_eq_of_iff P _ _ fun _ _ => by simp only [Prod.mk.injEq, true_and]
      have hfalse : shannonEntropy ⟨K1.trans false, K1.nonneg false, K1.sum_one false⟩ =
          shannonEntropy (P.map fun ω => (B ω, Z ω)) := by
        change shannonEntropy (P.map fun ω => (some (B ω), Z ω)) = shannonEntropy (P.map fun ω => (B ω, Z ω))
        exact shannonEntropy_map_eq_of_iff P _ _ fun _ _ => by
          simp only [Prod.mk.injEq, Option.some.injEq]
      rw [htrue, hfalse]; simp [PE]
    have hH2 : shannonEntropy (Q.map fun ω => (ω.2, Z ω.1)) - shannonEntropy (Q.map Prod.snd) =
        shannonEntropy (P.map Z) := by
      have hprod : (Q.map fun ω => (ω.2, Z ω.1)) = PE.prod (P.map Z) := by
        refine probDist_ext fun ⟨e, z⟩ => ?_
        simp only [ProbDist.map, Q, ProbDist.prod]
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single e]
        · by_cases hz : Z ω = z <;> simp [hz, mul_comm]
        · intro e' _ he'; simp [Prod.mk.injEq, he']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hPE : Q.map Prod.snd = PE := probDist_ext hsnd
      rw [hprod, hPE, shannonEntropy_prod]; ring
    unfold cEnt at *
    linarith
  linarith

private noncomputable def wcsiBase {k kS kU : ℕ}
    (pS : ProbDist (Fin kS)) (pU : DMC (Fin kS) (Fin kU))
    (pX : DMC (Fin kS × Fin kU) (Bool × Fin k))
    (pT : DMC (Fin kS) (Option Bool × Fin k → Bool)) :
    ProbDist (Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) where
  pmf t := pS.pmf t.1 * pU.trans t.1 t.2.1 * pX.trans (t.1, t.2.1) t.2.2.1 * pT.trans t.1 t.2.2.2
  nonneg t := by
    have := pS.nonneg t.1; have := pU.nonneg t.1 t.2.1
    have := pX.nonneg (t.1, t.2.1) t.2.2.1; have := pT.nonneg t.1 t.2.2.2
    positivity
  sum_one := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun s _ => ?_).trans pS.sum_one
    rw [Fintype.sum_prod_type]
    dsimp only
    trans ∑ u : Fin kU, pS.pmf s * pU.trans s u
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_prod_type]
      dsimp only
      simp_rw [← Finset.mul_sum, pT.sum_one, mul_one, ← Finset.mul_sum, pX.sum_one, mul_one]
    · simp_rw [← Finset.mul_sum, pU.sum_one, mul_one]

private noncomputable def wcsiPE (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : ProbDist Bool :=
  ⟨fun e => if e then ε else 1 - ε,
   fun e => by cases e <;> simp <;> linarith,
   by rw [Fintype.sum_bool]; simp⟩

private lemma wcsi_cEnt_sum_le (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (k : ℕ) (hk : 0 < k) {kS kU : ℕ}
    (pS : ProbDist (Fin kS)) (pU : DMC (Fin kS) (Fin kU))
    (pX : DMC (Fin kS × Fin kU) (Bool × Fin k))
    (pT : DMC (Fin kS) (Option Bool × Fin k → Bool)) :
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let base := wcsiBase pS pU pX pT
    let PE := wcsiPE ε hε0 hε1
    let PN : ProbDist (Fin k) := ProbDist.uniform
    let ΩP := base.prod (PE.prod PN)
    let bTil := fun ω : (Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) × (Bool × Fin k) =>
      if ω.2.1 then (none : Option Bool) else some ω.1.2.2.1.1
    let R_rv := fun ω : (Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) × (Bool × Fin k) =>
      ω.1.2.2.2 (bTil ω, ω.2.2)
    cEnt ΩP (fun ω => boolSum ω.1.2.2.1.1 (R_rv ω)) (fun ω => (ω.2.1, (ω.1.1, ω.1.2.1))) ≤
      (1 - ε) * log2 3 + ε * ((5 / 4 : ℝ) + (1 / 4 : ℝ) * cEnt base (fun t => t.2.2.1.1) (fun t => (t.1, t.2.1))) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let base := wcsiBase pS pU pX pT
  let PE := wcsiPE ε hε0 hε1
  let PN : ProbDist (Fin k) := ProbDist.uniform
  let ΩP := base.prod (PE.prod PN)
  let bTil (ω : (Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) × (Bool × Fin k)) :
      Option Bool := if ω.2.1 then none else some ω.1.2.2.1.1
  let R_rv (ω : (Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) × (Bool × Fin k)) :
      Bool := ω.1.2.2.2 (bTil ω, ω.2.2)
  change cEnt ΩP (fun ω => boolSum ω.1.2.2.1.1 (R_rv ω)) (fun ω => (ω.2.1, (ω.1.1, ω.1.2.1))) ≤ _
  let pSU (su : Fin kS × Fin kU) : ℝ := pS.pmf su.1 * pU.trans su.1 su.2
  let pB_su (su : Fin kS × Fin kU) : ℝ := ∑ m : Fin k, pX.trans su (true, m)
  let qR_s (s : Fin kS) : ℝ :=
    ∑ tr : Option Bool × Fin k → Bool, pT.trans s tr *
      (∑ n : Fin k, if tr (none, n) = true then PN.pmf n else 0)
  have hpB_01 : ∀ su, 0 ≤ pB_su su ∧ pB_su su ≤ 1 := fun su => by
    refine ⟨Finset.sum_nonneg fun m _ => pX.nonneg _ _, ?_⟩
    have htot := pX.sum_one su
    rw [Fintype.sum_prod_type] at htot
    have h2 := Fintype.sum_bool (fun b : Bool => ∑ m : Fin k, pX.trans su (b, m))
    rw [h2] at htot
    linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) => pX.nonneg su (false, m)]
  have hqR_01 : ∀ s, 0 ≤ qR_s s ∧ qR_s s ≤ 1 := fun s => by
    refine ⟨Finset.sum_nonneg fun tr _ => mul_nonneg (pT.nonneg s tr)
      (Finset.sum_nonneg fun n _ => by split_ifs; exact PN.nonneg n; exact le_rfl), ?_⟩
    calc qR_s s ≤ ∑ tr, pT.trans s tr * (∑ n : Fin k, PN.pmf n) :=
          Finset.sum_le_sum fun tr _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun n _ => by split_ifs; exact le_rfl; exact PN.nonneg n)
            (pT.nonneg s tr)
      _ = 1 := by simp [PN.sum_one, pT.sum_one]
  have hHB_su : cEnt base (fun t => t.2.2.1.1) (fun t => (t.1, t.2.1)) =
      ∑ su : Fin kS × Fin kU, pSU su * binaryEntropy (pB_su su) := by
    let KB : DMC (Fin kS × Fin kU) Bool :=
      ⟨fun su b => if b then pB_su su else 1 - pB_su su,
       fun su b => by cases b <;> simp <;> linarith [(hpB_01 su).1, (hpB_01 su).2],
       fun su => by simp⟩
    have hmarg_su : ∀ su, (base.map fun t => (t.1, t.2.1)).pmf su = pSU su := fun ⟨s, u⟩ => by
      simp only [ProbDist.map, base, wcsiBase, pSU]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
        · simp only [↓reduceIte]
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, pT.sum_one, mul_one, ← Finset.mul_sum, pX.sum_one, mul_one]
        · intro u' _ hu'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hu']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s' _ hs'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hs']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hKB : ∀ su b, (base.map fun t => ((t.1, t.2.1), t.2.2.1.1)).pmf (su, b) =
        (base.map fun t => (t.1, t.2.1)).pmf su * KB.trans su b := fun ⟨s, u⟩ b => by
      rw [hmarg_su]
      simp only [ProbDist.map, base, wcsiBase, pSU]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
        · rw [Fintype.sum_prod_type]
          simp only [Prod.mk.injEq, true_and]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
          · simp only [↓reduceIte, ← Finset.mul_sum, pT.sum_one, mul_one]
            congr 1
            cases b
            · dsimp only [KB, pB_su]; simp only [Bool.false_eq_true, ↓reduceIte]
              have htot := pX.sum_one (s, u)
              rw [Fintype.sum_prod_type] at htot
              have h2 := Fintype.sum_bool (fun b' : Bool => ∑ m : Fin k, pX.trans (s, u) (b', m))
              linarith
            · rfl
          · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hb']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u' _ hu'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hu']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s' _ hs'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hs']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsw : cEnt base (fun t => t.2.2.1.1) (fun t => (t.1, t.2.1)) =
        shannonEntropy (base.map fun t => ((t.1, t.2.1), t.2.2.1.1)) -
          shannonEntropy (base.map fun t => (t.1, t.2.1)) := by
      unfold cEnt; congr 1
      exact shannonEntropy_map_eq_of_iff base _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    rw [hsw, shannonEntropy_pair_sub_fst_of_kernel base (fun t => (t.1, t.2.1))
      (fun t => t.2.2.1.1) KB hKB]
    refine Finset.sum_congr rfl fun su _ => ?_
    rw [hmarg_su]
    congr 1
    unfold shannonEntropy binaryEntropy
    rw [Fintype.sum_bool]; simp [KB]
  let K_esu : DMC (Bool × (Fin kS × Fin kU)) (Fin 3) :=
    ⟨fun esu y =>
      if esu.1 then
        match y with
        | ⟨0, _⟩ => (1 - pB_su esu.2) * (1 - qR_s esu.2.1)
        | ⟨1, _⟩ => pB_su esu.2 * (1 - qR_s esu.2.1) + (1 - pB_su esu.2) * qR_s esu.2.1
        | ⟨2, _⟩ => pB_su esu.2 * qR_s esu.2.1
      else
        ∑ b : Bool, ∑ m : Fin k, ∑ tr : Option Bool × Fin k → Bool, ∑ n : Fin k,
          if boolSum b (tr (some b, n)) = y then
            pX.trans esu.2 (b, m) * pT.trans esu.2.1 tr * PN.pmf n
          else 0,
     fun esu y => by
       split_ifs
       · have hp := hpB_01 esu.2; have hq := hqR_01 esu.2.1
         fin_cases y <;> dsimp <;> nlinarith
       · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
           Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
             split_ifs
             · exact mul_nonneg (mul_nonneg (pX.nonneg _ _) (pT.nonneg _ _)) (PN.nonneg _)
             · exact le_rfl,
     fun esu => by
       split_ifs
       · rw [Fin.sum_univ_three]; dsimp; ring
       · rw [Finset.sum_comm]
         trans ∑ b : Bool, ∑ m : Fin k, ∑ tr : Option Bool × Fin k → Bool, ∑ n : Fin k,
             pX.trans esu.2 (b, m) * pT.trans esu.2.1 tr * PN.pmf n
         · refine Finset.sum_congr rfl fun b _ => ?_
           rw [Finset.sum_comm]
           refine Finset.sum_congr rfl fun m _ => ?_
           rw [Finset.sum_comm]
           refine Finset.sum_congr rfl fun tr _ => ?_
           rw [Finset.sum_comm]
           refine Finset.sum_congr rfl fun n _ => ?_
           rw [Finset.sum_eq_single (boolSum b (tr (some b, n)))]
           · simp
           · intro y _ hy; simp [Ne.symm hy]
           · intro h; exact absurd (Finset.mem_univ _) h
         · simp_rw [← Finset.mul_sum, PN.sum_one, mul_one, ← Finset.mul_sum, pT.sum_one, mul_one]
           rw [← Fintype.sum_prod_type]; exact pX.sum_one esu.2⟩
  have hmarg_esu : ∀ esu : Bool × (Fin kS × Fin kU),
      (ΩP.map fun ω => (ω.2.1, (ω.1.1, ω.1.2.1))).pmf esu = PE.pmf esu.1 * pSU esu.2 := by
    intro ⟨e, ⟨s, u⟩⟩
    simp only [ProbDist.map, ΩP, ProbDist.prod, base, wcsiBase, pSU]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single s]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · rw [Fintype.sum_prod_type]
        simp only [Prod.mk.injEq, and_true]
        have hinner : ∀ (x : Bool × Fin k) (tr : Option Bool × Fin k → Bool),
            (∑ en : Bool × Fin k, if en.1 = e then
              pS.pmf s * pU.trans s u * pX.trans (s, u) x * pT.trans s tr * (PE.pmf en.1 * PN.pmf en.2)
             else 0) =
            PE.pmf e * (pS.pmf s * pU.trans s u * pX.trans (s, u) x * pT.trans s tr) := fun x tr => by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single e]
          · simp only [↓reduceIte]
            trans (PE.pmf e * (pS.pmf s * pU.trans s u * pX.trans (s, u) x * pT.trans s tr)) * ∑ n : Fin k, PN.pmf n
            · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
            · rw [PN.sum_one, mul_one]
          · intro e' _ he'; exact Finset.sum_eq_zero fun _ _ => by simp [he']
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner, ← Finset.mul_sum, pT.sum_one, mul_one, ← Finset.mul_sum, pX.sum_one, mul_one]
      · intro u' _ hu'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hu']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s' _ hs'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hs']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hK_esu : ∀ esu y,
      (ΩP.map fun ω => ((ω.2.1, (ω.1.1, ω.1.2.1)), boolSum ω.1.2.2.1.1 (R_rv ω))).pmf (esu, y) =
      (ΩP.map fun ω => (ω.2.1, (ω.1.1, ω.1.2.1))).pmf esu * K_esu.trans esu y := by
    intro ⟨e, ⟨s, u⟩⟩ y
    rw [hmarg_esu]
    simp only [ProbDist.map, ΩP, ProbDist.prod, base, wcsiBase, pSU]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single s]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · rw [Fintype.sum_prod_type]
        simp only [Prod.mk.injEq, and_true]
        have hcollapse_e : ∀ (x : Bool × Fin k) (tr : Option Bool × Fin k → Bool),
            (∑ en : Bool × Fin k, if en.1 = e ∧ boolSum x.1 (R_rv ((s, u, x, tr), en)) = y then
              pS.pmf s * pU.trans s u * pX.trans (s, u) x * pT.trans s tr * (PE.pmf en.1 * PN.pmf en.2)
             else 0) =
            PE.pmf e * (pS.pmf s * pU.trans s u) *
              ∑ n : Fin k, if boolSum x.1 (tr (if e then none else some x.1, n)) = y then
                pX.trans (s, u) x * pT.trans s tr * PN.pmf n
              else 0 := fun x tr => by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single e]
          · simp only [R_rv, bTil, true_and, Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
          · intro e' _ he'; exact Finset.sum_eq_zero fun _ _ => by simp [he']
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hcollapse_e, ← Finset.mul_sum]
        congr 1
        rw [Fintype.sum_prod_type]
        cases e
        · rfl
        · have hfac : (∑ b : Bool, ∑ m : Fin k, ∑ tr : Option Bool × Fin k → Bool, ∑ n : Fin k,
              if boolSum b (tr (none, n)) = y then
                pX.trans (s, u) (b, m) * pT.trans s tr * PN.pmf n
              else 0) =
              ∑ b : Bool, ∑ r : Bool,
                if boolSum b r = y then
                  (∑ m : Fin k, pX.trans (s, u) (b, m)) *
                  (∑ tr : Option Bool × Fin k → Bool, pT.trans s tr *
                    ∑ n : Fin k, if tr (none, n) = r then PN.pmf n else 0)
                else 0 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            have hpull_m : (∑ m : Fin k, ∑ tr : Option Bool × Fin k → Bool, ∑ n : Fin k,
                if boolSum b (tr (none, n)) = y then
                  pX.trans (s, u) (b, m) * pT.trans s tr * PN.pmf n
                else 0) =
                (∑ m : Fin k, pX.trans (s, u) (b, m)) *
                (∑ tr : Option Bool × Fin k → Bool, pT.trans s tr *
                  ∑ n : Fin k, if boolSum b (tr (none, n)) = y then PN.pmf n else 0) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun tr _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
            rw [hpull_m]
            have hsplit_r : (∑ tr : Option Bool × Fin k → Bool, pT.trans s tr *
                ∑ n : Fin k, if boolSum b (tr (none, n)) = y then PN.pmf n else 0) =
                ∑ r : Bool, if boolSum b r = y then
                  ∑ tr : Option Bool × Fin k → Bool, pT.trans s tr *
                    ∑ n : Fin k, if tr (none, n) = r then PN.pmf n else 0
                else 0 := by
              trans ∑ tr : Option Bool × Fin k → Bool, ∑ n : Fin k, ∑ r : Bool,
                  if boolSum b r = y ∧ tr (none, n) = r then pT.trans s tr * PN.pmf n else 0
              · refine Finset.sum_congr rfl fun tr _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun n _ => ?_
                rw [Finset.sum_eq_single (tr (none, n))]
                · simp [mul_ite]
                · intro r _ hr; simp [Ne.symm hr]
                · intro h; exact absurd (Finset.mem_univ _) h
              · trans ∑ r : Bool, ∑ tr : Option Bool × Fin k → Bool, ∑ n : Fin k,
                    if boolSum b r = y ∧ tr (none, n) = r then pT.trans s tr * PN.pmf n else 0
                · trans ∑ tr : Option Bool × Fin k → Bool, ∑ r : Bool, ∑ n : Fin k,
                      if boolSum b r = y ∧ tr (none, n) = r then pT.trans s tr * PN.pmf n else 0
                  · exact Finset.sum_congr rfl fun tr _ => Finset.sum_comm
                  · exact Finset.sum_comm
                · refine Finset.sum_congr rfl fun r _ => ?_
                  by_cases hby : boolSum b r = y
                  · simp only [hby, true_and, ↓reduceIte]
                    refine Finset.sum_congr rfl fun tr _ => ?_
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
                  · simp [hby]
            rw [hsplit_r, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
          simp only [↓reduceIte]
          rw [hfac]
          have h1pB : 1 - pB_su (s, u) = ∑ m : Fin k, pX.trans (s, u) (false, m) := by
            have htot := pX.sum_one (s, u)
            rw [Fintype.sum_prod_type] at htot
            have h2 := Fintype.sum_bool (fun b' : Bool => ∑ m : Fin k, pX.trans (s, u) (b', m))
            dsimp only [pB_su]; linarith
          have h1qR : 1 - qR_s s = ∑ tr : Option Bool × Fin k → Bool, pT.trans s tr *
              ∑ n : Fin k, if tr (none, n) = false then PN.pmf n else 0 := by
            have hsum : (∑ tr : Option Bool × Fin k → Bool, pT.trans s tr *
                ∑ n : Fin k, if tr (none, n) = true then PN.pmf n else 0) +
                (∑ tr : Option Bool × Fin k → Bool, pT.trans s tr *
                ∑ n : Fin k, if tr (none, n) = false then PN.pmf n else 0) = 1 := by
              rw [← Finset.sum_add_distrib]
              trans ∑ tr : Option Bool × Fin k → Bool, pT.trans s tr * (∑ n : Fin k, PN.pmf n)
              · refine Finset.sum_congr rfl fun tr _ => ?_
                rw [← mul_add, ← Finset.sum_add_distrib]
                congr 1; exact Finset.sum_congr rfl fun n _ => by cases tr (none, n) <;> simp
              · simp [PN.sum_one, pT.sum_one]
            dsimp only [qR_s]; linarith
          rw [Fintype.sum_bool]
          simp_rw [Fintype.sum_bool]
          fin_cases y <;>
            simp only [K_esu, ↓reduceIte, h1pB, h1qR, pB_su, qR_s, boolSum, Fin.mk.injEq] <;>
            norm_num
      · intro u' _ hu'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hu']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s' _ hs'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hs']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsw : cEnt ΩP (fun ω => boolSum ω.1.2.2.1.1 (R_rv ω)) (fun ω => (ω.2.1, (ω.1.1, ω.1.2.1))) =
      shannonEntropy (ΩP.map fun ω => ((ω.2.1, (ω.1.1, ω.1.2.1)), boolSum ω.1.2.2.1.1 (R_rv ω))) -
        shannonEntropy (ΩP.map fun ω => (ω.2.1, (ω.1.1, ω.1.2.1))) := by
    unfold cEnt; congr 1
    exact shannonEntropy_map_eq_of_iff ΩP _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
  rw [hsw, shannonEntropy_pair_sub_fst_of_kernel ΩP (fun ω => (ω.2.1, (ω.1.1, ω.1.2.1)))
    (fun ω => boolSum ω.1.2.2.1.1 (R_rv ω)) K_esu hK_esu]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp_rw [hmarg_esu]
  have hpSU_sum : ∑ su : Fin kS × Fin kU, pSU su = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [pSU, ← Finset.mul_sum, pU.sum_one, mul_one]
    exact pS.sum_one
  have hpSU_nn : ∀ su, 0 ≤ pSU su := fun su => mul_nonneg (pS.nonneg su.1) (pU.nonneg su.1 su.2)
  have hfalse_le : (∑ su : Fin kS × Fin kU, PE.pmf false * pSU su *
      shannonEntropy ⟨K_esu.trans (false, su), K_esu.nonneg _, K_esu.sum_one _⟩) ≤
      (1 - ε) * log2 3 := by
    calc _ ≤ ∑ su : Fin kS × Fin kU, (1 - ε) * pSU su * log2 3 := by
          refine Finset.sum_le_sum fun su _ => ?_
          have hle3 := shannonEntropy_le_log2_card
            (⟨K_esu.trans (false, su), K_esu.nonneg _, K_esu.sum_one _⟩ : ProbDist (Fin 3))
          simp only [Fintype.card_fin, Nat.cast_ofNat] at hle3
          simp only [PE, wcsiPE, Bool.false_eq_true, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left hle3 (mul_nonneg (by linarith) (hpSU_nn su))
      _ = (1 - ε) * log2 3 := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hpSU_sum, one_mul]
  have htrue_le : (∑ su : Fin kS × Fin kU, PE.pmf true * pSU su *
      shannonEntropy ⟨K_esu.trans (true, su), K_esu.nonneg _, K_esu.sum_one _⟩) ≤
      ε * ((5 / 4 : ℝ) + (1 / 4 : ℝ) * ∑ su : Fin kS × Fin kU, pSU su * binaryEntropy (pB_su su)) := by
    calc _ ≤ ∑ su : Fin kS × Fin kU, ε * pSU su * ((5 / 4 : ℝ) + (1 / 4 : ℝ) * binaryEntropy (pB_su su)) := by
          refine Finset.sum_le_sum fun su _ => ?_
          simp only [PE, wcsiPE, ↓reduceIte]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hε0 (hpSU_nn su))
          unfold shannonEntropy
          rw [Fin.sum_univ_three]
          have hp := hpB_01 su; have hq := hqR_01 su.1
          have hb := indep_bernoulli_sum_entropy_le hp.1 hp.2 hq.1 hq.2
          have hq1 := InfoTheory.Known.binaryEntropy_le_one hq.1 hq.2
          dsimp only [K_esu]; simp only [↓reduceIte]; linarith
      _ = ε * ((5 / 4 : ℝ) + (1 / 4 : ℝ) * ∑ su : Fin kS × Fin kU, pSU su * binaryEntropy (pB_su su)) := by
          trans ε * ∑ su : Fin kS × Fin kU, (pSU su * (5 / 4 : ℝ) + (1 / 4 : ℝ) * (pSU su * binaryEntropy (pB_su su)))
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun su _ => by ring
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hpSU_sum, one_mul, ← Finset.mul_sum]
  rw [hHB_su]
  linarith

private lemma wcsi_cMI_U_Y1_eq (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (k : ℕ) (hk : 0 < k) {kS kU : ℕ}
    (pS : ProbDist (Fin kS)) (pU : DMC (Fin kS) (Fin kU))
    (pX : DMC (Fin kS × Fin kU) (Bool × Fin k))
    (pT : DMC (Fin kS) (Option Bool × Fin k → Bool)) :
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let base := wcsiBase pS pU pX pT
    let PE := wcsiPE ε hε0 hε1
    let PN : ProbDist (Fin k) := ProbDist.uniform
    let ΩP := base.prod (PE.prod PN)
    let bTil := fun ω : (Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) × (Bool × Fin k) =>
      if ω.2.1 then (none : Option Bool) else some ω.1.2.2.1.1
    cMI ΩP (fun ω => ω.1.2.1) (fun ω => (bTil ω, ω.2.2)) (fun ω => (ω.1.1, ω.1.2.2.2)) =
      (1 - ε) * (cEnt base (fun t => t.2.2.1.1) Prod.fst -
        cEnt base (fun t => t.2.2.1.1) (fun t => (t.1, t.2.1))) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let base := wcsiBase pS pU pX pT
  let PE := wcsiPE ε hε0 hε1
  let PN : ProbDist (Fin k) := ProbDist.uniform
  let ΩP := base.prod (PE.prod PN)
  let bTil (ω : (Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) × (Bool × Fin k)) :
      Option Bool := if ω.2.1 then none else some ω.1.2.2.1.1
  change cMI ΩP (fun ω => ω.1.2.1) (fun ω => (bTil ω, ω.2.2)) (fun ω => (ω.1.1, ω.1.2.2.2)) = _
  let Q := base.prod PE
  have hprojQ : (ΩP.map fun ω => (ω.1, ω.2.1)) = Q := by
    refine probDist_ext fun ⟨t, e⟩ => ?_
    simp only [ProbDist.map, ΩP, Q, ProbDist.prod]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single e]
      · simp only [↓reduceIte, ← Finset.mul_sum, PN.sum_one, mul_one]
      · intro e' _ he'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, he']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro t' _ ht'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, ht']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdropN : cMI ΩP (fun ω => ω.1.2.1) (fun ω => (bTil ω, ω.2.2)) (fun ω => (ω.1.1, ω.1.2.2.2)) =
      cMI Q (fun q => q.1.2.1) (fun q => if q.2 then (none : Option Bool) else some q.1.2.2.1.1)
        (fun q => (q.1.1, q.1.2.2.2)) := by
    rw [cMI_eq_cEnt_sub, cMI_eq_cEnt_sub]
    have haddN : ∀ {α : Type} [Fintype α]
        (f : ((Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) × Bool) → α),
        shannonEntropy (ΩP.map fun ω => (f (ω.1, ω.2.1), ω.2.2)) =
        shannonEntropy (Q.map f) + shannonEntropy PN := by
      intro α _ f
      have heq : (ΩP.map fun ω => (f (ω.1, ω.2.1), ω.2.2)) = (Q.map f).prod PN := by
        refine probDist_ext fun ⟨a, n⟩ => ?_
        simp only [ProbDist.map, ΩP, Q, ProbDist.prod]
        conv_lhs => rw [Fintype.sum_prod_type]
        conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_eq_single n]
        · by_cases hf : f (t, e) = a <;> simp [hf, mul_assoc]
        · intro n' _ hn'; simp [Prod.mk.injEq, hn']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [heq, shannonEntropy_prod]
    have hnoN : ∀ {α : Type} [Fintype α]
        (f : ((Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) × Bool) → α),
        shannonEntropy (ΩP.map fun ω => f (ω.1, ω.2.1)) = shannonEntropy (Q.map f) := by
      intro α _ f
      have h1 : (ΩP.map fun ω => f (ω.1, ω.2.1)) = (ΩP.map fun ω => (ω.1, ω.2.1)).map f := by
        rw [map_comp_probDist]; rfl
      rw [h1, hprojQ]
    unfold cEnt
    have ha : shannonEntropy (ΩP.map fun ω => ((bTil ω, ω.2.2), (ω.1.1, ω.1.2.2.2))) =
        shannonEntropy (Q.map fun q => ((if q.2 then none else some q.1.2.2.1.1), (q.1.1, q.1.2.2.2))) +
        shannonEntropy PN := by
      have hsw : shannonEntropy (ΩP.map fun ω => ((bTil ω, ω.2.2), (ω.1.1, ω.1.2.2.2))) =
          shannonEntropy (ΩP.map fun ω => (((bTil ω), (ω.1.1, ω.1.2.2.2)), ω.2.2)) :=
        shannonEntropy_map_eq_of_iff ΩP _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
      rw [hsw]; exact haddN (fun q => ((if q.2 then none else some q.1.2.2.1.1), (q.1.1, q.1.2.2.2)))
    have hb : shannonEntropy (ΩP.map fun ω => (ω.1.1, ω.1.2.2.2)) =
        shannonEntropy (Q.map fun q => (q.1.1, q.1.2.2.2)) := hnoN (fun q => (q.1.1, q.1.2.2.2))
    have hc : shannonEntropy (ΩP.map fun ω => ((bTil ω, ω.2.2), (ω.1.2.1, (ω.1.1, ω.1.2.2.2)))) =
        shannonEntropy (Q.map fun q => ((if q.2 then none else some q.1.2.2.1.1), (q.1.2.1, (q.1.1, q.1.2.2.2)))) +
        shannonEntropy PN := by
      have hsw : shannonEntropy (ΩP.map fun ω => ((bTil ω, ω.2.2), (ω.1.2.1, (ω.1.1, ω.1.2.2.2)))) =
          shannonEntropy (ΩP.map fun ω => (((bTil ω), (ω.1.2.1, (ω.1.1, ω.1.2.2.2))), ω.2.2)) :=
        shannonEntropy_map_eq_of_iff ΩP _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
      rw [hsw]; exact haddN (fun q => ((if q.2 then none else some q.1.2.2.1.1), (q.1.2.1, (q.1.1, q.1.2.2.2))))
    have hd : shannonEntropy (ΩP.map fun ω => (ω.1.2.1, (ω.1.1, ω.1.2.2.2))) =
        shannonEntropy (Q.map fun q => (q.1.2.1, (q.1.1, q.1.2.2.2))) :=
      hnoN (fun q => (q.1.2.1, (q.1.1, q.1.2.2.2)))
    linarith
  rw [hdropN, cMI_eq_cEnt_sub]
  have hc1 := cEnt_erased_bit base (fun t => t.2.2.1.1) (fun t => (t.1, t.2.2.2)) ε hε0 hε1
  have hc2 := cEnt_erased_bit base (fun t => t.2.2.1.1) (fun t => (t.2.1, (t.1, t.2.2.2))) ε hε0 hε1
  have hUB_T_indep : condMutualInfo (base.map fun t => ((t.2.1, t.2.2.1.1), t.2.2.2, t.1)) = 0 := by
    classical
    refine condMutualInfo_eq_zero_of_factor _
      (fun ub s => pS.pmf s * pU.trans s ub.1 * ∑ m : Fin k, pX.trans (s, ub.1) (ub.2, m))
      (fun tr s => pT.trans s tr)
      (fun ub s => mul_nonneg (mul_nonneg (pS.nonneg s) (pU.nonneg s ub.1))
        (Finset.sum_nonneg fun m _ => pX.nonneg _ _))
      (fun tr s => pT.nonneg s tr) ?_
    intro ⟨u, b⟩ tr s
    simp only [ProbDist.map]
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image fun m : Fin k => (s, u, (b, m), tr)))]
    · rw [Finset.sum_image (fun m₁ _ m₂ _ h => by simpa using h)]
      simp only [↓reduceIte, base, wcsiBase, Finset.mul_sum, Finset.sum_mul]
    · intro t _ ht
      rw [ite_eq_right]; intro heq
      apply ht
      refine Finset.mem_image.mpr ⟨t.2.2.1.2, Finset.mem_univ _, ?_⟩
      rcases t with ⟨s', u', ⟨b', m'⟩, tr'⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; rfl
  have hB_T_S : cEnt base (fun t => t.2.2.1.1) (fun t => (t.1, t.2.2.2)) =
      cEnt base (fun t => t.2.2.1.1) Prod.fst := by
    have h0 : cMI base (fun t => t.2.2.1.1) (fun t => t.2.2.2) Prod.fst = 0 := by
      have hle := cMI_nonneg base (fun t => t.2.2.1.1) (fun t => t.2.2.2) Prod.fst
      have hch := cMI_pair_left base (fun t => t.2.2.1.1) (fun t => t.2.1) (fun t => t.2.2.2) Prod.fst
      have hnonneg := cMI_nonneg base (fun t => t.2.1) (fun t => t.2.2.2) (fun t => (t.2.2.1.1, t.1))
      have hswap : cMI base (fun t => (t.2.2.1.1, t.2.1)) (fun t => t.2.2.2) Prod.fst = 0 := by
        rw [← hUB_T_indep]
        have h := (condMutualInfo_map_congr base id
          (fun t => (t.2.2.1.1, t.2.1)) (fun t => t.2.2.2) Prod.fst
          (fun t => (t.2.1, t.2.2.1.1)) (fun t => t.2.2.2) Prod.fst
          (fun _ _ => by simp only [id_eq, Prod.mk.injEq]; tauto) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)).symm
        rw [map_id_probDist] at h
        exact h
      linarith
    rw [cMI_eq_cEnt_sub_left] at h0
    have hsw : cEnt base (fun t => t.2.2.1.1) (fun t => (t.2.2.2, t.1)) =
        cEnt base (fun t => t.2.2.1.1) (fun t => (t.1, t.2.2.2)) :=
      cEnt_congr_cond base _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    linarith
  have hB_T_SU : cEnt base (fun t => t.2.2.1.1) (fun t => (t.2.1, (t.1, t.2.2.2))) =
      cEnt base (fun t => t.2.2.1.1) (fun t => (t.1, t.2.1)) := by
    have h0 : cMI base (fun t => t.2.2.1.1) (fun t => t.2.2.2) (fun t => (t.2.1, t.1)) = 0 := by
      have hle := cMI_nonneg base (fun t => t.2.2.1.1) (fun t => t.2.2.2) (fun t => (t.2.1, t.1))
      have hch := cMI_pair_left base (fun t => t.2.1) (fun t => t.2.2.1.1) (fun t => t.2.2.2) Prod.fst
      have hnonneg := cMI_nonneg base (fun t => t.2.1) (fun t => t.2.2.2) Prod.fst
      have h0' : cMI base (fun t => (t.2.1, t.2.2.1.1)) (fun t => t.2.2.2) Prod.fst = 0 := hUB_T_indep
      linarith
    rw [cMI_eq_cEnt_sub_left] at h0
    have hsw1 : cEnt base (fun t => t.2.2.1.1) (fun t => (t.2.1, t.1)) =
        cEnt base (fun t => t.2.2.1.1) (fun t => (t.1, t.2.1)) :=
      cEnt_congr_cond base _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have hsw2 : cEnt base (fun t => t.2.2.1.1) (fun t => (t.2.2.2, (t.2.1, t.1))) =
        cEnt base (fun t => t.2.2.1.1) (fun t => (t.2.1, (t.1, t.2.2.2))) :=
      cEnt_congr_cond base _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    linarith
  dsimp only [Q, PE, wcsiPE] at hc1 hc2 ⊢
  rw [hc1, hc2, hB_T_S, hB_T_SU]; ring

private lemma wcsi_cMI_TX_Y_le (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (k : ℕ) (hk : 0 < k) {kS kU : ℕ}
    (pS : ProbDist (Fin kS)) (pU : DMC (Fin kS) (Fin kU))
    (pX : DMC (Fin kS × Fin kU) (Bool × Fin k))
    (pT : DMC (Fin kS) (Option Bool × Fin k → Bool)) :
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let base := wcsiBase pS pU pX pT
    let PE := wcsiPE ε hε0 hε1
    let PN : ProbDist (Fin k) := ProbDist.uniform
    let ΩP := base.prod (PE.prod PN)
    let bTil := fun ω : (Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) × (Bool × Fin k) =>
      if ω.2.1 then (none : Option Bool) else some ω.1.2.2.1.1
    let R_rv := fun ω : (Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) × (Bool × Fin k) =>
      ω.1.2.2.2 (bTil ω, ω.2.2)
    cMI ΩP (fun ω => (ω.1.2.2.2, ω.1.2.2.1))
      (fun ω => (boolSum ω.1.2.2.1.1 (R_rv ω), finAdd hk ω.1.2.2.1.2 ω.2.2, ω.2.1))
      (fun ω => (ω.1.1, ω.1.2.1)) ≤
      cEnt ΩP (fun ω => boolSum ω.1.2.2.1.1 (R_rv ω)) (fun ω => (ω.2.1, (ω.1.1, ω.1.2.1))) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let base := wcsiBase pS pU pX pT
  let PE := wcsiPE ε hε0 hε1
  let PN : ProbDist (Fin k) := ProbDist.uniform
  let ΩP := base.prod (PE.prod PN)
  let bTil (ω : (Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) × (Bool × Fin k)) :
      Option Bool := if ω.2.1 then none else some ω.1.2.2.1.1
  let R_rv (ω : (Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) × (Bool × Fin k)) :
      Bool := ω.1.2.2.2 (bTil ω, ω.2.2)
  change cMI ΩP (fun ω => (ω.1.2.2.2, ω.1.2.2.1))
      (fun ω => (boolSum ω.1.2.2.1.1 (R_rv ω), finAdd hk ω.1.2.2.1.2 ω.2.2, ω.2.1))
      (fun ω => (ω.1.1, ω.1.2.1)) ≤ _
  rw [cMI_eq_cEnt_sub]
  have hH_Y_cond : cEnt ΩP
      (fun ω => (boolSum ω.1.2.2.1.1 (R_rv ω), finAdd hk ω.1.2.2.1.2 ω.2.2, ω.2.1))
      (fun ω => ((ω.1.2.2.2, ω.1.2.2.1), (ω.1.1, ω.1.2.1))) =
      shannonEntropy PE + log2 (k : ℝ) := by
    unfold cEnt
    have h1 : shannonEntropy (ΩP.map fun ω =>
        ((boolSum ω.1.2.2.1.1 (R_rv ω), finAdd hk ω.1.2.2.1.2 ω.2.2, ω.2.1),
         ((ω.1.2.2.2, ω.1.2.2.1), (ω.1.1, ω.1.2.1)))) =
        shannonEntropy ΩP := by
      refine shannonEntropy_map_injective ΩP fun ω₁ ω₂ h => ?_
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨_, hadd, he⟩, ⟨ht, hx⟩, hs, hu⟩
      have hm : ω₁.1.2.2.1.2 = ω₂.1.2.2.1.2 := congrArg Prod.snd hx
      rw [hm] at hadd
      have hn : ω₁.2.2 = ω₂.2.2 := finAdd_inj_right hk _ hadd
      rcases ω₁ with ⟨⟨s1, u1, x1, t1⟩, ⟨e1, n1⟩⟩
      rcases ω₂ with ⟨⟨s2, u2, x2, t2⟩, ⟨e2, n2⟩⟩
      dsimp only at hs hu hx ht he hn
      subst hs hu hx ht he hn; rfl
    have h2 : shannonEntropy (ΩP.map fun ω => ((ω.1.2.2.2, ω.1.2.2.1), (ω.1.1, ω.1.2.1))) =
        shannonEntropy base := by
      have hre : shannonEntropy (ΩP.map fun ω => ((ω.1.2.2.2, ω.1.2.2.1), (ω.1.1, ω.1.2.1))) =
          shannonEntropy (ΩP.map fun ω => ω.1) :=
        shannonEntropy_map_eq_of_iff ΩP _ _ fun ⟨⟨_, _, _, _⟩, _⟩ ⟨⟨_, _, _, _⟩, _⟩ => by
          simp only [Prod.mk.injEq]; tauto
      rw [hre]
      have hfst : (ΩP.map fun ω => ω.1) = base := by
        refine probDist_ext fun t => ?_
        simp only [ProbDist.map, ΩP, ProbDist.prod]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
        · simp only [↓reduceIte, ← Finset.mul_sum]
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, PN.sum_one, mul_one]
          rw [PE.sum_one, mul_one]
        · intro t' _ ht'; exact Finset.sum_eq_zero fun _ _ => by simp [ht']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hfst]
    have hPN : shannonEntropy PN = log2 (k : ℝ) := by
      rw [(shannonEntropy_eq_log2_card_iff PN).mpr rfl]; simp
    rw [h1, h2, show ΩP = base.prod (PE.prod PN) from rfl, shannonEntropy_prod, shannonEntropy_prod, hPN]
    ring
  have hH_Y_le : cEnt ΩP
      (fun ω => (boolSum ω.1.2.2.1.1 (R_rv ω), finAdd hk ω.1.2.2.1.2 ω.2.2, ω.2.1))
      (fun ω => (ω.1.1, ω.1.2.1)) ≤
      shannonEntropy PE +
      cEnt ΩP (fun ω => boolSum ω.1.2.2.1.1 (R_rv ω)) (fun ω => (ω.2.1, (ω.1.1, ω.1.2.1))) +
      log2 (k : ℝ) := by
    have hre : cEnt ΩP
        (fun ω => (boolSum ω.1.2.2.1.1 (R_rv ω), finAdd hk ω.1.2.2.1.2 ω.2.2, ω.2.1))
        (fun ω => (ω.1.1, ω.1.2.1)) =
        cEnt ΩP
        (fun ω => ((ω.2.1, boolSum ω.1.2.2.1.1 (R_rv ω)), finAdd hk ω.1.2.2.1.2 ω.2.2))
        (fun ω => (ω.1.1, ω.1.2.1)) :=
      cEnt_congr_left ΩP _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    rw [hre, cEnt_chain, cEnt_chain]
    have hbE : cEnt ΩP (fun ω => ω.2.1) (fun ω => (ω.1.1, ω.1.2.1)) ≤ shannonEntropy PE := by
      have h1 := cEnt_le_shannonEntropy ΩP (fun ω => ω.2.1) (fun ω => (ω.1.1, ω.1.2.1))
      have hE : (ΩP.map fun ω => ω.2.1) = PE := by
        refine probDist_ext fun e => ?_
        simp only [ProbDist.map, ΩP, ProbDist.prod]
        rw [Fintype.sum_prod_type]
        trans (∑ t, base.pmf t) * PE.pmf e
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single e]
          · simp only [↓reduceIte, ← Finset.mul_sum, PN.sum_one, mul_one]
          · intro e' _ he'; exact Finset.sum_eq_zero fun _ _ => by simp [he']
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [base.sum_one, one_mul]
      rw [hE] at h1; exact h1
    have hbZ : cEnt ΩP (fun ω => finAdd hk ω.1.2.2.1.2 ω.2.2)
        (fun ω => ((ω.2.1, boolSum ω.1.2.2.1.1 (R_rv ω)), (ω.1.1, ω.1.2.1))) ≤ log2 (k : ℝ) := by
      have h := cEnt_le_log2_card ΩP (fun ω => finAdd hk ω.1.2.2.1.2 ω.2.2)
        (fun ω => ((ω.2.1, boolSum ω.1.2.2.1.1 (R_rv ω)), (ω.1.1, ω.1.2.1)))
      simpa [Fintype.card_fin] using h
    linarith
  linarith

private lemma wcsi_joint_marg (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (k : ℕ) (hk : 0 < k) {kS kU kV : ℕ}
    (pS : ProbDist (Fin kS)) (pU : DMC (Fin kS) (Fin kU))
    (pX : DMC (Fin kS × Fin kU) (Bool × Fin k))
    (pT : DMC (Fin kS) (Option Bool × Fin k → Bool))
    (pV : DMC (Fin kS × Fin kU × (Option Bool × Fin k → Bool) × (Option Bool × Fin k)) (Fin kV)) :
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let W := liftWCSI ε hε0 hε1 k hk
    let J := chongMotaniJoint W pS pU pX pT pV
    let base := wcsiBase pS pU pX pT
    let PE := wcsiPE ε hε0 hε1
    let PN : ProbDist (Fin k) := ProbDist.uniform
    let ΩP := base.prod (PE.prod PN)
    let bTil := fun ω : (Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) × (Bool × Fin k) =>
      if ω.2.1 then (none : Option Bool) else some ω.1.2.2.1.1
    let R_rv := fun ω : (Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) × (Bool × Fin k) =>
      ω.1.2.2.2 (bTil ω, ω.2.2)
    let proj := fun ω : (Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) × (Bool × Fin k) =>
      (ω.1.1, ω.1.2.1, ω.1.2.2.1, ω.1.2.2.2,
        (boolSum ω.1.2.2.1.1 (R_rv ω), finAdd hk ω.1.2.2.1.2 ω.2.2, ω.2.1),
        (bTil ω, ω.2.2))
    (J.map fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1)) = ΩP.map proj := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let W := liftWCSI ε hε0 hε1 k hk
  let J := chongMotaniJoint W pS pU pX pT pV
  let base := wcsiBase pS pU pX pT
  let PE := wcsiPE ε hε0 hε1
  let PN : ProbDist (Fin k) := ProbDist.uniform
  let ΩP := base.prod (PE.prod PN)
  let bTil (ω : (Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) × (Bool × Fin k)) :
      Option Bool := if ω.2.1 then none else some ω.1.2.2.1.1
  let R_rv (ω : (Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) × (Bool × Fin k)) :
      Bool := ω.1.2.2.2 (bTil ω, ω.2.2)
  let proj (ω : (Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) × (Bool × Fin k)) :
      Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool) ×
      (Fin 3 × Fin k × Bool) × (Option Bool × Fin k) :=
    (ω.1.1, ω.1.2.1, ω.1.2.2.1, ω.1.2.2.2,
      (boolSum ω.1.2.2.1.1 (R_rv ω), finAdd hk ω.1.2.2.1.2 ω.2.2, ω.2.1),
      (bTil ω, ω.2.2))
  change (J.map fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1)) = ΩP.map proj
  refine probDist_ext fun ⟨s, u, ⟨b, m⟩, t, ⟨y1, y2, e⟩, ⟨btil, n⟩⟩ => ?_
  have hlhs : (J.map fun z => (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1)).pmf
        (s, u, (b, m), t, (y1, y2, e), (btil, n)) =
      base.pmf (s, u, (b, m), t) * W.trans ((b, m), t) ((y1, y2, e), (btil, n)) := by
    classical
    simp only [ProbDist.map]
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image fun v : Fin kV => (s, u, (b, m), t, (y1, y2, e), (btil, n), v)))]
    · rw [Finset.sum_image (fun v₁ _ v₂ _ h => by simpa using h)]
      simp only [↓reduceIte, J, chongMotaniJoint, base, wcsiBase]
      trans (pS.pmf s * pU.trans s u * pX.trans (s, u) (b, m) * pT.trans s t *
          W.trans ((b, m), t) ((y1, y2, e), (btil, n))) *
          ∑ v : Fin kV, pV.trans (s, u, t, (btil, n)) v
      · exact (Finset.mul_sum Finset.univ (fun v : Fin kV => pV.trans (s, u, t, (btil, n)) v) _).symm
      · rw [pV.sum_one, mul_one]
    · intro z _ hz
      rw [ite_eq_right]; intro heq
      apply hz
      refine Finset.mem_image.mpr ⟨z.2.2.2.2.2.2, Finset.mem_univ _, ?_⟩
      rcases z with ⟨s', u', x', t', y', yr', v'⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  rw [hlhs]
  simp only [ProbDist.map]
  by_cases hcond : btil = (if e then none else some b) ∧
      y1 = boolSum b (t (btil, n)) ∧ y2 = finAdd hk m n ∧ e = btil.isNone
  · rcases hcond with ⟨hbtil, hy1, hy2, he⟩
    symm
    rw [Finset.sum_eq_single ((s, u, (b, m), t), (e, n))]
    · have hproj_eq : proj ((s, u, (b, m), t), (e, n)) = (s, u, (b, m), t, (y1, y2, e), (btil, n)) := by
        simp only [proj, bTil, R_rv, ← hbtil, ← hy1, ← hy2]
      rw [ite_eq_left hproj_eq]
      simp only [ΩP, ProbDist.prod, PE, wcsiPE, PN, ProbDist.uniform, Fintype.card_fin, W, liftWCSI,
        liftRWD, wcsiW1, wcsiW2]
      cases e
      · simp only [Bool.false_eq_true, ↓reduceIte] at hbtil
        subst hbtil
        simp only [hy1, hy2, Bool.false_eq_true, Option.isNone_some, ↓reduceIte, and_self, mul_one]
        ring
      · simp only [↓reduceIte] at hbtil
        subst hbtil
        simp only [hy1, hy2, Option.isNone_none, ↓reduceIte, and_self, mul_one]
        ring
    · intro ω _ hne
      rw [ite_eq_right]; intro hpeq
      apply hne
      rcases ω with ⟨⟨s', u', x', t'⟩, ⟨e', n'⟩⟩
      simp only [proj, Prod.mk.injEq] at hpeq
      rcases hpeq with ⟨rfl, rfl, rfl, rfl, ⟨_, _, rfl⟩, ⟨_, rfl⟩⟩; rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · symm
    trans (0 : ℝ)
    · refine Finset.sum_eq_zero fun ω _ => ?_
      rw [ite_eq_right]; intro hpeq
      rcases ω with ⟨⟨s', u', ⟨b', m'⟩, t'⟩, ⟨e', n'⟩⟩
      simp only [proj, bTil, R_rv, Prod.mk.injEq] at hpeq
      rcases hpeq with ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, ⟨hy1, hy2, rfl⟩, ⟨hbtil, rfl⟩⟩
      apply hcond
      refine ⟨hbtil.symm, by rw [← hbtil]; exact hy1.symm, hy2.symm, ?_⟩
      rw [← hbtil]; cases e' <;> rfl
    · symm
      simp only [W, liftWCSI, liftRWD, wcsiW1, wcsiW2]
      by_cases h2 : y1 = boolSum b (t (btil, n)) ∧ y2 = finAdd hk m n ∧ e = btil.isNone
      · cases btil with
        | none =>
          exfalso; apply hcond
          have he : e = true := h2.2.2
          exact ⟨by simp [he], h2.1, h2.2.1, h2.2.2⟩
        | some b' =>
          by_cases hbb : b' = b
          · exfalso; apply hcond
            have he : e = false := h2.2.2
            exact ⟨by simp [he, hbb], h2.1, h2.2.1, h2.2.2⟩
          · simp [hbb]
      · simp [h2]

/-- **Symbolic 1-letter Chong–Motani upper bound on `Lift(W_CSI(ε, k))`**:
    for EVERY `ε ∈ [4/5, 1]` and EVERY `k > 0`,
    `chongMotaniRate (liftWCSI ε hε0 hε1 k hk) ≤ (1 - ε) * log2 3 + (3 / 2) * ε`.
    (Zero branch-and-bound, over all finite auxiliary alphabets `(S, U, V)`!) -/
theorem chongMotaniRate_liftWCSI_le (ε : ℝ) (hε_lo : 4 / 5 ≤ ε) (hε1 : ε ≤ 1)
    (k : ℕ) (hk : 0 < k) :
    chongMotaniRate (liftWCSI ε (by linarith) hε1 k hk) ≤ (1 - ε) * log2 3 + (3 / 2) * ε := by
  have hε0 : 0 ≤ ε := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hRHS0 : 0 ≤ (1 - ε) * log2 3 + (3 / 2) * ε := by
    have hlog3 : 0 ≤ log2 3 := div_nonneg (Real.log_nonneg (by norm_num)) hlog2_pos.le
    nlinarith
  unfold chongMotaniRate
  refine Real.sSup_le ?_ hRHS0
  rintro r ⟨kS, kU, kV, pS, pU, pX, pT, pV, rfl⟩
  set W := liftWCSI ε hε0 hε1 k hk
  set J := chongMotaniJoint W pS pU pX pT pV
  -- Bound the third constraint `c₃` of `chongMotaniMinRate J`!
  unfold chongMotaniMinRate
  dsimp only
  refine le_trans ((min_le_right _ _).trans (min_le_right _ _)) ?_
  -- Drop the nonnegative penalty `- I(Yr; V | S, U, X, T, Y) ≤ 0`.
  have hpen0 : 0 ≤ condMutualInfo (J.map fun t =>
      (t.2.2.2.2.2.1, t.2.2.2.2.2.2, (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1))) :=
    cMI_nonneg J _ _ _
  -- Combine `I(X; Y | S, U, T) + I(T; Y | S, U) = I((T, X); Y | S, U)`.
  have hcomb :
      cMI J (fun t => t.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1, t.2.2.2.1)) +
      cMI J (fun t => t.2.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1)) =
      cMI J (fun t => (t.2.2.2.1, t.2.2.1)) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1)) := by
    rw [cMI_pair_left J (fun t => t.2.2.2.1) (fun t => t.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1)),
      add_comm]
    congr 1
    have h := (condMutualInfo_map_congr J id
      (fun t => t.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1, t.2.2.2.1))
      (fun t => t.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.2.2.2.1, (t.1, t.2.1)))
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      (fun _ _ => by simp only [id_eq, Prod.mk.injEq]; tauto)).symm
    have hid : J.map id = J := map_id_probDist J
    rw [hid] at h
    exact h
  -- Realize the `(S, U, X, T, Y, Y₁)` marginal on `ΩP = base × (PE × PN)`!
  let base := wcsiBase pS pU pX pT
  let PE := wcsiPE ε hε0 hε1
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let PN : ProbDist (Fin k) := ProbDist.uniform
  let ΩP := base.prod (PE.prod PN)
  let bTil (ω : (Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) × (Bool × Fin k)) :
      Option Bool := if ω.2.1 then none else some ω.1.2.2.1.1
  let R_rv (ω : (Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) × (Bool × Fin k)) :
      Bool := ω.1.2.2.2 (bTil ω, ω.2.2)
  let proj (ω : (Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool)) × (Bool × Fin k)) :
      Fin kS × Fin kU × (Bool × Fin k) × (Option Bool × Fin k → Bool) ×
      (Fin 3 × Fin k × Bool) × (Option Bool × Fin k) :=
    (ω.1.1, ω.1.2.1, ω.1.2.2.1, ω.1.2.2.2,
      (boolSum ω.1.2.2.1.1 (R_rv ω), finAdd hk ω.1.2.2.1.2 ω.2.2, ω.2.1),
      (bTil ω, ω.2.2))
  have hJ_marg : (J.map fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1)) =
      ΩP.map proj :=
    wcsi_joint_marg ε hε0 hε1 k hk pS pU pX pT pV
  -- Pull both CMI terms onto `ΩP`:
  have hpull1 : cMI J (fun t => t.2.1) (fun t => t.2.2.2.2.2.1) (fun t => (t.1, t.2.2.2.1)) =
      cMI ΩP (fun ω => ω.1.2.1) (fun ω => (bTil ω, ω.2.2)) (fun ω => (ω.1.1, ω.1.2.2.2)) := by
    unfold cMI
    have h1 : J.map (fun t => (t.2.1, t.2.2.2.2.2.1, (t.1, t.2.2.2.1))) =
        (J.map fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1)).map
          (fun z => (z.2.1, z.2.2.2.2.2, (z.1, z.2.2.2.1))) := by rw [map_comp_probDist]; rfl
    rw [h1, hJ_marg, map_comp_probDist]; rfl
  have hpull2 : cMI J (fun t => (t.2.2.2.1, t.2.2.1)) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1)) =
      cMI ΩP (fun ω => (ω.1.2.2.2, ω.1.2.2.1))
        (fun ω => (boolSum ω.1.2.2.1.1 (R_rv ω), finAdd hk ω.1.2.2.1.2 ω.2.2, ω.2.1))
        (fun ω => (ω.1.1, ω.1.2.1)) := by
    unfold cMI
    have h1 : J.map (fun t => ((t.2.2.2.1, t.2.2.1), t.2.2.2.2.1, (t.1, t.2.1))) =
        (J.map fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1)).map
          (fun z => ((z.2.2.2.1, z.2.2.1), z.2.2.2.2.1, (z.1, z.2.1))) := by rw [map_comp_probDist]; rfl
    rw [h1, hJ_marg, map_comp_probDist]; rfl
  -- **Step 1**: `I(U; Y₁ | S, T) = (1 - ε) * (H(B | S) - H(B | S, U))`.
  have hTerm1 : cMI ΩP (fun ω => ω.1.2.1) (fun ω => (bTil ω, ω.2.2)) (fun ω => (ω.1.1, ω.1.2.2.2)) =
      (1 - ε) * (cEnt base (fun t => t.2.2.1.1) Prod.fst -
        cEnt base (fun t => t.2.2.1.1) (fun t => (t.1, t.2.1))) :=
    wcsi_cMI_U_Y1_eq ε hε0 hε1 k hk pS pU pX pT
  -- **Step 2**: `I((T, X); Y | S, U) ≤ H(B + R | S, U, E)`.
  have hTerm2 : cMI ΩP (fun ω => (ω.1.2.2.2, ω.1.2.2.1))
      (fun ω => (boolSum ω.1.2.2.1.1 (R_rv ω), finAdd hk ω.1.2.2.1.2 ω.2.2, ω.2.1))
      (fun ω => (ω.1.1, ω.1.2.1)) ≤
      cEnt ΩP (fun ω => boolSum ω.1.2.2.1.1 (R_rv ω)) (fun ω => (ω.2.1, (ω.1.1, ω.1.2.1))) :=
    wcsi_cMI_TX_Y_le ε hε0 hε1 k hk pS pU pX pT
  -- **Step 3**: `H(B + R | E, S, U) ≤ (1 - ε) * log2 3 + ε * (5/4 + (1/4) * H(B | S, U))`.
  have hTerm3 : cEnt ΩP (fun ω => boolSum ω.1.2.2.1.1 (R_rv ω)) (fun ω => (ω.2.1, (ω.1.1, ω.1.2.1))) ≤
      (1 - ε) * log2 3 + ε * ((5 / 4 : ℝ) + (1 / 4 : ℝ) * cEnt base (fun t => t.2.2.1.1) (fun t => (t.1, t.2.1))) :=
    wcsi_cEnt_sum_le ε hε0 hε1 k hk pS pU pX pT
  -- **Step 4**: Combine Steps 1–3 using `H(B | S) ≤ 1`, `H(B | S, U) ≤ 1`, and `ε ≥ 4/5`!
  have hHBS_le1 : cEnt base (fun t => t.2.2.1.1) Prod.fst ≤ 1 := by
    have h := cEnt_le_log2_card base (fun t => t.2.2.1.1) Prod.fst
    simp [Fintype.card_bool, log2, hlog2_pos.ne'] at h; exact h
  have hHBSU_le1 : cEnt base (fun t => t.2.2.1.1) (fun t => (t.1, t.2.1)) ≤ 1 := by
    have h := cEnt_le_log2_card base (fun t => t.2.2.1.1) (fun t => (t.1, t.2.1))
    simp [Fintype.card_bool, log2, hlog2_pos.ne'] at h; exact h
  have hstep_final :
      (1 - ε) * (cEnt base (fun t => t.2.2.1.1) Prod.fst -
          cEnt base (fun t => t.2.2.1.1) (fun t => (t.1, t.2.1))) +
        ((1 - ε) * log2 3 + ε * ((5 / 4 : ℝ) + (1 / 4 : ℝ) * cEnt base (fun t => t.2.2.1.1) (fun t => (t.1, t.2.1)))) ≤
      (1 - ε) * log2 3 + (3 / 2) * ε := by
    have h1 : (1 - ε) * cEnt base (fun t => t.2.2.1.1) Prod.fst ≤ (1 - ε) * 1 :=
      mul_le_mul_of_nonneg_left hHBS_le1 (by linarith)
    have h2 : (ε / 4 - (1 - ε)) * cEnt base (fun t => t.2.2.1.1) (fun t => (t.1, t.2.1)) ≤
        (ε / 4 - (1 - ε)) * 1 :=
      mul_le_mul_of_nonneg_left hHBSU_le1 (by linarith)
    set a := cEnt base (fun t => t.2.2.1.1) Prod.fst
    set b := cEnt base (fun t => t.2.2.1.1) (fun t => (t.1, t.2.1))
    linarith
  have hstep12 :
      cMI J (fun t => t.2.1) (fun t => t.2.2.2.2.2.1) (fun t => (t.1, t.2.2.2.1)) +
      (cMI J (fun t => t.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1, t.2.2.2.1)) +
       cMI J (fun t => t.2.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1))) ≤
      (1 - ε) * log2 3 + (3 / 2) * ε := by
    rw [hcomb, hpull1, hpull2, hTerm1]
    exact (add_le_add le_rfl (hTerm2.trans hTerm3)).trans hstep_final
  have hpen0' : 0 ≤ cMI J (fun t => t.2.2.2.2.2.1) (fun t => t.2.2.2.2.2.2)
      (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1)) := hpen0
  calc cMI J (fun t => t.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1, t.2.2.2.1)) +
        cMI J (fun t => t.2.1) (fun t => t.2.2.2.2.2.1) (fun t => (t.1, t.2.2.2.1)) +
        cMI J (fun t => t.2.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1)) -
        cMI J (fun t => t.2.2.2.2.2.1) (fun t => t.2.2.2.2.2.2)
          (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1))
      ≤ cMI J (fun t => t.2.1) (fun t => t.2.2.2.2.2.1) (fun t => (t.1, t.2.2.2.1)) +
          (cMI J (fun t => t.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1, t.2.2.2.1)) +
           cMI J (fun t => t.2.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1))) := by
        have hre : cMI J (fun t => t.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1, t.2.2.2.1)) +
            cMI J (fun t => t.2.1) (fun t => t.2.2.2.2.2.1) (fun t => (t.1, t.2.2.2.1)) +
            cMI J (fun t => t.2.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1)) =
            cMI J (fun t => t.2.1) (fun t => t.2.2.2.2.2.1) (fun t => (t.1, t.2.2.2.1)) +
            (cMI J (fun t => t.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1, t.2.2.2.1)) +
             cMI J (fun t => t.2.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1))) := by ring
        rw [hre]; exact sub_le_self _ hpen0'
    _ ≤ (1 - ε) * log2 3 + (3 / 2) * ε := hstep12

/-! ### 4. 1-Line Deterministic 2-Use Override & Exact Derivative on `W_CSI(ε, 6)` -/

/-- 1-letter optimal deterministic relay rule on `W_CSI(ε, 6)`. -/
def overrideF1 (y₁ : Option Bool × Fin 6) : Bool :=
  match y₁.1 with
  | some false => decide (y₁.2.1 < 2)
  | some true  => decide (y₁.2.1 < 4)
  | none       => decide (y₁.2.1 < 3)

/-- 1-line causal override at time 2: when `E₂ = 1` (`y₂.1 = none`), `E₁ = 0` (`y₁.1 = some b₁`),
    and the time-1 sum `b₁ + r₁ = 1` is ambiguous, override `R₂` to signal `b₁`! -/
def overrideF2 (y₁ y₂ : Option Bool × Fin 6) : Bool :=
  if y₂.1 = none ∧ y₁.1 = some false ∧ overrideF1 y₁ = true then true
  else if y₂.1 = none ∧ y₁.1 = some true ∧ overrideF1 y₁ = false then false
  else overrideF1 y₂

/-- Anti-correlated 2-use input distribution on `(Bool × Fin 6) × (Bool × Fin 6)` with
    `P(B₁ = B₂) = 1/2 - 2δ` and independent i.i.d. uniform masks `M₁, M₂ ∈ Fin 6`. -/
noncomputable def antiCorrInput (δ : ℝ) (hδ1 : -1 / 4 < δ) (hδ2 : δ < 1 / 4) :
    ProbDist ((Bool × Fin 6) × (Bool × Fin 6)) where
  pmf x := (if x.1.1 = x.2.1 then (1 / 4 : ℝ) - δ else (1 / 4 : ℝ) + δ) / 36
  nonneg x := div_nonneg (by split_ifs <;> linarith) (by norm_num)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp [Finset.sum_const]
    ring

private def fin3Case {α : Type} (a b c : α) : Fin 3 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private lemma fin3Case_zero {α : Type} (a b c : α) : fin3Case a b c 0 = a := rfl
private lemma fin3Case_one {α : Type} (a b c : α) : fin3Case a b c 1 = b := rfl
private lemma fin3Case_two {α : Type} (a b c : α) : fin3Case a b c 2 = c := rfl

/-- Explicit affine joint probabilities `P(B₁ + R₁ = s₁, B₂ + R₂ = s₂ | E₁ = e₁, E₂ = e₂)`
    under `(overrideF1, overrideF2)` and `antiCorrInput δ`. -/
noncomputable def qAff (δ : ℝ) (e₁ e₂ : Bool) : Fin 3 → Fin 3 → ℝ :=
  match e₁, e₂ with
  -- (false, false): no override
  | false, false =>
      fin3Case
        (fin3Case (1 / 9 - 4 * δ / 9) (1 / 9) (1 / 9 + 4 * δ / 9))
        (fin3Case (1 / 9) (1 / 9) (1 / 9))
        (fin3Case (1 / 9 + 4 * δ / 9) (1 / 9) (1 / 9 - 4 * δ / 9))
  -- (true, false): no override
  | true, false =>
      fin3Case
        (fin3Case (1 / 12 - δ / 3) (1 / 12) (1 / 12 + δ / 3))
        (fin3Case (1 / 6) (1 / 6) (1 / 6))
        (fin3Case (1 / 12 + δ / 3) (1 / 12) (1 / 12 - δ / 3))
  -- (true, true): no override
  | true, true =>
      fin3Case
        (fin3Case (1 / 16 - δ / 4) (1 / 8) (1 / 16 + δ / 4))
        (fin3Case (1 / 8) (1 / 4) (1 / 8))
        (fin3Case (1 / 16 + δ / 4) (1 / 8) (1 / 16 - δ / 4))
  -- (false, true): OVERRIDE AT `s₁ = 1`!
  | false, true =>
      fin3Case
        (fin3Case (1 / 12 - δ / 3) (1 / 6) (1 / 12 + δ / 3))
        (fin3Case (1 / 12 + δ / 3) (1 / 6 - 2 * δ / 3) (1 / 12 + δ / 3))
        (fin3Case (1 / 12 + δ / 3) (1 / 6) (1 / 12 - δ / 3))

/-- Exact per-use rate `R_override ε δ` of the 1-line deterministic 2-use override on `W_CSI(ε, 6)`. -/
noncomputable def R_override (ε δ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ e₁ : Bool, ∑ e₂ : Bool,
    (if e₁ then ε else 1 - ε) * (if e₂ then ε else 1 - ε) *
    ∑ s₁ : Fin 3, ∑ s₂ : Fin 3, negPLogP (qAff δ e₁ e₂ s₁ s₂)

/-- Exact finite count of `(n₁, n₂) ∈ Fin 6 × Fin 6` producing `(s₁, s₂)` given `(e₁, e₂, b₁, b₂)`. -/
private def overrideCount (e₁ e₂ b₁ b₂ : Bool) (s₁ s₂ : Fin 3) : ℕ :=
  ∑ n₁ : Fin 6, ∑ n₂ : Fin 6,
    let btil₁ := if e₁ then (none : Option Bool) else some b₁
    let btil₂ := if e₂ then (none : Option Bool) else some b₂
    if s₁ = boolSum b₁ (overrideF1 (btil₁, n₁)) ∧ s₂ = boolSum b₂ (overrideF2 (btil₁, n₁) (btil₂, n₂))
    then 1 else 0

private lemma qAff_eq_sum_overrideCount (δ : ℝ) (e₁ e₂ : Bool) (s₁ s₂ : Fin 3) :
    (∑ b₁ : Bool, ∑ b₂ : Bool,
      (if b₁ = b₂ then (1 / 4 : ℝ) - δ else (1 / 4 : ℝ) + δ) *
        ((overrideCount e₁ e₂ b₁ b₂ s₁ s₂ : ℝ) / 36)) = qAff δ e₁ e₂ s₁ s₂ := by
  have h1 : ∀ (c00 c01 c10 c11 : ℕ),
      overrideCount e₁ e₂ false false s₁ s₂ = c00 →
      overrideCount e₁ e₂ false true s₁ s₂ = c01 →
      overrideCount e₁ e₂ true false s₁ s₂ = c10 →
      overrideCount e₁ e₂ true true s₁ s₂ = c11 →
      (∑ b₁ : Bool, ∑ b₂ : Bool,
        (if b₁ = b₂ then (1 / 4 : ℝ) - δ else (1 / 4 : ℝ) + δ) *
          ((overrideCount e₁ e₂ b₁ b₂ s₁ s₂ : ℝ) / 36)) =
      ((1 / 4 : ℝ) - δ) * ((c00 + c11 : ℕ) : ℝ) / 36 +
      ((1 / 4 : ℝ) + δ) * ((c01 + c10 : ℕ) : ℝ) / 36 := by
    intro c00 c01 c10 c11 h00 h01 h10 h11
    rw [Fintype.sum_bool]
    simp_rw [Fintype.sum_bool]
    rw [h00, h01, h10, h11]
    push_cast; simp; ring
  have hsame : ∀ e₁ e₂ s₁ s₂,
      overrideCount e₁ e₂ false false s₁ s₂ + overrideCount e₁ e₂ true true s₁ s₂ =
      match e₁, e₂, s₁.1, s₂.1 with
      | false, false, 0, 0 => 16 | false, false, 0, 1 => 8 | false, false, 0, 2 => 0
      | false, false, 1, 0 => 8  | false, false, 1, 1 => 8 | false, false, 1, 2 => 8
      | false, false, 2, 0 => 0  | false, false, 2, 1 => 8 | false, false, 2, 2 => 16
      | true,  false, 0, 0 => 12 | true,  false, 0, 1 => 6 | true,  false, 0, 2 => 0
      | true,  false, 1, 0 => 12 | true,  false, 1, 1 => 12| true,  false, 1, 2 => 12
      | true,  false, 2, 0 => 0  | true,  false, 2, 1 => 6 | true,  false, 2, 2 => 12
      | true,  true,  0, 0 => 9  | true,  true,  0, 1 => 9 | true,  true,  0, 2 => 0
      | true,  true,  1, 0 => 9  | true,  true,  1, 1 => 18| true,  true,  1, 2 => 9
      | true,  true,  2, 0 => 0  | true,  true,  2, 1 => 9 | true,  true,  2, 2 => 9
      | false, true,  0, 0 => 12 | false, true,  0, 1 => 12| false, true,  0, 2 => 0
      | false, true,  1, 0 => 0  | false, true,  1, 1 => 24| false, true,  1, 2 => 0
      | false, true,  2, 0 => 0  | false, true,  2, 1 => 12| false, true,  2, 2 => 12
      | _, _, _, _ => 0 := by decide
  have hdiff : ∀ e₁ e₂ s₁ s₂,
      overrideCount e₁ e₂ false true s₁ s₂ + overrideCount e₁ e₂ true false s₁ s₂ =
      match e₁, e₂, s₁.1, s₂.1 with
      | false, false, 0, 0 => 0  | false, false, 0, 1 => 8 | false, false, 0, 2 => 16
      | false, false, 1, 0 => 8  | false, false, 1, 1 => 8 | false, false, 1, 2 => 8
      | false, false, 2, 0 => 16 | false, false, 2, 1 => 8 | false, false, 2, 2 => 0
      | true,  false, 0, 0 => 0  | true,  false, 0, 1 => 6 | true,  false, 0, 2 => 12
      | true,  false, 1, 0 => 12 | true,  false, 1, 1 => 12| true,  false, 1, 2 => 12
      | true,  false, 2, 0 => 12 | true,  false, 2, 1 => 6 | true,  false, 2, 2 => 0
      | true,  true,  0, 0 => 0  | true,  true,  0, 1 => 9 | true,  true,  0, 2 => 9
      | true,  true,  1, 0 => 9  | true,  true,  1, 1 => 18| true,  true,  1, 2 => 9
      | true,  true,  2, 0 => 9  | true,  true,  2, 1 => 9 | true,  true,  2, 2 => 0
      | false, true,  0, 0 => 0  | false, true,  0, 1 => 12| false, true,  0, 2 => 12
      | false, true,  1, 0 => 12 | false, true,  1, 1 => 0 | false, true,  1, 2 => 12
      | false, true,  2, 0 => 12 | false, true,  2, 1 => 12| false, true,  2, 2 => 0
      | _, _, _, _ => 0 := by decide
  rw [h1 _ _ _ _ rfl rfl rfl rfl, hsame e₁ e₂ s₁ s₂, hdiff e₁ e₂ s₁ s₂]
  cases e₁ <;> cases e₂ <;> fin_cases s₁ <;> fin_cases s₂ <;>
    simp [qAff, fin3Case] <;> ring

private lemma twoUseDMC_wcsi6_trans (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (b₁ b₂ : Bool) (m₁ m₂ : Fin 6) (s₁ s₂ : Fin 3) (z₁ z₂ : Fin 6) (e₁ e₂ : Bool) :
    (twoUseDMC (wcsiW1 ε hε0 hε1 6 (by norm_num)) (wcsiW2 (by norm_num)) overrideF1 overrideF2).trans
      ((b₁, m₁), (b₂, m₂)) ((s₁, z₁, e₁), (s₂, z₂, e₂)) =
    let btil₁ := if e₁ then (none : Option Bool) else some b₁
    let btil₂ := if e₂ then (none : Option Bool) else some b₂
    let n₁ := finSub (by norm_num) m₁ z₁
    let n₂ := finSub (by norm_num) m₂ z₂
    if s₁ = boolSum b₁ (overrideF1 (btil₁, n₁)) ∧ s₂ = boolSum b₂ (overrideF2 (btil₁, n₁) (btil₂, n₂)) then
      (if e₁ then ε else 1 - ε) * (if e₂ then ε else 1 - ε) / 36
    else 0 := by
  dsimp only [twoUseDMC, wcsiW1, wcsiW2]
  let btil₁ := if e₁ then (none : Option Bool) else some b₁
  let btil₂ := if e₂ then (none : Option Bool) else some b₂
  let n₁ := finSub (by norm_num) m₁ z₁
  let n₂ := finSub (by norm_num) m₂ z₂
  rw [Finset.sum_eq_single (btil₁, n₁)]
  · rw [Finset.sum_eq_single (btil₂, n₂)]
    · have hw1 : (match btil₁ with | none => ε | some b' => if b' = b₁ then 1 - ε else 0) =
          if e₁ then ε else 1 - ε := by dsimp only [btil₁]; cases e₁ <;> simp
      have hw2 : (match btil₂ with | none => ε | some b' => if b' = b₂ then 1 - ε else 0) =
          if e₂ then ε else 1 - ε := by dsimp only [btil₂]; cases e₂ <;> simp
      have hz1 : z₁ = finAdd (by norm_num) m₁ n₁ := (finAdd_finSub (by norm_num) m₁ z₁).symm
      have hz2 : z₂ = finAdd (by norm_num) m₂ n₂ := (finAdd_finSub (by norm_num) m₂ z₂).symm
      have he1 : e₁ = btil₁.isNone := by dsimp only [btil₁]; cases e₁ <;> rfl
      have he2 : e₂ = btil₂.isNone := by dsimp only [btil₂]; cases e₂ <;> rfl
      dsimp only
      by_cases hcond : s₁ = boolSum b₁ (overrideF1 (btil₁, n₁)) ∧
          s₂ = boolSum b₂ (overrideF2 (btil₁, n₁) (btil₂, n₂))
      · rw [ite_eq_left ⟨hcond.1, hz1, he1⟩, ite_eq_left ⟨hcond.2, hz2, he2⟩, ite_eq_left hcond, hw1, hw2]
        cases e₁ <;> cases e₂ <;> simp <;> ring
      · rw [ite_eq_right hcond, hw1, hw2]
        by_cases h1 : s₁ = boolSum b₁ (overrideF1 (btil₁, n₁))
        · have h2 : ¬ (s₂ = boolSum b₂ (overrideF2 (btil₁, n₁) (btil₂, n₂))) := fun h => hcond ⟨h1, h⟩
          have h2' : ¬ (s₂ = boolSum b₂ (overrideF2 (btil₁, n₁) (btil₂, n₂)) ∧
              z₂ = finAdd (by norm_num) m₂ n₂ ∧ e₂ = btil₂.isNone) := fun h => h2 h.1
          rw [ite_eq_right h2']; ring
        · have h1' : ¬ (s₁ = boolSum b₁ (overrideF1 (btil₁, n₁)) ∧
              z₁ = finAdd (by norm_num) m₁ n₁ ∧ e₁ = btil₁.isNone) := fun h => h1 h.1
          rw [ite_eq_right h1']; ring
    · intro y₂ _ hy₂
      by_cases hcond2 : z₂ = finAdd (by norm_num) m₂ y₂.2 ∧ e₂ = y₂.1.isNone
      · have hn2 : y₂.2 = n₂ := finAdd_inj_right (by norm_num) m₂
          (hcond2.1.symm.trans (finAdd_finSub (by norm_num) m₂ z₂).symm)
        have hb2 : y₂.1 ≠ btil₂ := fun hb => hy₂ (Prod.ext hb hn2)
        have hw0 : (match y₂.1 with | none => ε | some b' => if b' = b₂ then 1 - ε else 0) = 0 := by
          cases hopt : y₂.1 with
          | none =>
            exfalso; apply hb2; rw [hopt]; dsimp only [btil₂]
            have : e₂ = true := by rw [hcond2.2, hopt]; rfl
            simp [this]
          | some b' =>
            have he2 : e₂ = false := by rw [hcond2.2, hopt]; rfl
            have hne : b' ≠ b₂ := fun h => by
              apply hb2; rw [hopt, h]; dsimp only [btil₂]; simp [he2]
            simp [hne]
        rw [hw0]; ring
      · have hnot : ¬ (s₂ = boolSum b₂ (overrideF2 (btil₁, n₁) y₂) ∧
            z₂ = finAdd (by norm_num) m₂ y₂.2 ∧ e₂ = y₂.1.isNone) := fun h => hcond2 ⟨h.2.1, h.2.2⟩
        rw [ite_eq_right hnot]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y₁ _ hy₁
    refine Finset.sum_eq_zero fun y₂ _ => ?_
    by_cases hcond1 : z₁ = finAdd (by norm_num) m₁ y₁.2 ∧ e₁ = y₁.1.isNone
    · have hn1 : y₁.2 = n₁ := finAdd_inj_right (by norm_num) m₁
        (hcond1.1.symm.trans (finAdd_finSub (by norm_num) m₁ z₁).symm)
      have hb1 : y₁.1 ≠ btil₁ := fun hb => hy₁ (Prod.ext hb hn1)
      have hw0 : (match y₁.1 with | none => ε | some b' => if b' = b₁ then 1 - ε else 0) = 0 := by
        cases hopt : y₁.1 with
        | none =>
          exfalso; apply hb1; rw [hopt]; dsimp only [btil₁]
          have : e₁ = true := by rw [hcond1.2, hopt]; rfl
          simp [this]
        | some b' =>
          have he1 : e₁ = false := by rw [hcond1.2, hopt]; rfl
          have hne : b' ≠ b₁ := fun h => by
            apply hb1; rw [hopt, h]; dsimp only [btil₁]; simp [he1]
          simp [hne]
      rw [hw0]; ring
    · have hnot : ¬ (s₁ = boolSum b₁ (overrideF1 y₁) ∧
          z₁ = finAdd (by norm_num) m₁ y₁.2 ∧ e₁ = y₁.1.isNone) := fun h => hcond1 ⟨h.2.1, h.2.2⟩
      rw [ite_eq_right hnot]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma dmc_mutualInfo_eq_sub {A B : Type} [Fintype A] [Fintype B]
    (W : DMC A B) (P : ProbDist A) :
    W.mutualInfo P =
      shannonEntropy ((W.joint P).map Prod.snd) -
      ∑ x, P.pmf x * shannonEntropy ⟨W.trans x, W.nonneg x, W.sum_one x⟩ := by
  classical
  let J := W.joint P
  change mutualInfo J = _
  have hid : J = J.map (fun z => (z.1, z.2)) := (map_id_probDist J).symm
  have hmi : mutualInfo J = shannonEntropy (J.map Prod.snd) - cEnt J Prod.snd Prod.fst := by
    conv_lhs => rw [hid]
    exact mutualInfo_eq_shannonEntropy_sub_cEnt J Prod.fst Prod.snd
  rw [hmi]
  have hfst : ∀ x, (J.map Prod.fst).pmf x = P.pmf x := fun x => by
    simp only [ProbDist.map, J, DMC.joint]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp only [↓reduceIte, ← Finset.mul_sum, W.sum_one, mul_one]
    · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [hx']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsw : cEnt J Prod.snd Prod.fst =
      shannonEntropy (J.map fun z => (z.1, z.2)) - shannonEntropy (J.map Prod.fst) := by
    unfold cEnt; congr 1
    exact shannonEntropy_map_eq_of_iff J _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
  have hK : ∀ x y, (J.map fun z => (z.1, z.2)).pmf (x, y) = (J.map Prod.fst).pmf x * W.trans x y := by
    intro x y; rw [hfst, ← hid]; rfl
  rw [hsw, shannonEntropy_pair_sub_fst_of_kernel J Prod.fst Prod.snd W hK]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [hfst]

/-- **Exact closed-form 2-use mutual information**: for every `ε ∈ [0, 1]` and `δ ∈ (-1/4, 1/4)`,
    `(twoUseDMC (wcsiW1 ε 6) (wcsiW2 6) overrideF1 overrideF2).mutualInfo (antiCorrInput δ) / 2 = R_override ε δ`. -/
theorem twoUseDMC_wcsi6_mutualInfo (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (δ : ℝ) (hδ1 : -1 / 4 < δ) (hδ2 : δ < 1 / 4) :
    (twoUseDMC (wcsiW1 ε hε0 hε1 6 (by norm_num)) (wcsiW2 (by norm_num)) overrideF1 overrideF2).mutualInfo
      (antiCorrInput δ hδ1 hδ2) / 2 = R_override ε δ := by
  classical
  set W := twoUseDMC (wcsiW1 ε hε0 hε1 6 (by norm_num)) (wcsiW2 (by norm_num)) overrideF1 overrideF2
  set P := antiCorrInput δ hδ1 hδ2
  set J := W.joint P
  -- `W.mutualInfo P = H(Y) - H(Y | X)` where `H(Y | X) = ∑ x, P(x) H(W(·|x))`.
  have hMI_eq : W.mutualInfo P =
      shannonEntropy (J.map Prod.snd) -
      ∑ x, P.pmf x * shannonEntropy ⟨W.trans x, W.nonneg x, W.sum_one x⟩ :=
    dmc_mutualInfo_eq_sub W P
  -- Define `PE` and `PN6` to compute `H(W(·|x)) = 2 * binaryEntropy ε + 2 * log2 6`!
  let PE : ProbDist Bool :=
    ⟨fun e => if e then ε else 1 - ε,
     fun e => by cases e <;> simp <;> linarith,
     by rw [Fintype.sum_bool]; simp⟩
  let PN6 : ProbDist (Fin 6) := ProbDist.uniform
  let P_EN := (PE.prod PE).prod (PN6.prod PN6)
  have hH_PEN : shannonEntropy P_EN = 2 * binaryEntropy ε + 2 * log2 6 := by
    have hHE : shannonEntropy PE = binaryEntropy ε := by
      unfold shannonEntropy binaryEntropy; rw [Fintype.sum_bool]; simp [PE]
    have hHN : shannonEntropy PN6 = log2 6 := by
      rw [(shannonEntropy_eq_log2_card_iff PN6).mpr rfl]; simp
    dsimp only [P_EN]
    rw [shannonEntropy_prod, shannonEntropy_prod, shannonEntropy_prod, hHE, hHN]; ring
  -- For every `x`, `W(·|x)` is an injective pushforward of `P_EN`!
  have hrow : ∀ x, shannonEntropy ⟨W.trans x, W.nonneg x, W.sum_one x⟩ =
      2 * binaryEntropy ε + 2 * log2 6 := by
    rintro ⟨⟨b₁, m₁⟩, ⟨b₂, m₂⟩⟩
    let emb : (Bool × Bool) × (Fin 6 × Fin 6) → (Fin 3 × Fin 6 × Bool) × (Fin 3 × Fin 6 × Bool) :=
      fun p =>
        let btil₁ := if p.1.1 then none else some b₁
        let btil₂ := if p.1.2 then none else some b₂
        ((boolSum b₁ (overrideF1 (btil₁, p.2.1)), finAdd (by norm_num) m₁ p.2.1, p.1.1),
         (boolSum b₂ (overrideF2 (btil₁, p.2.1) (btil₂, p.2.2)), finAdd (by norm_num) m₂ p.2.2, p.1.2))
    have hemb_inj : Function.Injective emb := by
      rintro ⟨⟨e₁, e₂⟩, ⟨n₁, n₂⟩⟩ ⟨⟨e₁', e₂'⟩, ⟨n₁', n₂'⟩⟩ h
      simp only [emb, Prod.mk.injEq] at h
      rcases h with ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩
      exact Prod.ext rfl (Prod.ext (finAdd_inj_right (by norm_num) m₁ h1) (finAdd_inj_right (by norm_num) m₂ h2))
    have hrow_eq : (⟨W.trans ((b₁, m₁), (b₂, m₂)), W.nonneg _, W.sum_one _⟩ :
        ProbDist ((Fin 3 × Fin 6 × Bool) × (Fin 3 × Fin 6 × Bool))) = P_EN.map emb := by
      refine probDist_ext fun ⟨⟨s₁, z₁, e₁⟩, ⟨s₂, z₂, e₂⟩⟩ => ?_
      change W.trans ((b₁, m₁), (b₂, m₂)) ((s₁, z₁, e₁), (s₂, z₂, e₂)) = _
      rw [twoUseDMC_wcsi6_trans]
      simp only [ProbDist.map]
      let n₁ := finSub (by norm_num) m₁ z₁
      let n₂ := finSub (by norm_num) m₂ z₂
      by_cases hcond : s₁ = boolSum b₁ (overrideF1 ((if e₁ then none else some b₁), n₁)) ∧
          s₂ = boolSum b₂ (overrideF2 ((if e₁ then none else some b₁), n₁) ((if e₂ then none else some b₂), n₂))
      · rw [ite_eq_left hcond]
        symm
        rw [Finset.sum_eq_single ((e₁, e₂), (n₁, n₂))]
        · have he : emb ((e₁, e₂), (n₁, n₂)) = ((s₁, z₁, e₁), (s₂, z₂, e₂)) := by
            simp only [emb, ← hcond.1, ← hcond.2]
            exact Prod.ext (Prod.ext rfl (Prod.ext (finAdd_finSub _ _ _) rfl))
              (Prod.ext rfl (Prod.ext (finAdd_finSub _ _ _) rfl))
          rw [ite_eq_left he]
          simp only [P_EN, ProbDist.prod, PE, PN6, ProbDist.uniform, Fintype.card_fin]
          cases e₁ <;> cases e₂ <;> simp <;> ring
        · intro p _ hp
          rw [ite_eq_right]; intro heq
          apply hp; apply hemb_inj
          have he : emb ((e₁, e₂), (n₁, n₂)) = ((s₁, z₁, e₁), (s₂, z₂, e₂)) := by
            simp only [emb, ← hcond.1, ← hcond.2]
            exact Prod.ext (Prod.ext rfl (Prod.ext (finAdd_finSub _ _ _) rfl))
              (Prod.ext rfl (Prod.ext (finAdd_finSub _ _ _) rfl))
          exact heq.trans he.symm
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hcond]
        symm
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [ite_eq_right]; intro heq
        rcases p with ⟨⟨e₁', e₂'⟩, ⟨n₁', n₂'⟩⟩
        simp only [emb, Prod.mk.injEq] at heq
        rcases heq with ⟨⟨hs1, hz1, rfl⟩, ⟨hs2, hz2, rfl⟩⟩
        have hn1 : n₁' = n₁ := finAdd_inj_right (by norm_num) m₁ (hz1.trans (finAdd_finSub (by norm_num) m₁ z₁).symm)
        have hn2 : n₂' = n₂ := finAdd_inj_right (by norm_num) m₂ (hz2.trans (finAdd_finSub (by norm_num) m₂ z₂).symm)
        subst hn1 hn2
        exact hcond ⟨hs1.symm, hs2.symm⟩
    rw [hrow_eq, shannonEntropy_map_injective P_EN hemb_inj, hH_PEN]
  -- Now evaluate the output marginal `J.map Prod.snd`!
  -- `P_Y((s₁, z₁, e₁), (s₂, z₂, e₂)) = (1/36) * PE(e₁) * PE(e₂) * qAff δ e₁ e₂ s₁ s₂`!
  have hY_pmf : ∀ s₁ s₂ z₁ z₂ e₁ e₂,
      (J.map Prod.snd).pmf ((s₁, z₁, e₁), (s₂, z₂, e₂)) =
      (PN6.pmf z₁ * PN6.pmf z₂) * (PE.pmf e₁ * PE.pmf e₂ * qAff δ e₁ e₂ s₁ s₂) := by
    intro s₁ s₂ z₁ z₂ e₁ e₂
    have hsum : (J.map Prod.snd).pmf ((s₁, z₁, e₁), (s₂, z₂, e₂)) =
        ∑ x : (Bool × Fin 6) × (Bool × Fin 6), P.pmf x * W.trans x ((s₁, z₁, e₁), (s₂, z₂, e₂)) := by
      simp only [ProbDist.map, J, DMC.joint]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single ((s₁, z₁, e₁), (s₂, z₂, e₂))]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    -- Reindex `m₁ ↦ finSub m₁ z₁` and `m₂ ↦ finSub m₂ z₂`!
    let subEquiv (z : Fin 6) : Fin 6 ≃ Fin 6 :=
      { toFun := fun m => finSub (by norm_num) m z
        invFun := fun n => finSub (by norm_num) n z
        left_inv := fun m => by
          ext; simp only [finSub]; have hm := m.2; have hz := z.2
          omega
        right_inv := fun n => by
          ext; simp only [finSub]; have hn := n.2; have hz := z.2
          omega }
    have hstep1 : (∑ b₁ : Bool, ∑ m₁ : Fin 6, ∑ b₂ : Bool, ∑ m₂ : Fin 6,
        P.pmf ((b₁, m₁), (b₂, m₂)) * W.trans ((b₁, m₁), (b₂, m₂)) ((s₁, z₁, e₁), (s₂, z₂, e₂))) =
        (PN6.pmf z₁ * PN6.pmf z₂) * (PE.pmf e₁ * PE.pmf e₂) *
        ∑ b₁ : Bool, ∑ b₂ : Bool,
          (if b₁ = b₂ then (1 / 4 : ℝ) - δ else (1 / 4 : ℝ) + δ) *
            ((overrideCount e₁ e₂ b₁ b₂ s₁ s₂ : ℝ) / 36) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      trans ∑ n₁ : Fin 6, ∑ n₂ : Fin 6,
          P.pmf ((b₁, (subEquiv z₁).symm n₁), (b₂, (subEquiv z₂).symm n₂)) *
          W.trans ((b₁, (subEquiv z₁).symm n₁), (b₂, (subEquiv z₂).symm n₂)) ((s₁, z₁, e₁), (s₂, z₂, e₂))
      · refine Fintype.sum_equiv (subEquiv z₁) _ _ fun m₁ => ?_
        refine Fintype.sum_equiv (subEquiv z₂) _ _ fun m₂ => ?_
        simp
      have hterm : ∀ n₁ n₂ : Fin 6,
          P.pmf ((b₁, (subEquiv z₁).symm n₁), (b₂, (subEquiv z₂).symm n₂)) *
          W.trans ((b₁, (subEquiv z₁).symm n₁), (b₂, (subEquiv z₂).symm n₂)) ((s₁, z₁, e₁), (s₂, z₂, e₂)) =
          (PN6.pmf z₁ * PN6.pmf z₂) * (PE.pmf e₁ * PE.pmf e₂) *
          ((if b₁ = b₂ then (1 / 4 : ℝ) - δ else (1 / 4 : ℝ) + δ) / 36) *
          (if s₁ = boolSum b₁ (overrideF1 ((if e₁ then none else some b₁), n₁)) ∧
              s₂ = boolSum b₂ (overrideF2 ((if e₁ then none else some b₁), n₁) ((if e₂ then none else some b₂), n₂))
           then (1 : ℝ) else 0) := fun n₁ n₂ => by
        rw [twoUseDMC_wcsi6_trans]
        have h1 : finSub (by norm_num) ((subEquiv z₁).symm n₁) z₁ = n₁ := (subEquiv z₁).apply_symm_apply n₁
        have h2 : finSub (by norm_num) ((subEquiv z₂).symm n₂) z₂ = n₂ := (subEquiv z₂).apply_symm_apply n₂
        rw [h1, h2]
        simp only [P, antiCorrInput, PN6, PE, ProbDist.uniform, Fintype.card_fin]
        split_ifs <;> norm_num <;> ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hcnt : (∑ n₁ : Fin 6, ∑ n₂ : Fin 6,
          (if s₁ = boolSum b₁ (overrideF1 ((if e₁ then none else some b₁), n₁)) ∧
              s₂ = boolSum b₂ (overrideF2 ((if e₁ then none else some b₁), n₁) ((if e₂ then none else some b₂), n₂))
           then (1 : ℝ) else 0)) = (overrideCount e₁ e₂ b₁ b₂ s₁ s₂ : ℝ) := by
        unfold overrideCount; push_cast
        exact Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => by split_ifs <;> simp
      rw [hcnt]; ring
    rw [hstep1, qAff_eq_sum_overrideCount]; ring
  -- Compute `H(Y) = 2 * log2 6 + 2 * binaryEntropy ε + 2 * R_override ε δ`!
  -- Realize `J.map Prod.snd` up to permutation as `(PN6 × PN6) × P_ES` where `P_ES` has kernel `qAff` from `PE × PE`!
  let K_q : DMC (Bool × Bool) (Fin 3 × Fin 3) :=
    ⟨fun ee ss => qAff δ ee.1 ee.2 ss.1 ss.2,
     fun ee ss => by
       rcases ee with ⟨e₁, e₂⟩; rcases ss with ⟨s₁, s₂⟩
       cases e₁ <;> cases e₂ <;> fin_cases s₁ <;> fin_cases s₂ <;>
         simp [qAff, fin3Case] <;> linarith,
     fun ee => by
       rcases ee with ⟨e₁, e₂⟩
       rw [Fintype.sum_prod_type]
       simp_rw [Fin.sum_univ_three]
       cases e₁ <;> cases e₂ <;>
         simp only [qAff, fin3Case_zero, fin3Case_one, fin3Case_two] <;> ring⟩
  let P_ES : ProbDist ((Bool × Bool) × (Fin 3 × Fin 3)) := K_q.joint (PE.prod PE)
  let swapY : (Fin 3 × Fin 6 × Bool) × (Fin 3 × Fin 6 × Bool) ≃
      (Fin 6 × Fin 6) × ((Bool × Bool) × (Fin 3 × Fin 3)) :=
    { toFun := fun y => ((y.1.2.1, y.2.2.1), ((y.1.2.2, y.2.2.2), (y.1.1, y.2.1)))
      invFun := fun p => ((p.2.2.1, p.1.1, p.2.1.1), (p.2.2.2, p.1.2, p.2.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hHY_gen : ∀ (PY : ProbDist ((Fin 3 × Fin 6 × Bool) × (Fin 3 × Fin 6 × Bool))),
      (∀ s₁ s₂ z₁ z₂ e₁ e₂,
        PY.pmf ((s₁, z₁, e₁), (s₂, z₂, e₂)) =
        (PN6.pmf z₁ * PN6.pmf z₂) * (PE.pmf e₁ * PE.pmf e₂ * qAff δ e₁ e₂ s₁ s₂)) →
      shannonEntropy PY = 2 * log2 6 + 2 * binaryEntropy ε + 2 * R_override ε δ := by
    intro PY hPY
    have hY_eq : PY.map swapY = (PN6.prod PN6).prod P_ES := by
      refine probDist_ext fun ⟨⟨z₁, z₂⟩, ⟨⟨e₁, e₂⟩, ⟨s₁, s₂⟩⟩⟩ => ?_
      dsimp only [ProbDist.map]
      rw [Finset.sum_eq_single ((s₁, z₁, e₁), (s₂, z₂, e₂))]
      · dsimp only [swapY, Equiv.coe_fn_mk]
        rw [ite_eq_left rfl, hPY]
        change (PN6.pmf z₁ * PN6.pmf z₂) * (PE.pmf e₁ * PE.pmf e₂ * qAff δ e₁ e₂ s₁ s₂) =
          (PN6.pmf z₁ * PN6.pmf z₂) * ((PE.pmf e₁ * PE.pmf e₂) * qAff δ e₁ e₂ s₁ s₂)
        ring
      · intro y _ hy
        rw [ite_eq_right]; intro heq
        apply hy; exact swapY.injective heq
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1 : shannonEntropy PY = shannonEntropy ((PN6.prod PN6).prod P_ES) := by
      rw [← hY_eq]; exact (shannonEntropy_map_injective PY swapY.injective).symm
    rw [h1, shannonEntropy_prod, shannonEntropy_prod]
    have hHN : shannonEntropy PN6 = log2 6 := by
      rw [(shannonEntropy_eq_log2_card_iff PN6).mpr rfl]; simp
    have hHE : shannonEntropy PE = binaryEntropy ε := by
      unfold shannonEntropy binaryEntropy; rw [Fintype.sum_bool]; simp [PE]
    have hHPES : shannonEntropy P_ES = 2 * binaryEntropy ε + 2 * R_override ε δ := by
      have hdmc := shannonEntropy_dmc_joint (PE.prod PE) K_q
      rw [hdmc, shannonEntropy_prod, hHE]
      have h2 : ∑ e₁ : Bool, ∑ e₂ : Bool,
          (PE.prod PE).pmf (e₁, e₂) * shannonEntropy ⟨K_q.trans (e₁, e₂), K_q.nonneg _, K_q.sum_one _⟩ =
          2 * R_override ε δ := by
        unfold R_override
        have hsum : ∑ e₁ : Bool, ∑ e₂ : Bool,
            (PE.prod PE).pmf (e₁, e₂) * shannonEntropy ⟨K_q.trans (e₁, e₂), K_q.nonneg _, K_q.sum_one _⟩ =
            ∑ e₁ : Bool, ∑ e₂ : Bool,
              (if e₁ then ε else 1 - ε) * (if e₂ then ε else 1 - ε) *
              ∑ s₁ : Fin 3, ∑ s₂ : Fin 3, negPLogP (qAff δ e₁ e₂ s₁ s₂) := by
          refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
          change ((if e₁ then ε else 1 - ε) * (if e₂ then ε else 1 - ε)) *
              shannonEntropy ⟨K_q.trans (e₁, e₂), K_q.nonneg _, K_q.sum_one _⟩ = _
          apply congrArg (((if e₁ then ε else 1 - ε) * (if e₂ then ε else 1 - ε)) * ·)
          unfold shannonEntropy
          rw [Fintype.sum_prod_type]
        rw [hsum]; ring
      rw [Fintype.sum_prod_type, h2]; ring
    rw [hHN, hHPES]; ring
  have hHY : shannonEntropy (J.map Prod.snd) =
      2 * log2 6 + 2 * binaryEntropy ε + 2 * R_override ε δ := hHY_gen (J.map Prod.snd) hY_pmf
  rw [hMI_eq, hHY]
  simp_rw [hrow, ← Finset.sum_mul, P.sum_one, one_mul]
  ring

/-! ### 5. Exact Value and Derivative of `R_override ε δ` at `δ = 0` -/

private lemma hasDerivAt_negPLogP_affine {c m : ℝ} (hc : 0 < c) :
    HasDerivAt (fun δ : ℝ => negPLogP (c + m * δ)) (-m * (Real.log c + 1) / Real.log 2) 0 := by
  have heq : (fun δ : ℝ => negPLogP (c + m * δ)) =ᶠ[nhds (0 : ℝ)]
      (fun δ : ℝ => -(c + m * δ) * Real.log (c + m * δ) / Real.log 2) := by
    have hcont : Continuous (fun δ : ℝ => c + m * δ) := continuous_const.add (continuous_const.mul continuous_id)
    have hmem : (fun δ : ℝ => c + m * δ) ⁻¹' Set.Ioi 0 ∈ nhds (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by simpa using hc))
    filter_upwards [hmem] with δ hδ
    have hnot : ¬ (c + m * δ ≤ 0) := not_le.mpr hδ
    unfold negPLogP log2
    simp only [hnot, ↓reduceIte]; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hlin : HasDerivAt (fun δ : ℝ => c + m * δ) m 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul m).const_add c
  have hneg : HasDerivAt (fun δ : ℝ => -(c + m * δ)) (-m) 0 := hlin.neg
  have hlog : HasDerivAt (fun δ : ℝ => Real.log (c + m * δ)) (m / c) 0 := by
    have h := hlin.log (by simpa using hc.ne')
    simpa [div_eq_mul_inv] using h
  have hmul := (hneg.mul hlog).div_const (Real.log 2)
  convert hmul using 1
  simp only [mul_zero, add_zero]
  field_simp [hc.ne', (Real.log_pos one_lt_two).ne']
  ring

private lemma hasDerivAt_negPLogP_pair_zero {c m : ℝ} (hc : 0 < c) :
    HasDerivAt (fun δ : ℝ => negPLogP (c - m * δ) + negPLogP (c + m * δ)) 0 0 := by
  have h1 : HasDerivAt (fun δ : ℝ => negPLogP (c + (-m) * δ)) (-(-m) * (Real.log c + 1) / Real.log 2) 0 :=
    hasDerivAt_negPLogP_affine hc
  have h1' : HasDerivAt (fun δ : ℝ => negPLogP (c - m * δ)) (m * (Real.log c + 1) / Real.log 2) 0 := by
    convert h1 using 1
    · funext δ; congr 1; ring
    · ring
  have h2 := hasDerivAt_negPLogP_affine (m := m) hc
  convert h1'.add h2 using 1
  ring

/-- Value at `δ = 0`: `R_override ε 0 = (1 - ε) * log2 3 + (3 / 2) * ε`. -/
theorem R_override_zero (ε : ℝ) :
    R_override ε 0 = (1 - ε) * log2 3 + (3 / 2) * ε := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_inv : ∀ a : ℝ, 0 < a → negPLogP (1 / a) = (1 / a) * log2 a := fun a ha => by
    unfold negPLogP log2
    have hnot : ¬ (a⁻¹ ≤ 0) := not_le.mpr (inv_pos.mpr ha)
    simp only [one_div, hnot, ↓reduceIte, Real.log_inv]
    ring
  have hlog2_2 : log2 2 = 1 := by unfold log2; exact div_self hlog2_pos.ne'
  have hlog2_4 : log2 4 = 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log2_mul_pos (by norm_num) (by norm_num), hlog2_2]; ring
  have hlog2_6 : log2 6 = 1 + log2 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, log2_mul_pos (by norm_num) (by norm_num), hlog2_2]
  have hlog2_8 : log2 8 = 3 := by
    rw [show (8 : ℝ) = 2 * 4 by norm_num, log2_mul_pos (by norm_num) (by norm_num), hlog2_2, hlog2_4]; ring
  have hlog2_9 : log2 9 = 2 * log2 3 := by
    rw [show (9 : ℝ) = 3 * 3 by norm_num, log2_mul_pos (by norm_num) (by norm_num)]; ring
  have hlog2_12 : log2 12 = 2 + log2 3 := by
    rw [show (12 : ℝ) = 4 * 3 by norm_num, log2_mul_pos (by norm_num) (by norm_num), hlog2_4]
  have hlog2_16 : log2 16 = 4 := by
    rw [show (16 : ℝ) = 4 * 4 by norm_num, log2_mul_pos (by norm_num) (by norm_num), hlog2_4]; ring
  unfold R_override
  rw [Fintype.sum_bool]
  simp_rw [Fintype.sum_bool, Fin.sum_univ_three]
  simp only [qAff, fin3Case_zero, fin3Case_one, fin3Case_two,
    mul_zero, sub_zero, add_zero, zero_div, ↓reduceIte, Bool.false_eq_true]
  rw [hlog_inv 9 (by norm_num), hlog_inv 12 (by norm_num), hlog_inv 6 (by norm_num),
      hlog_inv 16 (by norm_num), hlog_inv 8 (by norm_num), hlog_inv 4 (by norm_num),
      hlog2_4, hlog2_6, hlog2_8, hlog2_9, hlog2_12, hlog2_16]
  ring

private lemma hasDerivAt_pair_add_const {f : ℝ → ℝ} (hf : HasDerivAt f 0 0) (c : ℝ) :
    HasDerivAt (fun δ : ℝ => f δ + f δ + c) 0 0 := by
  have h := (hf.add hf).add (hasDerivAt_const (0 : ℝ) c)
  have heq : (f + f) + (fun _ : ℝ => c) = fun δ => f δ + f δ + c := rfl
  rw [heq, add_zero, add_zero] at h
  exact h

private lemma hasDerivAt_pair_add_const_add {f g : ℝ → ℝ} {dg : ℝ}
    (hf : HasDerivAt f 0 0) (c : ℝ) (hg : HasDerivAt g dg 0) :
    HasDerivAt (fun δ : ℝ => f δ + f δ + c + g δ) dg 0 := by
  have h := (hasDerivAt_pair_add_const hf c).add hg
  have heq : (fun δ : ℝ => f δ + f δ + c) + g = fun δ => f δ + f δ + c + g δ := rfl
  rw [heq, zero_add] at h
  exact h

private lemma hasDerivAt_lincomb4 {f1 f2 f3 f4 : ℝ → ℝ} {a b c d d1 d2 d3 d4 : ℝ}
    (h1 : HasDerivAt f1 d1 0) (h2 : HasDerivAt f2 d2 0)
    (h3 : HasDerivAt f3 d3 0) (h4 : HasDerivAt f4 d4 0) :
    HasDerivAt (fun δ : ℝ => (1 / 2 : ℝ) * (a * f1 δ + b * f2 δ + c * f3 δ + d * f4 δ))
      ((1 / 2 : ℝ) * (a * d1 + b * d2 + c * d3 + d * d4)) 0 := by
  have h := ((((h1.const_mul a).add (h2.const_mul b)).add (h3.const_mul c)).add
    (h4.const_mul d)).const_mul (1 / 2 : ℝ)
  exact h

private noncomputable def rOverTT (δ : ℝ) : ℝ :=
  (negPLogP (1 / 16 - (1 / 4) * δ) + negPLogP (1 / 16 + (1 / 4) * δ)) +
  (negPLogP (1 / 16 - (1 / 4) * δ) + negPLogP (1 / 16 + (1 / 4) * δ)) +
  (4 * negPLogP (1 / 8) + negPLogP (1 / 4))

private noncomputable def rOverTF (δ : ℝ) : ℝ :=
  (negPLogP (1 / 12 - (1 / 3) * δ) + negPLogP (1 / 12 + (1 / 3) * δ)) +
  (negPLogP (1 / 12 - (1 / 3) * δ) + negPLogP (1 / 12 + (1 / 3) * δ)) +
  (2 * negPLogP (1 / 12) + 3 * negPLogP (1 / 6))

private noncomputable def rOverFT (δ : ℝ) : ℝ :=
  (negPLogP (1 / 12 - (1 / 3) * δ) + negPLogP (1 / 12 + (1 / 3) * δ)) +
  (negPLogP (1 / 12 - (1 / 3) * δ) + negPLogP (1 / 12 + (1 / 3) * δ)) +
  2 * negPLogP (1 / 6) +
  (negPLogP (1 / 12 + (1 / 3) * δ) + negPLogP (1 / 6 + (-2 / 3) * δ) + negPLogP (1 / 12 + (1 / 3) * δ))

private noncomputable def rOverFF (δ : ℝ) : ℝ :=
  (negPLogP (1 / 9 - (4 / 9) * δ) + negPLogP (1 / 9 + (4 / 9) * δ)) +
  (negPLogP (1 / 9 - (4 / 9) * δ) + negPLogP (1 / 9 + (4 / 9) * δ)) +
  5 * negPLogP (1 / 9)

private lemma R_override_eq_lincomb4 (ε : ℝ) :
    R_override ε = fun δ : ℝ =>
      (1 / 2 : ℝ) * (ε * ε * rOverTT δ + ε * (1 - ε) * rOverTF δ +
        (1 - ε) * ε * rOverFT δ + (1 - ε) * (1 - ε) * rOverFF δ) := by
  funext δ
  unfold R_override
  rw [Fintype.sum_bool]
  simp_rw [Fintype.sum_bool]
  have e1 : 1 / 16 - δ / 4 = 1 / 16 - 1 / 4 * δ := by ring
  have e2 : 1 / 16 + δ / 4 = 1 / 16 + 1 / 4 * δ := by ring
  have e3 : 1 / 12 - δ / 3 = 1 / 12 - 1 / 3 * δ := by ring
  have e4 : 1 / 12 + δ / 3 = 1 / 12 + 1 / 3 * δ := by ring
  have e5 : 1 / 6 - 2 * δ / 3 = 1 / 6 + (-2 / 3) * δ := by ring
  have e6 : 1 / 9 - 4 * δ / 9 = 1 / 9 - 4 / 9 * δ := by ring
  have e7 : 1 / 9 + 4 * δ / 9 = 1 / 9 + 4 / 9 * δ := by ring
  have hTT : (∑ s₁ : Fin 3, ∑ s₂ : Fin 3, negPLogP (qAff δ true true s₁ s₂)) = rOverTT δ := by
    simp_rw [Fin.sum_univ_three]
    simp only [qAff, fin3Case_zero, fin3Case_one, fin3Case_two, rOverTT, e1, e2]; ring
  have hTF : (∑ s₁ : Fin 3, ∑ s₂ : Fin 3, negPLogP (qAff δ true false s₁ s₂)) = rOverTF δ := by
    simp_rw [Fin.sum_univ_three]
    simp only [qAff, fin3Case_zero, fin3Case_one, fin3Case_two, rOverTF, e3, e4]; ring
  have hFT : (∑ s₁ : Fin 3, ∑ s₂ : Fin 3, negPLogP (qAff δ false true s₁ s₂)) = rOverFT δ := by
    simp_rw [Fin.sum_univ_three]
    simp only [qAff, fin3Case_zero, fin3Case_one, fin3Case_two, rOverFT, e3, e4, e5]; ring
  have hFF : (∑ s₁ : Fin 3, ∑ s₂ : Fin 3, negPLogP (qAff δ false false s₁ s₂)) = rOverFF δ := by
    simp_rw [Fin.sum_univ_three]
    simp only [qAff, fin3Case_zero, fin3Case_one, fin3Case_two, rOverFF, e6, e7]; ring
  simp only [↓reduceIte, Bool.false_eq_true, hTT, hTF, hFT, hFF]
  ring

/-- **Exact first derivative at `δ = 0`**: `HasDerivAt (R_override ε) (ε * (1 - ε) / 3) 0`. -/
theorem hasDerivAt_R_override (ε : ℝ) :
    HasDerivAt (R_override ε) (ε * (1 - ε) / 3) 0 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [R_override_eq_lincomb4]
  have hd16 := hasDerivAt_negPLogP_pair_zero (c := 1 / 16) (m := 1 / 4) (by norm_num)
  have hd12 := hasDerivAt_negPLogP_pair_zero (c := 1 / 12) (m := 1 / 3) (by norm_num)
  have hd9  := hasDerivAt_negPLogP_pair_zero (c := 1 / 9) (m := 4 / 9) (by norm_num)
  have hd_ov1 := hasDerivAt_negPLogP_affine (c := 1 / 12) (m := 1 / 3) (by norm_num)
  have hd_ov2 := hasDerivAt_negPLogP_affine (c := 1 / 6) (m := -2 / 3) (by norm_num)
  have hd_ov : HasDerivAt
      (fun δ : ℝ => negPLogP (1 / 12 + (1 / 3) * δ) + negPLogP (1 / 6 + (-2 / 3) * δ) +
        negPLogP (1 / 12 + (1 / 3) * δ)) (2 / 3) 0 := by
    convert (hd_ov1.add hd_ov2).add hd_ov1 using 1
    have hlog12 : Real.log (1 / 12 : ℝ) = -Real.log 12 := by rw [one_div, Real.log_inv]
    have hlog6 : Real.log (1 / 6 : ℝ) = -Real.log 6 := by rw [one_div, Real.log_inv]
    have h12 : Real.log (12 : ℝ) = Real.log 2 + Real.log 6 := by
      rw [show (12 : ℝ) = 2 * 6 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    rw [hlog12, hlog6, h12]
    field_simp [hlog2_pos.ne']; ring
  have h_tt : HasDerivAt rOverTT 0 0 :=
    hasDerivAt_pair_add_const hd16 (4 * negPLogP (1 / 8) + negPLogP (1 / 4))
  have h_tf : HasDerivAt rOverTF 0 0 :=
    hasDerivAt_pair_add_const hd12 (2 * negPLogP (1 / 12) + 3 * negPLogP (1 / 6))
  have h_ft : HasDerivAt rOverFT (2 / 3) 0 :=
    hasDerivAt_pair_add_const_add hd12 (2 * negPLogP (1 / 6)) hd_ov
  have h_ff : HasDerivAt rOverFF 0 0 :=
    hasDerivAt_pair_add_const hd9 (5 * negPLogP (1 / 9))
  have hall := hasDerivAt_lincomb4
    (a := ε * ε) (b := ε * (1 - ε)) (c := (1 - ε) * ε) (d := (1 - ε) * (1 - ε))
    h_tt h_tf h_ft h_ff
  have hval : (1 / 2 : ℝ) * (ε * ε * 0 + ε * (1 - ε) * 0 + (1 - ε) * ε * (2 / 3) + (1 - ε) * (1 - ε) * 0) =
      ε * (1 - ε) / 3 := by ring
  rw [hval] at hall
  exact hall

private lemma exists_pos_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt f d 0) (hdpos : 0 < d) :
    ∃ δ : ℝ, -1 / 4 < δ ∧ δ < 1 / 4 ∧ f 0 < f δ := by
  have htend := hd.tendsto_slope_zero_right
  have hev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < δ⁻¹ • (f (0 + δ) - f 0) :=
    htend.eventually (Ioi_mem_nhds hdpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  let δ : ℝ := min (r / 2) (1 / 8)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_lt_r : dist δ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hslope : (0 : ℝ) < δ⁻¹ * (f δ - f 0) := by
    simpa [smul_eq_mul, zero_add] using hr hδ_lt_r hδ_pos
  have hgt : f 0 < f δ := by
    have hmul := mul_pos hδ_pos hslope
    rw [← mul_assoc, mul_inv_cancel₀ hδ_pos.ne', one_mul] at hmul
    linarith
  exact ⟨δ, by linarith, lt_of_le_of_lt (min_le_right _ _) (by norm_num), hgt⟩

/-- Existence of an explicit small perturbation `δ ∈ (0, 1/4)` strictly beating
    `(1 - ε) * log2 3 + (3 / 2) * ε` whenever `0 < ε < 1`. -/
lemma exists_delta_R_override_gt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ δ : ℝ, -1 / 4 < δ ∧ δ < 1 / 4 ∧ (1 - ε) * log2 3 + (3 / 2) * ε < R_override ε δ := by
  rw [← R_override_zero]
  exact exists_pos_gt_of_hasDerivAt_pos (hasDerivAt_R_override ε) (by positivity)

/-! ### 6. Main Unconditional Strict Suboptimality Theorems -/

/-- **Continuum strict suboptimality of Chong–Motani (2011) Theorem 2 on `Lift(W_CSI(ε, 6))`**:
    for EVERY `ε ∈ [4/5, 1)`, the operational capacity of `Lift(W_CSI(ε, 6))` (a strictly causal
    DM relay channel with zero relay self-feedback!) strictly exceeds its Chong–Motani Theorem 2 rate. -/
theorem chongMotaniRate_lt_relayCapacity_liftWCSI (ε : ℝ) (hε_lo : 4 / 5 ≤ ε) (hε1 : ε < 1) :
    chongMotaniRate (liftWCSI ε (by linarith) hε1.le 6 (by norm_num)) <
      relayCapacity (liftWCSI ε (by linarith) hε1.le 6 (by norm_num)) := by
  have hCM := chongMotaniRate_liftWCSI_le ε hε_lo hε1.le 6 (by norm_num)
  obtain ⟨δ, hδ1, hδ2, hgt⟩ := exists_delta_R_override_gt (by linarith : 0 < ε) hε1
  have hach := twoUseDMC_mutualInfo_div_two_le_relayCapacity
    (wcsiW1 ε (by linarith) hε1.le 6 (by norm_num)) (wcsiW2 (by norm_num))
    overrideF1 overrideF2 (antiCorrInput δ hδ1 hδ2)
  rw [twoUseDMC_wcsi6_mutualInfo ε (by linarith) hε1.le δ hδ1 hδ2] at hach
  exact lt_of_le_of_lt hCM (lt_of_lt_of_le hgt hach)

/-- Same continuum strict suboptimality stated directly for `rwdCapacity` of `W_CSI(ε, 6)`. -/
theorem chongMotaniRate_lt_rwdCapacity_wcsi6 (ε : ℝ) (hε_lo : 4 / 5 ≤ ε) (hε1 : ε < 1) :
    chongMotaniRate (liftWCSI ε (by linarith) hε1.le 6 (by norm_num)) <
      rwdCapacity (wcsiW1 ε (by linarith) hε1.le 6 (by norm_num)) (wcsiW2 (by norm_num)) := by
  rw [rwdCapacity_eq_relayCapacity_lift]
  exact chongMotaniRate_lt_relayCapacity_liftWCSI ε hε_lo hε1

/-- **Unconditional strict suboptimality of Chong–Motani (2011) Theorem 2 (EGN form (7))**
    on a `Fin`-indexed strictly causal DM relay channel with zero relay self-feedback! -/
theorem exists_chongMotaniRate_lt_relayCapacity :
    ∃ (kX kXr kY kYr : ℕ) (W : RelayChannel (Fin kX) (Fin kXr) (Fin kY) (Fin kYr)),
      chongMotaniRate W < relayCapacity W := by
  let W0 := liftWCSI (4 / 5 : ℝ) (by norm_num) (by norm_num) 6 (by norm_num)
  have hlt : chongMotaniRate W0 < relayCapacity W0 :=
    chongMotaniRate_lt_relayCapacity_liftWCSI (4 / 5 : ℝ) le_rfl (by norm_num)
  let eX := Fintype.equivFin (Bool × Fin 6)
  let eXr := Fintype.equivFin (Option Bool × Fin 6 → Bool)
  let eY := Fintype.equivFin (Fin 3 × Fin 6 × Bool)
  let eYr := Fintype.equivFin (Option Bool × Fin 6)
  let W := relayChannelEquiv W0 eX eXr eY eYr
  refine ⟨_, _, _, _, W, ?_⟩
  rw [chongMotaniRate_relayChannelEquiv W0 eX eXr eY eYr,
      relayCapacity_relayChannelEquiv W0 eX eXr eY eYr]
  exact hlt

/-- **Unconditional strict suboptimality of original Chong–Motani (2011) Theorem 2**. -/
theorem exists_chongMotaniOrigRate_lt_relayCapacity :
    ∃ (kX kXr kY kYr : ℕ) (W : RelayChannel (Fin kX) (Fin kXr) (Fin kY) (Fin kYr)),
      chongMotaniOrigRate W < relayCapacity W := by
  obtain ⟨kX, kXr, kY, kYr, W, hlt⟩ := exists_chongMotaniRate_lt_relayCapacity
  exact ⟨kX, kXr, kY, kYr, W, by rw [chongMotaniOrigRate_eq_chongMotaniRate]; exact hlt⟩

/-- **Chong–Motani (2011) Theorem 2 (EGN form (7)) does NOT achieve general DM relay capacity**. -/
theorem not_forall_relayCapacity_eq_chongMotaniRate :
    ¬ (∀ (kX kXr kY kYr : ℕ) (W : RelayChannel (Fin kX) (Fin kXr) (Fin kY) (Fin kYr)),
      relayCapacity W = chongMotaniRate W) := by
  intro hall
  obtain ⟨kX, kXr, kY, kYr, W, hlt⟩ := exists_chongMotaniRate_lt_relayCapacity
  have heq := hall kX kXr kY kYr W
  linarith

/-- **Original Chong–Motani (2011) Theorem 2 does NOT achieve general DM relay capacity**. -/
theorem not_forall_relayCapacity_eq_chongMotaniOrigRate :
    ¬ (∀ (kX kXr kY kYr : ℕ) (W : RelayChannel (Fin kX) (Fin kXr) (Fin kY) (Fin kYr)),
      relayCapacity W = chongMotaniOrigRate W) := by
  intro hall
  obtain ⟨kX, kXr, kY, kYr, W, hlt⟩ := exists_chongMotaniOrigRate_lt_relayCapacity
  have heq := hall kX kXr kY kYr W
  linarith

end InfoTheory.Solutions.RelayChannelSupport.ChongMotani
