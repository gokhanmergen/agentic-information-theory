import InfoTheory.Solutions.RelayChannelSupport.ChongMotaniDefs
import InfoTheory.Solutions.RelayChannelSupport.ChongMotaniInequalities
import InfoTheory.Solutions.RelayChannelSupport.ChongMotaniChannelK
import InfoTheory.Solutions.RelayChannelSupport.ChongMotaniWCSI

/-!
# Chong–Motani (2011) Theorem 2: Exact Capacity on Channel `K` and Unconditional Strict Suboptimality

This top-level module brings together our complete, kernel-checked Lean 4 formalization of:

1. **Chong–Motani (2011) Theorem 2 rate region** (`ChongMotaniDefs.lean`):
   - `chongMotaniRate` (El Gamal–Nazeri / EGN form (7)) over all finite auxiliary alphabets
     `(S, U, V)` and admissible Markov kernels,
   - `chongMotaniOrigRate` (original Chong–Motani 2011, Theorem 2),
   - Exact equivalence `chongMotaniOrigRate_eq_chongMotaniRate`,
   - Dominance `coverElGamalTheorem7Rate_le_chongMotaniRate` over Cover–El Gamal Theorem 7.

2. **Theorem A — Resolution of Chong–Motani (2011) Remark 6 and strict cut-set gap on channel `K`**
   (`ChongMotaniChannelK.lean`):
   - Multi-letter converse `relayCapacity_channelK_le_chongMotaniRate : relayCapacity channelK ≤ chongMotaniRate channelK`,
   - Strict sub-cut-set capacity `relayCapacity_channelK_lt_log2_three : relayCapacity channelK < log2 3`
     and `relayCapacity_channelK_lt_cutsetBound : relayCapacity channelK < relayCutsetBound channelK`,
   - Cover–El Gamal Theorem 7 ceiling `coverElGamalTheorem7Rate_channelK_le : coverElGamalTheorem7Rate channelK ≤ 3 / 2`,
   - Explicit rational `p = 19/80` Chong–Motani witness `chongMotaniRate_channelK_gt : 15817 / 10000 < chongMotaniRate channelK`,
   - Strict separation `chongMotani_remark6_resolution : coverElGamalTheorem7Rate channelK < chongMotaniRate channelK`.

3. **Theorem B — Unconditional strict suboptimality of Chong–Motani (2011) Theorem 2**
   (`ChongMotaniInequalities.lean` and `ChongMotaniWCSI.lean`):
   - Elementary Bernoulli-sum inequality `indep_bernoulli_sum_entropy_le` (`H(B + R) ≤ 1 + (1/4) h(p) + (1/4) h(q)`),
   - Shannon-strategy lift `liftRWD` of a factorized DM relay channel without delay `(W₁, W₂)` to a
     strictly causal DM relay channel with zero relay self-feedback (`liftRWD_zero_self_feedback`) and
     exact operational capacity equivalence (`rwdCapacity_eq_relayCapacity_lift`),
   - Symbolic Chong–Motani upper bound `chongMotaniRate_liftWCSI_le`:
     for every `ε ∈ [4/5, 1]` and `k > 0`,
     `chongMotaniRate (liftWCSI ε _ _ k hk) ≤ (1 - ε) * log2 3 + (3 / 2) * ε`,
   - 1-line deterministic 2-use causal override `(overrideF1, overrideF2)` on `W_CSI(ε, 6)` with
     closed-form induced point-to-point DMC mutual information `twoUseDMC_wcsi6_mutualInfo`,
     value `R_override_zero`, and exact positive first derivative `hasDerivAt_R_override` (`ε(1-ε)/3 > 0`),
   - Unconditional achievability via `InfoTheory.Bridge.dmc_random_coding_bound` alone
     (`twoUseDMC_mutualInfo_div_two_le_relayCapacity`), yielding:
     * Continuum strict suboptimality `chongMotaniRate_lt_relayCapacity_liftWCSI` for EVERY `ε ∈ [4/5, 1)`,
     * Relay-without-delay strict separation `chongMotaniRate_lt_rwdCapacity_wcsi6`,
     * Existential strict suboptimality with zero relay self-feedback:
       `exists_chongMotaniRate_lt_relayCapacity` and `exists_chongMotaniOrigRate_lt_relayCapacity`,
     * Universal disproofs of Chong–Motani Theorem 2 tightness:
       `not_forall_relayCapacity_eq_chongMotaniRate` and `not_forall_relayCapacity_eq_chongMotaniOrigRate`.

All proofs use **zero `sorry`**, **zero custom axioms**, and depend solely on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace InfoTheory.Solutions.RelayChannelSupport.ChongMotaniSuboptimality

open InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.RelayChannel
open InfoTheory.Problems.RelayWithoutDelay
open InfoTheory.Solutions.RelayChannelSupport
open InfoTheory.Solutions.RelayChannelSupport.ChongMotani

/-! ### Part 1: Equivalence of Chong–Motani Formulations & Dominance over Theorem 7 -/

/-- Original Chong–Motani (2011, Theorem 2) rate equals the EGN form (7) rate on every DM relay channel. -/
theorem cm_orig_eq_egn {X Xr Y Yr : Type*}
    [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr]
    (W : RelayChannel X Xr Y Yr) :
    chongMotaniOrigRate W = chongMotaniRate W :=
  chongMotaniOrigRate_eq_chongMotaniRate W

/-- Chong–Motani (2011) Theorem 2 dominates Cover–El Gamal (1979) Theorem 7 on every DM relay channel. -/
theorem thm7_le_cm {X Xr Y Yr : Type*}
    [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr]
    (W : RelayChannel X Xr Y Yr) :
    coverElGamalTheorem7Rate W ≤ chongMotaniRate W :=
  coverElGamalTheorem7Rate_le_chongMotaniRate W

/-! ### Part 2 (Theorem A): Channel `K` — Remark 6 Resolution & Strict Cut-Set Gap -/

/-- Multi-letter converse on channel `K`: `C(K) ≤ R_CM(K)`. -/
theorem channelK_capacity_le_cm :
    relayCapacity channelK ≤ chongMotaniRate channelK :=
  relayCapacity_channelK_le_chongMotaniRate

/-- Operational capacity of channel `K` is strictly below `log₂ 3`. -/
theorem channelK_capacity_lt_log2_three :
    relayCapacity channelK < log2 3 :=
  relayCapacity_channelK_lt_log2_three

/-- The cut-set bound of channel `K` is at least `log₂ 3`. -/
theorem channelK_log2_three_le_cutset :
    log2 3 ≤ relayCutsetBound channelK :=
  log2_three_le_relayCutsetBound_channelK

/-- Channel `K` has a strict gap between operational capacity and the cut-set bound:
    `C(K) < C_cutset(K)`. -/
theorem channelK_capacity_lt_cutset :
    relayCapacity channelK < relayCutsetBound channelK :=
  relayCapacity_channelK_lt_cutsetBound

/-- Cover–El Gamal Theorem 7 on channel `K` is bounded above by `3/2`. -/
theorem channelK_thm7_le_three_halves :
    coverElGamalTheorem7Rate channelK ≤ 3 / 2 :=
  coverElGamalTheorem7Rate_channelK_le

/-- Explicit `p = 19/80` Chong–Motani witness certifying `R_CM(K) > 1.5817 > 3/2`. -/
theorem channelK_cm_gt_15817 :
    (15817 / 10000 : ℝ) < chongMotaniRate channelK :=
  chongMotaniRate_channelK_gt

/-- **Resolution of Chong–Motani (2011) Remark 6**: Chong–Motani Theorem 2 strictly outperforms
    Cover–El Gamal Theorem 7 on channel `K`. -/
theorem channelK_remark6_resolution :
    coverElGamalTheorem7Rate channelK < chongMotaniRate channelK :=
  chongMotani_remark6_resolution

/-! ### Part 3 (Theorem B): Unconditional Strict Suboptimality of Chong–Motani Theorem 2 -/

/-- Exact capacity identity between a factorized DM relay channel without delay `(W₁, W₂)` and its
    zero-self-feedback strictly causal Shannon-strategy lift `liftRWD W₁ W₂`. -/
theorem rwd_lift_capacity_eq {X X₁ Y₁ Y : Type*}
    [Fintype X] [Fintype X₁] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y]
    (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y) :
    rwdCapacity W₁ W₂ = relayCapacity (liftRWD W₁ W₂) :=
  rwdCapacity_eq_relayCapacity_lift W₁ W₂

/-- Symbolic Chong–Motani upper bound on `Lift(W_CSI(ε, k))` for every `ε ∈ [4/5, 1]` and `k > 0`. -/
theorem liftWCSI_cm_le (ε : ℝ) (hε_lo : 4 / 5 ≤ ε) (hε1 : ε ≤ 1) (k : ℕ) (hk : 0 < k) :
    chongMotaniRate (liftWCSI ε (by linarith) hε1 k hk) ≤ (1 - ε) * log2 3 + (3 / 2) * ε :=
  chongMotaniRate_liftWCSI_le ε hε_lo hε1 k hk

/-- **Continuum strict suboptimality of Chong–Motani (2011) Theorem 2**: for every `ε ∈ [4/5, 1)`,
    `R_CM(Lift(W_CSI(ε, 6))) < C(Lift(W_CSI(ε, 6)))` (strictly causal DM relay channel with zero
    relay self-feedback). -/
theorem liftWCSI6_cm_lt_capacity (ε : ℝ) (hε_lo : 4 / 5 ≤ ε) (hε1 : ε < 1) :
    chongMotaniRate (liftWCSI ε (by linarith) hε1.le 6 (by norm_num)) <
      relayCapacity (liftWCSI ε (by linarith) hε1.le 6 (by norm_num)) :=
  chongMotaniRate_lt_relayCapacity_liftWCSI ε hε_lo hε1

/-- **Continuum relay-without-delay separation**: for every `ε ∈ [4/5, 1)`,
    `R_CM(Lift(W_CSI(ε, 6))) < C_RWD(W_CSI(ε, 6))`. -/
theorem wcsi6_cm_lt_rwdCapacity (ε : ℝ) (hε_lo : 4 / 5 ≤ ε) (hε1 : ε < 1) :
    chongMotaniRate (liftWCSI ε (by linarith) hε1.le 6 (by norm_num)) <
      rwdCapacity (wcsiW1 ε (by linarith) hε1.le 6 (by norm_num)) (wcsiW2 (by norm_num)) :=
  chongMotaniRate_lt_rwdCapacity_wcsi6 ε hε_lo hε1

/-- `Lift(W_CSI(ε, 6))` has zero relay self-feedback: the marginal `P(Y_r | X, X_r)` is independent of `X_r`. -/
theorem liftWCSI6_zero_self_feedback (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x : Bool × Fin 6) (xr₁ xr₂ : Option Bool × Fin 6 → Bool) (yr : Option Bool × Fin 6) :
    (∑ y, (liftWCSI ε hε0 hε1 6 (by norm_num)).trans (x, xr₁) (y, yr)) =
    (∑ y, (liftWCSI ε hε0 hε1 6 (by norm_num)).trans (x, xr₂) (y, yr)) := by
  unfold liftWCSI
  rw [liftRWD_zero_self_feedback, liftRWD_zero_self_feedback]

/-- **Unconditional strict suboptimality of Chong–Motani (2011) Theorem 2 (EGN form (7))**:
    there exists a `Fin`-indexed strictly causal DM relay channel whose operational capacity
    strictly exceeds its Chong–Motani Theorem 2 rate. -/
theorem exists_cm_strictly_suboptimal :
    ∃ (kX kXr kY kYr : ℕ) (W : RelayChannel (Fin kX) (Fin kXr) (Fin kY) (Fin kYr)),
      chongMotaniRate W < relayCapacity W :=
  exists_chongMotaniRate_lt_relayCapacity

/-- **Unconditional strict suboptimality of original Chong–Motani (2011) Theorem 2**:
    there exists a `Fin`-indexed strictly causal DM relay channel whose operational capacity
    strictly exceeds `chongMotaniOrigRate W`. -/
theorem exists_cm_orig_strictly_suboptimal :
    ∃ (kX kXr kY kYr : ℕ) (W : RelayChannel (Fin kX) (Fin kXr) (Fin kY) (Fin kYr)),
      chongMotaniOrigRate W < relayCapacity W :=
  exists_chongMotaniOrigRate_lt_relayCapacity

/-- **Disproof of Chong–Motani (2011) Theorem 2 tightness (EGN form (7))**:
    `¬ (∀ W, relayCapacity W = chongMotaniRate W)`. -/
theorem not_forall_capacity_eq_cm :
    ¬ (∀ (kX kXr kY kYr : ℕ) (W : RelayChannel (Fin kX) (Fin kXr) (Fin kY) (Fin kYr)),
      relayCapacity W = chongMotaniRate W) :=
  not_forall_relayCapacity_eq_chongMotaniRate

/-- **Disproof of original Chong–Motani (2011) Theorem 2 tightness**:
    `¬ (∀ W, relayCapacity W = chongMotaniOrigRate W)`. -/
theorem not_forall_capacity_eq_cm_orig :
    ¬ (∀ (kX kXr kY kYr : ℕ) (W : RelayChannel (Fin kX) (Fin kXr) (Fin kY) (Fin kYr)),
      relayCapacity W = chongMotaniOrigRate W) :=
  not_forall_relayCapacity_eq_chongMotaniOrigRate

end InfoTheory.Solutions.RelayChannelSupport.ChongMotaniSuboptimality
