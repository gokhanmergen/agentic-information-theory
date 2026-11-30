import InfoTheory.Core
import InfoTheory.Problems.RelayChannel
import InfoTheory.Solutions.RelayChannelSupport.LTSStatement

/-!
# Bridge: our frozen relay-channel statement ↔ the lefttosolve restatement

`LTS.LTSMain` (ported in `LTSStatement.lean`) restates
`InfoTheory.Problems.RelayChannel.Statement` with plain real-valued pmfs and stochastic matrices
in place of `ProbDist` / `DMC`, and `Real.negMulLog / log 2` in place of `negPLogP`. This file
proves that on every relay channel the two capacities and the two Theorem 7 rates coincide, so
the two propositions are equivalent (`statement_iff_LTSMain`).

The only non-definitional points:
* entropy: `negMulLog p / log 2 = negPLogP p` for `p ≥ 0` (all pmfs that occur are nonnegative);
* the Theorem 7 rate is an `sSup` over bundled `ProbDist`/`DMC` kernels on our side and over
  unbundled functions with `IsPmf`/`IsKernel` side conditions on theirs; the two sets of
  candidate rates are equal.
The capacities agree definitionally (`IsRelayAchievable` differs only by `let`-bindings).
-/

open scoped BigOperators

namespace InfoTheory.Solutions.RelayChannelSupport

open InfoTheory

section Entropy

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem ent_eq_shannonEntropy (P : ProbDist α) :
    LTS.ent P.pmf = shannonEntropy P := by
  unfold LTS.ent shannonEntropy
  refine Finset.sum_congr rfl fun a _ => ?_
  have hp := P.nonneg a
  unfold negPLogP log2
  split_ifs with h
  · have : P.pmf a = 0 := le_antisymm h hp
    simp [this]
  · simp only [Real.negMulLog]
    ring

theorem push_eq_map (f : α → β) (P : ProbDist α) :
    LTS.push f P.pmf = (P.map f).pmf := by
  funext b
  unfold LTS.push ProbDist.map
  refine Finset.sum_congr rfl fun a _ => ?_
  congr

theorem cmi_eq_condMutualInfo (P : ProbDist (α × β × γ)) :
    LTS.cmi P.pmf = condMutualInfo P := by
  unfold LTS.cmi condMutualInfo
  simp only [push_eq_map, ent_eq_shannonEntropy]

end Entropy

section Theorem7

variable {X Xr Y Yr : Type*} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr]

theorem thm7Joint_pmf {Q Wc U V : Type*} [Fintype Q] [Fintype Wc] [Fintype U] [Fintype V]
    (W : RelayChannel X Xr Y Yr) (pQ : ProbDist Q) (pW : DMC Q Wc) (pU : DMC (Wc × Q) U)
    (pX : DMC (U × Q) X) (pXr : DMC (Wc × Q) Xr) (pV : DMC (U × Xr × Yr × Q) V) :
    (InfoTheory.Problems.RelayChannel.thm7Joint W pQ pW pU pX pXr pV).pmf =
      LTS.thm7Joint W.trans pQ.pmf pW.trans pU.trans pX.trans pXr.trans pV.trans := by
  funext t
  obtain ⟨q, w, u, x, xr, y, yr, v⟩ := t
  rfl

theorem thm7MinRate_eq {Q Wc U V : Type*} [Fintype Q] [Fintype Wc] [Fintype U] [Fintype V]
    (J : ProbDist (Q × Wc × U × X × Xr × Y × Yr × V)) :
    LTS.thm7MinRate J.pmf = InfoTheory.Problems.RelayChannel.thm7MinRate J := by
  unfold LTS.thm7MinRate InfoTheory.Problems.RelayChannel.thm7MinRate
  simp only [push_eq_map, cmi_eq_condMutualInfo]

/-- The two Theorem 7 rates agree on every relay channel. -/
theorem coverElGamalTheorem7Rate_eq (W : RelayChannel X Xr Y Yr) :
    LTS.coverElGamalTheorem7Rate W.trans =
      InfoTheory.Problems.RelayChannel.coverElGamalTheorem7Rate W := by
  unfold LTS.coverElGamalTheorem7Rate InfoTheory.Problems.RelayChannel.coverElGamalTheorem7Rate
  congr 1
  ext r
  constructor
  · rintro ⟨kQ, kW, kU, kV, pQ, pW, pU, pX, pXr, pV, hQ, hW, hU, hX, hXr, hV, hr⟩
    let PQ : ProbDist (Fin kQ) := ⟨pQ, hQ.1, hQ.2⟩
    let PW : DMC (Fin kQ) (Fin kW) := ⟨pW, hW.1, hW.2⟩
    let PU : DMC (Fin kW × Fin kQ) (Fin kU) := ⟨pU, hU.1, hU.2⟩
    let PX : DMC (Fin kU × Fin kQ) X := ⟨pX, hX.1, hX.2⟩
    let PXr : DMC (Fin kW × Fin kQ) Xr := ⟨pXr, hXr.1, hXr.2⟩
    let PV : DMC (Fin kU × Xr × Yr × Fin kQ) (Fin kV) := ⟨pV, hV.1, hV.2⟩
    refine ⟨kQ, kW, kU, kV, PQ, PW, PU, PX, PXr, PV, ?_⟩
    rw [hr, ← thm7MinRate_eq, thm7Joint_pmf]
  · rintro ⟨kQ, kW, kU, kV, PQ, PW, PU, PX, PXr, PV, hr⟩
    refine ⟨kQ, kW, kU, kV, PQ.pmf, PW.trans, PU.trans, PX.trans, PXr.trans, PV.trans,
      ⟨PQ.nonneg, PQ.sum_one⟩, ⟨PW.nonneg, PW.sum_one⟩, ⟨PU.nonneg, PU.sum_one⟩,
      ⟨PX.nonneg, PX.sum_one⟩, ⟨PXr.nonneg, PXr.sum_one⟩, ⟨PV.nonneg, PV.sum_one⟩, ?_⟩
    rw [hr, ← thm7MinRate_eq, thm7Joint_pmf]

/-- The two operational capacities agree on every relay channel (definitionally). -/
theorem relayCapacity_eq (W : RelayChannel X Xr Y Yr) :
    LTS.relayCapacity W.trans = InfoTheory.relayCapacity W :=
  rfl

end Theorem7

/-- Our frozen statement and the lefttosolve restatement are equivalent. -/
theorem statement_iff_LTSMain :
    InfoTheory.Problems.RelayChannel.Statement ↔ LTS.LTSMain := by
  constructor
  · intro h kX kXr kY kYr W hW
    let D : RelayChannel (Fin kX) (Fin kXr) (Fin kY) (Fin kYr) := ⟨W, hW.1, hW.2⟩
    have hD := h kX kXr kY kYr D
    rw [← relayCapacity_eq, ← coverElGamalTheorem7Rate_eq] at hD
    exact hD
  · intro h kX kXr kY kYr W
    rw [← relayCapacity_eq, ← coverElGamalTheorem7Rate_eq]
    exact h kX kXr kY kYr W.trans ⟨W.nonneg, W.sum_one⟩

theorem statement_imp_LTSMain :
    InfoTheory.Problems.RelayChannel.Statement → LTS.LTSMain :=
  statement_iff_LTSMain.mp

end InfoTheory.Solutions.RelayChannelSupport
