import HLL.LiftBound
import HLL.BaseNumerics
import HLL.Reduction

/-!
# HLL eq. (42) in Lean: `HLL42` is proved

`hll42 : HLL42`. The witness is the lift (`liftLaw`, `HLL/Lifting.lean`) of HLL's Appendix-A law
`P*` (`hllPstar`, `HLL/BaseLaw.lean`) to `T̃^{⊗2}`. The chain:

1. `hllMarton_lift_ge` (HLL (51)–(52)): in bits,
   `M_{T̃^{⊗2}}(lift P*) ≥ λ² (min{a, b} + c + d) + log₂ N · credit − e`, where
   `a = I(W;Y²)`, `b = I(W;Z²)`, `c = I(U;Y²|W)`, `d = I(V;Z²|W)`, `e = I(U;V|W)` are the Marton
   quantities of `P*` on the base channel `T^{⊗2}` and `credit = Σ_ℓ Σ_i δ_i P*(X_ℓ = i)`.
2. `log₂ N = 2·10⁶` exactly (`log2_hllN`), and `credit` is an exact rational (`hllCredit_eq`).
3. `a, …, e` are signed sums of ten entropies of marginals of `P*`, each enclosed to about `10⁻⁹`
   nats by a kernel-checked certificate (`HLL/BaseNumerics.lean`).
4. Arithmetic: the lower bound is `≥ 0.60168623` nats `> 0.6016855`.

Consequently `not_statements_of_hll40 : HLL40 → ¬ BroadcastChannel.Statement ∧ ¬ …`.
-/

open scoped BigOperators

namespace InfoTheory.HLL

open InfoTheory InfoTheory.Bridge

instance hllN_neZero : NeZero hllN := ⟨by unfold hllN; exact pow_ne_zero _ (by norm_num)⟩

theorem log2_hllN : log2 (hllN : ℝ) = 2000000 := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [log2, hllN, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  field_simp
  norm_num

/-- HLL (32) `δ` as exact rationals. -/
def hllDeltaQ : Fin 2 → ℚ := ![20970790337007940 / 10 ^ 23, 1830682234153118 / 10 ^ 23]

theorem hllDelta_eq (i : Fin 2) : hllDelta i = (hllDeltaQ i : ℝ) := by
  fin_cases i <;> norm_num [hllDelta, hllDeltaQ]

/-- The expected number of exposed labels per selector draw, as a rational. -/
def hllCreditQ : ℚ :=
  ∑ ℓ : Fin 2, ∑ w : Fin 4, ∑ u : Fin 4, ∑ v : Fin 4, hllTabQ w u v *
    ∑ i : Fin 2, hllDeltaQ i * (if vecOf (hllFXQ w u v) ℓ = Fin.castSucc i then 1 else 0)

theorem hllCreditQ_eq :
    hllCreditQ = 7544965692722250673722991439 / 25000000000000000000000000000000000 := by
  decide +kernel

theorem hllCredit_eq : liftCredit hllDelta Fin.castSucc hllPstar = (hllCreditQ : ℝ) := by
  unfold liftCredit hllCreditQ
  push_cast
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [hllPstar_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hllDelta_eq]
  split_ifs <;> simp

/-- The ten entropy enclosures, assembled into bounds on the Marton quantities of `P*` (nats). -/
theorem hll_base_bounds :
    (1682916679321 / 10 ^ 15 : ℝ) ≤ Real.log 2 * iW₁ (bcPow hllBase 2) hllPstar ∧
    (1682917676128 / 10 ^ 15 : ℝ) ≤ Real.log 2 * iW₂ (bcPow hllBase 2) hllPstar ∧
    (110852759582166 / 10 ^ 15 : ℝ) ≤ Real.log 2 * iU₁W (bcPow hllBase 2) hllPstar ∧
    (80033648335098 / 10 ^ 15 : ℝ) ≤ Real.log 2 * iV₂W (bcPow hllBase 2) hllPstar ∧
    Real.log 2 * iUVW hllPstar ≤ (9264736671663 / 10 ^ 15 : ℝ) := by
  have hY := entropy_unit_fst (bcPow hllBase 2) hllPstar (fun z => z.2.1)
  have hZ := entropy_unit_fst (bcPow hllBase 2) hllPstar (fun z => z.2.2)
  have a := iW₁_eq (bcPow hllBase 2) hllPstar
  have b := iW₂_eq (bcPow hllBase 2) hllPstar
  have c := iU₁W_eq (bcPow hllBase 2) hllPstar
  have d := iV₂W_eq (bcPow hllBase 2) hllPstar
  have e := iUVW_eq hllPstar
  have l1 := entW_lo
  have u1 := entW_hi
  have l6 := entUW_lo
  have u6 := entUW_hi
  have l7 := entVW_lo
  have u7 := entVW_hi
  have l10 := entUVW_lo
  have l2 := entY_lo
  have l3 := entZ_lo
  have l4 := entWY_lo
  have u4 := entWY_hi
  have l5 := entWZ_lo
  have u5 := entWZ_hi
  have u8 := entUWY_hi
  have u9 := entVWZ_hi
  rw [a, b, c, d, e, hY, hZ]
  push_cast at l1 u1 l6 u6 l7 u7 l10 l2 l3 l4 u4 l5 u5 u8 u9
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Explicit lower bound on the lifted Appendix-A witness, in nats. -/
theorem hll42_witness :
    (60168623 / 10 ^ 8 : ℝ) ≤
      Real.log 2 * hllMarton (bcPow hllT 2) (liftLaw (N := hllN) hllPstar) := by
  have hlift := hllMarton_lift_ge (N := hllN) hllBase hllLam hllDelta Fin.castSucc
    hllLam_nonneg hllDelta_nonneg hllWeights_sum hllPstar
  have hT : bcPow (mixtureBC (N := hllN) hllBase hllLam hllDelta Fin.castSucc hllLam_nonneg
      hllDelta_nonneg hllWeights_sum) 2 = bcPow hllT 2 := rfl
  rw [hT, log2_hllN, hllCredit_eq, hllCreditQ_eq] at hlift
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨ha, hb, hc, hd, he⟩ := hll_base_bounds
  obtain ⟨⟨l2, _⟩, _⟩ := lb_prime_logs
  set a := iW₁ (bcPow hllBase 2) hllPstar
  set b := iW₂ (bcPow hllBase 2) hllPstar
  set c := iU₁W (bcPow hllBase 2) hllPstar
  set d := iV₂W (bcPow hllBase 2) hllPstar
  set e := iUVW hllPstar
  have hlam : hllLam ^ 2 = (99999977198527428838942 / 10 ^ 23 : ℝ) ^ 2 := by
    simp only [hllLam]
  have hmin : (1682916679321 / 10 ^ 15 : ℝ) ≤ min (Real.log 2 * a) (Real.log 2 * b) :=
    le_min ha (le_trans (by norm_num) hb)
  have hkey : Real.log 2 * (hllLam ^ 2 * (min a b + c + d) +
      2000000 * ((7544965692722250673722991439 / 25000000000000000000000000000000000 : ℚ) : ℝ) - e) =
      hllLam ^ 2 * (min (Real.log 2 * a) (Real.log 2 * b) + Real.log 2 * c + Real.log 2 * d) +
      Real.log 2 * (2000000 *
        ((7544965692722250673722991439 / 25000000000000000000000000000000000 : ℚ) : ℝ)) -
      Real.log 2 * e := by
    rw [← mul_min_of_nonneg _ _ hl2.le]
    ring
  have hfin : (60168623 / 10 ^ 8 : ℝ) ≤ Real.log 2 * (hllLam ^ 2 * (min a b + c + d) +
      2000000 * ((7544965692722250673722991439 / 25000000000000000000000000000000000 : ℚ) : ℝ) -
        e) := by
    rw [hkey, hlam]
    push_cast
    nlinarith [hmin, hc, hd, he, l2]
  calc (60168623 / 10 ^ 8 : ℝ) ≤ _ := hfin
    _ ≤ Real.log 2 * hllMarton (bcPow hllT 2) (liftLaw hllPstar) :=
      mul_le_mul_of_nonneg_left hlift hl2.le

/-- HLL eq. (42), at the threshold in the reduction. -/
theorem hll42 : HLL42 := by
  refine ⟨Fin 4 × (Fin 2 → Fin hllN), Fin 4, Fin 4, inferInstance, inferInstance, inferInstance,
    liftLaw (N := hllN) hllPstar, ?_⟩
  exact le_trans (by norm_num) hll42_witness

/-- **The HLL disproof, reduced to HLL (40) alone.** -/
theorem not_statements_of_hll40 (h40 : HLL40) :
    ¬ InfoTheory.Problems.BroadcastChannel.Statement ∧
      ¬ InfoTheory.Problems.MartonInnerBoundTightness.Statement :=
  not_statements_of_hll_facts h40 hll42

end InfoTheory.HLL

#print axioms InfoTheory.HLL.hll42_witness
#print axioms InfoTheory.HLL.hll42
#print axioms InfoTheory.HLL.not_statements_of_hll40
