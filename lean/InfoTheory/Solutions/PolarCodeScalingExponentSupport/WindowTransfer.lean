import InfoTheory.Solutions.PolarCodeScalingExponentSupport.PrefixBounds
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.QuantileBrackets
import Mathlib.Order.Interval.Finset.Fin

/-! Transfer of prefix estimates from the finite mesh to any finite BMS. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

private theorem card_window_le {ℓ : ℕ} (B : Finset (Fin ℓ)) {a b : ℝ}
    (hab : a ≤ b) (hB : ∀ j ∈ B, a ≤ (j.val : ℝ) ∧ (j.val : ℝ) ≤ b) :
    (B.card : ℝ) ≤ b - a + 1 := by
  classical
  by_cases hne : B.Nonempty
  · let x := B.min' hne
    let y := B.max' hne
    have hx := B.min'_mem hne
    have hy := B.max'_mem hne
    have hxy : x ≤ y := B.min'_le y hy
    have hs : B ⊆ Finset.Icc x y := fun j hj =>
      Finset.mem_Icc.mpr ⟨B.min'_le j hj, B.le_max' j hj⟩
    have h := Finset.card_le_card hs
    rw [Fin.card_Icc] at h
    have hs' : (B.card : ℝ) ≤ (y.val : ℝ) + 1 - x.val := by
      have hh : (B.card : ℝ) ≤ ((y.val + 1 - x.val : ℕ) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_sub (show x.val ≤ y.val + 1 from Nat.le_succ_of_le hxy), Nat.cast_add, Nat.cast_one] at hh
      exact hh
    linarith only [hs', (hB x hx).1, (hB y hy).2]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    linarith

/-- Outside an interval of at most twice the margin plus two positions,
the child entropy or its deficit has the same absolute bound as on the mesh. -/
theorem transfer_center_window {n ℓ : ℕ} (hn : 0 < n)
    (G K : Fin ℓ → Fin ℓ → ZMod 2)
    (hK : Function.LeftInverse (kernelWord K) (kernelWord G))
    {s e : ℝ} (hs : 0 ≤ s)
    (hleft : ∀ (f : Fin n → Fin (n + 1)), Monotone f → ∀ {k : ℕ} (hk : k ≤ ℓ),
      (k : ℝ) ≤ (ℓ : ℝ) * (meshChannel hn f).channel.entropy - s →
      (k : ℝ) - (meshChannel hn f).labelPrefixEntropy K hk ≤ e)
    (hright : ∀ (f : Fin n → Fin (n + 1)), Monotone f → ∀ {k : ℕ} (hk : k ≤ ℓ),
      (ℓ : ℝ) * (meshChannel hn f).channel.entropy + s ≤ (k : ℝ) →
      (ℓ : ℝ) * (meshChannel hn f).channel.entropy -
        (meshChannel hn f).labelPrefixEntropy K hk ≤ e)
    (W : FiniteBMS) :
    ∃ B : Finset (Fin ℓ),
      (B.card : ℝ) ≤ 2 * s + 6 * ℓ / (n : ℝ) + 2 ∧
      ∀ i ∉ B, min (W.child G i).entropy (1 - (W.child G i).entropy) ≤ e := by
  classical
  obtain ⟨lo, hi, hlo, hhi, hu, hd, hgap⟩ := bms_quantile_brackets hn W
  let x := (ℓ : ℝ) * W.entropy
  let r := s + 3 * (ℓ : ℝ) / n
  let B : Finset (Fin ℓ) := Finset.univ.filter fun j => x - r < (j.val : ℝ) + 1 ∧ (j.val : ℝ) < x + r
  have hHlo := FiniteBMS.entropy_le_of_degradesTo hu
  have hHhi := FiniteBMS.entropy_le_of_degradesTo hd
  have hLo : x - r ≤ (ℓ : ℝ) * (meshChannel hn lo).channel.entropy - s := by
    have h := mul_le_mul_of_nonneg_left (show W.entropy - (meshChannel hn lo).channel.entropy ≤ 3 / (n : ℝ) by
      linarith only [hHhi, hgap]) (Nat.cast_nonneg ℓ)
    dsimp only [x, r]
    rw [show (ℓ : ℝ) * (3 / (n : ℝ)) = 3 * ℓ / n by ring] at h
    linarith only [h]
  have hHi : (ℓ : ℝ) * (meshChannel hn hi).channel.entropy + s ≤ x + r := by
    have h := mul_le_mul_of_nonneg_left (show (meshChannel hn hi).channel.entropy - W.entropy ≤ 3 / (n : ℝ) by
      linarith only [hHlo, hgap]) (Nat.cast_nonneg ℓ)
    dsimp only [x, r]
    rw [show (ℓ : ℝ) * (3 / (n : ℝ)) = 3 * ℓ / n by ring] at h
    linarith only [h]
  refine ⟨B, ?_, ?_⟩
  · have hr : 0 ≤ r := add_nonneg hs (by positivity)
    have hc := card_window_le B (a := x - r - 1) (b := x + r) (by linarith only [hr]) (by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      exact ⟨by linarith only [hj'.1], hj'.2.le⟩)
    dsimp only [r] at hc
    convert hc using 1 <;> ring
  · intro i hiB
    have hi' : (i.val : ℝ) + 1 ≤ x - r ∨ x + r ≤ (i.val : ℝ) := by
      simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] using hiB
    rcases hi' with hl | hh
    · have hp := hleft lo hlo (k := i.val + 1) i.isLt (by push_cast; exact hl.trans hLo)
      have hchild := (meshChannel hn lo).child_deficit_le_prefix G K hK i i.isLt (Nat.lt_succ_self _)
      have hmono := FiniteBMS.entropy_le_of_degradesTo (FiniteBMS.child_degradesTo hu G i)
      calc
        _ ≤ 1 - (W.child G i).entropy := min_le_right _ _
        _ ≤ 1 - ((meshChannel hn lo).channel.child G i).entropy := sub_le_sub_left hmono 1
        _ ≤ e := hchild.trans hp
    · have hp := hright hi hhi i.isLt.le (hHi.trans hh)
      have hchild := (meshChannel hn hi).child_entropy_le_residual G K hK i i.isLt.le le_rfl
      calc
        _ ≤ (W.child G i).entropy := min_le_left _ _
        _ ≤ ((meshChannel hn hi).channel.child G i).entropy :=
          FiniteBMS.entropy_le_of_degradesTo (FiniteBMS.child_degradesTo hd G i)
        _ ≤ e := hchild.trans hp

run_cmd do
  let decl := ``transfer_center_window
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
