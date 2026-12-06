import InfoTheory.Solutions.PolarCodeScalingExponentSupport.Index
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.BitEntropy
import InfoTheory.Bridge.ChannelCoding

/-!
# Entropy conservation for the frozen BSC tensor

The conditional entropy of a bit is the increment in the entropy of the
observed word and raw prefix. Summing over the scalar SC order telescopes.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open Problems.PolarCodeScalingExponent Bridge

private theorem sum_binary_field (f : ZMod 2 → ℝ) : ∑ b, f b = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- Binary entropy as the contribution between two successive prefix entropies. -/
theorem posteriorCellEntropy_chain {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    posteriorCellEntropy a b = negPLogP a + negPLogP b - negPLogP (a + b) := by
  by_cases h0 : a + b = 0
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    simp [ha', hb', posteriorCellEntropy, negPLogP]
  let s := a + b
  let q := a / s
  let r := b / s
  have hs : 0 < s := lt_of_le_of_ne (by dsimp [s]; positivity) (Ne.symm h0)
  have hq : 0 ≤ q := div_nonneg ha hs.le
  have hr : 0 ≤ r := div_nonneg hb hs.le
  have hqr : q + r = 1 := by dsimp [q, r]; rw [← add_div]; exact div_self hs.ne'
  have hqr' : 1 - q = r := by linarith
  have hcomp : binaryEntropy (min a b / s) = binaryEntropy q := by
    rcases le_total a b with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, ← show r = b / s by rfl, ← hqr', ← Known.binaryEntropy_symm]
  have hsa : s * q = a := mul_div_cancel₀ a hs.ne'
  have hsb : s * r = b := mul_div_cancel₀ b hs.ne'
  have hA := negPLogP_mul hs.le hq
  have hB := negPLogP_mul hs.le hr
  rw [hsa] at hA
  rw [hsb] at hB
  have hh : q * negPLogP s + r * negPLogP s = negPLogP s := by
    rw [← add_mul, hqr, one_mul]
  change s * binaryEntropy (min a b / s) = _
  rw [hcomp, binaryEntropy, hqr', mul_add, hA, hB]
  change s * negPLogP q + s * negPLogP r =
    s * negPLogP q + q * negPLogP s + (s * negPLogP r + r * negPLogP s) - negPLogP s
  linarith only [hh]

private def extendedPrefix {ℓ m : ℕ} (hℓ : 0 < ℓ) (k : ℕ)
    (u : PolarWord ℓ m) (i : Fin k) : ZMod 2 :=
  if hi : i.val < ℓ ^ m then u (polarIdx ℓ m hℓ ⟨i.val, hi⟩) else 0

open Classical in
private noncomputable def prefixMass {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (k : ℕ) (y : PolarOutput ℓ m) (pre : Fin k → ZMod 2) : ℝ :=
  ∑ u, if extendedPrefix hℓ k u = pre then polarBscWeight G p hp₀ hp₁ u y else 0

private theorem prefixMass_snoc {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (t : Fin (ℓ ^ m)) (y : PolarOutput ℓ m) (pre : Fin t.val → ZMod 2) (b : ZMod 2) :
    prefixMass hℓ G p hp₀ hp₁ (t.val + 1) y (Fin.snoc pre b) =
      bitChannelLik ℓ m hℓ G p hp₀ hp₁ t y pre b := by
  classical
  unfold prefixMass bitChannelLik
  refine Finset.sum_congr rfl fun u _ => ?_
  have heq : extendedPrefix hℓ (t.val + 1) u = Fin.snoc pre b ↔
      (∀ s : Fin t.val, u (polarIdx ℓ m hℓ ⟨s.val, s.isLt.trans t.isLt⟩) = pre s) ∧
        u (polarIdx ℓ m hℓ t) = b := by
    rw [funext_iff]
    constructor
    · intro h
      refine ⟨fun s => ?_, ?_⟩
      · simpa [extendedPrefix, s.isLt.trans t.isLt] using h s.castSucc
      · simpa [extendedPrefix, t.isLt, Fin.eta] using h (Fin.last t.val)
    · rintro ⟨hp, hb⟩ i
      refine Fin.lastCases ?_ (fun s => ?_) i
      · simpa [extendedPrefix, t.isLt, Fin.eta] using hb
      · simpa [extendedPrefix, s.isLt.trans t.isLt] using hp s
  by_cases h : extendedPrefix hℓ (t.val + 1) u = Fin.snoc pre b
  · simp [h, heq.mp h, polarBscWeight]
  · simp [h, mt heq.mpr h]

private theorem prefixMass_bit_sum {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (t : Fin (ℓ ^ m)) (y : PolarOutput ℓ m) (pre : Fin t.val → ZMod 2) :
    prefixMass hℓ G p hp₀ hp₁ t.val y pre =
      bitChannelLik ℓ m hℓ G p hp₀ hp₁ t y pre 0 +
        bitChannelLik ℓ m hℓ G p hp₀ hp₁ t y pre 1 := by
  classical
  unfold prefixMass bitChannelLik
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have heq : extendedPrefix hℓ t.val u = pre ↔
      ∀ s : Fin t.val, u (polarIdx ℓ m hℓ ⟨s.val, s.isLt.trans t.isLt⟩) = pre s := by
    rw [funext_iff]
    simp [extendedPrefix, fun (s : Fin t.val) => s.isLt.trans t.isLt]
  by_cases h : extendedPrefix hℓ t.val u = pre
  · have hh := heq.mp h
    have hb : u (polarIdx ℓ m hℓ t) = 0 ∨ u (polarIdx ℓ m hℓ t) = 1 := by
      generalize u (polarIdx ℓ m hℓ t) = b
      fin_cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hb with hb | hb <;> simp [h, hh, hb, polarBscWeight]
  · simp [h, mt heq.mpr h]

private noncomputable def prefixEntropyMass {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (k : ℕ) : ℝ :=
  ∑ y : PolarOutput ℓ m, ∑ pre : Fin k → ZMod 2,
    negPLogP (prefixMass hℓ G p hp₀ hp₁ k y pre)

/-- Each frozen conditional bit entropy is the increment in prefix entropy
with the uniform input normalizer. -/
private theorem bitEntropy_prefix_increment {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (t : Fin (ℓ ^ m)) :
    polarBitEntropy hℓ G p hp₀ hp₁ t =
      (1 / (Fintype.card (PolarWord ℓ m) : ℝ)) *
        (prefixEntropyMass (m := m) hℓ G p hp₀ hp₁ (t.val + 1) -
          prefixEntropyMass (m := m) hℓ G p hp₀ hp₁ t.val) := by
  classical
  unfold polarBitEntropy prefixEntropyMass
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← (Fin.snocEquiv (fun _ : Fin (t.val + 1) => ZMod 2)).sum_comp,
    Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun pre _ => ?_
  simp only [Fin.snocEquiv_apply, prefixMass_snoc, prefixMass_bit_sum]
  rw [sum_binary_field]
  exact posteriorCellEntropy_chain
    (bitChannelLik_nonneg hℓ G p hp₀ hp₁ t y pre 0)
    (bitChannelLik_nonneg hℓ G p hp₀ hp₁ t y pre 1)

private theorem bsc_col_sum (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (b : Bool) :
    (∑ c : ZMod 2, (bsc p hp₀ hp₁).trans (decide (c = 1)) b) = 1 := by
  rw [sum_binary_field]
  cases b <;> norm_num [bsc]

private theorem prefixEntropyMass_zero {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (hG : IsInvertibleKernel ℓ G) (p : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    prefixEntropyMass (m := m) hℓ G p hp₀ hp₁ 0 = 0 := by
  classical
  have hm (y : PolarOutput ℓ m) (pre : Fin 0 → ZMod 2) :
      prefixMass hℓ G p hp₀ hp₁ 0 y pre = 1 := by
    have hu (u : PolarWord ℓ m) : extendedPrefix hℓ 0 u = pre := Subsingleton.elim _ _
    simp only [prefixMass, hu, ite_true, polarBscWeight]
    let e := Equiv.ofBijective (polarEncode ℓ m G) (polarEncode_bijective ℓ m G hG)
    have hh := e.sum_comp (fun a => ∏ j, (bsc p hp₀ hp₁).trans (decide (a j = 1)) (y j))
    change (∑ u : PolarWord ℓ m, ∏ j, (bsc p hp₀ hp₁).trans
      (decide (polarEncode ℓ m G u j = 1)) (y j)) = _ at hh
    rw [hh, ← Fintype.prod_sum (fun j (c : ZMod 2) =>
      (bsc p hp₀ hp₁).trans (decide (c = 1)) (y j)), Finset.prod_eq_one]
    exact fun j _ => bsc_col_sum p hp₀ hp₁ (y j)
  simp [prefixEntropyMass, hm, negPLogP, log2]

private theorem bsc_row_entropy (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x : Bool) :
    shannonEntropy (dmcRow (bsc p hp₀ hp₁) x) = binaryEntropy p := by
  cases x <;> simp [shannonEntropy, dmcRow, bsc, Fintype.sum_bool, binaryEntropy, add_comm]

private theorem tensorBsc_row_entropy {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (u : PolarWord ℓ m) :
    (∑ y : PolarOutput ℓ m, negPLogP (polarBscWeight G p hp₀ hp₁ u y)) =
      ((ℓ ^ m : ℕ) : ℝ) * binaryEntropy p := by
  let e := polarIndexEquiv ℓ m hℓ
  let eY := Equiv.arrowCongr e (Equiv.refl Bool)
  let Q (i : Fin (ℓ ^ m)) := dmcRow (bsc p hp₀ hp₁) (decide (polarEncode ℓ m G u (e i) = 1))
  rw [← eY.sum_comp]
  have hweight (y : Fin (ℓ ^ m) → Bool) :
      polarBscWeight G p hp₀ hp₁ u (eY y) = (piProdDist Q).pmf y := by
    unfold polarBscWeight
    rw [← e.prod_comp]
    simp only [eY, Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply, e.symm_apply_apply]
    rfl
  simp only [hweight]
  change shannonEntropy (piProdDist Q) = _
  simp [shannonEntropy_piProdDist, Q, bsc_row_entropy]

private theorem prefixEntropyMass_full {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    prefixEntropyMass (m := m) hℓ G p hp₀ hp₁ (ℓ ^ m) =
      (Fintype.card (PolarWord ℓ m) : ℝ) * (((ℓ ^ m : ℕ) : ℝ) * binaryEntropy p) := by
  classical
  let e := Equiv.arrowCongr (polarIndexEquiv ℓ m hℓ).symm (Equiv.refl (ZMod 2))
  have he : extendedPrefix hℓ (ℓ ^ m) = e := by
    funext u i
    simp [extendedPrefix, e, Equiv.arrowCongr_apply, i.isLt]
  have hmass (y : PolarOutput ℓ m) (u : PolarWord ℓ m) :
      prefixMass hℓ G p hp₀ hp₁ (ℓ ^ m) y (e u) = polarBscWeight G p hp₀ hp₁ u y := by
    simp only [prefixMass, he, e.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold prefixEntropyMass
  simp_rw [← e.sum_comp, hmass]
  rw [Finset.sum_comm]
  simp [tensorBsc_row_entropy hℓ]

/-- The mean entropy of the frozen tensor bit-channels is the original BSC
entropy, regardless of the invertible binary kernel or tensor depth. -/
theorem frozen_bitEntropy_conservation {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (hG : IsInvertibleKernel ℓ G)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (∑ t, polarBitEntropy (m := m) hℓ G p hp₀ hp₁ t) =
      ((ℓ ^ m : ℕ) : ℝ) * binaryEntropy p := by
  let F := prefixEntropyMass (m := m) hℓ G p hp₀ hp₁
  have h (n : ℕ) : (∑ i ∈ Finset.range n, (F (i + 1) - F i)) = F n - F 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  simp_rw [bitEntropy_prefix_increment, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun n => F (n + 1) - F n), h]
  rw [show F 0 = 0 from prefixEntropyMass_zero hℓ G hG p hp₀ hp₁,
    show F (ℓ ^ m) = _ from prefixEntropyMass_full hℓ G p hp₀ hp₁, sub_zero]
  have hpos : (0 : ℝ) < Fintype.card (PolarWord ℓ m) := by exact_mod_cast Fintype.card_pos
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hpos.ne', one_mul]

run_cmd do
  let decl := ``frozen_bitEntropy_conservation
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
