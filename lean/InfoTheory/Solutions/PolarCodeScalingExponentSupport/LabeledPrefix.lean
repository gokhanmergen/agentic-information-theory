import InfoTheory.Bridge.ChannelCoding
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.NoisePrefix
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.ReliabilityChannel
import Mathlib.Data.Matrix.Mul

/-! The additive noise coordinates of the reliability-label transform. -/

open scoped BigOperators Matrix

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open Bridge

theorem kernelWord_additive {ℓ : ℕ} (G : Fin ℓ → Fin ℓ → ZMod 2)
    (u v : Fin ℓ → ZMod 2) : kernelWord G (u + v) = kernelWord G u + kernelWord G v := by
  funext j
  simp only [kernelWord, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem binaryWord_double {ι : Type*} (u : ι → ZMod 2) : u + u = 0 := by
  funext i
  change u i + u i = 0
  generalize u i = b
  rcases zmodTwo_eq_zero_or_one b with rfl | rfl <;> decide

theorem kernelWord_leftInverse {ℓ : ℕ} (G K : Fin ℓ → Fin ℓ → ZMod 2)
    (hK : ∀ i j : Fin ℓ, (∑ k : Fin ℓ, G i k * K k j) = if i = j then 1 else 0) :
    Function.LeftInverse (kernelWord K) (kernelWord G) := by
  intro v
  let g : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2) := G
  let k : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2) := K
  have h : g * k = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hK i j
  change (v ᵥ* g) ᵥ* k = v
  rw [Matrix.vecMul_vecMul, h, Matrix.vecMul_one]

theorem kernelWord_rightInverse {ℓ : ℕ} (G K : Fin ℓ → Fin ℓ → ZMod 2)
    (hK : Function.LeftInverse (kernelWord K) (kernelWord G)) :
    Function.RightInverse (kernelWord K) (kernelWord G) := by
  have hsurj := Finite.surjective_of_injective hK.injective
  intro z
  obtain ⟨u, rfl⟩ := hsurj z
  rw [hK]

namespace ReliabilityLabels

variable {L : Type} [Fintype L]

/-- The product law of the physical labels. -/
noncomputable def labelWordLaw (R : ReliabilityLabels L) (ℓ : ℕ) : ProbDist (Fin ℓ → L) :=
  piProdDist fun _ => R.law

/-- The product noise law conditional on its labels. -/
def physicalNoise (R : ReliabilityLabels L) {ℓ : ℕ} (ls : Fin ℓ → L) : ProbDist (Fin ℓ → ZMod 2) :=
  piProdDist fun j => R.noise (ls j)

/-- Physical noise expressed in raw coordinates by the inverse kernel. -/
noncomputable def rawNoise (R : ReliabilityLabels L) {ℓ : ℕ}
    (K : Fin ℓ → Fin ℓ → ZMod 2) (ls : Fin ℓ → L) : ProbDist (Fin ℓ → ZMod 2) :=
  (R.physicalNoise ls).map (kernelWord K)

theorem rawNoise_pmf (R : ReliabilityLabels L) {ℓ : ℕ} (G K : Fin ℓ → Fin ℓ → ZMod 2)
    (hK : Function.LeftInverse (kernelWord K) (kernelWord G))
    (ls : Fin ℓ → L) (u : Fin ℓ → ZMod 2) :
    (R.rawNoise K ls).pmf u = (R.physicalNoise ls).pmf (kernelWord G u) := by
  classical
  unfold rawNoise ProbDist.map
  refine Finset.sum_eq_single (kernelWord G u) ?_ ?_ |>.trans ?_
  · intro z _ hne
    exact ite_eq_right (fun h => hne ((congrArg (kernelWord G) h).symm.trans
      (kernelWord_rightInverse G K hK z)).symm)
  · simp
  · rw [ite_eq_left (hK u)]

/-- Each observation likelihood is a label mass times the corresponding
raw-noise prefix likelihood, shifted by the inverse image of the observed word. -/
theorem childLikelihood_label_noise (R : ReliabilityLabels L) {ℓ : ℕ}
    (G K : Fin ℓ → Fin ℓ → ZMod 2)
    (hK : Function.LeftInverse (kernelWord K) (kernelWord G))
    (a : Fin ℓ) (y : Fin ℓ → ZMod 2) (ls : Fin ℓ → L)
    (pre : Fin a.val → ZMod 2) (b : ZMod 2) :
    childLikelihood G R.channel a (fun j => (y j, ls j)) pre b =
      (R.labelWordLaw ℓ).pmf ls *
        followingMass (R.rawNoise K ls) a
          (pre + restrictWord a.isLt.le (kernelWord K y)) (b + kernelWord K y a) := by
  classical
  let s := kernelWord K y
  let e : (Fin ℓ → ZMod 2) ≃ (Fin ℓ → ZMod 2) := Equiv.addRight s
  unfold childLikelihood followingMass
  rw [Finset.mul_sum]
  conv_lhs => rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hs : kernelWord G s = y := kernelWord_rightInverse G K hK y
  have hy : y + kernelWord G (e u) = kernelWord G u := by
    change y + kernelWord G (u + s) = _
    rw [kernelWord_additive, hs]
    calc
      _ = kernelWord G u + (y + y) := by ac_rfl
      _ = _ := by rw [binaryWord_double, add_zero]
  have hshift (x z t : ZMod 2) : x + t = z ↔ x = z + t := by
    have hh : t + t = 0 := by rcases zmodTwo_eq_zero_or_one t with rfl | rfl <;> decide
    constructor <;> intro h
    · rw [← h, add_assoc, hh, add_zero]
    · rw [h, add_assoc, hh, add_zero]
  have hcond :
      ((∀ i, e u (beforeIndex a i) = pre i) ∧ e u a = b) ↔
        ((∀ i, u (beforeIndex a i) = (pre + restrictWord a.isLt.le s) i) ∧ u a = b + s a) := by
    change ((∀ i, u (beforeIndex a i) + s (beforeIndex a i) = pre i) ∧ u a + s a = b) ↔
      ((∀ i, u (beforeIndex a i) = pre i + s (beforeIndex a i)) ∧ u a = b + s a)
    simp_rw [hshift]
  by_cases h : (∀ i, e u (beforeIndex a i) = pre i) ∧ e u a = b
  · rw [ite_eq_left h, ite_eq_left (hcond.mp h), rawNoise_pmf R G K hK]
    simp only [channel_trans]
    rw [Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun j _ =>
      congrArg (R.noise (ls j)).pmf (congrFun hy j)
  · rw [ite_eq_right h, ite_eq_right (mt hcond.mpr h), mul_zero]

/-- The average entropy of the first raw noise bits conditional on the labels. -/
noncomputable def labelPrefixEntropy (R : ReliabilityLabels L) {ℓ k : ℕ}
    (K : Fin ℓ → Fin ℓ → ZMod 2) (hk : k ≤ ℓ) : ℝ :=
  ∑ ls, (R.labelWordLaw ℓ).pmf ls *
    shannonEntropy ((R.rawNoise K ls).map (restrictWord hk))

/-- For the additive label channel, every child entropy is the increment
between its adjacent conditional raw-noise prefix entropies. -/
theorem child_entropy_eq_prefix_increment (R : ReliabilityLabels L) {ℓ : ℕ}
    (G K : Fin ℓ → Fin ℓ → ZMod 2)
    (hK : Function.LeftInverse (kernelWord K) (kernelWord G)) (a : Fin ℓ) :
    (R.channel.child G a).entropy =
      R.labelPrefixEntropy K a.isLt - R.labelPrefixEntropy K a.isLt.le := by
  classical
  let Y := Fin ℓ → ZMod 2
  let A := Fin ℓ → L
  let P := Fin a.val → ZMod 2
  let e : (Y × A) ≃ (Fin ℓ → ZMod 2 × L) :=
    { toFun := fun z j => (z.1 j, z.2 j)
      invFun := fun o => (fun j => (o j).1, fun j => (o j).2)
      left_inv := fun z => Prod.ext rfl rfl
      right_inv := fun o => funext fun j => Prod.eta (o j) }
  let w (ls : A) := (R.labelWordLaw ℓ).pmf ls
  let cell (ls : A) (r : P) := posteriorCellEntropy
    (followingMass (R.rawNoise K ls) a r 0) (followingMass (R.rawNoise K ls) a r 1)
  let obsCell (o : (Fin ℓ → ZMod 2 × L) × P) :=
    posteriorCellEntropy ((R.channel.child G a).channel.trans 0 o) ((R.channel.child G a).channel.trans 1 o)
  have hc (y : Y) (ls : A) (r : P) :
      obsCell (e (y, ls), r) =
        (bitNormalizer ℓ * w ls) * cell ls (r + restrictWord a.isLt.le (kernelWord K y)) := by
    let s := kernelWord K y
    let q := r + restrictWord a.isLt.le s
    let f := followingMass (R.rawNoise K ls) a q
    change posteriorCellEntropy
      (bitNormalizer ℓ * childLikelihood G R.channel a (fun j => (y j, ls j)) r 0)
      (bitNormalizer ℓ * childLikelihood G R.channel a (fun j => (y j, ls j)) r 1) = _
    rw [childLikelihood_label_noise R G K hK, childLikelihood_label_noise R G K hK]
    change posteriorCellEntropy (bitNormalizer ℓ * (w ls * f (0 + s a)))
      (bitNormalizer ℓ * (w ls * f (1 + s a))) = _
    rw [← mul_assoc, ← mul_assoc, posteriorCellEntropy_mul
      (mul_nonneg (bitNormalizer_pos _).le ((R.labelWordLaw ℓ).nonneg ls))]
    congr 1
    rcases zmodTwo_eq_zero_or_one (s a) with h | h
    · simp [h, cell, f, q, s]
    · simp only [h, zero_add, show (1 : ZMod 2) + 1 = 0 by decide]
      exact show posteriorCellEntropy (f 1) (f 0) = posteriorCellEntropy (f 0) (f 1) by
        rw [posteriorCellEntropy, posteriorCellEntropy, add_comm, min_comm]
  have hcells (y : Y) (ls : A) :
      (∑ r, obsCell (e (y, ls), r)) = (bitNormalizer ℓ * w ls) * ∑ r, cell ls r := by
    simp_rw [hc, ← Finset.mul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.addRight (restrictWord a.isLt.le (kernelWord K y))) (cell ls)
  unfold FiniteBMS.entropy
  change (1 / 2 : ℝ) * (∑ o : (Fin ℓ → ZMod 2 × L) × P, obsCell o) = _
  rw [Fintype.sum_prod_type, ← e.sum_comp, Fintype.sum_prod_type]
  simp_rw [hcells, mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card Y : ℝ) = (2 : ℝ) ^ ℓ := by
    simp [Y, Fintype.card_pi_const, ZMod.card]
  have hnorm : (1 / 2 : ℝ) * bitNormalizer ℓ * (Fintype.card Y : ℝ) = 1 := by
    rw [hcard, bitNormalizer]
    field_simp
  rw [← mul_assoc, ← mul_assoc, hnorm, one_mul]
  unfold labelPrefixEntropy
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, entropy_prefix_increment]
  rfl

private theorem labelPrefixEntropy_zero (R : ReliabilityLabels L) {ℓ : ℕ}
    (K : Fin ℓ → Fin ℓ → ZMod 2) :
    R.labelPrefixEntropy K (Nat.zero_le ℓ) = 0 := by
  unfold labelPrefixEntropy
  refine Finset.sum_eq_zero fun ls _ => ?_
  let Q := (R.rawNoise K ls).map (restrictWord (Nat.zero_le ℓ))
  have h (z : Fin 0 → ZMod 2) : Q.pmf z = 1 := by
    rw [← Q.sum_one, Finset.sum_eq_single z]
    · intro x _ hx
      exact False.elim (hx (Subsingleton.elim _ _))
    · intro hz
      exact (hz (Finset.mem_univ z)).elim
  change (R.labelWordLaw ℓ).pmf ls * shannonEntropy Q = 0
  simp [shannonEntropy, h, negPLogP, log2]

/-- Summing child entropies over a prefix gives the conditional entropy
of precisely the corresponding raw-noise coordinates. -/
theorem labelPrefixEntropy_eq_child_sum (R : ReliabilityLabels L) {ℓ : ℕ}
    (G K : Fin ℓ → Fin ℓ → ZMod 2)
    (hK : Function.LeftInverse (kernelWord K) (kernelWord G)) {k : ℕ} (hk : k ≤ ℓ) :
    R.labelPrefixEntropy K hk =
      ∑ a : Fin k, (R.channel.child G (Fin.castLE hk a)).entropy := by
  induction k with
  | zero => rw [labelPrefixEntropy_zero]; simp
  | succ k ih =>
    let a : Fin ℓ := ⟨k, hk⟩
    have h₀ : k ≤ ℓ := Nat.le_of_succ_le hk
    have hc := child_entropy_eq_prefix_increment R G K hK a
    change (R.channel.child G a).entropy = R.labelPrefixEntropy K hk - R.labelPrefixEntropy K h₀ at hc
    rw [Fin.sum_univ_castSucc]
    have he : (∑ x : Fin k, (R.channel.child G (Fin.castLE hk x.castSucc)).entropy) =
        ∑ x : Fin k, (R.channel.child G (Fin.castLE h₀ x)).entropy :=
      Finset.sum_congr rfl fun x _ => rfl
    rw [he, ← ih h₀]
    change _ = R.labelPrefixEntropy K h₀ + (R.channel.child G a).entropy
    linarith only [hc]

/-- An invertible kernel rearranges the whole noise word and hence
preserves its entropy conditional on the labels. -/
theorem labelPrefixEntropy_all (R : ReliabilityLabels L) {ℓ : ℕ}
    (G K : Fin ℓ → Fin ℓ → ZMod 2)
    (hK : Function.LeftInverse (kernelWord K) (kernelWord G)) :
    R.labelPrefixEntropy K (le_refl ℓ) = (ℓ : ℝ) * R.channel.entropy := by
  let e : (Fin ℓ → ZMod 2) ≃ (Fin ℓ → ZMod 2) :=
    ⟨kernelWord K, kernelWord G, kernelWord_rightInverse G K hK, hK⟩
  have hr (ls : Fin ℓ → L) :
      shannonEntropy ((R.rawNoise K ls).map (restrictWord (le_refl ℓ))) =
        ∑ j, binaryEntropy (R.crossover (ls j)) := by
    rw [show restrictWord (le_refl ℓ) = (Equiv.refl _ : (Fin ℓ → ZMod 2) ≃ (Fin ℓ → ZMod 2)) by
      funext v j
      rfl, shannonEntropy_map_equiv]
    have he : R.rawNoise K ls = (R.physicalNoise ls).map e := rfl
    rw [he, shannonEntropy_map_equiv, physicalNoise, shannonEntropy_piProdDist]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold shannonEntropy
    rw [zmodTwo_sum, ReliabilityLabels.noise_zero, ReliabilityLabels.noise_one, binaryEntropy, add_comm]
  unfold labelPrefixEntropy
  simp_rw [hr, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hh (j : Fin ℓ) : (∑ ls : Fin ℓ → L,
      (R.labelWordLaw ℓ).pmf ls * binaryEntropy (R.crossover (ls j))) = R.channel.entropy := by
    let q (l : L) := binaryEntropy (R.crossover l)
    let E := Equiv.funSplitAt j L
    rw [← E.symm.sum_comp, Fintype.sum_prod_type, entropy_channel]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hget : ∀ z : {i : Fin ℓ // i ≠ j} → L, E.symm (l, z) j = l :=
      fun z => congrArg Prod.fst (E.apply_symm_apply (l, z))
    have hother : ∀ (z : {i : Fin ℓ // i ≠ j} → L) (i : {i : Fin ℓ // i ≠ j}),
        E.symm (l, z) i.val = z i :=
      fun z i => congrFun (congrArg Prod.snd (E.apply_symm_apply (l, z))) i
    have hterm (z : {i : Fin ℓ // i ≠ j} → L) :
        (R.labelWordLaw ℓ).pmf (E.symm (l, z)) * q (E.symm (l, z) j) =
          (R.law.pmf l * q l) * ∏ i : {i : Fin ℓ // i ≠ j}, R.law.pmf (z i) := by
      rw [hget]
      change (∏ i : Fin ℓ, R.law.pmf (E.symm (l, z) i)) * q l = _
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), hget]
      rw [Finset.prod_subtype (p := fun i => i ≠ j) (Finset.univ.erase j) (fun i => by simp)]
      simp_rw [hother]
      ring
    change (∑ z, (R.labelWordLaw ℓ).pmf (E.symm (l, z)) * q (E.symm (l, z) j)) = _
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (_ : {i : Fin ℓ // i ≠ j}) l => R.law.pmf l)]
    simp [R.law.sum_one, q]
  simp_rw [hh, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end ReliabilityLabels

run_cmd do
  for decl in [``ReliabilityLabels.childLikelihood_label_noise,
      ``ReliabilityLabels.child_entropy_eq_prefix_increment, ``ReliabilityLabels.labelPrefixEntropy_eq_child_sum,
      ``ReliabilityLabels.labelPrefixEntropy_all] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
