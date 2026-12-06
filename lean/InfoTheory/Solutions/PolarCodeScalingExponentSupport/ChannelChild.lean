import InfoTheory.Solutions.PolarCodeScalingExponentSupport.BinaryChannel

/-! The one-step bit-channel transform on finite BMS channels. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

def beforeIndex {ℓ : ℕ} (a : Fin ℓ) (i : Fin a.val) : Fin ℓ :=
  ⟨i.val, i.isLt.trans a.isLt⟩

def kernelWord {ℓ : ℕ} (G : Fin ℓ → Fin ℓ → ZMod 2) (u : Fin ℓ → ZMod 2)
    (j : Fin ℓ) : ZMod 2 := ∑ i, u i * G i j

open Classical in
/-- The unnormalized law over all kernel inputs agreeing with the prefix
and the current input bit. -/
noncomputable def childLikelihood {ℓ : ℕ} (G : Fin ℓ → Fin ℓ → ZMod 2)
    (W : FiniteBMS) (a : Fin ℓ) (y : Fin ℓ → W.Output)
    (pre : Fin a.val → ZMod 2) (b : ZMod 2) : ℝ :=
  ∑ u : Fin ℓ → ZMod 2,
    if (∀ i, u (beforeIndex a i) = pre i) ∧ u a = b then
      ∏ j, W.channel.trans (kernelWord G u j) (y j)
    else 0

/-- The factor for the uniform raw bits other than the chosen input bit. -/
noncomputable def bitNormalizer (n : ℕ) : ℝ := 2 / (2 : ℝ) ^ n

theorem bitNormalizer_pos (n : ℕ) : 0 < bitNormalizer n := by
  unfold bitNormalizer
  positivity

theorem childLikelihood_nonneg {ℓ : ℕ} (G : Fin ℓ → Fin ℓ → ZMod 2)
    (W : FiniteBMS) (a : Fin ℓ) (y : Fin ℓ → W.Output)
    (pre : Fin a.val → ZMod 2) (b : ZMod 2) :
    0 ≤ childLikelihood G W a y pre b := by
  unfold childLikelihood
  exact Finset.sum_nonneg fun u _ => by
    split_ifs
    · exact Finset.prod_nonneg fun j _ => W.channel.nonneg _ _
    · rfl

private theorem childLikelihood_total {ℓ : ℕ} (G : Fin ℓ → Fin ℓ → ZMod 2)
    (W : FiniteBMS) (a : Fin ℓ) (b : ZMod 2) :
    (∑ out : (Fin ℓ → W.Output) × (Fin a.val → ZMod 2),
      childLikelihood G W a out.1 out.2 b) = (2 : ℝ) ^ ℓ / 2 := by
  classical
  let pre (u : Fin ℓ → ZMod 2) (i : Fin a.val) := u (beforeIndex a i)
  have hbyWord (y : Fin ℓ → W.Output) :
      (∑ r : Fin a.val → ZMod 2, childLikelihood G W a y r b) =
        ∑ u : Fin ℓ → ZMod 2, if u a = b then
          ∏ j, W.channel.trans (kernelWord G u j) (y j) else 0 := by
    unfold childLikelihood
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (pre u)]
    · by_cases h : u a = b <;> simp [pre, h]
    · intro r _ hr
      have hne : ¬ ∀ i, u (beforeIndex a i) = r i := fun h => hr (funext h).symm
      rw [ite_eq_right (fun h => hne h.1)]
    · simp
  rw [Fintype.sum_prod_type]
  simp_rw [hbyWord]
  rw [Finset.sum_comm]
  have hsum (u : Fin ℓ → ZMod 2) :
      (∑ y : Fin ℓ → W.Output, if u a = b then
        ∏ j, W.channel.trans (kernelWord G u j) (y j) else 0) =
          if u a = b then 1 else 0 := by
    by_cases h : u a = b
    · simp only [h, ite_true]
      rw [← Fintype.prod_sum (fun j y => W.channel.trans (kernelWord G u j) y)]
      simp only [W.channel.sum_one, Finset.prod_const_one]
    · simp [h]
  simp_rw [hsum]
  let e := Equiv.funSplitAt a (ZMod 2)
  let B := { i : Fin ℓ // i ≠ a } → ZMod 2
  have hcount : (2 : ℝ) ^ ℓ = 2 * (Fintype.card B : ℝ) := by
    have h := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_pi_const, ZMod.card] at h
    exact_mod_cast h
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, hcount]
  have hfirst (z : ZMod 2) (u : B) : e.symm (z, u) a = z := by
    exact congrArg Prod.fst (e.apply_symm_apply (z, u))
  simp_rw [hfirst]
  simp [B, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- The output permutation for flipping one raw bit. -/
def childFlip {ℓ : ℕ} (G : Fin ℓ → Fin ℓ → ZMod 2)
    (W : FiniteBMS) (a : Fin ℓ) (y : Fin ℓ → W.Output) : Fin ℓ → W.Output :=
  fun j => W.shift (G a j) (y j)

theorem childLikelihood_flip {ℓ : ℕ} (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (a : Fin ℓ) (y : Fin ℓ → W.Output) (pre : Fin a.val → ZMod 2) (b : ZMod 2) :
    childLikelihood G W a (childFlip G W a y) pre (b + 1) =
      childLikelihood G W a y pre b := by
  classical
  let δ : Fin ℓ → ZMod 2 := Pi.single a 1
  let e : (Fin ℓ → ZMod 2) ≃ (Fin ℓ → ZMod 2) := Equiv.addRight δ
  unfold childLikelihood
  conv_lhs => rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hbefore (i : Fin a.val) : e u (beforeIndex a i) = u (beforeIndex a i) := by
    have hne : beforeIndex a i ≠ a := fun h => i.isLt.ne (congrArg Fin.val h)
    change u (beforeIndex a i) + δ (beforeIndex a i) = _
    simp [δ, Pi.single_eq_of_ne hne]
  have hat : e u a = u a + 1 := by
    change u a + δ a = u a + 1
    simp [δ]
  have hw (j : Fin ℓ) : kernelWord G (e u) j = kernelWord G u j + G a j := by
    change (∑ i, (u i + δ i) * G i j) = (∑ i, u i * G i j) + G a j
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single a]
    · simp [δ]
    · intro i _ hi
      simp [δ, Pi.single_eq_of_ne hi]
    · simp
  have hcond :
      ((∀ i, e u (beforeIndex a i) = pre i) ∧ e u a = b + 1) ↔
        (∀ i, u (beforeIndex a i) = pre i) ∧ u a = b := by
    simp_rw [hbefore, hat, add_left_inj]
  by_cases h : (∀ i, u (beforeIndex a i) = pre i) ∧ u a = b
  · rw [ite_eq_left (hcond.mpr h), ite_eq_left h]
    exact Finset.prod_congr rfl fun j _ => by rw [hw, childFlip, W.trans_shift]
  · rw [ite_eq_right (mt hcond.mp h), ite_eq_right h]

namespace FiniteBMS

/-- Apply an entire kernel, exposing the preceding raw bits alongside the
physical channel output. -/
noncomputable def child {ℓ : ℕ} (G : Fin ℓ → Fin ℓ → ZMod 2)
    (W : FiniteBMS) (a : Fin ℓ) : FiniteBMS where
  Output := (Fin ℓ → W.Output) × (Fin a.val → ZMod 2)
  channel :=
    { trans := fun b o => bitNormalizer ℓ * childLikelihood G W a o.1 o.2 b
      nonneg := fun b o => mul_nonneg (bitNormalizer_pos ℓ).le (childLikelihood_nonneg G W a o.1 o.2 b)
      sum_one := fun b => by
        rw [← Finset.mul_sum, childLikelihood_total]
        unfold bitNormalizer
        field_simp }
  flip := fun o => (childFlip G W a o.1, o.2)
  flip_involutive := fun o => Prod.ext (funext fun j => W.shift_involutive (G a j) (o.1 j)) rfl
  trans_flip := fun b o => by
    change bitNormalizer ℓ * childLikelihood G W a (childFlip G W a o.1) o.2 (b + 1) =
      bitNormalizer ℓ * childLikelihood G W a o.1 o.2 b
    rw [childLikelihood_flip]

@[simp]
theorem child_trans {ℓ : ℕ} (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS)
    (a : Fin ℓ) (y : Fin ℓ → W.Output) (pre : Fin a.val → ZMod 2) (b : ZMod 2) :
    (W.child G a).channel.trans b (y, pre) = bitNormalizer ℓ * childLikelihood G W a y pre b :=
  rfl

end FiniteBMS

run_cmd do
  for decl in [``childLikelihood_flip, ``FiniteBMS.child] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
