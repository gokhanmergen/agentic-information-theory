import InfoTheory.Solutions.PolarCodeScalingExponentSupport.Bhattacharyya

/-! A row-suffix coset controls the Bhattacharyya overlap of a child. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

private theorem sqrt_sum_le {A : Type*} (s : Finset A) (f : A → ℝ)
    (h : ∀ a ∈ s, 0 ≤ f a) : Real.sqrt (∑ a ∈ s, f a) ≤ ∑ a ∈ s, Real.sqrt (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h₁ := h a (Finset.mem_insert_self a s)
    have h₂ (x : A) (hx : x ∈ s) := h x (Finset.mem_insert_of_mem hx)
    have hs : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg h₂
    have hr : Real.sqrt (f a + ∑ x ∈ s, f x) ≤ Real.sqrt (f a) + Real.sqrt (∑ x ∈ s, f x) := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt h₁, Real.sq_sqrt hs,
        mul_nonneg (Real.sqrt_nonneg (f a)) (Real.sqrt_nonneg (∑ x ∈ s, f x))]
    exact hr.trans (add_le_add (le_refl _) (ih h₂))

private theorem kernelWord_add {ℓ : ℕ} (G : Fin ℓ → Fin ℓ → ZMod 2)
    (u v : Fin ℓ → ZMod 2) : kernelWord G (u + v) = kernelWord G u + kernelWord G v := by
  funext j
  simp only [kernelWord, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem binaryWord_add_self {ℓ : ℕ} (u : Fin ℓ → ZMod 2) : u + u = 0 := by
  funext i
  change u i + u i = 0
  generalize u i = z
  rcases zmodTwo_eq_zero_or_one z with rfl | rfl <;> decide

/-- Raw differences that agree before the current index and differ there. -/
def laterCoset {ℓ : ℕ} (a : Fin ℓ) (d : Fin ℓ → ZMod 2) : Prop :=
  (∀ i : Fin a.val, d (beforeIndex a i) = 0) ∧ d a = 1

open Classical in
/-- Child entropy is controlled by the overlap on the encoded suffix
coset. The factor two comes from bounding the number of first raw words by
the whole binary alphabet, which suffices for the endpoint contraction. -/
theorem child_entropy_le_coset {ℓ : ℕ} (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS) (a : Fin ℓ) :
    (W.child G a).entropy ≤ 2 * ∑ d : Fin ℓ → ZMod 2,
      if laterCoset a d then W.bhattacharyya ^ binaryWeight (kernelWord G d) else 0 := by
  classical
  let B := Fin ℓ → ZMod 2
  let Y := Fin ℓ → W.Output
  let P := Fin a.val → ZMod 2
  let rawPrefix (u : B) (i : Fin a.val) := u (beforeIndex a i)
  let weight (y : Y) (u : B) := ∏ j, W.channel.trans (kernelWord G u j) (y j)
  let cond (r : P) (b : ZMod 2) (u : B) := rawPrefix u = r ∧ u a = b
  let mass (y : Y) (r : P) (b : ZMod 2) (u : B) := if cond r b u then weight y u else 0
  let cost (d : B) := if laterCoset a d then W.bhattacharyya ^ binaryWeight (kernelWord G d) else 0
  have hm (y : Y) (r : P) (b : ZMod 2) (u : B) : 0 ≤ mass y r b u := by
    unfold mass
    split_ifs
    · exact Finset.prod_nonneg fun j _ => W.channel.nonneg _ _
    · rfl
  have hlike (y : Y) (r : P) (b : ZMod 2) :
      childLikelihood G W a y r b = ∑ u, mass y r b u := by
    unfold childLikelihood mass cond
    exact Finset.sum_congr rfl fun u _ => by
      by_cases h : rawPrefix u = r ∧ u a = b
      · rw [ite_eq_left ⟨funext_iff.mp h.1, h.2⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hh => h ⟨funext hh.1, hh.2⟩), ite_eq_right h]
  have hlocal (y : Y) (r : P) :
      Real.sqrt ((W.child G a).channel.trans 0 (y, r) * (W.child G a).channel.trans 1 (y, r)) ≤
        bitNormalizer ℓ * ∑ u, ∑ v, Real.sqrt (mass y r 0 u) * Real.sqrt (mass y r 1 v) := by
    simp only [FiniteBMS.child_trans, hlike]
    rw [show (bitNormalizer ℓ * (∑ u, mass y r 0 u)) * (bitNormalizer ℓ * ∑ v, mass y r 1 v) =
        bitNormalizer ℓ ^ 2 * ((∑ u, mass y r 0 u) * ∑ v, mass y r 1 v) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (bitNormalizer_pos _).le,
      Real.sqrt_mul (Finset.sum_nonneg fun u _ => hm y r 0 u)]
    apply mul_le_mul_of_nonneg_left _ (bitNormalizer_pos _).le
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul (sqrt_sum_le _ _ fun u _ => hm y r 0 u)
      (sqrt_sum_le _ _ fun v _ => hm y r 1 v) (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun u _ => Real.sqrt_nonneg _)
  have hsum (u v : B) :
      (∑ y, ∑ r, Real.sqrt (mass y r 0 u) * Real.sqrt (mass y r 1 v)) =
        if (rawPrefix u = rawPrefix v ∧ u a = 0 ∧ v a = 1) then
          W.bhattacharyya ^ binaryWeight (kernelWord G u + kernelWord G v) else 0 := by
    have hpre (y : Y) : (∑ r, Real.sqrt (mass y r 0 u) * Real.sqrt (mass y r 1 v)) =
        if (rawPrefix u = rawPrefix v ∧ u a = 0 ∧ v a = 1) then
          Real.sqrt (weight y u * weight y v) else 0 := by
      rw [Finset.sum_eq_single (rawPrefix u)]
      · unfold mass cond
        by_cases h : rawPrefix u = rawPrefix v <;> by_cases hu : u a = 0 <;> by_cases hv : v a = 1 <;>
          simp [h, hu, hv, eq_comm]
        exact (Real.sqrt_mul (Finset.prod_nonneg fun j _ => W.channel.nonneg _ _) _).symm
      · intro r _ hr
        have hn : rawPrefix u ≠ r := Ne.symm hr
        simp [mass, cond, hn]
      · simp
    simp_rw [hpre]
    by_cases h : rawPrefix u = rawPrefix v ∧ u a = 0 ∧ v a = 1
    · simp only [ite_eq_left h]
      exact bhattacharyya_product W (kernelWord G u) (kernelWord G v)
    · simp [h]
  have hdiff (u d : B) :
      (rawPrefix u = rawPrefix (u + d) ∧ u a = 0 ∧ (u + d) a = 1) ↔
        (u a = 0 ∧ laterCoset a d) := by
    rw [funext_iff]
    simp only [rawPrefix, Pi.add_apply, laterCoset]
    constructor
    · rintro ⟨h, hu, hv⟩
      exact ⟨hu, fun i => add_left_cancel ((h i).symm.trans (add_zero _).symm),
        by change u a + d a = 1 at hv; simpa [hu] using hv⟩
    · rintro ⟨hu, h, hv⟩
      refine ⟨?_, hu, ?_⟩
      · intro i
        change u (beforeIndex a i) = u (beforeIndex a i) + d (beforeIndex a i)
        rw [h i, add_zero]
      · change u a + d a = 1
        rw [hu, zero_add, hv]
  have hbound (u : B) :
      (∑ v : B, if rawPrefix u = rawPrefix v ∧ u a = 0 ∧ v a = 1 then
          W.bhattacharyya ^ binaryWeight (kernelWord G u + kernelWord G v) else 0) ≤
        ∑ d, cost d := by
    conv_lhs =>
      rw [← Equiv.sum_comp (Equiv.addLeft u)
        (fun v => if rawPrefix u = rawPrefix v ∧ u a = 0 ∧ v a = 1 then
          W.bhattacharyya ^ binaryWeight (kernelWord G u + kernelWord G v) else 0)]
    refine Finset.sum_le_sum fun d _ => ?_
    change (if rawPrefix u = rawPrefix (u + d) ∧ u a = 0 ∧ (u + d) a = 1 then
      W.bhattacharyya ^ binaryWeight (kernelWord G u + kernelWord G (u + d)) else 0) ≤ cost d
    have henc : kernelWord G u + kernelWord G (u + d) = kernelWord G d := by
      rw [kernelWord_add, ← add_assoc, binaryWord_add_self, zero_add]
    by_cases h : rawPrefix u = rawPrefix (u + d) ∧ u a = 0 ∧ (u + d) a = 1
    · unfold cost
      rw [ite_eq_left h, henc, ite_eq_left ((hdiff u d).mp h).2]
    · rw [ite_eq_right h]
      unfold cost
      split_ifs
      · exact pow_nonneg W.bhattacharyya_nonneg _
      · rfl
  calc
    _ ≤ (W.child G a).bhattacharyya := (W.child G a).entropy_le_bhattacharyya
    _ ≤ bitNormalizer ℓ * ∑ y : Y, ∑ r : P, ∑ u, ∑ v,
        Real.sqrt (mass y r 0 u) * Real.sqrt (mass y r 1 v) := by
      change (∑ o : Y × P, Real.sqrt ((W.child G a).channel.trans 0 o *
        (W.child G a).channel.trans 1 o)) ≤ _
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun r _ => by
        simpa only [Finset.mul_sum] using hlocal y r
    _ = bitNormalizer ℓ * ∑ u, ∑ v, ∑ y : Y, ∑ r : P,
        Real.sqrt (mass y r 0 u) * Real.sqrt (mass y r 1 v) := by
      congr 1
      have h := Finset.sum_comm (s := (Finset.univ : Finset (Y × P))) (t := (Finset.univ : Finset (B × B)))
        (f := fun yr uv => Real.sqrt (mass yr.1 yr.2 0 uv.1) * Real.sqrt (mass yr.1 yr.2 1 uv.2))
      simpa only [Fintype.sum_prod_type] using h
    _ ≤ bitNormalizer ℓ * ∑ _u : B, ∑ d, cost d := by
      simp_rw [hsum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hbound u) (bitNormalizer_pos _).le
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hc : Fintype.card B = 2 ^ ℓ := by simp [B, ZMod.card]
      rw [hc, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
      have h : bitNormalizer ℓ * (2 : ℝ) ^ ℓ = 2 := by
        unfold bitNormalizer
        exact div_mul_cancel₀ _ (by positivity)
      rw [h]

run_cmd do
  let decl := ``child_entropy_le_coset
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
