import InfoTheory.Core

open scoped BigOperators

namespace QaryNoiseEndpoints

open InfoTheory

/-- The retention parameter used in the high-noise estimate. -/
noncomputable def retention (q : ℕ) (α : ℝ) : ℝ :=
  1 - (q : ℝ) / ((q : ℝ) - 1) * α

/-- The retention form of the exact channel kernel used in the frozen statement. -/
theorem qarySC_retention_kernel (q : ℕ) (hq : 2 ≤ q) (α : ℝ) (h0 : 0 ≤ α)
    (h1 : α ≤ 1) (x y : Fin q) :
    (qarySC q hq α h0 h1).trans x y =
      (1 + retention q α * ((if x = y then (q : ℝ) else 0) - 1)) / (q : ℝ) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
  by_cases h : x = y
  · simp only [qarySC, retention, h, ite_true]
    field_simp [hq0, hq1]
    ring
  · simp only [qarySC, retention, h, Ne.symm h, ite_false]
    field_simp [hq0, hq1]
    ring

/-- The q-ary symmetric channel has column sums one as well as row sums one. -/
theorem qarySC_column_sum (q : ℕ) (hq : 2 ≤ q) (α : ℝ) (h0 : 0 ≤ α)
    (h1 : α ≤ 1) (y : Fin q) :
    ∑ x : Fin q, (qarySC q hq α h0 h1).trans x y = 1 := by
  have h (x : Fin q) :
      (qarySC q hq α h0 h1).trans x y = (qarySC q hq α h0 h1).trans y x := by
    by_cases he : x = y
    · simp [qarySC, he]
    · simp [qarySC, he, Ne.symm he]
  simpa only [h] using (qarySC q hq α h0 h1).sum_one y

/-- The exact block channel equals the product of the unnormalized retention factors
divided by the number of product words. -/
theorem qarySC_power_retention_kernel (q n : ℕ) (hq : 2 ≤ q) (α : ℝ) (h0 : 0 ≤ α)
    (h1 : α ≤ 1) (x y : Fin n → Fin q) :
    ((qarySC q hq α h0 h1).power n).trans x y =
      (∏ i : Fin n, (1 + retention q α * ((if x i = y i then (q : ℝ) else 0) - 1))) /
        (q : ℝ) ^ n := by
  change (∏ i : Fin n, (qarySC q hq α h0 h1).trans (x i) (y i)) = _
  simp_rw [qarySC_retention_kernel]
  rw [Finset.prod_div_distrib]
  simp

section Product

variable {ι A : Type*} [Fintype ι]

/-- A constant plus a sum of univariate functions on a finite product. -/
def IsAdditiveOnProduct (f : (ι → A) → ℝ) : Prop :=
  ∃ (c : ℝ) (g : ι → A → ℝ), ∀ x, f x = c + ∑ i, g i (x i)

private theorem update_difference {f : (ι → A) → ℝ} (c : ℝ) (g : ι → A → ℝ)
    (hf : ∀ x, f x = c + ∑ i, g i (x i)) [DecidableEq ι]
    (x : ι → A) (i : ι) (a : A) :
    f (Function.update x i a) - f x = g i a - g i (x i) := by
  rw [hf, hf, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Function.update_of_ne hji]
  · simp

private theorem at_most_one_active_coordinate {f : (ι → A) → ℝ}
    (h01 : ∀ x, f x = 0 ∨ f x = 1) (c : ℝ) (g : ι → A → ℝ)
    (hf : ∀ x, f x = c + ∑ i, g i (x i)) {i j : ι} (hij : i ≠ j)
    {a b s t : A} (hi : g i a < g i b) (hj : g j s < g j t) : False := by
  classical
  let x₀ : ι → A := Function.update (fun _ => a) j s
  let x₁ := Function.update x₀ i b
  let x₂ := Function.update x₁ j t
  have hi' := update_difference c g hf x₀ i b
  have hj' := update_difference c g hf x₁ j t
  have h₀ : x₀ i = a := by simp [x₀, Function.update_of_ne hij]
  have h₁ : x₁ j = s := by simp [x₁, x₀, Function.update_of_ne hij.symm]
  change f x₁ - f x₀ = _ at hi'
  change f x₂ - f x₁ = _ at hj'
  rw [h₀] at hi'
  rw [h₁] at hj'
  rcases h01 x₀ with h₀' | h₀' <;> rcases h01 x₁ with h₁' | h₁' <;>
    rcases h01 x₂ with h₂' | h₂' <;> linarith

/-- A Boolean-valued additive function is constant or depends on one coordinate. -/
theorem additive_indicator_constant_or_coordinate {f : (ι → A) → ℝ}
    (h01 : ∀ x, f x = 0 ∨ f x = 1) (hadd : IsAdditiveOnProduct f) :
    (∀ x y, f x = f y) ∨ ∃ (i : ι) (g : A → ℝ), ∀ x, f x = g (x i) := by
  classical
  obtain ⟨c, g, hf⟩ := hadd
  by_cases hactive : ∃ (i : ι) (a b : A), g i a < g i b
  · obtain ⟨i, a, b, hi⟩ := hactive
    have hinactive (j : ι) (hji : j ≠ i) (s t : A) : g j s = g j t := by
      rcases lt_trichotomy (g j s) (g j t) with h | h | h
      · exact (at_most_one_active_coordinate h01 c g hf hji.symm hi h).elim
      · exact h
      · exact (at_most_one_active_coordinate h01 c g hf hji.symm hi h).elim
    right
    refine ⟨i, fun u => f (Function.update (fun _ => a) i u), fun x => ?_⟩
    change f x = f (Function.update (fun _ => a) i (x i))
    rw [hf x, hf (Function.update (fun _ => a) i (x i))]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : j = i
    · subst j
      simp
    · exact hinactive j he _ _
  · left
    intro x y
    rw [hf, hf]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy (g i (x i)) (g i (y i)) with h | h | h
    · exact (hactive ⟨i, x i, y i, h⟩).elim
    · exact h
    · exact (hactive ⟨i, y i, x i, h⟩).elim

/-- If every two-coordinate rectangle has zero mixed difference, the function is additive. -/
theorem additive_of_zero_mixed [DecidableEq ι] {f : (ι → A) → ℝ} (base : ι → A)
    (hmixed : ∀ (x : ι → A) (i j : ι), i ≠ j → ∀ a b : A,
      f (Function.update (Function.update x i a) j b) - f (Function.update x i a) -
        f (Function.update x j b) + f x = 0) :
    IsAdditiveOnProduct f := by
  let changeAt (i : ι) (a : A) : ℝ := f (Function.update base i a) - f base
  refine ⟨f base, changeAt, fun x => ?_⟩
  classical
  let overlay (S : Finset ι) (i : ι) : A := if i ∈ S then x i else base i
  have empty_overlay : overlay ∅ = base := by ext i; simp [overlay]
  have insert_overlay (S : Finset ι) (i : ι) :
      overlay (insert i S) = Function.update (overlay S) i (x i) := by
    funext j
    by_cases he : j = i
    · subst j
      simp [overlay]
    · simp [overlay, he, Function.update_of_ne]
  have delta (S : Finset ι) (i : ι) (hi : i ∉ S) :
      f (Function.update (overlay S) i (x i)) - f (overlay S) = changeAt i (x i) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [empty_overlay]
    | @insert j S hj ih =>
      have hne : i ≠ j := by intro e; exact hi (by simp [e])
      have hnin : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
      rw [insert_overlay]
      have hm := hmixed (overlay S) i j hne (x i) (x j)
      rw [Function.update_comm hne] at hm
      linarith [ih hnin]
  have hsum (S : Finset ι) : f (overlay S) = f base + ∑ i ∈ S, changeAt i (x i) := by
    induction S using Finset.induction_on with
    | empty => simp [empty_overlay]
    | @insert i S hi ih =>
      rw [insert_overlay, Finset.sum_insert hi]
      linarith [delta S i hi]
  have hall : overlay Finset.univ = x := by ext i; simp [overlay]
  simpa only [hall] using hsum Finset.univ

end Product

section Labels

variable {ι A B : Type*} [Fintype ι] [DecidableEq B]

/-- The real-valued indicator of a fiber of a function. -/
def fiberIndicator (f : (ι → A) → B) (b : B) (x : ι → A) : ℝ :=
  if f x = b then 1 else 0

omit [Fintype ι] in
private theorem fiberIndicator_eq_one {f : (ι → A) → B} {b : B} {x : ι → A} :
    fiberIndicator f b x = 1 ↔ f x = b := by
  by_cases h : f x = b <;> simp [fiberIndicator, h]

/-- For a surjective function with at least two labels, additive fiber indicators all
depend on the same coordinate. -/
theorem surjective_additive_fibers_coordinate [Nontrivial B]
    (f : (ι → A) → B) (hsurj : Function.Surjective f)
    (hadd : ∀ b, IsAdditiveOnProduct (fiberIndicator f b)) :
    ∃ (i : ι) (g : A → B), (∀ x, f x = g (x i)) ∧ Function.Surjective g := by
  classical
  have hcoord (b : B) :
      ∃ (i : ι) (g : A → ℝ), ∀ x, fiberIndicator f b x = g (x i) := by
    refine (additive_indicator_constant_or_coordinate (fun x => ?_) (hadd b)).resolve_left ?_
    · by_cases h : f x = b <;> simp [fiberIndicator, h]
    · intro hc
      obtain ⟨b', hb'⟩ := exists_ne b
      obtain ⟨x, hx⟩ := hsurj b
      obtain ⟨y, hy⟩ := hsurj b'
      have h := hc x y
      simp [fiberIndicator, hx, hy, hb'] at h
  choose coord val hval using hcoord
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  let i := coord b₀
  obtain ⟨base, hbase⟩ := hsurj b₀
  have hsame (b : B) : coord b = i := by
    by_contra hdiff
    have hne : b ≠ b₀ := fun he => hdiff (congrArg coord he)
    obtain ⟨x, hx⟩ := hsurj b
    let y := Function.update base (coord b) (x (coord b))
    have hby : f y = b := fiberIndicator_eq_one.mp (by
      rw [hval b y, show y (coord b) = x (coord b) by simp [y], ← hval b x]
      exact fiberIndicator_eq_one.mpr hx)
    have hby₀ : f y = b₀ := fiberIndicator_eq_one.mp (by
      rw [hval b₀ y, show y (coord b₀) = base (coord b₀) by
        exact Function.update_of_ne (Ne.symm hdiff) _ _, ← hval b₀ base]
      exact fiberIndicator_eq_one.mpr hbase)
    exact hne (hby.symm.trans hby₀)
  let g (a : A) := f (Function.update base i a)
  have hfg (x : ι → A) : f x = g (x i) := by
    let y := Function.update base i (x i)
    have hxy : fiberIndicator f (f x) y = 1 := by
      rw [hval (f x) y, hsame (f x), show y i = x i by simp [y], ← hsame (f x), ← hval]
      exact fiberIndicator_eq_one.mpr rfl
    exact (fiberIndicator_eq_one.mp hxy).symm
  exact ⟨i, g, hfg, fun b => by obtain ⟨x, hx⟩ := hsurj b; exact ⟨x i, (hfg x).symm.trans hx⟩⟩

/-- With equal finite input and output alphabets, the coordinate map is bijective. -/
theorem surjective_additive_fibers_dictator [Finite A] [Nontrivial A] [DecidableEq A]
    (f : (ι → A) → A) (hsurj : Function.Surjective f)
    (hadd : ∀ a, IsAdditiveOnProduct (fiberIndicator f a)) :
    ∃ (i : ι) (g : A → A), Function.Bijective g ∧ ∀ x, f x = g (x i) := by
  obtain ⟨i, g, hfg, hg⟩ := surjective_additive_fibers_coordinate f hsurj hadd
  exact ⟨i, g, ⟨Finite.injective_iff_surjective.mpr hg, hg⟩, hfg⟩

end Labels

/-- A nonzero alternating sum of four indicator values has size at least one.
Cauchy's inequality turns it into a squared residual of at least a quarter. -/
theorem rectangle_residual_lower_bound {a b c d : ℝ}
    (h : 1 ≤ |a - b - c + d|) :
    1 / 4 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  have habs : (1 : ℝ) ≤ |a - b - c + d| ^ 2 := by
    nlinarith [sq_nonneg (|a - b - c + d| - 1)]
  rw [sq_abs] at habs
  have hsq : (a - b - c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (a - d),
      sq_nonneg (b - c), sq_nonneg (b + d), sq_nonneg (c + d)]
  linarith

/-- The explicit high-noise cutoff leaves at least half the quadratic gap after
two cubic remainder bounds. Information and the quadratic coefficients are in nats. -/
theorem gap_of_cubic_remainders {N B ρ dictCoeff coeff dictInfo info : ℝ}
    (hN : 0 < N) (hB : 0 < B)
    (hradius : ρ ≤ 1 / (224 * N * B ^ 3))
    (hcoeff : 1 / (4 * N) ≤ dictCoeff - coeff)
    (hd : |dictInfo - ρ ^ 2 * dictCoeff / 2| ≤ 7 * B ^ 3 * ρ ^ 3)
    (hf : |info - ρ ^ 2 * coeff / 2| ≤ 7 * B ^ 3 * ρ ^ 3) :
    ρ ^ 2 / (16 * N) ≤ dictInfo - info := by
  have hr : ρ * (224 * N * B ^ 3) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hradius
  have hbudget : 14 * B ^ 3 * ρ ≤ 1 / (16 * N) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hr]
  have hbudget' := mul_le_mul_of_nonneg_right hbudget (sq_nonneg ρ)
  have hquad := mul_le_mul_of_nonneg_left hcoeff (sq_nonneg ρ)
  have hscale : ρ ^ 2 * (1 / (4 * N)) = 4 * (ρ ^ 2 / (16 * N)) := by
    field_simp
    ring
  have hscale' : (1 / (16 * N)) * ρ ^ 2 = ρ ^ 2 / (16 * N) := by ring
  rw [hscale] at hquad
  rw [hscale'] at hbudget'
  have hd' := (abs_le.mp hd).1
  have hf' := (abs_le.mp hf).2
  nlinarith only [hbudget', hquad, hd', hf']

/-- The low-noise cutoff makes the entropy penalty of a balanced nondictator
strictly larger than the dictator's row entropy bound. -/
theorem low_noise_entropy_gap {a L lnN lnQ δ : ℝ} (ha : 0 < a)
    (hN : 0 ≤ lnN) (hQ : 0 ≤ lnQ) (hδ : δ ≤ 1)
    (hcutoff : 2 * (1 + lnN + lnQ) ≤ δ / 2 * L) :
    a * (L + 1 + lnQ) < a * (1 + δ / 2) * (L - lnN) := by
  have hnδ := mul_le_mul_of_nonneg_right hδ hN
  have he : L + 1 + lnQ < (1 + δ / 2) * (L - lnN) := by
    nlinarith only [hcutoff, hnδ, hN, hQ]
  calc
    _ < a * ((1 + δ / 2) * (L - lnN)) := mul_lt_mul_of_pos_left he ha
    _ = _ := by ring

#print axioms qarySC_retention_kernel
#print axioms qarySC_column_sum
#print axioms qarySC_power_retention_kernel
#print axioms additive_indicator_constant_or_coordinate
#print axioms additive_of_zero_mixed
#print axioms surjective_additive_fibers_coordinate
#print axioms surjective_additive_fibers_dictator

#print axioms rectangle_residual_lower_bound
#print axioms gap_of_cubic_remainders

#print axioms low_noise_entropy_gap

end QaryNoiseEndpoints

