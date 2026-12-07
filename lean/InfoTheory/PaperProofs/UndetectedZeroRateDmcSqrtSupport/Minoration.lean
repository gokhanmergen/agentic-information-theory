import InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrtSupport.Product

/-! # Exponential-weights minoration for bounded label-valued product noise

For independent coordinates `Yₖ ∼ qₖ` on a finite alphabet and centred bounded scores
`Vᵢ = ∑ₖ gᵢₖ(Yₖ)`, the Gibbs weights `wᵢ ∝ exp(l Vᵢ)` give
`E maxᵢ Vᵢ ≥ ∑ₖ E ∑ᵢ wᵢ gᵢₖ(Yₖ)`.  Each coordinate term is bounded below by a tilt
inequality against the cavity weights (the weights with coordinate `k` removed).  Pairwise
separation of the score increments then gives a lower bound of order `l n`. -/

namespace InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt

open scoped BigOperators

/-! ### Elementary tilt inequalities -/

theorem exp_sub_mul_sub_ge {a b A l : ℝ} (hl : 0 ≤ l) (ha : |a| ≤ A) (hb : |b| ≤ A) :
    l * Real.exp (-(l * A)) * (a - b) ^ 2 ≤ (Real.exp (l * a) - Real.exp (l * b)) * (a - b) := by
  have key : ∀ u v : ℝ, |v| ≤ A → v ≤ u →
      l * Real.exp (-(l * A)) * (u - v) ^ 2 ≤ (Real.exp (l * u) - Real.exp (l * v)) * (u - v) := by
    intro u v hv huv
    have h1 : Real.exp (l * v) * (l * (u - v)) ≤ Real.exp (l * u) - Real.exp (l * v) := by
      have h := Real.add_one_le_exp (l * (u - v))
      have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (l * v)).le
      rw [← Real.exp_add, show l * v + l * (u - v) = l * u by ring] at h'
      linarith
    have h2 : Real.exp (-(l * A)) ≤ Real.exp (l * v) := by
      rw [Real.exp_le_exp]
      have := (abs_le.mp hv).1
      nlinarith
    have hd : 0 ≤ u - v := sub_nonneg.mpr huv
    calc
      l * Real.exp (-(l * A)) * (u - v) ^ 2 ≤ l * Real.exp (l * v) * (u - v) ^ 2 := by
        gcongr
      _ = Real.exp (l * v) * (l * (u - v)) * (u - v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hd
  rcases le_total b a with h | h
  · exact key a b hb h
  · have := key b a ha h
    calc
      _ = l * Real.exp (-(l * A)) * (b - a) ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := by ring

section Tilt

variable {I : Type*} [Fintype I]

/-- Tilted weights `ρᵢ = πᵢ e^{l fᵢ} / ∑ⱼ πⱼ e^{l fⱼ}`. -/
noncomputable def tilt (π f : I → ℝ) (l : ℝ) (i : I) : ℝ :=
  π i * Real.exp (l * f i) / ∑ j, π j * Real.exp (l * f j)

variable {π f : I → ℝ} {A l : ℝ}

private theorem tiltZ_bounds (hπ : ∀ i, 0 ≤ π i) (hπ1 : ∑ i, π i = 1)
    (hf : ∀ i, |f i| ≤ A) (hl : 0 ≤ l) :
    Real.exp (-(l * A)) ≤ ∑ j, π j * Real.exp (l * f j) ∧
      ∑ j, π j * Real.exp (l * f j) ≤ Real.exp (l * A) := by
  constructor
  · calc
      Real.exp (-(l * A)) = ∑ j, π j * Real.exp (-(l * A)) := by rw [← Finset.sum_mul, hπ1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          have := (abs_le.mp (hf j)).1; nlinarith)) (hπ j)
  · calc
      _ ≤ ∑ j, π j * Real.exp (l * A) := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
            have := (abs_le.mp (hf j)).2; nlinarith)) (hπ j)
      _ = _ := by rw [← Finset.sum_mul, hπ1, one_mul]

theorem tilt_nonneg (hπ : ∀ i, 0 ≤ π i) (hπ1 : ∑ i, π i = 1) (hf : ∀ i, |f i| ≤ A)
    (hl : 0 ≤ l) (i : I) : 0 ≤ tilt π f l i := by
  have hZ := (tiltZ_bounds hπ hπ1 hf hl).1
  exact div_nonneg (mul_nonneg (hπ i) (Real.exp_pos _).le) ((Real.exp_pos _).le.trans hZ)

theorem tilt_le (hπ : ∀ i, 0 ≤ π i) (hπ1 : ∑ i, π i = 1) (hf : ∀ i, |f i| ≤ A)
    (hl : 0 ≤ l) (i : I) : tilt π f l i ≤ Real.exp (2 * l * A) * π i := by
  have hZ := (tiltZ_bounds hπ hπ1 hf hl).1
  have hZp : 0 < ∑ j, π j * Real.exp (l * f j) := (Real.exp_pos _).trans_le hZ
  unfold tilt
  rw [div_le_iff₀ hZp]
  have he : Real.exp (l * f i) ≤ Real.exp (l * A) := Real.exp_le_exp.mpr (by
    have := (abs_le.mp (hf i)).2; nlinarith)
  have h2 : Real.exp (2 * l * A) * Real.exp (-(l * A)) = Real.exp (l * A) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    π i * Real.exp (l * f i) ≤ π i * Real.exp (l * A) := mul_le_mul_of_nonneg_left he (hπ i)
    _ = Real.exp (2 * l * A) * π i * Real.exp (-(l * A)) := by rw [← h2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hZ (mul_nonneg (Real.exp_pos _).le (hπ i))

/-- **Tilt gain.** The tilted mean exceeds the untilted mean by at least
`l e^{-2lA} Var_π(f)`, written as a half double sum. -/
theorem tilt_gain (hπ : ∀ i, 0 ≤ π i) (hπ1 : ∑ i, π i = 1) (hf : ∀ i, |f i| ≤ A)
    (hl : 0 ≤ l) :
    l * Real.exp (-(2 * l * A)) / 2 * ∑ i, ∑ j, π i * π j * (f i - f j) ^ 2 ≤
      ∑ i, tilt π f l i * f i - ∑ i, π i * f i := by
  set e : I → ℝ := fun i => Real.exp (l * f i) with he_def
  set Z := ∑ j, π j * e j with hZdef
  have hZb := tiltZ_bounds hπ hπ1 hf hl
  have hZp : 0 < Z := (Real.exp_pos _).trans_le hZb.1
  have hid : ∑ i, ∑ j, π i * π j * ((e i - e j) * (f i - f j)) =
      2 * (∑ i, π i * e i * f i - Z * ∑ i, π i * f i) := by
    have hpt : ∀ i j, π i * π j * ((e i - e j) * (f i - f j)) =
        (π i * e i * f i) * π j + π i * (π j * e j * f j) -
          (π i * e i) * (π j * f j) - (π i * f i) * (π j * e j) := by
      intro i j; ring
    have hexp : ∑ i, ∑ j, π i * π j * ((e i - e j) * (f i - f j)) =
        (∑ i, π i * e i * f i) * (∑ j, π j) + (∑ i, π i) * (∑ j, π j * e j * f j) -
          (∑ i, π i * e i) * (∑ j, π j * f j) - (∑ i, π i * f i) * (∑ j, π j * e j) := by
      simp only [Finset.sum_mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j
    rw [hexp, hπ1, ← hZdef]
    ring
  have hlow : l * Real.exp (-(l * A)) * ∑ i, ∑ j, π i * π j * (f i - f j) ^ 2 ≤
      ∑ i, ∑ j, π i * π j * ((e i - e j) * (f i - f j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    have h := exp_sub_mul_sub_ge hl (hf i) (hf j)
    have hpp : 0 ≤ π i * π j := mul_nonneg (hπ i) (hπ j)
    calc
      _ = π i * π j * (l * Real.exp (-(l * A)) * (f i - f j) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hpp
  have hS : 0 ≤ ∑ i, ∑ j, π i * π j * (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hπ i) (hπ j)) (sq_nonneg _)
  have htilt : ∑ i, tilt π f l i * f i = (∑ i, π i * e i * f i) / Z := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    simp only [tilt, he_def, hZdef]; ring
  rw [htilt]
  rw [show (∑ i, π i * e i * f i) / Z - ∑ i, π i * f i =
      (∑ i, π i * e i * f i - Z * ∑ i, π i * f i) / Z by field_simp]
  rw [le_div_iff₀ hZp]
  have h2 : Real.exp (-(2 * l * A)) * Real.exp (l * A) = Real.exp (-(l * A)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hl0 : 0 ≤ l * Real.exp (-(2 * l * A)) / 2 * ∑ i, ∑ j, π i * π j * (f i - f j) ^ 2 := by
    positivity
  have hZ2 : Z ≤ Real.exp (l * A) := hZb.2
  calc
    (l * Real.exp (-(2 * l * A)) / 2 * ∑ i, ∑ j, π i * π j * (f i - f j) ^ 2) * Z ≤
        (l * Real.exp (-(2 * l * A)) / 2 * ∑ i, ∑ j, π i * π j * (f i - f j) ^ 2) *
          Real.exp (l * A) := mul_le_mul_of_nonneg_left hZ2 hl0
    _ = (l * Real.exp (-(l * A)) * ∑ i, ∑ j, π i * π j * (f i - f j) ^ 2) / 2 := by
      rw [← h2]; ring
    _ ≤ (∑ i, ∑ j, π i * π j * ((e i - e j) * (f i - f j))) / 2 := by linarith
    _ = ∑ i, π i * e i * f i - Z * ∑ i, π i * f i := by rw [hid]; ring

/-- **One-coordinate gain.** Averaging the tilt gain over a centred coordinate and replacing
the cavity weights by the tilted ones. -/
theorem one_coord_gain {C : Type*} [Fintype C] (r : C → ℝ) (F : C → I → ℝ)
    (hπ : ∀ i, 0 ≤ π i) (hπ1 : ∑ i, π i = 1) (hr : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1)
    (hF : ∀ c i, |F c i| ≤ A) (hcent : ∀ i, ∑ c, r c * F c i = 0) (hl : 0 ≤ l) :
    l * Real.exp (-(6 * l * A)) / 2 * ∑ c, r c * ∑ i, ∑ j,
        tilt π (F c) l i * tilt π (F c) l j * (∑ c', r c' * (F c' i - F c' j) ^ 2) ≤
      ∑ c, r c * ∑ i, tilt π (F c) l i * F c i := by
  set E : I → I → ℝ := fun i j => ∑ c', r c' * (F c' i - F c' j) ^ 2 with hE
  have hE0 : ∀ i j, 0 ≤ E i j := fun i j =>
    Finset.sum_nonneg fun c _ => mul_nonneg (hr c) (sq_nonneg _)
  -- cavity double sum dominates the tilted one at every `c`
  have hcmp : ∀ c, Real.exp (-(4 * l * A)) *
      (∑ i, ∑ j, tilt π (F c) l i * tilt π (F c) l j * E i j) ≤
        ∑ i, ∑ j, π i * π j * E i j := by
    intro c
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    have hi := tilt_le hπ hπ1 (hF c) hl i
    have hj := tilt_le hπ hπ1 (hF c) hl j
    have hi0 := tilt_nonneg hπ hπ1 (hF c) hl i
    have hj0 := tilt_nonneg hπ hπ1 (hF c) hl j
    have hprod : tilt π (F c) l i * tilt π (F c) l j ≤
        Real.exp (4 * l * A) * (π i * π j) := by
      have h4 : Real.exp (4 * l * A) = Real.exp (2 * l * A) * Real.exp (2 * l * A) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h4]
      calc
        _ ≤ (Real.exp (2 * l * A) * π i) * (Real.exp (2 * l * A) * π j) :=
          mul_le_mul hi hj hj0 (mul_nonneg (Real.exp_pos _).le (hπ i))
        _ = _ := by ring
    have hinv : Real.exp (-(4 * l * A)) * Real.exp (4 * l * A) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      Real.exp (-(4 * l * A)) * (tilt π (F c) l i * tilt π (F c) l j * E i j) ≤
          Real.exp (-(4 * l * A)) * (Real.exp (4 * l * A) * (π i * π j) * E i j) := by
        gcongr
        exact hE0 i j
      _ = π i * π j * E i j := by rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hinv, one_mul]
  -- the tilt gain at each `c`, averaged
  have hgain : l * Real.exp (-(2 * l * A)) / 2 * ∑ i, ∑ j, π i * π j * E i j ≤
      ∑ c, r c * ∑ i, tilt π (F c) l i * F c i := by
    have hcen : ∑ c, r c * ∑ i, π i * F c i = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro i _
      rw [show ∑ c, r c * (π i * F c i) = π i * ∑ c, r c * F c i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring, hcent i, mul_zero]
    have hEsum : ∑ i, ∑ j, π i * π j * E i j =
        ∑ c, r c * ∑ i, ∑ j, π i * π j * (F c i - F c j) ^ 2 := by
      simp only [hE, Finset.mul_sum]
      symm
      rw [Finset.sum_comm (s := (Finset.univ : Finset C)) (t := (Finset.univ : Finset I))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset C)) (t := (Finset.univ : Finset I))]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hEsum, Finset.mul_sum]
    calc
      _ ≤ ∑ c, r c * (∑ i, tilt π (F c) l i * F c i - ∑ i, π i * F c i) := by
        apply Finset.sum_le_sum; intro c _
        have h := tilt_gain hπ hπ1 (hF c) hl
        calc
          _ = r c * (l * Real.exp (-(2 * l * A)) / 2 *
              ∑ i, ∑ j, π i * π j * (F c i - F c j) ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h (hr c)
      _ = _ := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hcen, sub_zero]
  have h6 : Real.exp (-(6 * l * A)) = Real.exp (-(2 * l * A)) * Real.exp (-(4 * l * A)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hk0 : 0 ≤ l * Real.exp (-(2 * l * A)) / 2 := by positivity
  have hpull : ∑ c, r c * (Real.exp (-(4 * l * A)) *
      ∑ i, ∑ j, tilt π (F c) l i * tilt π (F c) l j * E i j) =
      Real.exp (-(4 * l * A)) * ∑ c, r c *
        ∑ i, ∑ j, tilt π (F c) l i * tilt π (F c) l j * E i j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
  calc
    _ = l * Real.exp (-(2 * l * A)) / 2 * ∑ c, r c * (Real.exp (-(4 * l * A)) *
          ∑ i, ∑ j, tilt π (F c) l i * tilt π (F c) l j * E i j) := by
      rw [hpull, h6]; ring
    _ ≤ l * Real.exp (-(2 * l * A)) / 2 * ∑ c, r c * ∑ i, ∑ j, π i * π j * E i j := by
      apply mul_le_mul_of_nonneg_left _ hk0
      exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hcmp c) (hr c)
    _ = l * Real.exp (-(2 * l * A)) / 2 * ∑ i, ∑ j, π i * π j * E i j := by
      rw [← Finset.sum_mul, hr1, one_mul]
    _ ≤ _ := hgain

end Tilt

/-! ### Gibbs weights over a product space -/

section Gibbs

variable {Y : Type*} [Fintype Y] {I : Type*} [Fintype I] [Nonempty I] {n : ℕ}

/-- Score `Vᵢ(y) = ∑ₖ gᵢₖ(yₖ)`. -/
def lscore (g : I → Fin n → Y → ℝ) (i : I) (y : Fin n → Y) : ℝ := ∑ k, g i k (y k)

/-- Maximal score. -/
noncomputable def lmax (g : I → Fin n → Y → ℝ) (y : Fin n → Y) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => lscore g i y)

/-- Gibbs weights at inverse temperature `l`. -/
noncomputable def lgibbs (g : I → Fin n → Y → ℝ) (l : ℝ) (y : Fin n → Y) (i : I) : ℝ :=
  Real.exp (l * lscore g i y) / ∑ j, Real.exp (l * lscore g j y)

theorem lscore_le_lmax (g : I → Fin n → Y → ℝ) (y : Fin n → Y) (i : I) :
    lscore g i y ≤ lmax g y :=
  Finset.le_sup' (fun i => lscore g i y) (Finset.mem_univ i)

theorem exists_lscore_eq_lmax (g : I → Fin n → Y → ℝ) (y : Fin n → Y) :
    ∃ i, lscore g i y = lmax g y := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => lscore g i y)
  exact ⟨i, hi.symm⟩

private theorem gibbsZ_pos (g : I → Fin n → Y → ℝ) (l : ℝ) (y : Fin n → Y) :
    0 < ∑ j, Real.exp (l * lscore g j y) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem lgibbs_nonneg (g : I → Fin n → Y → ℝ) (l : ℝ) (y : Fin n → Y) (i : I) :
    0 ≤ lgibbs g l y i := div_nonneg (Real.exp_pos _).le (gibbsZ_pos g l y).le

theorem lgibbs_sum (g : I → Fin n → Y → ℝ) (l : ℝ) (y : Fin n → Y) :
    ∑ i, lgibbs g l y i = 1 := by
  simp only [lgibbs, ← Finset.sum_div]
  exact div_self (gibbsZ_pos g l y).ne'

/-- Single-coordinate expectations. -/
theorem pmean_coord {q : Fin n → Y → ℝ} (hq : IsLaw q) (k : Fin n) (h : Y → ℝ) :
    pmean q (fun y => h (y k)) = ∑ c, q k c * h c := by
  classical
  have he : (fun y : Fin n → Y => h (y k)) =
      fun y => ∏ j, (fun j b => if j = k then h b else 1) j (y j) := by
    funext y
    simp [Finset.prod_ite_eq']
  rw [he]
  refine (pmean_prod (q := q) (fun j b => if j = k then h b else 1)).trans ?_
  have hf : ∀ j, (∑ b, q j b * (if j = k then h b else 1)) =
      if j = k then ∑ b, q k b * h b else 1 := by
    intro j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj, hq.2 j]
  simp_rw [hf]
  simp [Finset.prod_ite_eq']

private theorem div_sum_scale {J : Type*} [Fintype J] (a b : J → ℝ) (S : ℝ) (hS : 0 < S)
    (i : J) : a i * b i / ∑ x, a x * b x = a i / S * b i / ∑ x, a x / S * b x := by
  have h : ∑ x, a x / S * b x = (∑ x, a x * b x) / S := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [h]
  rcases eq_or_ne (∑ x, a x * b x) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- The Gibbs weights with coordinate `k` inserted equal the tilt of the cavity weights. -/
private theorem lgibbs_insertNth {g : I → Fin (n + 1) → Y → ℝ} (l : ℝ) (k : Fin (n + 1))
    (c : Y) (z : Fin n → Y) (i : I) :
    let U : I → ℝ := fun i => ∑ j, g i (k.succAbove j) (z j)
    let π : I → ℝ := fun i => Real.exp (l * U i) / ∑ i', Real.exp (l * U i')
    lgibbs g l (Fin.insertNth k c z) i = tilt π (fun i => g i k c) l i := by
  intro U π
  have hs : ∀ i, lscore g i (Fin.insertNth k c z) = g i k c + U i := by
    intro i
    simp only [lscore, U]
    rw [Fin.sum_univ_succAbove _ k]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hSU : 0 < ∑ i', Real.exp (l * U i') :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hnum : ∀ i, Real.exp (l * (g i k c + U i)) =
      Real.exp (l * U i) * Real.exp (l * g i k c) := by
    intro i; rw [← Real.exp_add]; congr 1; ring
  unfold lgibbs tilt
  simp only [hs, hnum, π]
  exact div_sum_scale _ _ _ hSU i

variable {q : Fin n → Y → ℝ}

/-- Pairwise increment energies `∑_c qₖ(c) (gᵢₖ(c) − gⱼₖ(c))²`. -/
def incr (q : Fin n → Y → ℝ) (g : I → Fin n → Y → ℝ) (k : Fin n) (i j : I) : ℝ :=
  ∑ c, q k c * (g i k c - g j k c) ^ 2

/-- **Coordinate gain** on the product space. -/
theorem coord_gain (hq : IsLaw q) (g : I → Fin n → Y → ℝ) {A l : ℝ}
    (hA : ∀ i k y, |g i k y| ≤ A) (hc : ∀ i k, ∑ y, q k y * g i k y = 0) (hl : 0 ≤ l)
    (k : Fin n) :
    l * Real.exp (-(6 * l * A)) / 2 *
        pmean q (fun y => ∑ i, ∑ j, lgibbs g l y i * lgibbs g l y j * incr q g k i j) ≤
      pmean q (fun y => ∑ i, lgibbs g l y i * g i k (y k)) := by
  cases n with
  | zero => exact k.elim0
  | succ n =>
    rw [pmean_split k, pmean_split k, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    have hr0 : 0 ≤ ∏ j, q (k.succAbove j) (z j) :=
      Finset.prod_nonneg fun j _ => hq.1 _ _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hr0
    let U : I → ℝ := fun i => ∑ j, g i (k.succAbove j) (z j)
    let π : I → ℝ := fun i => Real.exp (l * U i) / ∑ i', Real.exp (l * U i')
    have hSU : 0 < ∑ i', Real.exp (l * U i') :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    have hπ : ∀ i, 0 ≤ π i := fun i => div_nonneg (Real.exp_pos _).le hSU.le
    have hπ1 : ∑ i, π i = 1 := by
      simp only [π, ← Finset.sum_div]; exact div_self hSU.ne'
    have h := one_coord_gain (π := π) (A := A) (l := l) (q k) (fun c i => g i k c) hπ hπ1
      (hq.1 k) (hq.2 k) (fun c i => hA i k c) (fun i => hc i k) hl
    have hw : ∀ c i, lgibbs g l (Fin.insertNth k c z) i = tilt π (fun i => g i k c) l i :=
      fun c i => lgibbs_insertNth l k c z i
    simp only [Fin.insertNth_apply_same, hw]
    exact h

/-- **Total gain.** Summing the coordinate gains bounds the expected maximum. -/
theorem total_gain (hq : IsLaw q) (g : I → Fin n → Y → ℝ) {A l : ℝ}
    (hA : ∀ i k y, |g i k y| ≤ A) (hc : ∀ i k, ∑ y, q k y * g i k y = 0) (hl : 0 ≤ l) :
    l * Real.exp (-(6 * l * A)) / 2 *
        pmean q (fun y => ∑ i, ∑ j, lgibbs g l y i * lgibbs g l y j * ∑ k, incr q g k i j) ≤
      pmean q (lmax g) := by
  have hsplit : (fun y => ∑ i, ∑ j, lgibbs g l y i * lgibbs g l y j * ∑ k, incr q g k i j) =
      fun y => ∑ k, ∑ i, ∑ j, lgibbs g l y i * lgibbs g l y j * incr q g k i j := by
    funext y
    simp_rw [Finset.mul_sum]
    symm
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset I))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset I))]
  rw [hsplit, pmean_sum, Finset.mul_sum]
  calc
    _ ≤ ∑ k, pmean q (fun y => ∑ i, lgibbs g l y i * g i k (y k)) :=
      Finset.sum_le_sum fun k _ => coord_gain hq g hA hc hl k
    _ = pmean q (fun y => ∑ i, lgibbs g l y i * lscore g i y) := by
      rw [← pmean_sum]
      congr 1; funext y
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [lscore, Finset.mul_sum]
    _ ≤ _ := by
      apply pmean_mono hq
      intro y
      calc
        _ ≤ ∑ i, lgibbs g l y i * lmax g y := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (lscore_le_lmax g y i) (lgibbs_nonneg g l y i)
        _ = _ := by rw [← Finset.sum_mul, lgibbs_sum, one_mul]

/-- Average score. -/
noncomputable def lavg (g : I → Fin n → Y → ℝ) (y : Fin n → Y) : ℝ :=
  (Fintype.card I : ℝ)⁻¹ * ∑ i, lscore g i y

theorem lavg_le_lmax (g : I → Fin n → Y → ℝ) (y : Fin n → Y) : lavg g y ≤ lmax g y := by
  unfold lavg
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card I)]
  calc
    _ ≤ ∑ _ : I, lmax g y := Finset.sum_le_sum fun i _ => lscore_le_lmax g y i
    _ = _ := by simp [mul_comm]

theorem pmean_lavg (hq : IsLaw q) (g : I → Fin n → Y → ℝ)
    (hc : ∀ i k, ∑ y, q k y * g i k y = 0) : pmean q (lavg g) = 0 := by
  unfold lavg
  rw [pmean_smul, pmean_sum]
  have h0 : ∀ i, pmean q (lscore g i) = 0 := by
    intro i
    unfold lscore
    rw [pmean_sum]
    exact Finset.sum_eq_zero fun k _ => (pmean_coord hq k (g i k)).trans (hc i k)
  simp [h0]

private theorem gibbs_le_of_gap (g : I → Fin n → Y → ℝ) {l t : ℝ} (hl : 0 ≤ l)
    (y : Fin n → Y) (i : I) (hM : 2 * Real.exp (l * t) ≤ (Fintype.card I : ℝ))
    (hy : lmax g y - lavg g y ≤ t) : lgibbs g l y i ≤ 1 / 2 := by
  unfold lgibbs
  rw [div_le_iff₀ (gibbsZ_pos g l y)]
  have hZ : (Fintype.card I : ℝ) * Real.exp (l * lavg g y) ≤
      ∑ j, Real.exp (l * lscore g j y) := by
    have ht : ∀ j, Real.exp (l * lavg g y) * (l * (lscore g j y - lavg g y) + 1) ≤
        Real.exp (l * lscore g j y) := by
      intro j
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (l * (lscore g j y - lavg g y)))
        (Real.exp_pos (l * lavg g y)).le
      rw [← Real.exp_add, show l * lavg g y + l * (lscore g j y - lavg g y) =
        l * lscore g j y by ring] at h
      exact h
    have hcenter : (∑ j, (lscore g j y - lavg g y)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      simp [lavg, ← mul_assoc, show (Fintype.card I : ℝ) ≠ 0 by positivity]
    have he := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ht j)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hcenter, mul_zero,
      zero_add, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one, mul_comm] at he
    exact he
  have ha : Real.exp (l * lscore g i y) ≤ Real.exp (l * t) * Real.exp (l * lavg g y) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have := lscore_le_lmax g y i
    nlinarith
  have hpos := (Real.exp_pos (l * lavg g y)).le
  nlinarith [mul_le_mul_of_nonneg_right hM hpos]

/-- **Exponential-weights minoration for label-valued product noise.** If the increments are
pairwise separated, `δ n ≤ ∑ₖ E(gᵢₖ − gⱼₖ)²`, and there are at least `2 e^{l t}` indices, then
`E maxᵢ Vᵢ ≥ min (t/2) (l e^{-6lA} δ n / 8)`. -/
theorem label_minoration (hq : IsLaw q) (g : I → Fin n → Y → ℝ) {A l t δ : ℝ}
    (hA : ∀ i k y, |g i k y| ≤ A) (hc : ∀ i k, ∑ y, q k y * g i k y = 0)
    (hl : 0 < l) (ht : 0 < t) (hδ : 0 ≤ δ)
    (hsep : ∀ i j, i ≠ j → δ * n ≤ ∑ k, ∑ y, q k y * (g i k y - g j k y) ^ 2)
    (hM : 2 * Real.exp (l * t) ≤ (Fintype.card I : ℝ)) :
    min (t / 2) (l * Real.exp (-(6 * l * A)) * δ * n / 8) ≤ pmean q (lmax g) := by
  classical
  let B : (Fin n → Y) → ℝ := fun y => lmax g y - lavg g y
  have hB : ∀ y, 0 ≤ B y := fun y => sub_nonneg.mpr (lavg_le_lmax g y)
  have hEB : pmean q B = pmean q (lmax g) := by
    simp only [B]; rw [pmean_sub, pmean_lavg hq g hc, sub_zero]
  by_cases hb : t / 2 ≤ pmean q (lmax g)
  · exact (min_le_left _ _).trans hb
  · apply (min_le_right _ _).trans
    have hb' : pmean q (lmax g) < t / 2 := lt_of_not_ge hb
    let G : (Fin n → Y) → Prop := fun y => B y ≤ t
    have hmark : t * pprob q (fun y => ¬ G y) ≤ pmean q B :=
      mul_pprob_le_pmean hq hB (fun y hy => le_of_lt (lt_of_not_ge hy))
    have hG : 1 / 2 ≤ pprob q G := by
      rw [pprob_compl hq, hEB] at hmark
      have h1 : t * (1 - pprob q G) < t * (1 / 2) := by linarith
      have h2 := lt_of_mul_lt_mul_left h1 ht.le
      linarith
    have hnδ : 0 ≤ δ * n := mul_nonneg hδ (Nat.cast_nonneg _)
    have hpair : ∀ y, G y → δ * n / 2 ≤
        ∑ i, ∑ j, lgibbs g l y i * lgibbs g l y j * ∑ k, incr q g k i j := by
      intro y hy
      let w := lgibbs g l y
      have hw0 := lgibbs_nonneg g l y
      have hw1 := lgibbs_sum g l y
      have hsmall : ∀ i, w i ≤ 1 / 2 := fun i => gibbs_le_of_gap g hl.le y i hM hy
      have hle : ∀ i j, w i * w j * (if i = j then 0 else δ * n) ≤
          w i * w j * ∑ k, incr q g k i j := by
        intro i j
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw0 i) (hw0 j))
        by_cases h : i = j
        · simp only [h, ite_true]
          exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun c _ =>
            mul_nonneg (hq.1 k c) (sq_nonneg _)
        · simp only [h, ite_false]
          simpa [incr] using hsep i j h
      have hrow : ∀ i, ∑ j, w i * w j * (if i = j then 0 else δ * n) =
          w i * (1 - w i) * (δ * n) := by
        intro i
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        simp only [ite_true, mul_zero, add_zero]
        rw [Finset.sum_congr rfl (fun j hj => by
          rw [if_neg (Finset.ne_of_mem_erase hj).symm])]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        have hs := Finset.sum_erase_add Finset.univ w (Finset.mem_univ i)
        rw [hw1] at hs
        rw [show (∑ j ∈ Finset.univ.erase i, w j) = 1 - w i by linarith]
      calc
        δ * n / 2 = ∑ i, w i * (1 / 2) * (δ * n) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, hw1]; ring
        _ ≤ ∑ i, w i * (1 - w i) * (δ * n) := by
          apply Finset.sum_le_sum; intro i _
          apply mul_le_mul_of_nonneg_right _ hnδ
          exact mul_le_mul_of_nonneg_left (by linarith [hsmall i]) (hw0 i)
        _ = ∑ i, ∑ j, w i * w j * (if i = j then 0 else δ * n) := by simp_rw [hrow]
        _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j
    have hEpair : δ * n / 2 * pprob q G ≤
        pmean q (fun y => ∑ i, ∑ j, lgibbs g l y i * lgibbs g l y j * ∑ k, incr q g k i j) := by
      apply mul_pprob_le_pmean hq _ hpair
      intro y
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (lgibbs_nonneg g l y i) (lgibbs_nonneg g l y j))
          (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun c _ =>
            mul_nonneg (hq.1 k c) (sq_nonneg _))
    have htot := total_gain hq g hA hc hl.le
    have hk : 0 ≤ l * Real.exp (-(6 * l * A)) / 2 := by positivity
    calc
      l * Real.exp (-(6 * l * A)) * δ * n / 8 =
          l * Real.exp (-(6 * l * A)) / 2 * (δ * n / 2 * (1 / 2)) := by ring
      _ ≤ l * Real.exp (-(6 * l * A)) / 2 * (δ * n / 2 * pprob q G) := by gcongr
      _ ≤ _ := (mul_le_mul_of_nonneg_left hEpair hk).trans htot

end Gibbs

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt
