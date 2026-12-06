import InfoTheory.Known.ZeroError
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Lovász's odd-cycle value, using a Fourier Gram representation and its
three-dimensional complementary representation. -/

namespace InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier

open InfoTheory InfoTheory.Known
open scoped BigOperators ComplexConjugate

private noncomputable def gamma (n : ℕ) : ℝ := Real.cos (Real.pi / n)

private theorem gamma_pos {n : ℕ} (hn : 2 < n) : 0 < gamma n := by
  have h : (2 : ℝ) < n := by exact_mod_cast hn
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have hp : 0 < Real.pi / (n : ℝ) := by positivity
    linarith [Real.pi_pos]
  · exact (div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)).mpr h

private theorem gamma_lt_one {n : ℕ} (hn : 2 < n) : gamma n < 1 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [← Real.cos_zero]
  apply Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
  · exact div_le_self Real.pi_pos.le h
  · positivity

private noncomputable def phase {n : ℕ} [NeZero n] (x : ZMod n) : ℂ :=
  ZMod.stdAddChar x

private theorem phase_add {n : ℕ} [NeZero n] (x y : ZMod n) :
    phase (x + y) = phase x * phase y := ZMod.stdAddChar.map_add_eq_mul x y

private theorem phase_neg {n : ℕ} [NeZero n] (x : ZMod n) :
    phase (-x) = conj (phase x) := by
  rw [phase, ZMod.stdAddChar_apply,
    AddChar.map_neg_eq_inv (ZMod.toCircle (N := n)), Circle.coe_inv_eq_conj]
  rfl

private theorem phase_re {n : ℕ} [NeZero n] (x : ZMod n) :
    (phase x).re = Real.cos (2 * Real.pi * (x.val : ℝ) / n) := by
  simp only [phase, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * x.val / n =
    ((2 * Real.pi * (x.val : ℝ) / n : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

private theorem phase_zero {n : ℕ} [NeZero n] : phase (0 : ZMod n) = 1 :=
  ZMod.stdAddChar.map_zero_eq_one

private theorem phase_dot {n : ℕ} [NeZero n] (x y : ZMod n) :
    (phase x).re * (phase y).re + (phase x).im * (phase y).im = (phase (x - y)).re := by
  rw [sub_eq_add_neg, phase_add, phase_neg, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem phase_cos_mul {n : ℕ} [NeZero n] (x y : ZMod n) :
    (phase x).re * (phase y).re = ((phase (x + y)).re + (phase (x - y)).re) / 2 := by
  rw [phase_add, Complex.mul_re, ← phase_dot]
  ring

private theorem phase_sum {n : ℕ} [NeZero n] (x : ZMod n) :
    ∑ j : ZMod n, (phase (x * j)).re = if x = 0 then (n : ℝ) else 0 := by
  classical
  have hs : ∑ j : ZMod n, phase (x * j) = if x = 0 then (n : ℂ) else 0 := by
    by_cases hx : x = 0
    · simp [hx, phase_zero, ZMod.card]
    · rw [ite_eq_right hx]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n hx)
  have hre := congrArg Complex.re hs
  rw [Complex.re_sum] at hre
  by_cases hx : x = 0 <;> simpa [hx] using hre

private theorem phase_re_ge {m : ℕ} (hm : 2 ≤ m) [NeZero (2 * m + 1)]
    (j : ZMod (2 * m + 1)) : -gamma (2 * m + 1) ≤ (phase j).re := by
  let n := 2 * m + 1
  have hj : j.val < n := ZMod.val_lt j
  have hn : (0 : ℝ) < n := by positivity
  let t := 2 * Real.pi * (j.val : ℝ) / n
  have ht : 0 ≤ t := by positivity
  have ht₂ : t ≤ 2 * Real.pi := by
    dsimp [t]
    apply (div_le_iff₀ hn).mpr
    gcongr
  have hπ : Real.pi - Real.pi / n ≤ Real.pi := sub_le_self _ (by positivity)
  have hg : -gamma n = Real.cos (Real.pi - Real.pi / n) := (Real.cos_pi_sub _).symm
  rw [phase_re, hg]
  change Real.cos (Real.pi - Real.pi / n) ≤ Real.cos t
  by_cases hmj : j.val ≤ m
  · apply Real.cos_le_cos_of_nonneg_of_le_pi ht hπ
    have hjm : (j.val : ℝ) ≤ m := by exact_mod_cast hmj
    have hn' : (n : ℝ) = 2 * (m : ℝ) + 1 := by simp [n]
    dsimp [t]
    apply (div_le_iff₀ hn).mpr
    have h := mul_le_mul_of_nonneg_left hjm (show 0 ≤ 2 * Real.pi by positivity)
    have he : (Real.pi - Real.pi / n) * n = Real.pi * (n - 1) := by field_simp
    rw [he, hn']
    nlinarith
  · rw [← Real.cos_two_pi_sub t]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr ht₂) hπ
    have hjm : (m : ℝ) + 1 ≤ j.val := by exact_mod_cast (show m + 1 ≤ j.val by omega)
    have hn' : (n : ℝ) = 2 * (m : ℝ) + 1 := by simp [n]
    dsimp [t]
    have hh := mul_le_mul_of_nonneg_left hjm (show 0 ≤ 2 * Real.pi by positivity)
    apply (le_of_mul_le_mul_right ?_ hn)
    have he : (Real.pi - Real.pi / n) * n = Real.pi * (n - 1) := by field_simp
    have he' : (2 * Real.pi - 2 * Real.pi * (j.val : ℝ) / n) * n =
        2 * Real.pi * (n - (j.val : ℝ)) := by field_simp
    rw [he, he', hn']
    nlinarith

private theorem theta_oddCycle_upper (m : ℕ) (hm : 2 ≤ m) [NeZero (2 * m + 1)] :
    lovaszTheta (cycleGraph (2 * m + 1)) ≤
      ((2 * m + 1 : ℕ) : ℝ) * gamma (2 * m + 1) / (1 + gamma (2 * m + 1)) := by
  classical
  let n := 2 * m + 1
  let γ := gamma n
  have hγ : 0 < γ := gamma_pos (by omega)
  let weight (f : ZMod n) : ℝ := (1 + (phase f).re / γ) / (n : ℝ)
  have hweight (f : ZMod n) : 0 ≤ weight f := by
    apply div_nonneg _ (by positivity)
    have hh := (le_div_iff₀ hγ).mpr (show (-1 : ℝ) * γ ≤ (phase f).re by
      simpa using phase_re_ge hm f)
    linarith
  let u (x : ZMod n) (i : ZMod n × Bool) :=
    Real.sqrt (weight i.1) * if i.2 then (phase (x * i.1)).re else (phase (x * i.1)).im
  let e := Fintype.equivFin (ZMod n × Bool)
  let U (x : ZMod n) (i : Fin (Fintype.card (ZMod n × Bool))) := u x (e.symm i)
  let c : Fin (Fintype.card (ZMod n × Bool)) → ℝ := Pi.single (e (0, true)) 1
  have gram (x y : ZMod n) : ∑ i, U x i * U y i =
      ∑ f : ZMod n, weight f * (phase ((x - y) * f)).re := by
    rw [← e.sum_comp]
    simp only [U, Equiv.symm_apply_apply, Fintype.sum_prod_type, Fintype.sum_bool, u]
    apply Finset.sum_congr rfl
    intro f _
    simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [sub_mul, ← phase_dot]
    have hs := Real.mul_self_sqrt (hweight f)
    linear_combination
      ((phase (x * f)).re * (phase (y * f)).re +
        (phase (x * f)).im * (phase (y * f)).im) * hs
  have weights (x : ZMod n) : ∑ f : ZMod n, weight f * (phase (x * f)).re =
      (if x = 0 then 1 else 0) + (if x = 1 then (2 * γ)⁻¹ else 0) +
        (if x = -1 then (2 * γ)⁻¹ else 0) := by
    have he (f : ZMod n) : weight f * (phase (x * f)).re =
        (n : ℝ)⁻¹ * (phase (x * f)).re +
        (2 * γ * (n : ℝ))⁻¹ * ((phase ((1 + x) * f)).re +
          (phase ((1 - x) * f)).re) := by
      have hcos : (phase f).re * (phase (x * f)).re =
          ((phase ((1 + x) * f)).re + (phase ((1 - x) * f)).re) / 2 := by
        simp only [phase_cos_mul, add_mul, sub_mul, one_mul]
      dsimp [weight]
      calc
        _ = (n : ℝ)⁻¹ * (phase (x * f)).re +
          (γ * (n : ℝ))⁻¹ * ((phase f).re * (phase (x * f)).re) := by ring
        _ = _ := by rw [hcos]; ring
    simp_rw [he]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, phase_sum, phase_sum, phase_sum]
    have ha : (1 + x = 0) ↔ x = -1 := by rw [add_comm, add_eq_zero_iff_eq_neg]
    have hb : (1 - x = 0) ↔ x = 1 := by rw [sub_eq_zero, eq_comm]
    simp only [ha, hb]
    have hn : (n : ℝ) ≠ 0 := by positivity
    split_ifs <;> field_simp <;> ring
  have h1 : (1 : ZMod n) ≠ 0 := by
    intro h
    have he := congrArg ZMod.val h
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at he
    omega
  apply csInf_le (lovaszTheta_set_bddBelow _)
  refine ⟨_, U, c, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    simp only [pow_two]
    rw [gram, weights, sub_self]
    simp [h1, h1.symm]
  · intro x y hxy hbad
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hp : x - y ≠ 1 := fun he => hbad ⟨hxy, Or.inl he⟩
    have hm' : x - y ≠ -1 := fun he => hbad ⟨hxy, Or.inr (by linear_combination -he)⟩
    rw [gram, weights]
    simp [hne, hp, hm']
  · rw [Finset.sum_eq_single (e (0, true))]
    · simp [c]
    · intro i _ hi
      simp [c, hi]
    · simp
  · intro x
    have he : ∑ i, c i * U x i = Real.sqrt (weight 0) := by
      rw [Finset.sum_eq_single (e (0, true))]
      · simp [c, U, u, phase_zero]
      · intro i _ hi
        simp [c, hi]
      · simp
    have hp : 0 < weight 0 := by
      dsimp [weight]
      rw [phase_zero, Complex.one_re]
      positivity
    rw [he, Real.sq_sqrt hp.le]
    refine ⟨(Real.sqrt_pos.mpr hp).ne', ?_⟩
    apply le_of_eq
    simp only [weight, phase_zero, Complex.one_re]
    change 1 / ((1 + 1 / γ) / (n : ℝ)) = (n : ℝ) * γ / (1 + γ)
    field_simp; ring

private theorem theta_oddCycle_lower (m : ℕ) (hm : 2 ≤ m) [NeZero (2 * m + 1)] :
    ((2 * m + 1 : ℕ) : ℝ) * gamma (2 * m + 1) / (1 + gamma (2 * m + 1)) ≤
      lovaszTheta (cycleGraph (2 * m + 1)) := by
  classical
  let n := 2 * m + 1
  let γ := gamma n
  have hγ : 0 < γ := gamma_pos (by omega)
  let p := Real.sqrt (γ / (1 + γ))
  let r := Real.sqrt ((1 + γ)⁻¹)
  have hp : p ^ 2 = γ / (1 + γ) := Real.sq_sqrt (by positivity)
  have hr : r ^ 2 = (1 + γ)⁻¹ := Real.sq_sqrt (by positivity)
  let v (x : ZMod n) : Fin 3 → ℝ :=
    ![p, r * (phase ((m : ZMod n) * x)).re, r * (phase ((m : ZMod n) * x)).im]
  have hval : (phase (m : ZMod n)).re = -γ := by
    rw [phase_re, ZMod.val_natCast_of_lt (by omega)]
    change Real.cos _ = -Real.cos (Real.pi / n)
    rw [← Real.cos_pi_sub]
    congr 1
    have hn : (n : ℝ) = 2 * (m : ℝ) + 1 := by simp [n]
    have hnz : (n : ℝ) ≠ 0 := by positivity
    field_simp [hnz]
    rw [hn]
    ring
  have hdot (x y : ZMod n) : (∑ i, v x i * v y i) =
      γ / (1 + γ) + (1 + γ)⁻¹ * (phase ((m : ZMod n) * (x - y))).re := by
    rw [mul_sub, ← phase_dot]
    simp [v, Fin.sum_univ_three]
    linear_combination hp + ((phase ((m : ZMod n) * x)).re *
      (phase ((m : ZMod n) * y)).re + (phase ((m : ZMod n) * x)).im *
      (phase ((m : ZMod n) * y)).im) * hr
  have hvn (x : ZMod n) : ∑ i, v x i ^ 2 = 1 := by
    simp only [pow_two]
    rw [hdot, sub_self, mul_zero, phase_zero, Complex.one_re]
    field_simp; ring
  have hva (x y : ZMod n) (h : (cycleGraph n).Adj x y) : ∑ i, v x i * v y i = 0 := by
    rw [hdot]
    have he : (phase ((m : ZMod n) * (x - y))).re = -γ := by
      rcases h.2 with he | he
      · simpa [he] using hval
      · have he' : x - y = -1 := by linear_combination -he
        rw [he', mul_neg, mul_one, phase_neg, Complex.conj_re, hval]
    rw [he]
    field_simp; ring
  unfold lovaszTheta
  refine le_csInf (lovaszTheta_set_nonempty _) ?_
  rintro s ⟨d, u, c, hu, hc, hs⟩
  let t (a : Fin d → ℝ) (b : Fin 3 → ℝ) (i : Fin (d * 3)) :=
    a (finProdFinEquiv.symm i).1 * b (finProdFinEquiv.symm i).2
  have dot (a a' : Fin d → ℝ) (b b' : Fin 3 → ℝ) :
      (∑ i, t a b i * t a' b' i) = (∑ i, a i * a' i) * ∑ j, b j * b' j := by
    rw [← (finProdFinEquiv : Fin d × Fin 3 ≃ Fin (d * 3)).sum_comp, Finset.sum_mul]
    simp only [t, Equiv.symm_apply_apply, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  let e0 : Fin 3 → ℝ := ![1, 0, 0]
  have hnorm : ∑ i, (t c e0 i) ^ 2 = 1 := by
    simp only [pow_two]
    rw [dot]
    simp [← pow_two, hc, e0, Fin.sum_univ_three]
  have hproj (x : ZMod n) :
      ∑ i, t c e0 i * t (u x) (v x) i = (∑ i, c i * u x i) * p := by
    rw [dot]
    simp [e0, v, Fin.sum_univ_three]
  have hb := bessel_sum_sq_le Finset.univ (fun x => t (u x) (v x)) (t c e0)
    (fun x _ => by simp only [pow_two]; rw [dot]; simp [← pow_two, hu.1, hvn])
    (fun x _ y _ hxy => by
      rw [dot]
      by_cases h : (cycleGraph n).Adj x y
      · rw [hva x y h, mul_zero]
      · rw [hu.2 x y hxy h, zero_mul])
  simp only [hproj, hnorm, mul_pow, hp, ← Finset.sum_mul] at hb
  have hspos : 0 < s := (div_pos one_pos (sq_pos_of_ne_zero (hs 0).1)).trans_le (hs 0).2
  have hsum : (n : ℝ) ≤ (∑ x, (∑ i, c i * u x i) ^ 2) * s := by
    rw [Finset.sum_mul, show (n : ℝ) = ∑ _ : ZMod n, (1 : ℝ) by simp [ZMod.card]]
    apply Finset.sum_le_sum
    intro x _
    rw [mul_comm]
    exact (div_le_iff₀ (sq_pos_of_ne_zero (hs x).1)).mp (hs x).2
  have hγq : 0 ≤ γ / (1 + γ) := by positivity
  have hx := mul_le_mul_of_nonneg_right hsum hγq
  have hy := mul_le_mul_of_nonneg_right hb hspos.le
  change (n : ℝ) * γ / (1 + γ) ≤ s
  rw [mul_div_assoc]
  exact hx.trans (by convert hy using 1 <;> ring)

theorem lovaszTheta_oddCycle (m : ℕ) (hm : 2 ≤ m) [NeZero (2 * m + 1)] :
    lovaszTheta (cycleGraph (2 * m + 1)) =
      ((2 * m + 1 : ℕ) : ℝ) * Real.cos (Real.pi / (2 * m + 1 : ℕ)) /
        (1 + Real.cos (Real.pi / (2 * m + 1 : ℕ))) :=
  le_antisymm (theta_oddCycle_upper m hm) (theta_oddCycle_lower m hm)

theorem lovaszTheta_oddCycle_lt_half (m : ℕ) (hm : 2 ≤ m) [NeZero (2 * m + 1)] :
    lovaszTheta (cycleGraph (2 * m + 1)) < ((2 * m + 1 : ℕ) : ℝ) / 2 := by
  rw [lovaszTheta_oddCycle m hm]
  let n := 2 * m + 1
  have hγ := gamma_pos (n := n) (by omega)
  have hl := gamma_lt_one (n := n) (by omega)
  change (n : ℝ) * gamma n / (1 + gamma n) < (n : ℝ) / 2
  rw [div_lt_div_iff₀ (by positivity) two_pos]
  nlinarith [mul_pos (sub_pos.mpr hl) (by positivity : (0 : ℝ) < n)]

end InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier
