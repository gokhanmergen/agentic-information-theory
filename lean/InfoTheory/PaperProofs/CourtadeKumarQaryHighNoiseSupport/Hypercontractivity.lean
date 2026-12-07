import InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Channel
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators

namespace InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

theorem avg_nonneg {A : Type*} [Fintype A] {f : A → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ avg f := div_nonneg (Finset.sum_nonneg fun x _ => hf x) (by positivity)

theorem avg_cauchy {A : Type*} [Fintype A] [Nonempty A] (f g : A → ℝ) :
    avg (fun x => f x * g x) ≤ Real.sqrt (avg (fun x => f x^2)) *
      Real.sqrt (avg (fun x => g x^2)) := by
  have hc : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold avg
  rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _), div_mul_div_comm,
    ← sq, Real.sq_sqrt hc.le]
  exact div_le_div_of_nonneg_right (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hc.le

theorem avg_comm {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  simp only [avg, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm]

private theorem avg_mul_right {C : Type*} [Fintype C] (g : C → ℝ) (c : ℝ) :
    avg (fun x => g x * c) = avg g * c := by
  simp_rw [mul_comm _ c, avg_mul_left]

private theorem avg_mix_sq {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (f : A → B → ℝ) :
    avg (fun b => (avg (fun a => f a b))^2) ≤
      (avg (fun a => Real.sqrt (avg (fun b => (f a b)^2))))^2 := by
  have hh (g : B → A → ℝ) (h : B → A → ℝ) :
      avg (fun b => avg (g b) * avg (h b)) =
      avg (fun a => avg (fun a' => avg (fun b => g b a * h b a'))) := by
    calc
      _ = avg (fun b => avg (fun a => avg (fun a' => g b a * h b a'))) := by
        apply congrArg avg
        funext b
        simp_rw [avg_mul_left, avg_mul_right]
      _ = avg (fun a => avg (fun b => avg (fun a' => g b a * h b a'))) := avg_comm _
      _ = _ := congrArg avg (funext fun a => avg_comm (fun b a' => g b a * h b a'))
  calc
    _ = avg (fun a => avg (fun a' => avg (fun b => f a b * f a' b))) := by
      simpa only [pow_two] using hh (fun b a => f a b) (fun b a => f a b)
    _ ≤ avg (fun a => avg (fun a' => Real.sqrt (avg (fun b => (f a b)^2)) *
         Real.sqrt (avg (fun b => (f a' b)^2)))) :=
      avg_mono fun a => avg_mono fun a' => avg_cauchy (f a) (f a')
    _ = _ := by simp_rw [avg_mul_left, avg_mul_right, pow_two]

private theorem avg_pow4_bound {q : ℕ} (hq : 0 < q) (t : ℝ)
    (ht : 0 ≤ t) (ht2 : t^2 ≤ 1/4) (ht3 : t^3 * Real.sqrt q ≤ 1/8)
    (ht4 : (q : ℝ) * t^4 ≤ 1/16) (f : Fin q → ℝ) :
    avg (fun x => (avg f + t * (f x - avg f))^4) ≤ (avg (fun x => f x^2))^2 := by
  letI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let m := avg f
  let b := fun x => f x - m
  let v := avg (fun x => b x^2)
  have hv : 0 ≤ v := avg_nonneg fun _ => sq_nonneg _
  have hb : avg b = 0 := by simp [b, m, avg_sub, avg_const]
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hpoint (x : Fin q) : b x^2 ≤ (q : ℝ) * v := by
    dsimp [v, avg]
    rw [Fintype.card_fin, mul_div_cancel₀ _ hq'.ne']
    exact Finset.single_le_sum (fun y _ => sq_nonneg (b y)) (Finset.mem_univ x)
  have hpoint' (x : Fin q) : |b x| ≤ Real.sqrt q * Real.sqrt v := by
    rw [← Real.sqrt_mul hq'.le, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hpoint x)
  have h4 : avg (fun x => b x^4) ≤ q * v^2 := by
    calc
      _ ≤ avg (fun x => ((q : ℝ) * v) * b x^2) :=
        avg_mono (fun x => by
          rw [show b x^4 = b x^2 * b x^2 by ring]
          exact mul_le_mul_of_nonneg_right (hpoint x) (sq_nonneg _))
      _ = _ := by rw [avg_mul_left]; change _ * v = _; ring
  have h3 (x : Fin q) : m * b x^3 ≤
      |m| * (Real.sqrt q * Real.sqrt v) * b x^2 := by
    calc
      _ ≤ |m * b x^3| := le_abs_self _
      _ = (|m| * |b x|) * b x^2 := by rw [abs_mul, abs_pow, ← sq_abs]; ring
      _ ≤ _ := by gcongr; exact hpoint' x
  have h3avg : avg (fun x => m * b x^3) ≤ Real.sqrt q * ((m^2 + v) / 2) * v := by
    calc
      _ ≤ avg (fun x => |m| * (Real.sqrt q * Real.sqrt v) * b x^2) := avg_mono h3
      _ = (Real.sqrt q * (|m| * Real.sqrt v)) * v := by
        rw [avg_mul_left]; change _ * v = _; ring
      _ ≤ _ := by
        have hh : |m| * Real.sqrt v ≤ (m^2 + v) / 2 := by
          nlinarith only [sq_nonneg (|m| - Real.sqrt v), sq_abs m, Real.sq_sqrt hv]
        gcongr
  have hexp : avg (fun x => (m + t * b x)^4) =
      m^4 + 6 * t^2 * m^2 * v + 4 * t^3 * avg (fun x => m * b x^3) +
      t^4 * avg (fun x => b x^4) := by
    simp_rw [show ∀ x, (m + t * b x)^4 =
      m^4 + (4 * m^3 * t) * b x + (6 * t^2 * m^2) * b x^2 +
        (4 * t^3) * (m * b x^3) + t^4 * b x^4 from fun x => by ring,
      avg_add, avg_const, avg_mul_left, hb, mul_zero, add_zero]
    rfl
  have hvar : avg (fun x => f x^2) = m^2 + v := by
    simp_rw [show ∀ x, f x^2 = m^2 + (2 * m) * b x + b x^2 from fun x => by
      dsimp [b]; ring, avg_add, avg_const, avg_mul_left, hb, mul_zero, add_zero]
    rfl
  change avg (fun x => (m + t * b x)^4) ≤ _
  rw [hexp, hvar]
  have ha := mul_le_mul_of_nonneg_right ht2 (show 0 ≤ 6 * m^2 * v by positivity)
  have hb' := mul_le_mul_of_nonneg_right ht3 (show 0 ≤ 2 * (m^2 + v) * v by positivity)
  have hc := mul_le_mul_of_nonneg_right ht4 (sq_nonneg v)
  have hd := mul_le_mul_of_nonneg_left h3avg (show 0 ≤ 4 * t^3 by positivity)
  have he := mul_le_mul_of_nonneg_left h4 (show 0 ≤ t^4 by positivity)
  nlinarith only [ha, hb', hc, hd, he, mul_nonneg (sq_nonneg m) hv, sq_nonneg v]

private noncomputable def oneNoise {q : ℕ} (t : ℝ) (f : Fin q → ℝ) (y : Fin q) :=
  ∑ x, kernel t x y * f x

private theorem oneNoise_apply {q : ℕ} (t : ℝ) (f : Fin q → ℝ) (y : Fin q) :
    oneNoise t f y = avg f + t * (f y - avg f) := by
  unfold oneNoise kernel avg
  simp_rw [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ← Finset.mul_sum]
  simp only [Finset.mem_univ, ite_true, Fintype.card_fin]
  ring

theorem avg_cons {q n : ℕ} (f : (Fin (n + 1) → Fin q) → ℝ) :
    avg f = avg (fun a => avg (fun x => f (Fin.cons a x))) := by
  unfold avg
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin q)).sum_comp f, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, ← Finset.sum_div, div_div, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, pow_succ]
  simp only [Nat.cast_mul, Nat.cast_pow]

private theorem noise_cons {q n : ℕ} (t : ℝ) (f : (Fin (n + 1) → Fin q) → ℝ)
    (a : Fin q) (y : Fin n → Fin q) :
    noise t f (Fin.cons a y) =
      oneNoise t (fun b => noise t (fun x => f (Fin.cons b x)) y) a := by
  unfold noise oneNoise
  let g : (Fin (n+1) → Fin q) → ℝ := fun x => (∏ i, kernel t (x i) ((Fin.cons a y : Fin (n+1) → Fin q) i)) * f x
  change (∑ x, g x) = _
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin q)).sum_comp g, Fintype.sum_prod_type]
  simp [g, Fin.prod_univ_succ, Finset.mul_sum, mul_assoc]

/-- Tensorized fourth moment contraction of the q-ary noise operator. -/
theorem noise_fourth_moment {q : ℕ} (hq : 0 < q) (t : ℝ) (ht : 0 ≤ t)
    (ht2 : t^2 ≤ 1/4) (ht3 : t^3 * Real.sqrt q ≤ 1/8) (ht4 : (q : ℝ) * t^4 ≤ 1/16) :
    ∀ (n : ℕ) (f : (Fin n → Fin q) → ℝ),
      avg (fun x => noise t f x ^ 4) ≤ (avg (fun x => f x^2))^2 := by
  letI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  intro n
  induction n with
  | zero =>
    intro f
    let x₀ : Fin 0 → Fin q := Fin.elim0
    haveI : Unique (Fin 0 → Fin q) := ⟨⟨x₀⟩, fun x => funext fun i => i.elim0⟩
    simp [noise, avg]
    ring_nf
    rfl
  | succ n ih =>
    intro f
    let u := fun a (y : Fin n → Fin q) => noise t (fun x => f (Fin.cons a x)) y
    have hsingle (y : Fin n → Fin q) :
        avg (fun a => oneNoise t (fun b => u b y) a ^ 4) ≤
        (avg (fun a => u a y ^ 2))^2 := by
      simp_rw [oneNoise_apply]
      exact avg_pow4_bound hq t ht ht2 ht3 ht4 _
    calc
      _ = avg (fun y => avg (fun a => oneNoise t (fun b => u b y) a ^ 4)) := by
        rw [avg_cons, avg_comm]
        simp [noise_cons, u]
      _ ≤ avg (fun y => (avg (fun a => u a y ^ 2))^2) := avg_mono hsingle
      _ ≤ (avg (fun a => Real.sqrt (avg (fun y => (u a y ^ 2)^2))))^2 := avg_mix_sq _
      _ ≤ (avg (fun a => avg (fun x => f (Fin.cons a x)^2)))^2 := by
        apply pow_le_pow_left₀ (avg_nonneg fun _ => Real.sqrt_nonneg _) _
        apply avg_mono
        intro a
        have hh : 0 ≤ avg (fun x => f (Fin.cons a x)^2) := avg_nonneg fun _ => sq_nonneg _
        rw [← Real.sqrt_sq hh, Real.sqrt_le_sqrt_iff (sq_nonneg _)]
        simp_rw [← pow_mul]
        exact ih _
      _ = _ := by rw [avg_cons (fun x => f x^2)]

end InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise
