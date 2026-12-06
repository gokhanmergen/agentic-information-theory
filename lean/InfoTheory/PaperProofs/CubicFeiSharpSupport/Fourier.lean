import InfoTheory.Problems.LogSobolevHypercubeSharp
import Mathlib.Data.ZMod.Basic

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.CubicFeiSharp

abbrev Bit := ZMod 2
abbrev Cube (ι : Type*) := ι → Bit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sign associated to an algebraic Boolean value. -/
def sign (b : Bit) : ℝ := if b = 0 then 1 else -1

lemma bit_cases (b : Bit) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp] lemma sign_zero : sign 0 = 1 := by simp [sign]
@[simp] lemma sign_one : sign 1 = -1 := by simp [sign]
@[simp] lemma sign_sq (b : Bit) : sign b ^ 2 = 1 := by
  rcases bit_cases b with rfl | rfl <;> norm_num

lemma sign_add (a b : Bit) : sign (a+b) = sign a * sign b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> simp
  exact congrArg sign (by decide : (1 : Bit)+1 = 0)

lemma bit_add_self (a : Bit) : a + a = 0 := by
  rcases bit_cases a with rfl | rfl
  · simp
  · decide

lemma bit_mul_self (a : Bit) : a * a = a := by
  rcases bit_cases a with rfl | rfl <;> simp

/-- Uniform average on a nonempty finite type. -/
noncomputable def avg {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card X

lemma avg_nonneg {X : Type*} [Fintype X] {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg fun x _ => hf x) (Nat.cast_nonneg _)

lemma avg_mono {X : Type*} [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

@[simp] lemma avg_const {X : Type*} [Fintype X] [Nonempty X] (c : ℝ) : avg (fun _ : X => c) = c := by
  unfold avg
  simp [nsmul_eq_mul, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

lemma avg_add {X : Type*} [Fintype X] (f g : X → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by simp [avg, Finset.sum_add_distrib, add_div]

lemma avg_sub {X : Type*} [Fintype X] (f g : X → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by simp [avg, Finset.sum_sub_distrib, sub_div]

lemma avg_const_mul {X : Type*} [Fintype X] (c : ℝ) (f : X → ℝ) :
    avg (fun x => c * f x) = c * avg f := by rw [avg, avg, ← Finset.mul_sum, mul_div_assoc]

lemma avg_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℝ) :
    avg (fun x => f (e x)) = avg f := by simp [avg, e.sum_comp, Fintype.card_congr e]

lemma avg_prod {X Y : Type*} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x,y))) := by
  simp [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div,
    mul_comm ((Fintype.card X : ℕ) : ℝ)]

lemma avg_comm {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  rw [← avg_prod (fun z : X × Y => f z.1 z.2),
    ← avg_prod (fun z : Y × X => f z.2 z.1)]
  exact avg_equiv (Equiv.prodComm X Y) (fun z => f z.2 z.1)

lemma avg_mul_avg {X Y : Type*} [Fintype X] [Fintype Y] (f : X → ℝ) (g : Y → ℝ) :
    avg f * avg g = avg (fun z : X × Y => f z.1 * g z.2) := by
  rw [avg_prod]
  simp_rw [avg_const_mul]
  rw [mul_comm, ← avg_const_mul]
  congr 1
  funext x
  ring

lemma avg_sum {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    avg (fun x => ∑ y, f x y) = ∑ y, avg (fun x => f x y) := by
  simp only [avg, ← Finset.sum_div]
  rw [Finset.sum_comm]

lemma avg_eq_zero_of_nonneg {X : Type*} [Fintype X] [Nonempty X] {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (h : avg f = 0) : ∀ x, f x = 0 := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ x, f x = 0 := (div_eq_zero_iff.mp h).resolve_right hn
  intro x
  exact le_antisymm (hsum ▸ Finset.single_le_sum (fun y _ => hf y) (mem_univ x)) (hf x)

def dot (t x : Cube ι) : Bit := ∑ i, t i * x i

@[simp] lemma dot_zero_left (x : Cube ι) : dot 0 x = 0 := by simp [dot]
@[simp] lemma dot_zero_right (t : Cube ι) : dot t 0 = 0 := by simp [dot]
lemma dot_add_left (a b x : Cube ι) : dot (a+b) x = dot a x + dot b x := by
  simp [dot, add_mul, Finset.sum_add_distrib]
lemma dot_add_right (t x y : Cube ι) : dot t (x+y) = dot t x + dot t y := by
  simp [dot, mul_add, Finset.sum_add_distrib]
lemma dot_comm (t x : Cube ι) : dot t x = dot x t := by simp [dot, mul_comm]

def bitUnit (i : ι) : Cube ι := Pi.single i 1

@[simp] lemma dot_bitUnit (x : Cube ι) (i : ι) : dot x (bitUnit i) = x i := by
  classical
  unfold dot bitUnit
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

@[simp] lemma dot_unit_left (x : Cube ι) (i : ι) : dot (bitUnit i) x = x i := by
  rw [dot_comm, dot_bitUnit]

lemma cube_add_self (x : Cube ι) : x + x = 0 := funext fun _ => bit_add_self _

lemma cube_add_eq_zero (x y : Cube ι) : x+y = 0 ↔ x=y := by
  constructor
  · intro h
    calc
      x = (x+y)+y := by rw [add_assoc, cube_add_self, add_zero]
      _ = y := by rw [h, zero_add]
  · rintro rfl
    exact cube_add_self _

lemma avg_character (t : Cube ι) :
    avg (fun x => sign (dot t x)) = if t = 0 then 1 else 0 := by
  classical
  split_ifs with ht
  · simp [ht]
  · obtain ⟨i,hi⟩ : ∃ i, t i ≠ 0 := Function.ne_iff.mp ht
    have hi' : t i = 1 := (bit_cases (t i)).resolve_left hi
    have h := avg_equiv (Equiv.addRight (bitUnit i)) (fun x => sign (dot t x))
    simp only [Equiv.coe_addRight, dot_add_right, dot_bitUnit, hi', sign_add, sign_one] at h
    have he : (fun x => sign (dot t x) * (-1 : ℝ)) = fun x => (-1 : ℝ) * sign (dot t x) :=
      funext fun _ => mul_comm _ _
    rw [he, avg_const_mul] at h
    linarith

/-- Walsh coefficient of an algebraic Boolean phase, indexed by its frequency vector. -/
noncomputable def walsh (F : Cube ι → Bit) (t : Cube ι) : ℝ :=
  avg fun x => sign (F x + dot t x)

noncomputable def weight (F : Cube ι → Bit) (t : Cube ι) : ℝ := walsh F t ^ 2

@[simp] lemma walsh_const (b : Bit) (t : Cube ι) :
    walsh (fun _ => b) t = if t = 0 then sign b else 0 := by
  unfold walsh
  simp_rw [sign_add, avg_const_mul, avg_character]
  split_ifs <;> ring

lemma weight_nonneg (F : Cube ι → Bit) (t : Cube ι) : 0 ≤ weight F t := sq_nonneg _

lemma weight_translate_output (F : Cube ι → Bit) (b : Bit) (t : Cube ι) :
    weight (fun x => b+F x) t = weight F t := by
  unfold weight walsh
  simp only [add_assoc, sign_add (a := b), avg_const_mul, mul_pow, sign_sq, one_mul]

/-- The real Walsh transform with uniform normalization. -/
noncomputable def realWalsh (f : Cube ι → ℝ) (t : Cube ι) : ℝ :=
  avg fun x => f x * sign (dot t x)

lemma walsh_eq_realWalsh (F : Cube ι → Bit) (t : Cube ι) :
    walsh F t = realWalsh (sign ∘ F) t := by simp [walsh, realWalsh, sign_add]

private lemma realWalsh_mul_expand (f g : Cube ι → ℝ) (t : Cube ι) :
    realWalsh f t * realWalsh g t = avg (fun x => avg (fun y =>
      f x * g y * sign (dot t (x+y)))) := by
  rw [realWalsh, realWalsh, avg_mul_avg, avg_prod]
  congr 1
  funext x
  congr 1
  funext y
  rw [dot_add_right, sign_add]
  ring

lemma realWalsh_inner (f g : Cube ι → ℝ) :
    (∑ t, realWalsh f t * realWalsh g t) = avg fun x => f x*g x := by
  classical
  simp_rw [realWalsh_mul_expand, ← avg_sum]
  have hChar (x y : Cube ι) :
      (∑ t, sign (dot t (x+y))) = if x=y then (Fintype.card (Cube ι) : ℝ) else 0 := by
    simp_rw [dot_comm _ (x+y)]
    have h := avg_character (x+y)
    simp only [avg, cube_add_eq_zero] at h
    have hN : (Fintype.card (Cube ι) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    apply (div_eq_iff hN).mp at h
    simpa only [ite_mul, one_mul, zero_mul] using h
  simp_rw [← Finset.mul_sum, hChar]
  have hInner (x : Cube ι) : avg (fun y =>
      f x * g y * (if x=y then (Fintype.card (Cube ι) : ℝ) else 0)) = f x * g x := by
    rw [avg]
    rw [Finset.sum_eq_single x]
    · simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  simp_rw [hInner]

lemma sum_weight (F : Cube ι → Bit) : ∑ t, weight F t = 1 := by
  simp_rw [weight, walsh_eq_realWalsh, pow_two]
  rw [realWalsh_inner]
  simp [← pow_two]

lemma realWalsh_translate (f : Cube ι → ℝ) (a t : Cube ι) :
    realWalsh (fun x => f (x+a)) t = sign (dot t a) * realWalsh f t := by
  unfold realWalsh
  calc
    _ = avg (fun x => f ((x+a)+a) * sign (dot t (x+a))) :=
      (avg_equiv (Equiv.addRight a) (fun x => f (x+a) * sign (dot t x))).symm
    _ = _ := by
      simp_rw [add_assoc, cube_add_self, add_zero, dot_add_right, sign_add]
      rw [← avg_const_mul]
      congr 1
      funext x
      ring

/-- Fraction of inputs at which the algebraic phase takes value one. -/
noncomputable def density (F : Cube ι → Bit) : ℝ := avg fun x => if F x = 1 then 1 else 0

lemma density_nonneg (F : Cube ι → Bit) : 0 ≤ density F :=
  avg_nonneg fun _ => by split <;> norm_num

lemma density_le_one (F : Cube ι → Bit) : density F ≤ 1 := by
  rw [← avg_const (X := Cube ι) 1]
  exact avg_mono fun _ => by split <;> norm_num

lemma density_eq_zero_iff (F : Cube ι → Bit) : density F = 0 ↔ F = 0 := by
  constructor
  · intro h
    funext x
    have hv := avg_eq_zero_of_nonneg (fun x => show (0 : ℝ) ≤ if F x = 1 then 1 else 0 from
      by split <;> norm_num) h x
    rcases bit_cases (F x) with he | he
    · exact he
    · simp [he] at hv
  · rintro rfl
    simp [density]

lemma sign_avg (F : Cube ι → Bit) :
    avg (fun x => sign (F x)) = 1 - 2*density F := by
  unfold density
  rw [← avg_const_mul, ← avg_const (X := Cube ι) 1, ← avg_sub]
  congr 1
  funext x
  rcases bit_cases (F x) with h | h <;> simp [h] <;> norm_num

noncomputable def influence (F : Cube ι → Bit) (i : ι) : ℝ :=
  ∑ t, if t i = 1 then weight F t else 0

/-- The spectral marginal is the fraction of sign changes under the input flip. -/
theorem influence_eq_density (F : Cube ι → Bit) (i : ι) :
    influence F i = density (fun x => F (x+bitUnit i)+F x) := by
  let f : Cube ι → ℝ := sign ∘ F
  have h := realWalsh_inner (fun x => f (x+bitUnit i)) f
  have hL (t : Cube ι) :
      realWalsh (fun x => f (x+bitUnit i)) t * realWalsh f t =
        weight F t - 2*(if t i = 1 then weight F t else 0) := by
    rw [realWalsh_translate, dot_bitUnit, weight, walsh_eq_realWalsh]
    rcases bit_cases (t i) with he | he <;> simp [he,f] <;> ring
  have hR (x : Cube ι) : f (x+bitUnit i) * f x = sign (F (x+bitUnit i)+F x) :=
    (sign_add _ _).symm
  simp_rw [hL, hR, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_weight, sign_avg] at h
  unfold influence
  linarith

end InfoTheory.PaperProofs.CubicFeiSharp
