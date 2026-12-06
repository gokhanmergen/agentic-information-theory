import InfoTheory.Problems.UndetectedErrorExponentDmc
import Mathlib.Data.Fin.Tuple.Basic

/-! Finite product Bernoulli expectations and coordinate splitting. -/

namespace InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt

open scoped BigOperators
open InfoTheory

abbrev Word (n : ℕ) := Fin n → Bool

def bit (b : Bool) : ℝ := if b then 1 else 0

def bitMass (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

def noiseMass {n : ℕ} (p : ℝ) (z : Word n) : ℝ := ∏ k, bitMass p (z k)

def noiseMean {n : ℕ} (p : ℝ) (f : Word n → ℝ) : ℝ :=
  ∑ z, noiseMass p z * f z

open scoped Classical in
noncomputable def noiseProb {n : ℕ} (p : ℝ) (A : Word n → Prop) : ℝ :=
  noiseMean p (fun z => if A z then 1 else 0)

def noiseScore {n : ℕ} (p : ℝ) (S : Finset (Fin n)) (z : Word n) : ℝ :=
  ∑ i ∈ S, (bit (z i) - p)

theorem noiseMass_nonneg {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (z : Word n) :
    0 ≤ noiseMass p z := by
  exact Finset.prod_nonneg fun i _ => by cases z i <;> simp [bitMass, hp, hp₁]

theorem noiseMean_mono {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    {f g : Word n → ℝ} (h : ∀ z, f z ≤ g z) :
    noiseMean p f ≤ noiseMean p g :=
  Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (noiseMass_nonneg hp hp₁ z)

theorem noiseMean_const {n : ℕ} (p c : ℝ) : noiseMean p (fun _ : Word n => c) = c := by
  unfold noiseMean noiseMass
  rw [← Finset.sum_mul, ← Fintype.prod_sum]
  simp [bitMass]

theorem noiseMean_add {n : ℕ} (p : ℝ) (f g : Word n → ℝ) :
    noiseMean p (fun z => f z + g z) = noiseMean p f + noiseMean p g := by
  simp [noiseMean, mul_add, Finset.sum_add_distrib]

theorem noiseMean_sub {n : ℕ} (p : ℝ) (f g : Word n → ℝ) :
    noiseMean p (fun z => f z - g z) = noiseMean p f - noiseMean p g := by
  simp [noiseMean, mul_sub, Finset.sum_sub_distrib]

theorem noiseMean_smul {n : ℕ} (p c : ℝ) (f : Word n → ℝ) :
    noiseMean p (fun z => c * f z) = c * noiseMean p f := by
  simp [noiseMean, Finset.mul_sum, mul_left_comm]

theorem noiseMean_sum {n : ℕ} {I : Type*} (p : ℝ) (s : Finset I)
    (f : I → Word n → ℝ) : noiseMean p (fun z => ∑ i ∈ s, f i z) =
      ∑ i ∈ s, noiseMean p (f i) := by
  simp only [noiseMean, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem noiseProb_nonneg {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (A : Word n → Prop) : 0 ≤ noiseProb p A := by
  classical
  rw [← noiseMean_const p (n := n) 0]
  exact noiseMean_mono hp hp₁ fun z => by split_ifs <;> norm_num

theorem noiseProb_mono {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    {A B : Word n → Prop} (h : ∀ z, A z → B z) : noiseProb p A ≤ noiseProb p B := by
  apply noiseMean_mono hp hp₁
  intro z
  by_cases ha : A z
  · simp [ha, h z ha]
  · by_cases hb : B z <;> simp [ha, hb]

theorem noiseProb_compl {n : ℕ} (p : ℝ) (A : Word n → Prop) :
    noiseProb p (fun z => ¬ A z) = 1 - noiseProb p A := by
  classical
  unfold noiseProb
  calc
    _ = noiseMean p (fun z => 1 - (if A z then 1 else 0)) := by
      congr 1
      funext z
      by_cases h : A z <;> simp [h]
    _ = _ := by rw [noiseMean_sub, noiseMean_const]

theorem noiseProb_union_le {n : ℕ} {I : Type*} {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (s : Finset I) (A : I → Word n → Prop) :
    noiseProb p (fun z => ∃ i ∈ s, A i z) ≤ ∑ i ∈ s, noiseProb p (A i) := by
  classical
  simp only [noiseProb]
  rw [← noiseMean_sum]
  apply noiseMean_mono hp hp₁
  intro z
  split_ifs with h
  · obtain ⟨i, hi, ha⟩ := h
    simpa [ha] using
      (Finset.single_le_sum (f := fun j => if A j z then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) hi)
  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

theorem noiseProb_mul_le_mean {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    {A : Word n → Prop} {f : Word n → ℝ} {a : ℝ}
    (hf : ∀ z, 0 ≤ f z) (hA : ∀ z, A z → a ≤ f z) :
    a * noiseProb p A ≤ noiseMean p f := by
  classical
  rw [noiseProb, ← noiseMean_smul]
  apply noiseMean_mono hp hp₁
  intro z
  by_cases hz : A z
  · simpa [hz] using hA z hz
  · simpa [hz] using hf z

theorem noiseMean_cons {n : ℕ} (p : ℝ) (f : Word (n + 1) → ℝ) :
    noiseMean p f =
      (1 - p) * noiseMean p (fun z => f (Fin.cons false z)) +
        p * noiseMean p (fun z => f (Fin.cons true z)) := by
  let e : Bool × Word n ≃ Word (n + 1) := Fin.consEquiv (fun _ => Bool)
  unfold noiseMean
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [e, Fin.consEquiv_apply, noiseMass, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, bitMass, Bool.false_eq_true, ite_false, ite_true, Finset.mul_sum]
  rw [add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro z _ <;> ring

private theorem noiseMass_permute {n : ℕ} (p : ℝ) (e : Equiv.Perm (Fin n)) (z : Word n) :
    noiseMass p (z ∘ e) = noiseMass p z :=
  Equiv.prod_comp e (fun i => bitMass p (z i))

private theorem noiseMean_permute {n : ℕ} (p : ℝ) (e : Equiv.Perm (Fin n))
    (f : Word n → ℝ) : noiseMean p (fun z => f (z ∘ e)) = noiseMean p f := by
  let v : Word n ≃ Word n := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  have h (z : Word n) : v z = z ∘ e := by rfl
  unfold noiseMean
  calc
    _ = ∑ z, noiseMass p (v z) * f (v z) := by simp only [h, noiseMass_permute]
    _ = _ := v.sum_comp (fun z => noiseMass p z * f z)

theorem noiseMean_update {n : ℕ} (p : ℝ) (k : Fin n) (f : Word n → ℝ) :
    noiseMean p f = noiseMean p (fun z =>
      (1 - p) * f (Function.update z k false) + p * f (Function.update z k true)) := by
  classical
  cases n with
  | zero => exact k.elim0
  | succ n =>
    let e := Equiv.swap (0 : Fin (n + 1)) k
    rw [← noiseMean_permute p e f, ← noiseMean_permute p e (fun z =>
      (1 - p) * f (Function.update z k false) + p * f (Function.update z k true))]
    have he (b c : Bool) (z : Word n) :
        Function.update (Fin.cons c z ∘ e) k b = Fin.cons b z ∘ e := by
      funext i
      by_cases hi : i = k
      · subst i
        simp [e]
      · have h0 : e i ≠ 0 := fun h => hi (e.injective (h.trans (Equiv.swap_apply_right 0 k).symm))
        obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr h0
        simp [Function.update_of_ne hi, Function.comp_apply, ← hj]
    rw [noiseMean_cons, noiseMean_cons]
    simp only [he, noiseMean_add, noiseMean_smul]
    ring

theorem bernoulli_integration_by_parts {n : ℕ} (p : ℝ) (k : Fin n) (f : Word n → ℝ) :
    noiseMean p (fun z => (bit (z k) - p) * f z) =
      p * (1 - p) * noiseMean p (fun z =>
        f (Function.update z k true) - f (Function.update z k false)) := by
  conv_lhs => rw [noiseMean_update p k]
  simp only [Function.update_self, bit, Bool.false_eq_true, ite_false, ite_true]
  rw [← noiseMean_smul]
  apply congrArg (noiseMean p)
  funext z
  ring

theorem noiseMean_score {n : ℕ} (p : ℝ) (S : Finset (Fin n)) :
    noiseMean p (noiseScore p S) = 0 := by
  unfold noiseScore
  rw [noiseMean_sum]
  apply Finset.sum_eq_zero
  intro i _
  have h := bernoulli_integration_by_parts p i (fun _ => 1)
  simpa only [mul_one, sub_self, noiseMean_const, mul_zero] using h

theorem noiseMean_product {n : ℕ} (p : ℝ) (g : Fin n → Bool → ℝ) :
    noiseMean p (fun z => ∏ i, g i (z i)) =
      ∏ i, ((1 - p) * g i false + p * g i true) := by
  unfold noiseMean noiseMass
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => bitMass p b * g i b)]
  simp [bitMass, add_comm]

end InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt
