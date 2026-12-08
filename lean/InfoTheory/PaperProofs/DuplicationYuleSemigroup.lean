import InfoTheory.Problems.BinaryDuplicationChannel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Yule-semigroup structure of the geometric duplication run kernel

Kernel-level identities for the frozen run-length transition law
`dupRunTrans p r s = C(s, r) (1 - p)^(r+1) p^(s - r)` (`s ≥ r`, zero-indexed:
input run `r + 1`, output run `s + 1`) of
`InfoTheory.Problems.BinaryDuplicationChannel`.

* `dupRunTrans_comp` (**Chapman–Kolmogorov / degradation**): running the channel with
  parameter `p₁` and then with `p₂` is the channel with parameter `1 - (1-p₁)(1-p₂)`.
  No hypothesis on `p₁, p₂` is needed (polynomial identity).  The `tsum` form is
  `dupRunTrans_comp_tsum`.
* `hasDerivAt_dupRunTrans` (**forward / birth equation in `p`**):
  `∂ₚ W(s|r) = (s·W(s-1|r) - (s+1)·W(s|r)) / (1-p)` for `p ≠ 1`.
* `hasDerivAt_dupRunTrans_yule` (**Yule forward equation**): with `p = 1 - e^{-t}`,
  `∂ₜ W(s|r) = s·W(s-1|r) - (s+1)·W(s|r)`.
* `hasDerivAt_dupRunTrans_deriv` (**second derivative in `p`**):
  `∂ₚ² W(s|r) = (s(s-1)·W(s-2|r) - 2s²·W(s-1|r) + s(s+1)·W(s|r)) / (1-p)²`.

In one-indexed notation (`s ↦ s - 1`) the last two are the formulas
`U_s = ((s-1)Q_{s-1} - sQ_s)/q` and
`T_s = ((s-1)(s-2)Q_{s-2} - 2(s-1)²Q_{s-1} + s(s-1)Q_s)/q²` used for output laws
`Q = P W_p` (they pass to finite mixtures by linearity).
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.DuplicationYuleSemigroup

open InfoTheory.Problems.BinaryDuplicationChannel

lemma chooseNat_eq_choose : ∀ n k : ℕ, chooseNat n k = n.choose k
  | _, 0 => by simp [chooseNat]
  | 0, _ + 1 => by simp [chooseNat]
  | n + 1, k + 1 => by
      rw [chooseNat, chooseNat_eq_choose n k, chooseNat_eq_choose n (k + 1),
        Nat.choose_succ_succ]

lemma dupRunTrans_of_le {p : ℝ} {r s : ℕ} (h : r ≤ s) :
    dupRunTrans p r s = (s.choose r : ℝ) * (1 - p) ^ (r + 1) * p ^ (s - r) := by
  simp [dupRunTrans, binomR, chooseNat_eq_choose, h]

lemma dupRunTrans_of_lt {p : ℝ} {r s : ℕ} (h : s < r) : dupRunTrans p r s = 0 := by
  have : ¬ r ≤ s := by omega
  simp [dupRunTrans, this]

/-- **Chapman–Kolmogorov.** Composing the run kernels with parameters `p₁` and `p₂`
gives the run kernel with `1 - p = (1 - p₁)(1 - p₂)`. -/
theorem dupRunTrans_comp (p₁ p₂ : ℝ) (r s : ℕ) :
    ∑ u ∈ Finset.range (s + 1), dupRunTrans p₁ r u * dupRunTrans p₂ u s =
      dupRunTrans (1 - (1 - p₁) * (1 - p₂)) r s := by
  rcases lt_or_ge s r with hsr | hrs
  · rw [dupRunTrans_of_lt hsr]
    refine Finset.sum_eq_zero (fun u hu => ?_)
    have : u < r := by have := Finset.mem_range.1 hu; omega
    rw [dupRunTrans_of_lt this, zero_mul]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hrs
    have hsplit : r + n + 1 = r + (n + 1) := by omega
    rw [hsplit, Finset.sum_range_add]
    have h0 : ∑ u ∈ Finset.range r, dupRunTrans p₁ r u * dupRunTrans p₂ u (r + n) = 0 :=
      Finset.sum_eq_zero (fun u hu => by
        have : u < r := Finset.mem_range.1 hu
        rw [dupRunTrans_of_lt this, zero_mul])
    rw [h0, zero_add, dupRunTrans_of_le (Nat.le_add_right r n)]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        dupRunTrans p₁ r (r + j) * dupRunTrans p₂ (r + j) (r + n) =
          ((r + n).choose r : ℝ) * ((1 - p₁) * (1 - p₂)) ^ (r + 1) *
            ((p₁ * (1 - p₂)) ^ j * p₂ ^ (n - j) * (n.choose j : ℝ)) := by
      intro j hj
      have hjn : j ≤ n := by have := Finset.mem_range.1 hj; omega
      rw [dupRunTrans_of_le (Nat.le_add_right r j), dupRunTrans_of_le (by omega : r + j ≤ r + n)]
      have hc : (r + n).choose (r + j) * (r + j).choose r = (r + n).choose r * n.choose j := by
        have := Nat.choose_mul (n := r + n) (k := r + j) (s := r) (by omega)
        have e : r + n - r = n := by omega
        have e' : r + j - r = j := by omega
        rw [e, e'] at this
        exact this
      have hc' : ((r + n).choose (r + j) : ℝ) * ((r + j).choose r : ℝ) =
          ((r + n).choose r : ℝ) * (n.choose j : ℝ) := by exact_mod_cast hc
      have e1 : r + j - r = j := by omega
      have e2 : r + n - (r + j) = n - j := by omega
      rw [e1, e2]
      calc ((r + j).choose r : ℝ) * (1 - p₁) ^ (r + 1) * p₁ ^ j *
            (((r + n).choose (r + j) : ℝ) * (1 - p₂) ^ (r + j + 1) * p₂ ^ (n - j))
          = (((r + n).choose (r + j) : ℝ) * ((r + j).choose r : ℝ)) * (1 - p₁) ^ (r + 1) *
              ((1 - p₂) ^ (r + 1) * (1 - p₂) ^ j) * p₁ ^ j * p₂ ^ (n - j) := by ring
        _ = _ := by rw [hc', mul_pow, mul_pow]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow]
    have e3 : r + n - r = n := by omega
    rw [e3]
    have e4 : p₁ * (1 - p₂) + p₂ = 1 - (1 - p₁) * (1 - p₂) := by ring
    have e5 : 1 - (1 - (1 - p₁) * (1 - p₂)) = (1 - p₁) * (1 - p₂) := by ring
    rw [e4, e5]

/-- `tsum` form of Chapman–Kolmogorov (all terms with `u > s` vanish). -/
theorem dupRunTrans_comp_tsum (p₁ p₂ : ℝ) (r s : ℕ) :
    ∑' u : ℕ, dupRunTrans p₁ r u * dupRunTrans p₂ u s =
      dupRunTrans (1 - (1 - p₁) * (1 - p₂)) r s := by
  rw [tsum_eq_sum (s := Finset.range (s + 1)), dupRunTrans_comp]
  intro u hu
  have : s < u := by simp at hu; omega
  rw [dupRunTrans_of_lt this, mul_zero]

/-- **Forward (birth) equation in `p`.** -/
theorem hasDerivAt_dupRunTrans {p : ℝ} (hp : p ≠ 1) (r s : ℕ) :
    HasDerivAt (fun x => dupRunTrans x r s)
      (((s : ℝ) * dupRunTrans p r (s - 1) - ((s : ℝ) + 1) * dupRunTrans p r s) / (1 - p)) p := by
  have hq : (1 - p) ≠ 0 := sub_ne_zero.2 (Ne.symm hp)
  rcases lt_trichotomy s r with hsr | rfl | hrs
  · have hf : (fun x => dupRunTrans x r s) = fun _ => (0 : ℝ) := by
      funext x; exact dupRunTrans_of_lt hsr
    rw [hf, dupRunTrans_of_lt hsr, dupRunTrans_of_lt (by omega : s - 1 < r)]
    simpa using hasDerivAt_const p (0 : ℝ)
  · have hf : (fun x => dupRunTrans x s s) = fun x => (1 - x) ^ (s + 1) := by
      funext x; rw [dupRunTrans_of_le le_rfl]; simp
    rw [hf, dupRunTrans_of_le le_rfl]
    have hder : HasDerivAt (fun x : ℝ => (1 - x) ^ (s + 1))
        (((s + 1 : ℕ) : ℝ) * (1 - p) ^ s * (-1)) p := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) p :=
        HasDerivAt.fun_sub (hasDerivAt_const p (1 : ℝ)) (hasDerivAt_id' p)
      convert HasDerivAt.fun_pow h1 (s + 1) using 1
      simp only [Nat.add_sub_cancel]; ring
    convert hder using 1
    simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one, one_mul]
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · subst h0; field_simp; ring
    · rw [dupRunTrans_of_lt (by omega : s - 1 < s)]
      field_simp
      push_cast
      ring
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hrs
    -- s = r + n + 1
    have hf : (fun x => dupRunTrans x r (r + n + 1)) =
        fun x => ((r + n + 1).choose r : ℝ) * ((1 - x) ^ (r + 1) * x ^ (n + 1)) := by
      funext x; rw [dupRunTrans_of_le (by omega)]
      have : r + n + 1 - r = n + 1 := by omega
      rw [this]; ring
    rw [hf, dupRunTrans_of_le (by omega : r ≤ r + n + 1 - 1),
      dupRunTrans_of_le (by omega : r ≤ r + n + 1)]
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) p :=
      HasDerivAt.fun_sub (hasDerivAt_const p (1 : ℝ)) (hasDerivAt_id' p)
    have hder := HasDerivAt.const_mul ((r + n + 1).choose r : ℝ)
      (HasDerivAt.fun_mul (HasDerivAt.fun_pow h1 (r + 1))
        (HasDerivAt.fun_pow (hasDerivAt_id' p) (n + 1)))
    convert hder using 1
    have e1 : r + n + 1 - 1 = r + n := by omega
    have e2 : r + n - r = n := by omega
    have e3 : r + n + 1 - r = n + 1 := by omega
    rw [e1, e2, e3]
    -- (r+n+1) * C(r+n, r) = (n+1) * C(r+n+1, r)
    have hc : (r + n).choose r * (r + n + 1) = (r + n + 1).choose r * (r + n + 1 - r) :=
      Nat.choose_mul_succ_eq (r + n) r
    rw [e3] at hc
    have hc' : ((r + n).choose r : ℝ) * ((r + n : ℝ) + 1) =
        ((r + n + 1).choose r : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast hc
    field_simp
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    have hp1 : (1 - p) ^ (r + 1) = (1 - p) ^ r * (1 - p) := pow_succ _ _
    have hp2 : p ^ (n + 1) = p ^ n * p := pow_succ _ _
    rw [hp1, hp2]
    linear_combination p ^ n * (1 - p) ^ r * (1 - p) * hc'

/-- **Yule forward equation.** In logarithmic time `p = 1 - e^{-t}` the run kernel is a
pure-birth (Yule) semigroup: `∂ₜ W(s|r) = s·W(s-1|r) - (s+1)·W(s|r)`. -/
theorem hasDerivAt_dupRunTrans_yule (t : ℝ) (r s : ℕ) :
    HasDerivAt (fun τ => dupRunTrans (1 - Real.exp (-τ)) r s)
      ((s : ℝ) * dupRunTrans (1 - Real.exp (-t)) r (s - 1) -
        ((s : ℝ) + 1) * dupRunTrans (1 - Real.exp (-t)) r s) t := by
  have hp : (1 - Real.exp (-t)) ≠ 1 := by
    have := Real.exp_pos (-t); intro h; linarith
  have hin : HasDerivAt (fun τ => 1 - Real.exp (-τ)) (0 - Real.exp (-t) * (-1)) t :=
    HasDerivAt.fun_sub (hasDerivAt_const t (1 : ℝ)) (HasDerivAt.exp (HasDerivAt.neg (hasDerivAt_id' t)))
  have hcomp := HasDerivAt.comp t (hasDerivAt_dupRunTrans hp r s) hin
  refine HasDerivAt.congr_deriv hcomp ?_
  have hq : 1 - (1 - Real.exp (-t)) = Real.exp (-t) := by ring
  rw [hq]
  field_simp
  ring

/-- **Second derivative in `p`.** The `p`-derivative of the forward-equation right-hand side
is `(s(s-1)W(s-2) - 2s²W(s-1) + s(s+1)W(s)) / (1-p)²`. -/
theorem hasDerivAt_dupRunTrans_deriv {p : ℝ} (hp : p ≠ 1) (r s : ℕ) :
    HasDerivAt
      (fun x => ((s : ℝ) * dupRunTrans x r (s - 1) - ((s : ℝ) + 1) * dupRunTrans x r s) / (1 - x))
      (((s : ℝ) * ((s : ℝ) - 1) * dupRunTrans p r (s - 2)
          - 2 * (s : ℝ) ^ 2 * dupRunTrans p r (s - 1)
          + (s : ℝ) * ((s : ℝ) + 1) * dupRunTrans p r s) / (1 - p) ^ 2) p := by
  have hq : (1 - p) ≠ 0 := sub_ne_zero.2 (Ne.symm hp)
  have hden : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) p :=
    HasDerivAt.fun_sub (hasDerivAt_const p (1 : ℝ)) (hasDerivAt_id' p)
  have hA := hasDerivAt_dupRunTrans hp r (s - 1)
  have hB := hasDerivAt_dupRunTrans hp r s
  have hnum := HasDerivAt.fun_sub (HasDerivAt.const_mul (s : ℝ) hA)
    (HasDerivAt.const_mul ((s : ℝ) + 1) hB)
  have hquot := HasDerivAt.fun_div hnum hden hq
  convert hquot using 1
  rcases Nat.eq_zero_or_pos s with h0 | hpos
  · subst h0
    simp
    field_simp
    ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hpos
    have e1 : 0 + k + 1 - 1 = k := by omega
    have e2 : 0 + k + 1 - 2 = k - 1 := by omega
    rw [e1, e2]
    simp only [Nat.cast_add, Nat.cast_one, zero_add]
    field_simp
    ring

end InfoTheory.PaperProofs.DuplicationYuleSemigroup

open Lean InfoTheory.PaperProofs.DuplicationYuleSemigroup in
run_cmd do
  for result in [``dupRunTrans_comp, ``dupRunTrans_comp_tsum, ``hasDerivAt_dupRunTrans,
      ``hasDerivAt_dupRunTrans_yule, ``hasDerivAt_dupRunTrans_deriv] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
