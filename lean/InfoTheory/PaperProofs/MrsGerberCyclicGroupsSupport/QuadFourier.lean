import InfoTheory.PaperProofs.MrsGerberCyclicGroupsSupport.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Lemma 7: quadratic Fourier expansion of entropy near uniformity

For a finite abelian group `K` of order `d ≥ 2` and `p ∈ Δ(K)` with
`ρ := d ‖p - U_K‖_∞ ≤ 1/2`,
`((1/2 - 2ρ/3)/ln 2) Σ_{χ ≠ χ₀} |p̂(χ)|² ≤ log₂ d - H(p) ≤ ((1/2 + 2ρ/3)/ln 2) Σ_{χ ≠ χ₀} |p̂(χ)|²`,
with `p̂(χ) = Σ_x p(x) χ(x)` over the complex characters `χ : AddChar K ℂ` (trivial character `0`).
-/

open scoped BigOperators ComplexConjugate
open InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Solutions.MrsGerberGeneral (antitoneOn_of_deriv2_nonpos_Icc)

namespace InfoTheory.PaperProofs.MrsGerberCyclicGroups

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ### The cubic Taylor bound for `ψ(u) = (1 + u) ln(1 + u)` -/

/-- `e(u) = ψ(u) - u - u²/2` with `ψ(u) = (1 + u) ln(1 + u)`. -/
def taylorErr (u : ℝ) : ℝ := (1 + u) * Real.log (1 + u) - u - u ^ 2 / 2

/-- If `F(0) = 0`, `F'(0) = 0` and `F'' ≤ 0` on `[0, 1/2)`, then `F ≤ 0` on `[0, 1/2]`. -/
lemma nonpos_of_deriv2 (F F' F'' : ℝ → ℝ) (hF0 : F 0 = 0) (hF'0 : F' 0 = 0)
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt F (F' s) s)
    (hd2 : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 2), HasDerivAt F' (F'' s) s)
    (hneg : ∀ s ∈ Set.Ico (0 : ℝ) (1 / 2), F'' s ≤ 0) :
    ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), F s ≤ 0 := by
  have hcont : ContinuousOn F (Set.Icc 0 (1 / 2)) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hanti := antitoneOn_of_deriv2_nonpos_Icc F F' (by norm_num) hcont
    (fun s hs => hd s ⟨hs.1, hs.2.le⟩) (fun s hs => ⟨F'' s, hd2 s hs, hneg s hs⟩) hF'0
  intro s hs
  rw [← hF0]
  exact hanti ⟨le_rfl, by norm_num⟩ hs hs.1

lemma hd_e {s : ℝ} (hs : -1 < s) : HasDerivAt taylorErr (Real.log (1 + s) - s) s := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 s := (hasDerivAt_id' s).const_add 1
  have h2 := h1.log (by linarith : (1 + s) ≠ 0)
  have h3 := ((h1.mul h2).sub (hasDerivAt_id' s)).sub ((hasDerivAt_pow 2 s).div_const 2)
  refine h3.congr_deriv ?_
  field_simp [show (1 + s) ≠ 0 by linarith]
  norm_num
  ring

lemma hd_lp {s : ℝ} (hs : -1 < s) :
    HasDerivAt (fun t => Real.log (1 + t) - t) (1 / (1 + s) - 1) s := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 s := (hasDerivAt_id' s).const_add 1
  exact ((h1.log (by linarith : (1 + s) ≠ 0)).sub (hasDerivAt_id' s)).congr_deriv (by ring)

lemma hd_em {s : ℝ} (hs : s < 1) :
    HasDerivAt (fun t => taylorErr (-t)) (-Real.log (1 - s) - s) s := by
  have h := (hd_e (by linarith : -1 < -s)).comp s (hasDerivAt_neg s)
  refine h.congr_deriv ?_
  rw [← sub_eq_add_neg]; ring

lemma hd_lm {s : ℝ} (hs : s < 1) :
    HasDerivAt (fun t => -Real.log (1 - t) - t) (1 / (1 - s) - 1) s := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := (hasDerivAt_id' s).const_sub 1
  refine ((h1.log (by linarith : (1 - s) ≠ 0)).neg.sub (hasDerivAt_id' s)).congr_deriv ?_
  ring

/-- `|ψ(u) - u - u²/2| ≤ (2/3)|u|³` for `|u| ≤ 1/2`. -/
lemma taylorErr_abs_le {u : ℝ} (hu : |u| ≤ 1 / 2) : |taylorErr u| ≤ 2 / 3 * |u| ^ 3 := by
  have h0 : taylorErr 0 = 0 := by simp [taylorErr]
  rcases le_total 0 u with hu0 | hu0
  · have hs : u ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hu0, by rw [abs_of_nonneg hu0] at hu; exact hu⟩
    have hup := nonpos_of_deriv2 taylorErr (fun s => Real.log (1 + s) - s)
      (fun s => 1 / (1 + s) - 1) h0 (by simp)
      (fun s hs => hd_e (by linarith [hs.1])) (fun s hs => hd_lp (by linarith [hs.1]))
      (fun s hs => by
        rw [sub_nonpos, div_le_one (by linarith [hs.1])]; linarith [hs.1]) u hs
    have hlo := nonpos_of_deriv2 (fun s => -(taylorErr s + 2 / 3 * s ^ 3))
      (fun s => -((Real.log (1 + s) - s) + 2 * s ^ 2))
      (fun s => -((1 / (1 + s) - 1) + 4 * s)) (by simp [h0]) (by simp)
      (fun s hs => ((hd_e (by linarith [hs.1])).add
        ((hasDerivAt_pow 3 s).const_mul (2 / 3))).neg.congr_deriv (by norm_num; ring))
      (fun s hs => ((hd_lp (by linarith [hs.1])).add
        ((hasDerivAt_pow 2 s).const_mul 2)).neg.congr_deriv (by norm_num; ring))
      (fun s hs => by
        have h1 : 0 < 1 + s := by linarith [hs.1]
        have : 1 - s ≤ 1 / (1 + s) := by rw [le_div_iff₀ h1]; nlinarith [hs.1]
        linarith [hs.1]) u hs
    rw [abs_le, abs_of_nonneg hu0]
    constructor <;> linarith
  · have hs : -u ∈ Set.Icc (0 : ℝ) (1 / 2) :=
      ⟨by linarith, by rw [abs_of_nonpos hu0] at hu; exact hu⟩
    have hlo := nonpos_of_deriv2 (fun s => -taylorErr (-s)) (fun s => -(-Real.log (1 - s) - s))
      (fun s => -(1 / (1 - s) - 1)) (by simp [h0]) (by simp)
      (fun s hs => (hd_em (by linarith [hs.2])).neg)
      (fun s hs => (hd_lm (by linarith [hs.2])).neg)
      (fun s hs => by
        have h1 : 0 < 1 - s := by linarith [hs.2]
        have : 1 ≤ 1 / (1 - s) := by rw [le_div_iff₀ h1]; linarith [hs.1]
        linarith) (-u) hs
    have hup := nonpos_of_deriv2 (fun s => taylorErr (-s) - 2 / 3 * s ^ 3)
      (fun s => (-Real.log (1 - s) - s) - 2 * s ^ 2)
      (fun s => (1 / (1 - s) - 1) - 4 * s) (by simp [h0]) (by simp)
      (fun s hs => ((hd_em (by linarith [hs.2])).sub
        ((hasDerivAt_pow 3 s).const_mul (2 / 3))).congr_deriv (by norm_num; ring))
      (fun s hs => ((hd_lm (by linarith [hs.2])).sub
        ((hasDerivAt_pow 2 s).const_mul 2)).congr_deriv (by norm_num; ring))
      (fun s hs => by
        have h1 : 0 < 1 - s := by linarith [hs.2]
        have : 1 / (1 - s) ≤ 1 + 2 * s := by
          rw [div_le_iff₀ h1]; nlinarith [hs.1, hs.2]
        linarith [hs.1]) (-u) hs
    simp only [neg_neg] at hlo hup
    rw [abs_le, abs_of_nonpos hu0]
    have : (-u) ^ 3 = -u ^ 3 := by ring
    rw [this] at hup
    constructor <;> nlinarith

/-! ### Parseval on a finite abelian group -/

variable {K : Type*} [AddCommGroup K] [Fintype K]

/-- Fourier coefficient `p̂(χ) = Σ_x p(x) χ(x)`. -/
def fourierCoeff (f : K → ℝ) (χ : AddChar K ℂ) : ℂ := ∑ x, (f x : ℂ) * χ x

lemma normSq_fourierCoeff (f : K → ℝ) (χ : AddChar K ℂ) :
    ((‖fourierCoeff f χ‖ ^ 2 : ℝ) : ℂ) = ∑ x, ∑ y, (f x : ℂ) * f y * χ (x - y) := by
  have h : ((‖fourierCoeff f χ‖ ^ 2 : ℝ) : ℂ) = fourierCoeff f χ * conj (fourierCoeff f χ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h]
  unfold fourierCoeff
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, sub_eq_add_neg,
    AddChar.map_add_eq_mul]
  ring

/-- **Parseval**: `Σ_χ |f̂(χ)|² = |K| Σ_x f(x)²` for real `f`. -/
lemma parseval (f : K → ℝ) :
    ∑ χ : AddChar K ℂ, ‖fourierCoeff f χ‖ ^ 2 = Fintype.card K * ∑ x, f x ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have h1 : ∀ χ : AddChar K ℂ, ((‖fourierCoeff f χ‖ : ℂ)) ^ 2 =
      ∑ x, ∑ y, (f x : ℂ) * f y * χ (x - y) := by
    intro χ; rw [← normSq_fourierCoeff]; push_cast; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := AddChar K ℂ)]
  simp_rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp; ring
  · intro y _ hy; simp [Ne.symm hy]
  · simp

lemma sum_char_eq_zero {χ : AddChar K ℂ} (hχ : χ ≠ 0) : ∑ x, χ x = 0 := by
  rw [AddChar.sum_eq_ite]; simp [hχ]

/-! ### Lemma 7 -/

/-- Entropy identity: `ln 2 · (log₂ d - H(p)) = (1/d) Σ_x ψ(u_x)` with `u_x = d p(x) - 1`. -/
lemma entropy_gap_identity (p : ProbDist K) :
    Real.log 2 * (log2 (Fintype.card K) - shannonEntropy p) =
      (1 / (Fintype.card K : ℝ)) * ∑ x, (1 + ((Fintype.card K : ℝ) * p.pmf x - 1)) *
        Real.log (1 + ((Fintype.card K : ℝ) * p.pmf x - 1)) := by
  have hd : (0 : ℝ) < (Fintype.card K : ℝ) := by
    have : Nonempty K := ⟨0⟩; exact_mod_cast Fintype.card_pos
  set d : ℝ := (Fintype.card K : ℝ)
  have hterm : ∀ x, (1 + (d * p.pmf x - 1)) * Real.log (1 + (d * p.pmf x - 1)) =
      d * (p.pmf x * Real.log d - Real.negMulLog (p.pmf x)) := by
    intro x
    rw [add_sub_cancel]
    rcases (p.nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [Real.log_mul hd.ne' hpos.ne', Real.negMulLog]; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_one,
    shannonEntropy_eq_sum_negMulLog]
  unfold log2
  field_simp

/-- **Lemma 7**, with any `ρ ≥ d ‖p - U_K‖_∞`, `ρ ≤ 1/2`. -/
lemma lemma7_aux (p : ProbDist K) {ρ : ℝ} (hρ : ∀ x, |(Fintype.card K : ℝ) * p.pmf x - 1| ≤ ρ)
    (hρ2 : ρ ≤ 1 / 2) :
    let S : ℝ := ∑ χ ∈ Finset.univ.erase (0 : AddChar K ℂ), ‖fourierCoeff p.pmf χ‖ ^ 2
    (1 / 2 - 2 / 3 * ρ) / Real.log 2 * S ≤ log2 (Fintype.card K) - shannonEntropy p ∧
      log2 (Fintype.card K) - shannonEntropy p ≤ (1 / 2 + 2 / 3 * ρ) / Real.log 2 * S := by
  intro S
  have hd : (0 : ℝ) < (Fintype.card K : ℝ) := by
    have : Nonempty K := ⟨0⟩; exact_mod_cast Fintype.card_pos
  set d : ℝ := (Fintype.card K : ℝ)
  set u : K → ℝ := fun x => d * p.pmf x - 1
  have hu : ∀ x, |u x| ≤ 1 / 2 := fun x => (hρ x).trans hρ2
  have hsumu : ∑ x, u x = 0 := by
    simp only [u]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_one]; simp [d]
  -- S = Σ u² / d via Parseval applied to δ = u / d
  have hS : S = (∑ x, u x ^ 2) / d := by
    have hpar := parseval (fun x => u x / d)
    have hδ0 : fourierCoeff (fun x => u x / d) 0 = 0 := by
      unfold fourierCoeff
      simp only [AddChar.zero_apply, mul_one]
      rw [← Complex.ofReal_sum, ← Finset.sum_div, hsumu]; simp
    have hδχ : ∀ χ : AddChar K ℂ, χ ≠ 0 → fourierCoeff (fun x => u x / d) χ =
        fourierCoeff p.pmf χ := by
      intro χ hχ
      unfold fourierCoeff
      have : ∀ x, ((u x / d : ℝ) : ℂ) * χ x = (p.pmf x : ℂ) * χ x - (1 / d : ℂ) * χ x := by
        have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
        intro x; simp only [u]; push_cast; field_simp
      simp_rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_char_eq_zero hχ, mul_zero, sub_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : AddChar K ℂ)), hδ0] at hpar
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add] at hpar
    have hsum_eq : ∑ χ ∈ Finset.univ.erase (0 : AddChar K ℂ),
        ‖fourierCoeff (fun x => u x / d) χ‖ ^ 2 = S :=
      Finset.sum_congr rfl fun χ hχ => by rw [hδχ χ (Finset.ne_of_mem_erase hχ)]
    rw [hsum_eq] at hpar
    rw [hpar]
    simp_rw [div_pow]
    rw [← Finset.sum_div]
    simp only [d]
    field_simp
  -- the entropy identity and the Taylor bound
  have hid := entropy_gap_identity p
  have hψ : ∀ x, (1 + u x) * Real.log (1 + u x) = u x + u x ^ 2 / 2 + taylorErr (u x) := by
    intro x; simp only [taylorErr]; ring
  simp_rw [show ∀ x, (Fintype.card K : ℝ) * p.pmf x - 1 = u x from fun x => rfl, hψ] at hid
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsumu, zero_add, ← Finset.sum_div] at hid
  have herr : |∑ x, taylorErr (u x)| ≤ 2 / 3 * ρ * ∑ x, u x ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => (taylorErr_abs_le (hu x)).trans ?_
    have h3 : |u x| ^ 3 = |u x| * u x ^ 2 := by rw [pow_succ', sq_abs]
    rw [h3]
    have : 0 ≤ u x ^ 2 := sq_nonneg _
    nlinarith [hρ x, abs_nonneg (u x)]
  rw [abs_le] at herr
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hgap : log2 d - shannonEntropy p =
      ((∑ x, u x ^ 2) / 2 + ∑ x, taylorErr (u x)) / d / Real.log 2 := by
    rw [eq_div_iff hL.ne', mul_comm, hid]; simp only [d]; field_simp
  rw [hgap, hS]
  have hU : 0 ≤ ∑ x, u x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hpos : 0 < d * Real.log 2 := mul_pos hd hL
  rw [div_div, div_mul_div_comm, div_mul_div_comm, mul_comm (Real.log 2) d]
  exact ⟨div_le_div_of_nonneg_right (by linarith [herr.1]) hpos.le,
    div_le_div_of_nonneg_right (by linarith [herr.2]) hpos.le⟩

/-- Lemma 7 in physical space: `T = Σ_x (d p(x) - 1)² / d` in place of the Fourier sum. -/
lemma lemma7_real (p : ProbDist K) {ρ : ℝ} (hρ : ∀ x, |(Fintype.card K : ℝ) * p.pmf x - 1| ≤ ρ)
    (hρ2 : ρ ≤ 1 / 2) :
    let S : ℝ := (∑ x, ((Fintype.card K : ℝ) * p.pmf x - 1) ^ 2) / (Fintype.card K : ℝ)
    (1 / 2 - 2 / 3 * ρ) / Real.log 2 * S ≤ log2 (Fintype.card K) - shannonEntropy p ∧
      log2 (Fintype.card K) - shannonEntropy p ≤ (1 / 2 + 2 / 3 * ρ) / Real.log 2 * S := by
  intro S
  have hd : (0 : ℝ) < (Fintype.card K : ℝ) := by
    have : Nonempty K := ⟨0⟩; exact_mod_cast Fintype.card_pos
  set d : ℝ := (Fintype.card K : ℝ)
  set u : K → ℝ := fun x => d * p.pmf x - 1
  have hu : ∀ x, |u x| ≤ 1 / 2 := fun x => (hρ x).trans hρ2
  have hsumu : ∑ x, u x = 0 := by
    simp only [u]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_one]; simp [d]
  have hS : S = (∑ x, u x ^ 2) / d := rfl
  -- the entropy identity and the Taylor bound
  have hid := entropy_gap_identity p
  have hψ : ∀ x, (1 + u x) * Real.log (1 + u x) = u x + u x ^ 2 / 2 + taylorErr (u x) := by
    intro x; simp only [taylorErr]; ring
  simp_rw [show ∀ x, (Fintype.card K : ℝ) * p.pmf x - 1 = u x from fun x => rfl, hψ] at hid
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsumu, zero_add, ← Finset.sum_div] at hid
  have herr : |∑ x, taylorErr (u x)| ≤ 2 / 3 * ρ * ∑ x, u x ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => (taylorErr_abs_le (hu x)).trans ?_
    have h3 : |u x| ^ 3 = |u x| * u x ^ 2 := by rw [pow_succ', sq_abs]
    rw [h3]
    have : 0 ≤ u x ^ 2 := sq_nonneg _
    nlinarith [hρ x, abs_nonneg (u x)]
  rw [abs_le] at herr
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hgap : log2 d - shannonEntropy p =
      ((∑ x, u x ^ 2) / 2 + ∑ x, taylorErr (u x)) / d / Real.log 2 := by
    rw [eq_div_iff hL.ne', mul_comm, hid]; simp only [d]; field_simp
  rw [hgap, hS]
  have hU : 0 ≤ ∑ x, u x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hpos : 0 < d * Real.log 2 := mul_pos hd hL
  rw [div_div, div_mul_div_comm, div_mul_div_comm, mul_comm (Real.log 2) d]
  exact ⟨div_le_div_of_nonneg_right (by linarith [herr.1]) hpos.le,
    div_le_div_of_nonneg_right (by linarith [herr.2]) hpos.le⟩

/-- **Lemma 7 (quadratic Fourier expansion near uniformity).** Let `K` be a finite abelian group
of order `d ≥ 2`, `p ∈ Δ(K)` with `ρ := d ‖p - U_K‖_∞ ≤ 1/2`. Then
`((1/2 - 2ρ/3)/ln 2) Σ_{χ ≠ χ₀} |p̂(χ)|² ≤ log₂ d - H(p) ≤ ((1/2 + 2ρ/3)/ln 2) Σ_{χ ≠ χ₀} |p̂(χ)|²`. -/
theorem lemma7_quad_fourier (_hd : 2 ≤ Fintype.card K) (p : ProbDist K)
    (hρ : (Fintype.card K : ℝ) * Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
      (fun x => |p.pmf x - 1 / (Fintype.card K : ℝ)|) ≤ 1 / 2) :
    let d : ℝ := Fintype.card K
    let ρ : ℝ := d * Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun x => |p.pmf x - 1 / d|)
    let S : ℝ := ∑ χ ∈ Finset.univ.erase (0 : AddChar K ℂ), ‖fourierCoeff p.pmf χ‖ ^ 2
    (1 / 2 - 2 / 3 * ρ) / Real.log 2 * S ≤ log2 d - shannonEntropy p ∧
      log2 d - shannonEntropy p ≤ (1 / 2 + 2 / 3 * ρ) / Real.log 2 * S := by
  intro d ρ S
  have hdpos : 0 < d := by
    show (0 : ℝ) < (Fintype.card K : ℝ)
    have : Nonempty K := ⟨0⟩; exact_mod_cast Fintype.card_pos
  refine lemma7_aux p (ρ := ρ) (fun x => ?_) hρ
  have hle : |p.pmf x - 1 / d| ≤ Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
      (fun x => |p.pmf x - 1 / d|) := Finset.le_sup' (fun x => |p.pmf x - 1 / d|)
      (Finset.mem_univ x)
  have : d * p.pmf x - 1 = d * (p.pmf x - 1 / d) := by field_simp
  rw [this, abs_mul, abs_of_pos hdpos]
  exact mul_le_mul_of_nonneg_left hle hdpos.le

end

end InfoTheory.PaperProofs.MrsGerberCyclicGroups
