import InfoTheory.PaperProofs.MrsGerberCyclicGroupsSupport.CoreBound

/-!
# The constructions of Theorem 2 (eq. (gen-liminf))

On a finite abelian group `K` of order `d ≥ 2`, pick a character `χ ≠ 0`, of order `2` when `d`
is even. With `c(x) = Re χ(x)` and `p_γ(x) = (1 + γ c(x))/d`:
`Σ_x c(x) c(z - x) = κ(d) d c(z)`, hence `p_γ * p_γ = p_{κ γ²}`, and
`Σ_x (d p_γ(x) - 1)²/d = κ γ²`. Lemma 7 then gives, for `H(p_γ) = log₂ d - ε`,
`log₂ d - H(p_γ * p_γ) ≥ (c(d) - η) ε²` once `γ` is small.
-/

open scoped BigOperators ComplexConjugate Topology
open Filter InfoTheory InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.PaperProofs.MrsGerberCyclicGroups

noncomputable section

attribute [local instance] Classical.propDecidable

variable {K : Type*} [AddCommGroup K] [Fintype K]

lemma norm_char (χ : AddChar K ℂ) (x : K) : ‖χ x‖ = 1 := by
  have h : χ x * conj (χ x) = 1 := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  have h2 : ‖χ x‖ ^ 2 = 1 := by exact_mod_cast h
  have h0 := norm_nonneg (χ x)
  nlinarith

lemma abs_re_char_le (χ : AddChar K ℂ) (x : K) : |(χ x).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm_char χ x).le

lemma exists_good_char (hd : 2 ≤ Fintype.card K) :
    ∃ χ : AddChar K ℂ, χ ≠ 0 ∧ (Even (Fintype.card K) → (2 : ℕ) • χ = 0) := by
  by_cases hev : Even (Fintype.card K)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨χ, hχ⟩ := exists_prime_addOrderOf_dvd_card (G := AddChar K ℂ) 2
      (by rw [AddChar.card_eq]; exact even_iff_two_dvd.mp hev)
    refine ⟨χ, ?_, fun _ => ?_⟩
    · rintro rfl; simp at hχ
    · rw [← hχ]; exact addOrderOf_nsmul_eq_zero χ
  · have : Nontrivial (AddChar K ℂ) := by
      rw [← Fintype.one_lt_card_iff_nontrivial, AddChar.card_eq]; omega
    obtain ⟨χ, hχ⟩ := exists_ne (0 : AddChar K ℂ)
    exact ⟨χ, hχ, fun h => absurd h hev⟩

lemma re_mul_re (a b : ℂ) : a.re * b.re = ((a * b).re + (a * conj b).re) / 2 := by
  simp [Complex.mul_re]

section Char

variable (χ : AddChar K ℂ)

/-- `c(x) = Re χ(x)`. -/
def cre (x : K) : ℝ := (χ x).re

lemma sum_cre (hχ : χ ≠ 0) : ∑ x, cre χ x = 0 := by
  unfold cre; rw [← Complex.re_sum, sum_char_eq_zero hχ]; rfl

lemma cre_neg (x : K) : cre χ (-x) = cre χ x := by
  unfold cre; rw [AddChar.map_neg_eq_conj, Complex.conj_re]

lemma sum_cre_mul (hχ : χ ≠ 0) (h2 : Even (Fintype.card K) → (2 : ℕ) • χ = 0) (z : K) :
    ∑ x, cre χ x * cre χ (z - x) = kappa (Fintype.card K) * Fintype.card K * cre χ z := by
  have hterm : ∀ x, cre χ x * cre χ (z - x) =
      ((χ z).re + (((2 : ℕ) • χ) x * χ (-z)).re) / 2 := by
    intro x
    unfold cre
    rw [re_mul_re, ← AddChar.map_add_eq_mul, add_sub_cancel, ← AddChar.map_neg_eq_conj,
      ← AddChar.map_add_eq_mul, AddChar.nsmul_apply, sq, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 3; abel_nf
  simp_rw [hterm]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Complex.re_sum, ← Finset.sum_mul, AddChar.sum_eq_ite]
  unfold kappa
  by_cases hodd : Odd (Fintype.card K)
  · have h2χ : ¬ (2 : ℕ) • χ = 0 := by
      intro h; apply neg_ne_self_of_odd hodd hχ
      rw [two_nsmul] at h; exact neg_eq_of_add_eq_zero_left h
    rw [if_neg h2χ, if_pos hodd]
    simp only [zero_mul, Complex.zero_re, add_zero, cre]
    ring
  · have h2χ := h2 (Nat.not_odd_iff_even.mp hodd)
    rw [if_pos h2χ, if_neg hodd]
    have hz : (χ (-z)).re = (χ z).re := by rw [AddChar.map_neg_eq_conj, Complex.conj_re]
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, hz, cre]
    ring

lemma sum_cre_sq (hχ : χ ≠ 0) (h2 : Even (Fintype.card K) → (2 : ℕ) • χ = 0) :
    ∑ x, cre χ x ^ 2 = kappa (Fintype.card K) * Fintype.card K := by
  have h := sum_cre_mul χ hχ h2 0
  have h0 : cre χ 0 = 1 := by simp [cre]
  rw [h0, mul_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [zero_sub, cre_neg, sq]

/-- `p_γ(x) = (1 + γ c(x)) / d`. -/
def pg (γ : ℝ) (hγ : |γ| ≤ 1) (hχ : χ ≠ 0) : ProbDist K where
  pmf x := (1 + γ * cre χ x) / Fintype.card K
  nonneg x := by
    have := abs_re_char_le χ x
    have h1 : |γ * cre χ x| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ hγ (abs_nonneg _) this
    have : 0 ≤ 1 + γ * cre χ x := by linarith [neg_abs_le (γ * cre χ x)]
    positivity
  sum_one := by
    have : Nonempty K := ⟨0⟩
    have hd : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, sum_cre χ hχ]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_zero, add_zero]
    exact div_self hd.ne'

lemma kappa_le_one (d : ℕ) : kappa d ≤ 1 := by unfold kappa; split_ifs <;> norm_num

lemma pg_conv (γ : ℝ) (hγ : |γ| ≤ 1) (hχ : χ ≠ 0) (h2 : Even (Fintype.card K) → (2 : ℕ) • χ = 0)
    (hγ' : |kappa (Fintype.card K) * γ ^ 2| ≤ 1) :
    sumDist (pg χ γ hγ hχ) (pg χ γ hγ hχ) = pg χ (kappa (Fintype.card K) * γ ^ 2) hγ' hχ := by
  have : Nonempty K := ⟨0⟩
  have hd : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  apply pd_ext; intro z
  rw [sumDist_pmf]
  simp only [pg]
  have hshift : ∑ x, cre χ (z - x) = 0 := by
    rw [← sum_cre χ hχ]
    exact Fintype.sum_equiv (Equiv.subLeft z) _ _ (fun x => rfl)
  have hexp : ∀ x, (1 + γ * cre χ x) / Fintype.card K * ((1 + γ * cre χ (z - x)) / Fintype.card K) =
      (1 + γ * cre χ x + γ * cre χ (z - x) + γ ^ 2 * (cre χ x * cre χ (z - x))) /
        (Fintype.card K) ^ 2 := by
    intro x; field_simp; ring
  simp_rw [hexp]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_cre χ hχ, hshift,
    sum_cre_mul χ hχ h2]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp
  ring

/-- The physical-space quadratic quantity of `p_γ`. -/
lemma pg_T (γ : ℝ) (hγ : |γ| ≤ 1) (hχ : χ ≠ 0) (h2 : Even (Fintype.card K) → (2 : ℕ) • χ = 0) :
    (∑ x, ((Fintype.card K : ℝ) * (pg χ γ hγ hχ).pmf x - 1) ^ 2) / (Fintype.card K : ℝ) =
      kappa (Fintype.card K) * γ ^ 2 := by
  have : Nonempty K := ⟨0⟩
  have hd : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have h : ∀ x, (Fintype.card K : ℝ) * (pg χ γ hγ hχ).pmf x - 1 = γ * cre χ x := by
    intro x; simp only [pg]; field_simp; ring
  simp_rw [h, mul_pow]
  rw [← Finset.mul_sum, sum_cre_sq χ hχ h2]
  field_simp

lemma pg_close (γ : ℝ) (hγ : |γ| ≤ 1) (hχ : χ ≠ 0) (x : K) :
    |(Fintype.card K : ℝ) * (pg χ γ hγ hχ).pmf x - 1| ≤ |γ| := by
  have : Nonempty K := ⟨0⟩
  have hd : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have h : (Fintype.card K : ℝ) * (pg χ γ hγ hχ).pmf x - 1 = γ * cre χ x := by
    simp only [pg]; field_simp; ring
  rw [h, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_re_char_le χ x)

/-- Two-sided entropy bounds for `p_γ`, `0 ≤ γ ≤ 1/2`. -/
lemma pg_entropy (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2) (hγ : |γ| ≤ 1) (hχ : χ ≠ 0)
    (h2 : Even (Fintype.card K) → (2 : ℕ) • χ = 0) :
    (1 / 2 - 2 / 3 * γ) / Real.log 2 * (kappa (Fintype.card K) * γ ^ 2) ≤
        log2 (Fintype.card K) - shannonEntropy (pg χ γ hγ hχ) ∧
      log2 (Fintype.card K) - shannonEntropy (pg χ γ hγ hχ) ≤
        (1 / 2 + 2 / 3 * γ) / Real.log 2 * (kappa (Fintype.card K) * γ ^ 2) := by
  have h := lemma7_real (pg χ γ hγ hχ) (ρ := γ)
    (fun x => (pg_close χ γ hγ hχ x).trans (le_of_eq (abs_of_nonneg hγ0))) hγ1
  simp only at h
  rwa [pg_T χ γ hγ hχ h2] at h

end Char

lemma continuous_pg_entropy (χ : AddChar K ℂ) :
    Continuous (fun γ : ℝ => ∑ x, negPLogP ((1 + γ * cre χ x) / Fintype.card K)) :=
  continuous_finsetSum _ fun x _ => continuous_negPLogP'.comp (by fun_prop)

/-- **Theorem 2, constructions (eq. (gen-liminf))** on a finite abelian group `K` of order
`d ≥ 2`: for every `η > 0` there is `δ > 0` such that for every `ε ∈ (0, δ)` some `p ∈ Δ(K)` has
`H(p) = log₂ d - ε` and `H(p * p) ≤ log₂ d - (c(d) - η) ε²`. -/
theorem construction (hd : 2 ≤ Fintype.card K) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ → ∃ p : ProbDist K,
      shannonEntropy p = log2 (Fintype.card K) - ε ∧
      shannonEntropy (sumDist p p) ≤
        log2 (Fintype.card K) - (cConst (Fintype.card K) - η) * ε ^ 2 := by
  obtain ⟨χ, hχ, h2⟩ := exists_good_char hd
  set κ := kappa (Fintype.card K)
  have hκ0 : 0 < κ := kappa_pos _
  have hκ1 : κ ≤ 1 := kappa_le_one _
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdpos : (0 : ℝ) < Fintype.card K := by exact_mod_cast (by omega : 0 < Fintype.card K)
  -- `g(γ) = (1/2 - 2κγ²/3) κ ln 2 / (1/2 + 2γ/3)²`, continuous with `g(0) = c(d)`
  let g : ℝ → ℝ := fun γ => (1 / 2 - 2 / 3 * (κ * γ ^ 2)) * κ * Real.log 2 / (1 / 2 + 2 / 3 * γ) ^ 2
  have hg0 : g 0 = cConst (Fintype.card K) := by
    simp only [g, κ, kappa, cConst]; split_ifs <;> ring
  have hgc : ContinuousAt g 0 := by
    show ContinuousAt (fun γ : ℝ => (1 / 2 - 2 / 3 * (κ * γ ^ 2)) * κ * Real.log 2 /
      (1 / 2 + 2 / 3 * γ) ^ 2) 0
    exact ContinuousAt.div (((continuousAt_const.sub (continuousAt_const.mul
      (continuousAt_const.mul (continuousAt_id.pow 2)))).mul continuousAt_const).mul
      continuousAt_const) ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow 2)
      (by show ((1 : ℝ) / 2 + 2 / 3 * 0) ^ 2 ≠ 0; norm_num)
  have hev := hgc.eventually (lt_mem_nhds (show cConst (Fintype.card K) - η < g 0 by
    rw [hg0]; linarith))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set γ0 := min (r / 2) (1 / 2)
  have hγ0 : 0 < γ0 := by positivity
  have hγ0le : γ0 ≤ 1 / 2 := min_le_right _ _
  have hgγ0 : cConst (Fintype.card K) - η < g γ0 := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hγ0]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
  -- monotonicity of `g` on `[0, γ0]`
  have hgmono : ∀ γ, 0 ≤ γ → γ ≤ γ0 → g γ0 ≤ g γ := by
    intro γ h0 h1
    simp only [g]
    have hnum : (1 / 2 - 2 / 3 * (κ * γ0 ^ 2)) * κ * Real.log 2 ≤
        (1 / 2 - 2 / 3 * (κ * γ ^ 2)) * κ * Real.log 2 := by
      have hsq : γ ^ 2 ≤ γ0 ^ 2 := pow_le_pow_left₀ h0 h1 2
      have hk : 0 ≤ κ * κ * Real.log 2 := by positivity
      have := mul_le_mul_of_nonneg_left hsq hk
      nlinarith
    have hnum0 : 0 ≤ (1 / 2 - 2 / 3 * (κ * γ0 ^ 2)) * κ * Real.log 2 := by
      have h4 : γ0 ^ 2 ≤ 1 / 4 := by nlinarith
      have h5 := mul_le_mul_of_nonneg_right hκ1 (sq_nonneg γ0)
      have : 0 ≤ 1 / 2 - 2 / 3 * (κ * γ0 ^ 2) := by nlinarith
      positivity
    have hden : (1 / 2 + 2 / 3 * γ) ^ 2 ≤ (1 / 2 + 2 / 3 * γ0) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc (1 / 2 - 2 / 3 * (κ * γ0 ^ 2)) * κ * Real.log 2 / (1 / 2 + 2 / 3 * γ0) ^ 2
        ≤ (1 / 2 - 2 / 3 * (κ * γ0 ^ 2)) * κ * Real.log 2 / (1 / 2 + 2 / 3 * γ) ^ 2 :=
          div_le_div_of_nonneg_left hnum0 (by positivity) hden
      _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)
  -- `δ`
  have hγ0abs : |γ0| ≤ 1 := by rw [abs_of_pos hγ0]; linarith
  set δ := (1 / 2 - 2 / 3 * γ0) / Real.log 2 * (κ * γ0 ^ 2)
  have hδ : 0 < δ := by
    have : 0 < 1 / 2 - 2 / 3 * γ0 := by linarith
    positivity
  refine ⟨δ, hδ, fun ε hε0 hεδ => ?_⟩
  -- IVT for `γ ↦ H(p_γ)` on `[0, γ0]`
  have hF := continuous_pg_entropy χ
  have hF0 : (∑ x, negPLogP ((1 + 0 * cre χ x) / Fintype.card K)) = log2 (Fintype.card K) := by
    have : Nonempty K := ⟨0⟩
    simp only [zero_mul, add_zero]
    have := shannonEntropy_uniform (α := K)
    unfold shannonEntropy ProbDist.uniform at this
    simpa using this
  have hFγ0 : (∑ x, negPLogP ((1 + γ0 * cre χ x) / Fintype.card K)) ≤
      log2 (Fintype.card K) - δ := by
    have := (pg_entropy χ γ0 hγ0.le hγ0le hγ0abs hχ h2).1
    have heq : shannonEntropy (pg χ γ0 hγ0abs hχ) =
        ∑ x, negPLogP ((1 + γ0 * cre χ x) / Fintype.card K) := rfl
    linarith
  obtain ⟨γ, ⟨hγ0', hγ1'⟩, hγeq⟩ := intermediate_value_Icc' hγ0.le hF.continuousOn
    (show log2 (Fintype.card K) - ε ∈ Set.Icc
      (∑ x, negPLogP ((1 + γ0 * cre χ x) / Fintype.card K))
      (∑ x, negPLogP ((1 + 0 * cre χ x) / Fintype.card K)) by
        rw [hF0]; constructor <;> linarith)
  have hγle : γ ≤ 1 / 2 := hγ1'.trans hγ0le
  have hγabs : |γ| ≤ 1 := by rw [abs_of_nonneg hγ0']; linarith
  set p := pg χ γ hγabs hχ
  have hHp : shannonEntropy p = log2 (Fintype.card K) - ε := hγeq
  refine ⟨p, hHp, ?_⟩
  -- the convolution is `p_{κγ²}`
  have hγ'abs : |κ * γ ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith
  have hconv := pg_conv χ γ hγabs hχ h2 hγ'abs
  have hγ'0 : 0 ≤ κ * γ ^ 2 := by positivity
  have hγ'1 : κ * γ ^ 2 ≤ 1 / 2 := by nlinarith
  have hlow := (pg_entropy χ (κ * γ ^ 2) hγ'0 hγ'1 hγ'abs hχ h2).1
  have hup := (pg_entropy χ γ hγ0' hγle hγabs hχ h2).2
  rw [hHp] at hup
  rw [hconv]
  -- `g(γ) ε² ≤ log₂ d - H(p * p)`
  have hε_le : ε ≤ (1 / 2 + 2 / 3 * γ) / Real.log 2 * (κ * γ ^ 2) := by linarith
  have hgγ : cConst (Fintype.card K) - η ≤ g γ := (hgγ0.trans_le (hgmono γ hγ0' hγ1')).le
  have hg_nonneg : 0 ≤ g γ := by
    simp only [g]
    have h4 : γ ^ 2 ≤ 1 / 4 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_right hκ1 (sq_nonneg γ)
    have : 0 ≤ 1 / 2 - 2 / 3 * (κ * γ ^ 2) := by nlinarith
    positivity
  have hkey : g γ * ε ^ 2 ≤ (1 / 2 - 2 / 3 * (κ * γ ^ 2)) / Real.log 2 *
      (κ * (κ * γ ^ 2) ^ 2) := by
    have hsq : ε ^ 2 ≤ ((1 / 2 + 2 / 3 * γ) / Real.log 2 * (κ * γ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ hε0.le hε_le 2
    refine (mul_le_mul_of_nonneg_left hsq hg_nonneg).trans (le_of_eq ?_)
    simp only [g]
    have : (1 / 2 + 2 / 3 * γ) ≠ 0 := by positivity
    field_simp
  have hε2 : 0 ≤ ε ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hgγ hε2]

end

end InfoTheory.PaperProofs.MrsGerberCyclicGroups
