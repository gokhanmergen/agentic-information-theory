import InfoTheory.PaperProofs.MrsGerberCyclicGroupsSupport.QuadFourier

/-!
# Characters: convolution, conjugate pairs, and the parity constant

* `fourierCoeff_sumDist`: `(p * q)^(χ) = p̂(χ) q̂(χ)`;
* `norm_fourierCoeff_neg`: `|p̂(-χ)| = |p̂(χ)|` for real `p` (`-χ = χ̄`);
* `conv_fourier_le`: `Σ_{χ≠0} |p̂ q̂|² ≤ κ(d) (Σ_{χ≠0} |p̂|²)(Σ_{χ≠0} |q̂|²)` with `κ = 1/2` for odd
  `d = |K|` (conjugate pairing) and `κ = 1` for even `d`.
-/

open scoped BigOperators ComplexConjugate
open InfoTheory InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.PaperProofs.MrsGerberCyclicGroups

noncomputable section

attribute [local instance] Classical.propDecidable

variable {K : Type*} [AddCommGroup K] [Fintype K]

lemma fourierCoeff_sumDist (p q : ProbDist K) (χ : AddChar K ℂ) :
    fourierCoeff (sumDist p q).pmf χ = fourierCoeff p.pmf χ * fourierCoeff q.pmf χ := by
  unfold fourierCoeff
  simp_rw [sumDist_pmf]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  rw [← Fintype.sum_equiv (Equiv.addRight x) (fun w => (p.pmf x : ℂ) * q.pmf w * χ (w + x))
    (fun z => (p.pmf x : ℂ) * q.pmf (z - x) * χ z) (fun w => by simp)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [AddChar.map_add_eq_mul]; ring

lemma norm_fourierCoeff_neg (f : K → ℝ) (χ : AddChar K ℂ) :
    ‖fourierCoeff f (-χ)‖ = ‖fourierCoeff f χ‖ := by
  have : fourierCoeff f (-χ) = conj (fourierCoeff f χ) := by
    unfold fourierCoeff
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, Complex.conj_ofReal, AddChar.neg_apply, AddChar.map_neg_eq_conj]
  rw [this, RCLike.norm_conj]

/-- For odd `|K|`, no nontrivial character is self-conjugate. -/
lemma neg_ne_self_of_odd (hodd : Odd (Fintype.card K)) {χ : AddChar K ℂ} (hχ : χ ≠ 0) :
    -χ ≠ χ := by
  intro h
  have h2 : (2 : ℕ) • χ = 0 := by
    rw [two_nsmul]; nth_rewrite 1 [← h]; exact neg_add_cancel χ
  have hd2 : addOrderOf χ ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2
  have hdK : addOrderOf χ ∣ Fintype.card K := by
    have := addOrderOf_dvd_card (x := χ); rwa [AddChar.card_eq] at this
  have h1 : addOrderOf χ = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h | h
    · exact h
    · rw [h] at hdK
      exact absurd (even_iff_two_dvd.mpr hdK) (Nat.not_even_iff_odd.mpr hodd)
  exact hχ (AddMonoid.addOrderOf_eq_one_iff.mp h1)

/-- The parity factor `κ(d)`: `1/2` for odd `d`, `1` for even `d`. -/
def kappa (d : ℕ) : ℝ := if Odd d then 1 / 2 else 1

/-- Even/odd character inequality used in eq. (conv-quad). -/
lemma pair_sum_le (a b : AddChar K ℂ → ℝ) (ha : ∀ χ, 0 ≤ a χ) (hb : ∀ χ, 0 ≤ b χ)
    (ha' : ∀ χ, a (-χ) = a χ) (hb' : ∀ χ, b (-χ) = b χ) :
    ∑ χ ∈ Finset.univ.erase (0 : AddChar K ℂ), a χ * b χ ≤
      kappa (Fintype.card K) * (∑ χ ∈ Finset.univ.erase (0 : AddChar K ℂ), a χ) *
        (∑ χ ∈ Finset.univ.erase (0 : AddChar K ℂ), b χ) := by
  set S := Finset.univ.erase (0 : AddChar K ℂ)
  have hprod : (∑ χ ∈ S, a χ) * (∑ χ ∈ S, b χ) = ∑ χ ∈ S, ∑ ψ ∈ S, a χ * b ψ :=
    Finset.sum_mul_sum _ _ _ _
  unfold kappa
  split_ifs with hodd
  · -- odd: each row contains the two distinct terms `ψ = χ` and `ψ = -χ`
    have hrow : ∀ χ ∈ S, 2 * (a χ * b χ) ≤ ∑ ψ ∈ S, a χ * b ψ := by
      intro χ hχ
      have hχ0 : χ ≠ 0 := Finset.ne_of_mem_erase hχ
      have hneg : -χ ∈ S := Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hχ0, Finset.mem_univ _⟩
      have hsub : ({χ, -χ} : Finset (AddChar K ℂ)) ⊆ S := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hχ
        · rw [Finset.mem_singleton.mp hx]; exact hneg
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun ψ _ _ => mul_nonneg (ha χ) (hb ψ))
      rw [Finset.sum_pair (neg_ne_self_of_odd hodd hχ0).symm, hb'] at hle
      linarith
    have := Finset.sum_le_sum hrow
    rw [← Finset.mul_sum, ← hprod] at this
    linarith
  · have hrow : ∀ χ ∈ S, a χ * b χ ≤ ∑ ψ ∈ S, a χ * b ψ := fun χ hχ =>
      Finset.single_le_sum (f := fun ψ => a χ * b ψ) (fun ψ _ => mul_nonneg (ha χ) (hb ψ)) hχ
    have := Finset.sum_le_sum hrow
    rw [← hprod] at this
    linarith

/-- `Σ_{χ≠0} |(p*q)^(χ)|² ≤ κ(d) (Σ_{χ≠0} |p̂(χ)|²)(Σ_{χ≠0} |q̂(χ)|²)`. -/
lemma conv_fourier_le (p q : ProbDist K) :
    ∑ χ ∈ Finset.univ.erase (0 : AddChar K ℂ), ‖fourierCoeff (sumDist p q).pmf χ‖ ^ 2 ≤
      kappa (Fintype.card K) *
        (∑ χ ∈ Finset.univ.erase (0 : AddChar K ℂ), ‖fourierCoeff p.pmf χ‖ ^ 2) *
        (∑ χ ∈ Finset.univ.erase (0 : AddChar K ℂ), ‖fourierCoeff q.pmf χ‖ ^ 2) := by
  have h : ∀ χ, ‖fourierCoeff (sumDist p q).pmf χ‖ ^ 2 =
      ‖fourierCoeff p.pmf χ‖ ^ 2 * ‖fourierCoeff q.pmf χ‖ ^ 2 := by
    intro χ; rw [fourierCoeff_sumDist, norm_mul, mul_pow]
  simp_rw [h]
  exact pair_sum_le _ _ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun χ => by rw [norm_fourierCoeff_neg]) (fun χ => by rw [norm_fourierCoeff_neg])

end

end InfoTheory.PaperProofs.MrsGerberCyclicGroups
