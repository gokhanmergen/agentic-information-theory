import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.BernoulliCapacityPriorAtoms

/-- Binomial transition probability `P(S = s | θ) = C(n, s) θ^s (1 - θ)^(n - s)`
    for `n` i.i.d. `Bernoulli(θ)` observations summarized by their sufficient statistic
    `S = ∑ X_i ∈ {0, …, n}`. -/
def binomProb (n : ℕ) (θ : ℝ) (s : Fin (n + 1)) : ℝ :=
  (Nat.choose n s.1 : ℝ) * θ ^ s.1 * (1 - θ) ^ (n - s.1)

/-- Joint distribution of `(J, S)` on `Fin k × Fin (n + 1)` induced by a finite discrete prior
    with `k` atoms `atoms : Fin k → [0, 1]` and mixing weights `w : ProbDist (Fin k)` passed
    through the `n`-sample binomial channel `S | (J = j) ~ Bin(n, atoms j)`. -/
noncomputable def binomJoint (n : ℕ) {k : ℕ} (atoms : Fin k → ℝ)
    (hatoms : ∀ j, 0 ≤ atoms j ∧ atoms j ≤ 1) (w : ProbDist (Fin k)) :
    ProbDist (Fin k × Fin (n + 1)) where
  pmf js := w.pmf js.1 * binomProb n (atoms js.1) js.2
  nonneg js := by
    have h0 : 0 ≤ atoms js.1 := (hatoms js.1).1
    have h1 : 0 ≤ 1 - atoms js.1 := sub_nonneg.mpr (hatoms js.1).2
    have hw : 0 ≤ w.pmf js.1 := w.nonneg js.1
    unfold binomProb
    positivity
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hsum : ∀ θ : ℝ, ∑ s : Fin (n + 1), binomProb n θ s = 1 := fun θ => by
      unfold binomProb
      rw [Fin.sum_univ_eq_sum_range (fun m => (Nat.choose n m : ℝ) * θ ^ m * (1 - θ) ^ (n - m))]
      have h := add_pow θ (1 - θ) n
      rw [add_sub_cancel, one_pow] at h
      exact (Finset.sum_congr rfl fun m _ => by ring).trans h.symm
    simp_rw [← Finset.mul_sum, hsum, mul_one, w.sum_one]

/-- Mutual information `I(Θ; S)` (in bits) between a `k`-atom discrete prior `(atoms, w)` on
    `[0, 1]` and the `n`-sample binomial sufficient statistic `S ~ Bin(n, Θ)`. Merging identical
    atoms leaves `I(J; S)` unchanged, so `binomMI` coincides with `I(Θ; S)`. -/
noncomputable def binomMI (n : ℕ) {k : ℕ} (atoms : Fin k → ℝ)
    (hatoms : ∀ j, 0 ≤ atoms j ∧ atoms j ≤ 1) (w : ProbDist (Fin k)) : ℝ :=
  mutualInfo (binomJoint n atoms hatoms w)

/-- Channel capacity `C_n = sup_π I(Θ; X^n)` (in bits) of the `n`-sample i.i.d. Bernoulli
    statistical experiment `Θ ∈ [0, 1] ↦ Ber(Θ)^⊗n` (equivalently `Θ ↦ Bin(n, Θ)` by
    sufficiency of `S = ∑ X_i`). By Carathéodory's theorem on the `(n + 1)`-point output simplex,
    the supremum over all probability measures on `[0, 1]` equals the supremum over finitely
    supported priors. -/
noncomputable def binomChannelCapacity (n : ℕ) : ℝ :=
  sSup { v : ℝ | ∃ (k : ℕ) (atoms : Fin k → ℝ) (hatoms : ∀ j, 0 ≤ atoms j ∧ atoms j ≤ 1)
    (w : ProbDist (Fin k)), v = binomMI n atoms hatoms w }

/-- Minimum number of atoms `k_n` of an exact capacity-achieving discrete prior for the
    `n`-sample i.i.d. Bernoulli channel `Θ ↦ Bin(n, Θ)`. By compactness and Carathéodory's
    theorem, an achieving prior with at most `n + 1` atoms always exists, so the set is
    nonempty; for `n ≥ 1`, every achieving prior has `k ≥ 2` (certified in
    `Known.Certificates.BernoulliCapacityPriorAtoms`). -/
noncomputable def binomCapacityMinAtoms (n : ℕ) : ℕ :=
  sInf { k : ℕ | ∃ (atoms : Fin k → ℝ) (hatoms : ∀ j, 0 ≤ atoms j ∧ atoms j ≤ 1)
    (w : ProbDist (Fin k)), binomMI n atoms hatoms w = binomChannelCapacity n }

/-- Exact growth rate of the support size `k_n` of the capacity-achieving prior for `n` i.i.d.
    Bernoulli observations (Mattingly, Transtrum, Abbott, and Machta 2018; Abbott and Machta 2019;
    Polyanskiy and Wu 2024, Ch. 13, §13.3, p. 248): does `k_n` scale as `Θ(n^{2/3})`?
    While the channel capacity itself is well known (`C_n = ½ log₂(n / (2πe)) + log₂ π + o(1)`),
    the optimal prior is discrete with finitely many atoms `k_n ≤ n + 1`, and proving
    `k_n ≍ n^{2/3}` remains open. -/
def Statement : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N : ℕ, ∀ n ≥ N,
    c₁ * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (binomCapacityMinAtoms n : ℝ) ∧
    (binomCapacityMinAtoms n : ℝ) ≤ c₂ * (n : ℝ) ^ ((2 : ℝ) / 3)

def problem : OpenProblem where
  id := "bernoulli-capacity-prior-atoms"
  title := "Asymptotic Number of Atoms of the Capacity-Achieving Prior for i.i.d. Bernoulli Samples"
  category := .sourceCoding
  status := .open
  posedBy := "Henry H. Mattingly, Mark K. Transtrum, Michael C. Abbott, and Benjamin B. Machta; Yury Polyanskiy and Yihong Wu"
  posedYear := 2018
  statement := Statement

end InfoTheory.Problems.BernoulliCapacityPriorAtoms
