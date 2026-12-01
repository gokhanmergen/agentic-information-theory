import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.ChannelSimulationPermutationInvariant

/-- The `n`-letter i.i.d. product joint distribution `P^{⊗ n}` on `(Fin n → A) × (Fin n → B)`. -/
def prodJoint {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist (A × B)) (n : ℕ) : ProbDist ((Fin n → A) × (Fin n → B)) where
  pmf := fun ab => ∏ i : Fin n, P.pmf (ab.1 i, ab.2 i)
  nonneg := fun ab => Finset.prod_nonneg (fun i _ => P.nonneg _)
  sum_one := by
    let e : (Fin n → A) × (Fin n → B) ≃ (Fin n → A × B) :=
      { toFun := fun ab i => (ab.1 i, ab.2 i)
        invFun := fun z => (fun i => (z i).1, fun i => (z i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    have h : ∑ ab : (Fin n → A) × (Fin n → B), ∏ i : Fin n, P.pmf (ab.1 i, ab.2 i) =
        ∑ z : Fin n → A × B, ∏ i : Fin n, P.pmf (z i) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [h, ← Fintype.prod_sum]
    exact Finset.prod_eq_one (fun _ _ => P.sum_one)

/-- Joint distribution on `(Fin n → A) × (Fin n → B)` induced by a channel simulation protocol
    without common randomness: `A^n ~ P_A^{⊗ n}`, stochastic encoder `enc : A^n → Δ(Fin M)`,
    and stochastic decoder `dec : Fin M → Δ(B^n)`. -/
def simJoint {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist (A × B)) (n M : ℕ)
    (enc : (Fin n → A) → ProbDist (Fin M))
    (dec : Fin M → ProbDist (Fin n → B)) :
    ProbDist ((Fin n → A) × (Fin n → B)) where
  pmf := fun ab =>
    (∏ i : Fin n, P.fst.pmf (ab.1 i)) * ∑ m : Fin M, (enc ab.1).pmf m * (dec m).pmf ab.2
  nonneg := fun ab =>
    mul_nonneg
      (Finset.prod_nonneg (fun i _ => P.fst.nonneg _))
      (Finset.sum_nonneg (fun m _ => mul_nonneg ((enc _).nonneg m) ((dec m).nonneg _)))
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin n → A,
        ∑ b : Fin n → B, (∏ i : Fin n, P.fst.pmf (a i)) *
          ∑ m : Fin M, (enc a).pmf m * (dec m).pmf b = ∏ i : Fin n, P.fst.pmf (a i) := by
      intro a
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hsum : ∑ m : Fin M, ∑ b : Fin n → B, (enc a).pmf m * (dec m).pmf b = 1 := by
        simp_rw [← Finset.mul_sum, (dec _).sum_one, mul_one, (enc a).sum_one]
      rw [hsum, mul_one]
    simp_rw [hinner, ← Fintype.prod_sum]
    exact Finset.prod_eq_one (fun _ _ => P.fst.sum_one)

/-- A test event `F ⊆ A^n × B^n` is permutation-invariant if membership is invariant under
    simultaneous coordinate permutations `(a, b) ↦ (a ∘ σ, b ∘ σ)`. -/
def IsPermInvariant {n : ℕ} {A B : Type*}
    (F : Finset ((Fin n → A) × (Fin n → B))) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (a : Fin n → A) (b : Fin n → B),
    (a, b) ∈ F ↔ (a ∘ σ, b ∘ σ) ∈ F

/-- Channel Simulation Without Common Randomness Under Permutation-Invariant Tests
    (Polyanskiy & Wu 2024, Ch. 25, Section 25.2*, p. 502; cf. Wyner 1975, Cuff 2013):
    For every finite joint distribution `P` on `Fin kA × Fin kB` and every rate
    `R > I(A; B)` (in bits), can `P^{⊗ n}` be simulated without common randomness at message
    size `M = max(1, ⌊2^{n R}⌋)` so that the event probability difference vanishes uniformly
    over all permutation-invariant test sets `F`?
    It is known that full TV simulation without common randomness requires rate `C_W(A; B)`
    (Wyner 1975; Cuff 2013), while rates `R ≥ log₂ kA` trivially achieve zero error and
    product distributions (`I(A; B) = 0`) achieve zero error at every rate `R ≥ 0`. -/
def Statement : Prop :=
  ∀ (kA kB : ℕ), 1 ≤ kA → 1 ≤ kB →
    ∀ (P : ProbDist (Fin kA × Fin kB)) (R : ℝ),
      mutualInfo P < R →
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        let M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
        ∃ (enc : (Fin n → Fin kA) → ProbDist (Fin M))
          (dec : Fin M → ProbDist (Fin n → Fin kB)),
          ∀ F : Finset ((Fin n → Fin kA) × (Fin n → Fin kB)),
            IsPermInvariant F →
            |∑ ab ∈ F, (simJoint P n M enc dec).pmf ab -
             ∑ ab ∈ F, (prodJoint P n).pmf ab| ≤ ε

def problem : OpenProblem where
  id := "channel-simulation-permutation-invariant"
  title := "Channel Simulation Without Common Randomness Under Permutation-Invariant Tests"
  category := .sourceCoding
  status := .open
  posedBy := "Yury Polyanskiy and Yihong Wu"
  posedYear := 2024
  statement := Statement

end InfoTheory.Problems.ChannelSimulationPermutationInvariant
