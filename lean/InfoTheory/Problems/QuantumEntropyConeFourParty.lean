import InfoTheory.Core

/-!
# New Unconstrained Inequalities for Four-Party von Neumann Entropy

For a quantum state `ρ` of `n` parties and a set `S` of parties, let `S(ρ_S)` be the von Neumann
entropy of the marginal `ρ_S = Tr_{Sᶜ} ρ`.  The vector `(S(ρ_S))_{S ⊆ [n]} ∈ ℝ^{2^n}` is the
*quantum entropy vector* of `ρ`.  Every such vector satisfies strong subadditivity (SSA, Lieb and
Ruskai 1973), `S(ρ_{S ∪ T}) + S(ρ_{S ∩ T}) ≤ S(ρ_S) + S(ρ_T)`, and weak monotonicity (WM),
`S(ρ_{S \ T}) + S(ρ_{T \ S}) ≤ S(ρ_S) + S(ρ_T)`.  Pippenger (IEEE T-IT 2003) proved that the
closure of the set of quantum entropy vectors is a convex cone and that for `n = 3` it is
exactly the cone cut out by SSA and WM.  Linden and Winter (CMP 2005) found a *constrained*
four-party inequality not implied by SSA and WM, and Cadney, Linden and Winter (IEEE T-IT 2012)
found infinitely many; but no *unconstrained* linear inequality beyond SSA and WM is known for
any `n ≥ 4`.  (Yeung, *Information Theory and Network Coding*, 2008, Ch. 15 historical notes.)

We formalize the four-party question: is there a set function `h` on subsets of `Fin 4` that
satisfies `h ∅ = 0`, SSA and WM, but is **not** a limit of four-party quantum entropy vectors?
Since every quantum entropy vector satisfies SSA and WM, `Statement` holds iff the closed
quantum entropy cone is strictly smaller than the SSA+WM cone, i.e. iff some new valid
unconstrained linear inequality exists.

Conventions.  A four-party state with local dimension `d` is a positive semidefinite, trace-one
matrix on `(ℂ^d)^{⊗4}`, whose computational basis is indexed by `Fin 4 → Fin d` (party `p`
holds coordinate `p`).  One common local dimension loses nothing: a state with local dimensions
`d₀, …, d₃` embeds, with the same marginal spectra up to zeros, into local dimension
`max dᵢ`.  The marginal on `S` is indexed by `↥S → Fin d`; it is transported to `Fin _` indices
by `Fintype.equivFin` before taking `matEntropy` (a basis relabelling, which does not change the
spectrum).  Entropies are in bits.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.Problems.QuantumEntropyConeFourParty

/-- A four-party quantum state on `(ℂ^d)^{⊗4}`, with basis indexed by `Fin 4 → Fin d`. -/
structure FourPartyState (d : ℕ) where
  mat : Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ
  posSemidef : mat.PosSemidef
  trace_one : mat.trace = 1

/-- Glue a basis configuration `i` of the parties in `S` and a configuration `k` of the parties
    outside `S` into a configuration of all four parties. -/
def glue {d : ℕ} (S : Finset (Fin 4)) (i : ↥S → Fin d) (k : ↥(Sᶜ) → Fin d) : Fin 4 → Fin d :=
  fun p => if h : p ∈ S then i ⟨p, h⟩ else k ⟨p, Finset.mem_compl.mpr h⟩

/-- The reduced density matrix `ρ_S = Tr_{Sᶜ} ρ`: `(ρ_S)_{i j} = ∑_k ρ_{(i,k),(j,k)}`. -/
def reducedMat {d : ℕ} (ρ : Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ) (S : Finset (Fin 4)) :
    Matrix (↥S → Fin d) (↥S → Fin d) ℂ :=
  fun i j => ∑ k : ↥(Sᶜ) → Fin d, ρ (glue S i k) (glue S j k)

/-- The von Neumann entropy (in bits) of the marginal of `ρ` on the parties in `S`. -/
noncomputable def quantumEntropyVec {d : ℕ} (ρ : FourPartyState d) (S : Finset (Fin 4)) : ℝ :=
  matEntropy (Matrix.reindex (Fintype.equivFin _) (Fintype.equivFin _) (reducedMat ρ.mat S))

/-- `h` is a limit of four-party quantum entropy vectors (of any local dimension): it lies in
    the closed quantum entropy cone `cl Σ*₄`. -/
def IsQuantumAlmostEntropic (h : Finset (Fin 4) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (d : ℕ) (ρ : FourPartyState d), ∀ S, |h S - quantumEntropyVec ρ S| < ε

/-- **Is there a new unconstrained four-party von Neumann entropy inequality?**  There is a set
    function on the subsets of four parties that vanishes on `∅` and satisfies strong
    subadditivity and weak monotonicity, yet is not a limit of quantum entropy vectors.
    Equivalently, the closed four-party quantum entropy cone is strictly contained in the cone
    cut out by SSA and WM (Pippenger 2003; Linden–Winter 2005). -/
def Statement : Prop :=
  ∃ h : Finset (Fin 4) → ℝ, h ∅ = 0 ∧
    (∀ S T : Finset (Fin 4), h (S ∪ T) + h (S ∩ T) ≤ h S + h T) ∧
    (∀ S T : Finset (Fin 4), h (S \ T) + h (T \ S) ≤ h S + h T) ∧
    ¬ IsQuantumAlmostEntropic h

def problem : OpenProblem where
  id := "quantum-entropy-cone-four-party"
  title := "New Unconstrained Inequalities for Four-Party von Neumann Entropy"
  category := .quantumInfo
  status := .open
  posedBy := "Nicholas Pippenger; Noah Linden and Andreas Winter"
  posedYear := 2003
  statement := Statement

end InfoTheory.Problems.QuantumEntropyConeFourParty
