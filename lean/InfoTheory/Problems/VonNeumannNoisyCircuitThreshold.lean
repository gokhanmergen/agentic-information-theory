import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

/-- A fan-in `K` acyclic Boolean circuit on `n` primary inputs with `G` gates.
    Wires `0 .. n-1` are the primary inputs; wire `n + g` is the output of gate `g : Fin G`,
    whose `K` inputs come from strictly earlier wires `< n + g`. -/
structure BoolCircuit (n K G : ℕ) where
  inputs : (g : Fin G) → Fin K → Fin (n + g.1)
  gateFn : Fin G → (Fin K → Bool) → Bool
  outWire : Fin (n + G)

/-- Deterministic evaluation of wire `w < n + G` of circuit `C` on input `x : Fin n → Bool`
    under gate noise vector `η : Fin G → Bool` (`η g = true` flips gate `g`'s output). -/
def evalWire {n K G : ℕ} (C : BoolCircuit n K G) (x : Fin n → Bool) (η : Fin G → Bool) :
    (w : ℕ) → w < n + G → Bool
  | w, hw =>
    if h : w < n then
      x ⟨w, h⟩
    else
      let g : Fin G := ⟨w - n, by omega⟩
      let vals : Fin K → Bool := fun j =>
        evalWire C x η (C.inputs g j).1 (by have := (C.inputs g j).2; omega)
      xor (C.gateFn g vals) (η g)
termination_by w => w
decreasing_by
  have := (C.inputs g j).2
  omega

/-- Probability that circuit `C` outputs `true` on input `x` when each of its `G` gates
    independently flips its output with probability `δ`. -/
noncomputable def circuitOutputProb {n K G : ℕ} (C : BoolCircuit n K G)
    (δ : ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ η : Fin G → Bool,
    (if evalWire C x η C.outWire.1 C.outWire.2 then (1 : ℝ) else 0) *
    (∏ g : Fin G, if η g then δ else 1 - δ)

/-- Noise level `δ ∈ [0, 1/2)` admits reliable computation of all Boolean functions by
    fan-in `K` circuits if there is a uniform margin `ε₀ > 0` such that every Boolean
    function `f : (Fin n → Bool) → Bool` (`n ≥ 1`) is computed within worst-case error
    `1 / 2 - ε₀`. -/
def IsReliablyComputable (K : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ < 1 / 2 ∧
  ∃ ε₀ > 0, ∀ (n : ℕ), 1 ≤ n → ∀ (f : (Fin n → Bool) → Bool),
    ∃ (G : ℕ) (C : BoolCircuit n K G),
      ∀ x : Fin n → Bool,
        |circuitOutputProb C δ x - (if f x then (1 : ℝ) else 0)| ≤ 1 / 2 - ε₀

/-- The noise threshold `δ*(K)` for reliable computation by general (arbitrary fan-out)
    circuits of `K`-input noisy Boolean gates. -/
noncomputable def noisyCircuitThreshold (K : ℕ) : ℝ :=
  sSup { δ : ℝ | IsReliablyComputable K δ }

/-- Exact Noise Threshold for Reliable Computation by General 3-Input Noisy Circuits
    (von Neumann 1956; Pippenger 1988; Hajek–Weller 1991; Evans–Schulman 1999;
    Polyanskiy & Wu 2024, Ch. 33, Section 33.1, Theorems 33.1–33.2, pp. 627–629):
    It is known that `1/6 ≤ noisyCircuitThreshold 3 ≤ 1/2 - 1/(2√3) ≈ 0.21132`, where
    `1/6` is the exact noise threshold for tree formulas (fan-out 1) of 3-input gates.
    Does the threshold for general circuits of 3-input noisy gates equal `1/6`? -/
def Statement : Prop :=
  noisyCircuitThreshold 3 = 1 / 6

def problem : OpenProblem where
  id := "von-neumann-noisy-circuit-threshold"
  title := "Exact Noise Threshold for Reliable Computation by General 3-Input Boolean Circuits"
  category := .statisticalInfoTheory
  status := .open
  posedBy := "John von Neumann; Nicholas Pippenger; William Evans and Leonard J. Schulman"
  posedYear := 1956
  statement := Statement

end InfoTheory.Problems.VonNeumannNoisyCircuitThreshold
