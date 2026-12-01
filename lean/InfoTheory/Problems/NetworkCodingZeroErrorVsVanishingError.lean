import InfoTheory.Core

/-!
# Zero-Error versus Vanishing-Error Capacity of Network Coding (the Edge-Removal Problem)

For single-source multicast over an acyclic network, every rate below the max-flow bound is
achievable with *zero* decoding error, and allowing a small error probability does not help
(Yeung 2008, Ch. 18, Remark 2 after Thm 18.3).  Chan and Grant (2010) showed the same when all
sources sit at one node.  For general multi-source networks, which Yeung (2008, Ch. 21, Def. 21.2)
defines with vanishing error, it is open whether the zero-error capacity can be smaller than the
vanishing-error capacity.  Langberg and Effros (2011; IEEE Trans. Inf. Theory 2020) showed that the
question is equivalent to the *edge-removal problem*: whether deleting an edge of negligible
capacity has a negligible effect on capacity.  Langberg and Effros (ISIT 2021) settled it for
undirected networks; the directed acyclic case is open.

The network model, `IsAsympAchievable` and `dagAsympCapacity` are copied verbatim from
`InfoTheory.Problems.NetworkCodingCapacityDecidability` (statement files are self-contained).
Every edge carries `t` bits per block; `M = max 1 ⌊2^{tR}⌋` messages per source; edge values
are local and causal; sink `v` decodes source `i` from its incoming edges and its own sources.
`IsZeroErrorAchievable` has the same code shape and the same "all sufficiently large
blocklengths" quantifier; only the error criterion changes, from average block error `≤ ε`
to no decoding error at any demanding sink.
-/

open scoped BigOperators

namespace InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError

/-- A finite directed acyclic multi-source network with `V` vertices (edges `u → v` active iff
    `u.1 < v.1 ∧ adj u v = true`), `K` sources, and sink demand matrix `dem`. -/
structure MultiSourceDAG (V K : ℕ) where
  adj : Fin V → Fin V → Bool
  src : Fin K → Fin V
  dem : Fin V → Fin K → Bool

/-- Asymptotic (vanishing-error) symmetric rate achievability over a multi-source DAG network:
    for every `ε > 0`, for all sufficiently large blocklengths `t ≥ N`, there exists a valid
    local network code at rate `R` with block error at most `ε`. -/
def IsAsympAchievable {V K : ℕ} (net : MultiSourceDAG V K) (R : ℝ) : Prop :=
  0 ≤ R ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ (N : ℕ), 0 < N ∧ ∀ (t : ℕ), N ≤ t →
      let M : ℕ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((t : ℝ) * R)))
      ∃ (edgeVal : (Fin K → Fin M) → Fin V → Fin V → Fin (2 ^ t))
        (dec : ∀ (v : Fin V) (i : Fin K), (Fin V → Fin (2 ^ t)) → (Fin K → Fin M) → Fin M),
        (∀ msg u v, ¬ (u.1 < v.1 ∧ net.adj u v = true) → (edgeVal msg u v).1 = 0) ∧
        (∀ msg₁ msg₂ u,
          (∀ w : Fin V, edgeVal msg₁ w u = edgeVal msg₂ w u) →
          (∀ i : Fin K, net.src i = u → msg₁ i = msg₂ i) →
          ∀ v : Fin V, edgeVal msg₁ u v = edgeVal msg₂ u v) ∧
        (∀ v i inc msg₁ msg₂,
          (∀ j : Fin K, net.src j = v → msg₁ j = msg₂ j) →
          dec v i inc msg₁ = dec v i inc msg₂) ∧
        let errCount : ℕ :=
          (Finset.univ.filter (fun msg : Fin K → Fin M =>
            ∃ (v : Fin V) (i : Fin K), net.dem v i = true ∧
              dec v i (fun w : Fin V => edgeVal msg w v) msg ≠ msg i)).card
        (errCount : ℝ) / ((M ^ K : ℕ) : ℝ) ≤ ε

/-- Asymptotic symmetric network coding capacity `C_asymp(N)`. -/
noncomputable def dagAsympCapacity {V K : ℕ} (net : MultiSourceDAG V K) : ℝ :=
  sSup { R : ℝ | IsAsympAchievable net R }

/-- Zero-error achievability of the symmetric rate `R`: for all sufficiently large blocklengths
    `t ≥ N` there is a local network code with `max 1 ⌊2^{tR}⌋` messages per source and **no**
    decoding error at any demanding sink, for any source messages.  The locality and causality
    constraints are those of `IsAsympAchievable`.

    The blocklength quantifier is "for all `t ≥ N`", as in `IsAsympAchievable`.  A version with
    "for every `δ > 0` some `t`" and `⌊2^{t(R-δ)}⌋` messages would be junk: with `t = 1` and
    `R - δ < 1` it allows `M = 1`, so every `R < 1` would be zero-error achievable on every
    network, including networks whose sinks are cut off from their sources. -/
def IsZeroErrorAchievable {V K : ℕ} (net : MultiSourceDAG V K) (R : ℝ) : Prop :=
  0 ≤ R ∧
  ∃ (N : ℕ), 0 < N ∧ ∀ (t : ℕ), N ≤ t →
    let M : ℕ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((t : ℝ) * R)))
    ∃ (edgeVal : (Fin K → Fin M) → Fin V → Fin V → Fin (2 ^ t))
      (dec : Fin V → Fin K → (Fin V → Fin (2 ^ t)) → (Fin K → Fin M) → Fin M),
      (∀ msg u v, ¬ (u.1 < v.1 ∧ net.adj u v = true) → (edgeVal msg u v).1 = 0) ∧
      (∀ msg₁ msg₂ u,
        (∀ w : Fin V, edgeVal msg₁ w u = edgeVal msg₂ w u) →
        (∀ i : Fin K, net.src i = u → msg₁ i = msg₂ i) →
        ∀ v : Fin V, edgeVal msg₁ u v = edgeVal msg₂ u v) ∧
      (∀ v i inc msg₁ msg₂,
        (∀ j : Fin K, net.src j = v → msg₁ j = msg₂ j) →
        dec v i inc msg₁ = dec v i inc msg₂) ∧
      ∀ (msg : Fin K → Fin M) (v : Fin V) (i : Fin K), net.dem v i = true →
        dec v i (fun w : Fin V => edgeVal msg w v) msg = msg i

/-- Zero-error symmetric network coding capacity `C_0(N)`. -/
noncomputable def dagZeroErrorCapacity {V K : ℕ} (net : MultiSourceDAG V K) : ℝ :=
  sSup { R : ℝ | IsZeroErrorAchievable net R }

/-- **Zero error costs no rate in network coding.**  For every finite acyclic multi-source
    network, the zero-error symmetric capacity equals the vanishing-error symmetric capacity.
    (`C_0 ≤ C_asymp` is immediate; the open direction is `C_asymp ≤ C_0`.) -/
def Statement : Prop :=
  ∀ (V K : ℕ) (net : MultiSourceDAG V K), dagZeroErrorCapacity net = dagAsympCapacity net

def problem : OpenProblem where
  id := "network-coding-zero-error-vs-vanishing-error"
  title := "Zero-Error versus Vanishing-Error Capacity of Network Coding (the Edge-Removal Problem)"
  category := .networkCoding
  status := .open
  posedBy := "Michael Langberg and Michelle Effros"
  posedYear := 2011
  statement := Statement

end InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
