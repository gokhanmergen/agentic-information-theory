import InfoTheory.Core

/-!
# Essential Average Mutual Information (Abu-Mostafa 1987)

Let `(S, C)` be jointly distributed on `{0, …, N-1} × {0, …, M-1}`.  Compress `S` by a
deterministic map `f : {0, …, N-1} → {0, …, M-1}`, so the compressed observation has as many
values as the target `C`.  By data processing `I(f(S); C) ≤ I(S; C)`.  Abu-Mostafa (Cover–Gopinath,
*Open Problems in Communication and Computation*, 1987, §3.17) asks for the worst-case fraction
of the information that the best such map keeps:

  `a(N, M) = inf_{p(s,c) : I(S;C) > 0}  max_f  I(f(S); C) / I(S; C)`.

He shows `a(3, 2) < 1` by an example.

Known (see `problems/essential-average-mutual-information.md`):
* `a(N, M) = 1` when `N ≤ M` (take `f` injective).  Certified.
* `(M - 1)/N ≤ a(N, M)` for `N > M` (Bhatt–Nazer–Ordentlich–Polyanskiy, IEEE T-IT 2021,
  Prop. 1: keep the `M - 1` symbols with the largest `p(s) D(P_{C|s} ‖ P_C)` and merge the rest).
* `a(N, M) ≤ (M - 1)/(N - 1)`: a weak-dependence construction with one heavy symbol and `N - 1`
  light symbols at geometrically separated scales (sketch and numerics on the problem page).
* For `M = 2` the upper bound is attained: `a(N, 2) = 1/(N - 1)`.  The lower bound follows
  from `I(S;C) ≤ ∑_j I(f_j(S); C)` over the `N - 1` threshold quantizers in posterior order
  (proved on the problem page; no published source found).  The case `a(3, 2) = 1/2` is
  certified.

**Conjecture.**  `a(N, M) = (M - 1)/(N - 1)` for all `2 ≤ M ≤ N`.  The case `M = 2` is settled
as above; every case with `M ≥ 3` and `N > M` is open, the smallest being `a(4, 3) ∈ [1/2, 2/3]`.

Modelling: the joint law is a `ProbDist (Fin N × Fin M)`; `I(f(S); C)` is the mutual information
of its pushforward along `(s, c) ↦ (f s, c)`.  The maximum over the finite set of maps
`Fin N → Fin M` is written as an `iSup`, which is a genuine maximum because the index type is
finite and nonempty (`M ≥ 1`).  The defining set of `essentialAvgMI N M` is nonempty and lies in
`[0, 1]` when `N, M ≥ 2`, so the `sInf` is genuine (both facts are certified).
-/

open scoped BigOperators

namespace InfoTheory.Problems.EssentialAverageMutualInformation

open InfoTheory

/-- `I(f(S); C)`: the mutual information kept when `S` is compressed by `f`. -/
noncomputable def quantizedInfo {N M : ℕ} (P : ProbDist (Fin N × Fin M)) (f : Fin N → Fin M) :
    ℝ :=
  mutualInfo (P.map (fun sc => (f sc.1, sc.2)))

/-- `max_f I(f(S); C) / I(S; C)` for a joint pmf `P` on `Fin N × Fin M`. -/
noncomputable def bestQuantizerRatio {N M : ℕ} (P : ProbDist (Fin N × Fin M)) : ℝ :=
  (⨆ f : Fin N → Fin M, quantizedInfo P f) / mutualInfo P

/-- Abu-Mostafa's `a(N, M)`: the infimum of `bestQuantizerRatio P` over all joint pmfs `P` on
    `Fin N × Fin M` with `I(S; C) > 0`. -/
noncomputable def essentialAvgMI (N M : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ P : ProbDist (Fin N × Fin M), 0 < mutualInfo P ∧ r = bestQuantizerRatio P}

/-- **Conjecture.**  For all `2 ≤ M ≤ N`, `a(N, M) = (M - 1)/(N - 1)`. -/
def Statement : Prop :=
  ∀ N M : ℕ, 2 ≤ M → M ≤ N → essentialAvgMI N M = ((M : ℝ) - 1) / ((N : ℝ) - 1)

def problem : OpenProblem where
  id := "essential-average-mutual-information"
  title :=
    "Essential Average Mutual Information: How Much Information Survives Optimal Quantization?"
  category := .entropyInequalities
  status := .open
  posedBy := "Yaser S. Abu-Mostafa"
  posedYear := 1987
  statement := Statement

end InfoTheory.Problems.EssentialAverageMutualInformation
