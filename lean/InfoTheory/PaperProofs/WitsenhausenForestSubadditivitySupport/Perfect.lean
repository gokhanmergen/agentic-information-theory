import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.OrPower
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

open InfoTheory InfoTheory.Problems.GraphEntropySubadditivity

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

/-- Every induced subgraph, including the empty graph, has chromatic number equal to its
clique number. The number of colors of a finite graph is finite. -/
def IsPerfect (F : SimpleGraph V) : Prop :=
  ∀ S : Set V, (F.induce S).chromaticNumber = (F.induce S).cliqueNum

/-- Körner, “Coding of an information source having ambiguous alphabet and the entropy of
graphs,” Proc. 6th Prague Conf., 1973, pp. 411–425: the asymptotic high-probability
chromatic rate of co-normal powers equals the minimum of `I(X; W)` over independent
sets containing `X`. The operational formulation is also stated in CKLMS (1990), p. 29. -/
def KornerCoding (V : Type*) [Fintype V] [Nonempty V] [DecidableEq V] : Prop :=
  ∀ (F : SimpleGraph V) (P : ProbDist V), kornerOpEntropy F P = kornerGraphEntropy F P

/-- Koulgi, Tuncel, Regunathan and Rose, IEEE Trans. Inf. Theory 49(1), 2003,
p. 104, Lemma 3, equation (20). The complementary entropy uses strong powers, and
the single-letter graph entropy is evaluated on the complement. -/
def KoulgiLowerBound (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (F : SimpleGraph V) (P : ProbDist V),
    shannonEntropy P - kornerGraphEntropy Fᶜ P ≤ complementaryGraphEntropy F P

/-- Csiszár, Körner, Lovász, Marton and Simonyi, Combinatorica 10(1), 1990, pp. 29–30,
Theorem 2 and equation (3), perfect-to-strongly-splitting direction. -/
def CKLMSSplitting (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (F : SimpleGraph V), IsPerfect F → ∀ P : ProbDist V,
    shannonEntropy P = kornerGraphEntropy F P + kornerGraphEntropy Fᶜ P

/-- Corollary 1, equation (one-sided-hbar), with the manuscript's single-letter entropies. -/
theorem corollary1_singleLetter (coding : KornerCoding V) (F G : SimpleGraph V) (P : ProbDist V) :
    complementaryGraphEntropy (graphUnion F G) P ≤
      min (kornerGraphEntropy F P + complementaryGraphEntropy G P)
        (complementaryGraphEntropy F P + kornerGraphEntropy G P) := by
  apply le_min
  · rw [← coding F P]
    exact coEntropy_union_le_kornerOp_add F G P
  · rw [← coding G P]
    exact coEntropy_union_le_add_kornerOp F G P

/-- Perfect graphs have identical complementary and single-letter graph entropy for every law. -/
theorem coEntropy_eq_korner_of_perfect (coding : KornerCoding V)
    (lower : KoulgiLowerBound V) (splitting : CKLMSSplitting V)
    (F : SimpleGraph V) (hF : IsPerfect F) (P : ProbDist V) :
    complementaryGraphEntropy F P = kornerGraphEntropy F P := by
  apply le_antisymm
  · rw [← coding F P]
    exact coEntropy_le_kornerOp F P
  · have h := lower F P
    rw [splitting F hF P] at h
    linarith

/-- Corollary 2, including both the one-sided equality criterion and its perfect-graph case. -/
theorem corollary2 (coding : KornerCoding V)
    (lower : KoulgiLowerBound V) (splitting : CKLMSSplitting V)
    (F G : SimpleGraph V) (P : ProbDist V)
    (h : (complementaryGraphEntropy F P = kornerGraphEntropy F P ∨
        complementaryGraphEntropy G P = kornerGraphEntropy G P) ∨
      (IsPerfect F ∨ IsPerfect G)) :
    complementaryGraphEntropy (graphUnion F G) P ≤
      complementaryGraphEntropy F P + complementaryGraphEntropy G P := by
  have htight : complementaryGraphEntropy F P = kornerGraphEntropy F P ∨
      complementaryGraphEntropy G P = kornerGraphEntropy G P := by
    rcases h with h | (hF | hG)
    · exact h
    · exact Or.inl (coEntropy_eq_korner_of_perfect coding lower splitting F hF P)
    · exact Or.inr (coEntropy_eq_korner_of_perfect coding lower splitting G hG P)
  have hbound := corollary1_singleLetter coding F G P
  rcases htight with hF | hG
  · rw [hF]
    exact hbound.trans (min_le_left _ _)
  · rw [hG]
    exact hbound.trans (min_le_right _ _)

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
