import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.MixedEntropy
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
sets containing `X`. Published formulations compared here are Csiszár–Körner–Lovász–
Marton–Simonyi, Combinatorica 10(1), 1990, p. 29, after equation (3), and
p. 33, equation (4) in Lemma 8, and Koulgi–Tuncel–Regunathan–Rose, IEEE Trans.
Inf. Theory 49(1), 2003, p. 104, Definition 5, equation (18) and following text. The source law is arbitrary on the finite alphabet;
strict and weak retained-mass cutoffs give the same outer limit by nesting. -/
def KornerCoding (V : Type*) [Fintype V] [Nonempty V] [DecidableEq V] : Prop :=
  ∀ (F : SimpleGraph V) (P : ProbDist V), kornerOpEntropy F P = kornerGraphEntropy F P

/-- Koulgi, Tuncel, Regunathan and Rose, IEEE Trans. Inf. Theory 49(1), 2003,
p. 104, Lemma 3, equation (20). We prove it by pairing a strong-power coloring
with an OR-power coloring of the complement, applying the AEP on the complete
graph, and using Körner's coding identity to pass to the single-letter entropy. -/
theorem koulgiLowerBound (coding : KornerCoding V) (F : SimpleGraph V) (P : ProbDist V) :
    shannonEntropy P - kornerGraphEntropy Fᶜ P ≤ complementaryGraphEntropy F P := by
  have h := mixed_entropy_operational F P
  rw [coding Fᶜ P] at h
  linarith

/-- Csiszár, Körner, Lovász, Marton and Simonyi, Combinatorica 10(1), 1990, pp. 29–30,
Theorem 2, perfect-to-strongly-splitting direction, with the graph-entropy
identification in Lemma 8 and equation (4). -/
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
    (splitting : CKLMSSplitting V)
    (F : SimpleGraph V) (hF : IsPerfect F) (P : ProbDist V) :
    complementaryGraphEntropy F P = kornerGraphEntropy F P := by
  apply le_antisymm
  · rw [← coding F P]
    exact coEntropy_le_kornerOp F P
  · have h := koulgiLowerBound coding F P
    rw [splitting F hF P] at h
    linarith

/-- Corollary 2, including both the one-sided equality criterion and its perfect-graph case. -/
theorem corollary2 (coding : KornerCoding V)
    (splitting : CKLMSSplitting V)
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
    · exact Or.inl (coEntropy_eq_korner_of_perfect coding splitting F hF P)
    · exact Or.inr (coEntropy_eq_korner_of_perfect coding splitting G hG P)
  have hbound := corollary1_singleLetter coding F G P
  rcases htight with hF | hG
  · rw [hF]
    exact hbound.trans (min_le_left _ _)
  · rw [hG]
    exact hbound.trans (min_le_right _ _)

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
