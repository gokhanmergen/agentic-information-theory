import InfoTheory.Core

/-!
# Do Groups of Odd Order Satisfy the Ingleton Inequality?

**Group-characterizable entropy (Chan–Yeung 2002; Yeung 2008, Ch. 16).**  Let `G` be a finite
group with subgroups `G₁, …, Gₙ`, and let `X` be uniform on `G`.  The random variables
`Xᵢ = X Gᵢ` (the left coset of `Gᵢ` containing `X`) have joint entropies
`H(X_S) = log (|G| / |G_S|)`, where `G_S = ⋂_{i ∈ S} Gᵢ`.  Every entropic vector is a limit of
scaled vectors of this form, so linear information inequalities are exactly the inequalities
satisfied by all finite groups.

**Ingleton inequality.**  For four random variables the Ingleton inequality reads
`I(X₁;X₂) ≤ I(X₁;X₂|X₃) + I(X₁;X₂|X₄) + I(X₃;X₄)`, i.e.
`h₁₂ + h₁₃ + h₁₄ + h₂₃ + h₂₄ ≥ h₁ + h₂ + h₃₄ + h₁₂₃ + h₁₂₄`.  Substituting
`h_S = log |G| − log |G_S|` (five terms on each side, so `log |G|` cancels) and exponentiating
gives the **group Ingleton inequality**
`|G₁₂| |G₁₃| |G₁₄| |G₂₃| |G₂₄| ≤ |G₁| |G₂| |G₃₄| |G₁₂₃| |G₁₂₄|`.
It holds for all abelian groups (Chan 2007) and, more generally, whenever `G₁G₂` is a subgroup.
It fails for some groups: the smallest violator is `S₅` (Mao–Hassibi 2009).

**The question (Craven 2025, Question 1.5).**  Is there an Ingleton violator of odd order?
Every known violator has even order; violators with cyclic Sylow `2`-subgroup, even of order
twice an odd number, exist, and an exhaustive search finds no odd-order violator of order up to
`2000` (Craven, arXiv:2505.22565).  The statement below asserts that there is none; a proof or
a disproof resolves the question.
-/

namespace InfoTheory.Problems.IngletonOddOrderGroups

/-- **Group form of the Ingleton inequality** for four subgroups `G₁, G₂, G₃, G₄` of a finite
    group (from `h_S = log (|G| / |G_S|)`):
    `|G₁₂| |G₁₃| |G₁₄| |G₂₃| |G₂₄| ≤ |G₁| |G₂| |G₃₄| |G₁₂₃| |G₁₂₄|`,
    where `G_S = ⋂_{i ∈ S} Gᵢ`. -/
def SatisfiesGroupIngleton {G : Type*} [Group G] (G₁ G₂ G₃ G₄ : Subgroup G) : Prop :=
  Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
      Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) ≤
    Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
      Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)

/-- **No Ingleton violator of odd order.**  Every finite group of odd order satisfies the group
    Ingleton inequality for every choice of four subgroups. -/
def Statement : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) →
    ∀ G₁ G₂ G₃ G₄ : Subgroup G, SatisfiesGroupIngleton G₁ G₂ G₃ G₄

def problem : OpenProblem where
  id := "ingleton-odd-order-groups"
  title := "Do Groups of Odd Order Satisfy the Ingleton Inequality?"
  category := .entropyInequalities
  status := .open
  posedBy := "David A. Craven"
  posedYear := 2025
  statement := Statement

end InfoTheory.Problems.IngletonOddOrderGroups
