import InfoTheory.Core
import InfoTheory.Bridge.MethodOfTypes

/-!
# Entropy tools for the primitive BSC relay disproof

Generic facts about `shannonEntropy` of pushforwards `P.map f`, written for this solution only
(namespace `InfoTheory.Solutions.PrimitiveRelayChannelBscSupport`):

* `ent_map`: `H(f(A)) = -∑ₐ P(a) log₂ P_f(f a)`;
* `ent_map_comp_inj`: entropy is invariant under injective relabelling of the output;
* `fst_map_pmf`, `snd_map_pmf`, `map_map_pmf`: marginals of pushforwards are pushforwards;
* `psi` (`a log₂ (a / b)` with `0 log 0 = 0`) and the two-term log-sum inequality.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.PrimitiveRelayChannelBscSupport

open InfoTheory

section General

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem ent_congr {P Q : ProbDist α} (h : ∀ a, P.pmf a = Q.pmf a) :
    shannonEntropy P = shannonEntropy Q := by
  unfold shannonEntropy; simp_rw [h]

theorem mutualInfo_congr {P Q : ProbDist (α × β)} (h : ∀ a, P.pmf a = Q.pmf a) :
    mutualInfo P = mutualInfo Q := by
  have : P = Q := by
    cases P; cases Q
    simp only [ProbDist.mk.injEq]
    exact funext h
  rw [this]

theorem negPLogP_eq {x : ℝ} (hx : 0 ≤ x) : negPLogP x = -x * log2 x := by
  unfold negPLogP
  split_ifs with h
  · have : x = 0 := le_antisymm h hx
    simp [this]
  · rfl

theorem map_pmf [DecidableEq β] (P : ProbDist α) (f : α → β) (b : β) :
    (P.map f).pmf b = ∑ a, if f a = b then P.pmf a else 0 := by
  unfold ProbDist.map
  dsimp only
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> rfl

theorem ent_map [DecidableEq β] (P : ProbDist α) (f : α → β) :
    shannonEntropy (P.map f) = -∑ a, P.pmf a * log2 ((P.map f).pmf (f a)) := by
  have h1 : shannonEntropy (P.map f) =
      -∑ b, (P.map f).pmf b * log2 ((P.map f).pmf b) := by
    unfold shannonEntropy
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [negPLogP_eq ((P.map f).nonneg b)]; ring
  rw [h1]
  congr 1
  have h2 : ∀ b, (P.map f).pmf b * log2 ((P.map f).pmf b) =
      ∑ a, if f a = b then P.pmf a * log2 ((P.map f).pmf (f a)) else 0 := by
    intro b
    nth_rewrite 1 [map_pmf P f b]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rw [h]
    · simp
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

theorem map_pmf_comp_inj [DecidableEq β] [DecidableEq γ] (P : ProbDist α) (f : α → β)
    (g : β → γ) (hg : Function.Injective g) (a : α) :
    (P.map (fun x => g (f x))).pmf (g (f a)) = (P.map f).pmf (f a) := by
  rw [map_pmf, map_pmf]
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [hg.eq_iff]

theorem ent_map_comp_inj (P : ProbDist α) (f : α → β) (g : β → γ)
    (hg : Function.Injective g) :
    shannonEntropy (P.map (fun x => g (f x))) = shannonEntropy (P.map f) := by
  classical
  rw [ent_map, ent_map]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_pmf_comp_inj P f g hg a]

theorem map_pmf_inj [DecidableEq β] (P : ProbDist α) (f : α → β) (hf : Function.Injective f)
    (a : α) : (P.map f).pmf (f a) = P.pmf a := by
  rw [map_pmf]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hf.ne hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem fst_map_pmf (P : ProbDist α) (f : α → β × γ) (b : β) :
    (P.map f).fst.pmf b = (P.map (fun a => (f a).1)).pmf b := by
  classical
  unfold ProbDist.fst
  dsimp only
  simp_rw [map_pmf]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : (f a).1 = b
  · rw [if_pos h, Finset.sum_eq_single (f a).2]
    · rw [if_pos (by rw [← h])]
    · intro c _ hc
      rw [if_neg]
      intro he
      exact hc (by rw [he])
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg]
    intro he
    exact h (by rw [he])

theorem snd_map_pmf (P : ProbDist α) (f : α → β × γ) (c : γ) :
    (P.map f).snd.pmf c = (P.map (fun a => (f a).2)).pmf c := by
  classical
  unfold ProbDist.snd
  dsimp only
  simp_rw [map_pmf]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : (f a).2 = c
  · rw [if_pos h, Finset.sum_eq_single (f a).1]
    · rw [if_pos (by rw [← h])]
    · intro b _ hb
      rw [if_neg]
      intro he
      exact hb (by rw [he])
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    intro he
    exact h (by rw [he])

theorem map_map_pmf (P : ProbDist α) (f : α → β) (g : β → γ) (c : γ) :
    ((P.map f).map g).pmf c = (P.map (fun a => g (f a))).pmf c := by
  rw [InfoTheory.Bridge.map_comp_eq]
  rfl

end General

end InfoTheory.Solutions.PrimitiveRelayChannelBscSupport
