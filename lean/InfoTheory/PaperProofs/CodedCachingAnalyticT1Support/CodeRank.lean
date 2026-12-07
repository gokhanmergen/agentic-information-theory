import InfoTheory.PaperProofs.CodedCachingAnalyticT1Support.Symmetry
import InfoTheory.Known.EntropyRegion
import InfoTheory.Known.Entropy
import InfoTheory.Bridge.CoverThomas
import InfoTheory.Known.Certificates.CodedCachingExactTradeoff

/-! Associate a normalized Shannon polymatroid to a finite zero-error code. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.CodedCachingAnalyticT1

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.MapEntropy
open InfoTheory.Known.Certificates.CodedCachingExactTradeoff
open InfoTheory.PaperProofs.RegeneratingCodesMbrFacet

private theorem map_pmf {α β : Type} [Fintype α] [Fintype β] (P : ProbDist α)
    (f : α → β) (b : β) : (P.map f).pmf b = ∑ a, @ite ℝ (f a = b) (Classical.propDecidable _) (P.pmf a) 0 := rfl

private theorem uniform_map_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    [Nonempty β] (e : α ≃ β) : (ProbDist.uniform : ProbDist α).map e = ProbDist.uniform := by
  classical
  cases he : (ProbDist.uniform : ProbDist α).map e with
  | mk f hf hg =>
    cases hU : (ProbDist.uniform : ProbDist β) with
    | mk g hg₁ hg₂ =>
      congr 1
      funext b
      change (ProbDist.mk f hf hg).pmf b = (ProbDist.mk g hg₁ hg₂).pmf b
      rw [← he, ← hU, map_pmf, sum_eq_single (e.symm b)]
      · simp [ProbDist.uniform, Fintype.card_congr e]
      · intro a _ ha
        simp [show e a ≠ b from fun hh => ha (e.eq_symm_apply.mpr hh)]
      · simp

private theorem uniform_map_fst {α β : Type} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] :
    (ProbDist.uniform : ProbDist (α × β)).map Prod.fst = ProbDist.uniform := by
  classical
  cases he : (ProbDist.uniform : ProbDist (α × β)).map Prod.fst with
  | mk f hf hg =>
    cases hU : (ProbDist.uniform : ProbDist α) with
    | mk g hg₁ hg₂ =>
      congr 1
      funext a
      change (ProbDist.mk f hf hg).pmf a = (ProbDist.mk g hg₁ hg₂).pmf a
      rw [← he, ← hU, map_pmf, Fintype.sum_prod_type, sum_eq_single a]
      · have h : (Fintype.card β : ℝ) ≠ 0 := by positivity
        simp [ProbDist.uniform, Fintype.card_prod, h]
      · intro a' _ ha'
        simp [ha']
      · simp

private theorem uniform_map_restrict {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [Nonempty V]
    (A : Finset ι) :
    (ProbDist.uniform : ProbDist (ι → V)).map (fun w (i : A) => w i) = ProbDist.uniform := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ A) (fun _ => V)
  calc
    _ = ((ProbDist.uniform : ProbDist (ι → V)).map e).map Prod.fst := by
      rw [map_comp_eq]; rfl
    _ = _ := by rw [uniform_map_equiv, uniform_map_fst]

variable {Ω L V : Type} [Fintype Ω] [Fintype V] [DecidableEq L]

private def observe (v : Ω → L → V) (A : Finset L) (w : Ω) (i : A) : V := v w i

private theorem observe_eq (v : Ω → L → V) (A : Finset L) (w z : Ω) :
    observe v A w = observe v A z ↔ ∀ i ∈ A, v w i = v z i := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    funext i
    exact h i i.2

private noncomputable def entropyRank (P : ProbDist Ω) (v : Ω → L → V)
    (F : ℝ) (hF : 0 ≤ F) : Rank L where
  value A := shannonEntropy (P.map (observe v A)) / F
  empty := by
    rw [entropy_map_eq_zero_of_const]
    · simp
    · intro w z
      simp [observe_eq]
  mono _ _ h := div_le_div_of_nonneg_right
    (entropy_map_le_of_factor P (fun w z e =>
      (observe_eq v _ w z).2 (fun i hi => (observe_eq v _ w z).1 e i (h hi)))) hF
  submod A B := by
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hF
    have hc := entropy_submod_triple P (observe v A) (observe v B) (observe v (A ∩ B))
    have eu : shannonEntropy (P.map (fun w => (observe v A w, observe v B w,
        observe v (A ∩ B) w))) = shannonEntropy (P.map (observe v (A ∪ B))) := by
      apply entropy_map_eq_of_ker
      intro w z
      simp only [Prod.mk.injEq, observe_eq, mem_union, mem_inter]
      constructor
      · intro h
        exact ⟨fun i hi => h i (.inl hi), fun i hi => h i (.inr hi), fun i hi => h i (.inl hi.1)⟩
      · rintro ⟨ha, hb, -⟩ i (hi | hi)
        exacts [ha i hi, hb i hi]
    have eA : shannonEntropy (P.map (fun w => (observe v A w, observe v (A ∩ B) w))) =
        shannonEntropy (P.map (observe v A)) := by
      apply entropy_map_eq_of_ker
      intro w z
      simp only [Prod.mk.injEq, observe_eq, mem_inter]
      tauto
    have eB : shannonEntropy (P.map (fun w => (observe v B w, observe v (A ∩ B) w))) =
        shannonEntropy (P.map (observe v B)) := by
      apply entropy_map_eq_of_ker
      intro w z
      simp only [Prod.mk.injEq, observe_eq, mem_inter]
      tauto
    rwa [eu, eA, eB] at hc

variable {N K F C B : ℕ}
private abbrev Library (N F : ℕ) := Fin N → Fin F → Bool
private abbrev Value (F C B : ℕ) := (Fin F → Bool) ⊕ (Fin C ⊕ Fin B)

private def codeValue (place : Fin K → Library N F → Fin C)
    (deliver : Demand N K → Library N F → Fin B) (w : Library N F) :
    Label N K → Value F C B
  | .inl i => .inl (w i)
  | .inr (.inl i) => .inr (.inl (place i w))
  | .inr (.inr d) => .inr (.inr (deliver d w))

private theorem file_entropy (A : Finset (Fin N)) :
    shannonEntropy ((ProbDist.uniform : ProbDist (Library N F)).map
      (fun w (i : A) => w i)) = (A.card : ℝ) * F := by
  rw [uniform_map_restrict, shannonEntropy_uniform]
  simp [log2_pow', (show log2 2 = 1 by simpa only [pow_one, Nat.cast_one] using log2_two_pow 1), mul_comm]

noncomputable def code_to_rank {M R : ℝ} (hF : 0 < F) (hC : 0 < C) (hB : 0 < B)
    (place : Fin K → Library N F → Fin C) (deliver : Demand N K → Library N F → Fin B)
    (dec : Fin K → Demand N K → Fin C → Fin B → Fin F → Bool)
    (hdec : ∀ d w i, dec i d (place i w) (deliver d w) = w (d i))
    (hM : log2 (C : ℝ) ≤ M * F) (hR : log2 (B : ℝ) ≤ R * F) :
    CachingRank N K M R := by
  classical
  let P : ProbDist (Library N F) := ProbDist.uniform
  let v := codeValue place deliver
  have hF' : 0 < (F : ℝ) := by exact_mod_cast hF
  refine ⟨entropyRank P v F hF'.le, ?_, ?_, ?_, ?_, ?_⟩
  · intro A
    change shannonEntropy (P.map (observe v (A.image file))) / F = _
    have e : shannonEntropy (P.map (observe v (A.image file))) =
        shannonEntropy (P.map (fun w (i : A) => w i)) := by
      apply entropy_map_eq_of_ker
      intro w z
      simp only [observe_eq, forall_mem_image]
      constructor
      · intro h i hi
        simpa [v, file, codeValue] using congrFun h ⟨i, hi⟩
      · intro h
        funext i
        simpa [v, file, codeValue] using h i.2
    rw [e, file_entropy]
    exact mul_div_cancel_right₀ _ hF'.ne'
  · intro i
    letI : Nonempty (Fin C) := ⟨⟨0, hC⟩⟩
    change shannonEntropy (P.map (observe v {cache i})) / F ≤ M
    apply (div_le_iff₀ hF').2
    refine le_trans (entropy_map_le_of_factor P (f := place i) ?_) ?_
    · intro w z h
      simpa [observe_eq, v, cache, codeValue] using h
    · exact (shannonEntropy_le_log2_card (P.map (place i))).trans (by simpa using hM)
  · intro d
    letI : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
    change shannonEntropy (P.map (observe v {broadcast d})) / F ≤ R
    apply (div_le_iff₀ hF').2
    refine le_trans (entropy_map_le_of_factor P (f := deliver d) ?_) ?_
    · intro w z h
      simpa [observe_eq, v, broadcast, codeValue] using h
    · exact (shannonEntropy_le_log2_card (P.map (deliver d))).trans (by simpa using hR)
  · intro d i
    apply sub_eq_zero.mpr
    change shannonEntropy (P.map (observe v ({file (d i)} ∪ {cache i, broadcast d}))) / F =
      shannonEntropy (P.map (observe v {cache i, broadcast d})) / F
    congr 1
    apply entropy_map_eq_of_ker
    intro w z
    simp only [observe_eq, mem_union, mem_singleton, mem_insert, forall_eq_or_imp, forall_eq]
    have hh : place i w = place i z → deliver d w = deliver d z → w (d i) = z (d i) := by
      intro hp hd
      rw [← hdec d w i, ← hdec d z i, hp, hd]
    simp only [v, cache, broadcast, file, codeValue, Sum.inl.injEq, Sum.inr.injEq]
    tauto
  · intro A
    change shannonEntropy (P.map (observe v A)) / F ≤ N
    apply (div_le_iff₀ hF').2
    have he := entropy_map_le_of_factor P (g := observe v A) (f := id)
      (fun w z he => congrArg (observe v A) he)
    have hid : P.map id = P := by
      unfold ProbDist.map
      cases P
      congr
      funext z
      simp
    rw [hid, shannonEntropy_uniform] at he
    exact he.trans (by simp [log2_pow', (show log2 2 = 1 by simpa only [pow_one, Nat.cast_one] using log2_two_pow 1), mul_comm])

end InfoTheory.PaperProofs.CodedCachingAnalyticT1
