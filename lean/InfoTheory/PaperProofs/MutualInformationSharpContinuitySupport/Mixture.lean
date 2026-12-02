import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.Basic

/-!
# Mixture (flag) decomposition of conditional mutual information

For a split `P = M + A` of a distribution into nonnegative parts, attach a binary flag `E`
(`E = 1` on the `A` part). Then

  `|I(X;Y|Z)_P - (J(M) + J(A))| ≤ h(∑ A)`,

where `J` is the unnormalized CMI functional (`J(M) + J(A) = I(X;Y|Z,E)`). This is the
chain-rule step of the paper's maximal-coupling proof of the general upper bound
(Theorem 2, eqs. (coupling-step1)/(coupling-step2)).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

section Flag

variable {α : Type*} [Fintype α]

/-- Flagged joint law: `R(a, true) = A a`, `R(a, false) = M a`. -/
noncomputable def flagDist (M A : α → ℝ) (hM : ∀ a, 0 ≤ M a) (hA : ∀ a, 0 ≤ A a)
    (hsum : ∑ a, M a + ∑ a, A a = 1) : ProbDist (α × Bool) where
  pmf := fun ω => if ω.2 then A ω.1 else M ω.1
  nonneg := fun ω => by split_ifs; exact hA _; exact hM _
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [Finset.sum_add_distrib]; linarith

variable {M A : α → ℝ} {hM : ∀ a, 0 ≤ M a} {hA : ∀ a, 0 ≤ A a}
  {hsum : ∑ a, M a + ∑ a, A a = 1}

lemma flag_pair_pmf {T : Type*} [Fintype T] (g : α → T) (t : T) (b : Bool) :
    ((flagDist M A hM hA hsum).map (fun ω => (g ω.1, ω.2))).pmf (t, b) =
      push (fun a => if b then A a else M a) g t := by
  classical
  rw [map_pmf_eq_push]
  unfold push
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]
  cases b <;> by_cases h : g a = t <;> simp [h, flagDist]

lemma flag_single_pmf {T : Type*} [Fintype T] (g : α → T) (t : T) :
    ((flagDist M A hM hA hsum).map (fun ω => g ω.1)).pmf t =
      push (fun a => M a + A a) g t := by
  classical
  rw [map_pmf_eq_push]
  unfold push
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]
  by_cases h : g a = t <;> simp [h, flagDist, add_comm]

lemma Hf_flag_pair {T : Type*} [Fintype T] (g : α → T) :
    Hf (flagDist M A hM hA hsum) (fun ω => (g ω.1, ω.2)) = Sent A g + Sent M g := by
  unfold Hf shannonEntropy Sent
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_bool, flag_pair_pmf, flag_pair_pmf]
  simp

lemma Hf_flag_single {T : Type*} [Fintype T] (g : α → T) :
    Hf (flagDist M A hM hA hsum) (fun ω => g ω.1) = Sent (fun a => M a + A a) g := by
  unfold Hf shannonEntropy Sent
  simp_rw [flag_single_pmf]

lemma Hf_flag_snd :
    Hf (flagDist M A hM hA hsum) (fun ω => ω.2) = binaryEntropy (∑ a, A a) := by
  have h := Hf_flag_pair (M := M) (A := A) (hM := hM) (hA := hA) (hsum := hsum)
    (fun _ : α => ())
  have e : Hf (flagDist M A hM hA hsum) (fun ω => ω.2) =
      Hf (flagDist M A hM hA hsum) (fun ω => ((fun _ : α => ()) ω.1, ω.2)) :=
    Hf_eq_of_factor _ _ _ (fun p => p.2) (fun b => ((), b)) (fun _ => rfl) (fun _ => rfl)
  rw [e, h]
  unfold Sent binaryEntropy
  have hpA : push A (fun _ : α => ()) () = ∑ a, A a := by simp [push]
  have hpM : push M (fun _ : α => ()) () = ∑ a, M a := by simp [push]
  simp only [Fintype.univ_punit, Finset.sum_singleton, hpA, hpM]
  have : ∑ a, M a = 1 - ∑ a, A a := by linarith
  rw [this]

end Flag

section Gap

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- The chain-rule estimate `|I(X;Y|Z) - I(X;Y|Z,E)| ≤ H(E)` for a joint law of
`((X, Y, Z), E)`. -/
lemma cmi_flag_gap (R : ProbDist ((α × β × γ) × Bool)) :
    |condMutualInfo (R.map Prod.fst) -
        (Hf R (fun ω => (pXZ ω.1, ω.2)) + Hf R (fun ω => (pYZ ω.1, ω.2)) -
          Hf R (fun ω => (ω.1, ω.2)) - Hf R (fun ω => (pZ ω.1, ω.2)))| ≤
      Hf R (fun ω => ω.2) := by
  have hcmi : condMutualInfo (R.map Prod.fst) =
      Hf R (fun ω => pXZ ω.1) + Hf R (fun ω => pYZ ω.1) - Hf R (fun ω => ω.1) -
        Hf R (fun ω => pZ ω.1) := by
    unfold condMutualInfo
    simp only [map_comp_eq]
    rfl
  rw [hcmi]
  -- abbreviations
  set E : (α × β × γ) × Bool → Bool := fun ω => ω.2
  -- (1) H(E|XYZ) ≤ H(E|YZ)
  have s1 := Hf_submod R E (fun ω => ω.1.1) (fun ω => pYZ ω.1)
  have i1a : Hf R (fun ω => (E ω, ω.1.1, pYZ ω.1)) = Hf R (fun ω => (ω.1, ω.2)) :=
    Hf_eq_of_factor R _ _ (fun p => (p.2, p.1.1, p.1.2.1, p.1.2.2))
      (fun q => ((q.2.1, q.2.2.1, q.2.2.2), q.1)) (fun _ => rfl) (fun _ => rfl)
  have i1b : Hf R (fun ω => (E ω, pYZ ω.1)) = Hf R (fun ω => (pYZ ω.1, ω.2)) :=
    Hf_eq_of_factor R _ _ (fun p => (p.2, p.1)) (fun q => (q.2, q.1)) (fun _ => rfl)
      (fun _ => rfl)
  have i1c : Hf R (fun ω => (ω.1.1, pYZ ω.1)) = Hf R (fun ω => ω.1) :=
    Hf_eq_of_factor R _ _ id id (fun _ => rfl) (fun _ => rfl)
  -- (4) H(E|XZ) ≤ H(E|Z)
  have s4 := Hf_submod R E (fun ω => ω.1.1) (fun ω => pZ ω.1)
  have i4a : Hf R (fun ω => (E ω, ω.1.1, pZ ω.1)) = Hf R (fun ω => (pXZ ω.1, ω.2)) :=
    Hf_eq_of_factor R _ _ (fun p => (p.2, p.1.1, p.1.2)) (fun q => ((q.2.1, q.2.2), q.1))
      (fun _ => rfl) (fun _ => rfl)
  have i4b : Hf R (fun ω => (E ω, pZ ω.1)) = Hf R (fun ω => (pZ ω.1, ω.2)) :=
    Hf_eq_of_factor R _ _ (fun p => (p.2, p.1)) (fun q => (q.2, q.1)) (fun _ => rfl)
      (fun _ => rfl)
  have i4c : Hf R (fun ω => (ω.1.1, pZ ω.1)) = Hf R (fun ω => pXZ ω.1) :=
    Hf_eq_of_factor R _ _ id id (fun _ => rfl) (fun _ => rfl)
  -- monotonicity
  have m2 : Hf R (fun ω => pXZ ω.1) ≤ Hf R (fun ω => (pXZ ω.1, ω.2)) :=
    Hf_le_of_factor R _ _ Prod.fst (fun _ => rfl)
  have m5 : Hf R (fun ω => ω.1) ≤ Hf R (fun ω => (ω.1, ω.2)) :=
    Hf_le_of_factor R _ _ Prod.fst (fun _ => rfl)
  -- subadditivity
  have a3 := Hf_pair_le R (fun ω => pZ ω.1) E
  have a6 := Hf_pair_le R (fun ω => pYZ ω.1) E
  rw [i1a, i1b, i1c] at s1
  rw [i4a, i4b, i4c] at s4
  rw [abs_le]
  constructor <;> linarith

variable {M A : α × β × γ → ℝ}

/-- `|I(X;Y|Z)_{M+A} - (J(M) + J(A))| ≤ h(∑ A)` for a split of a distribution. -/
lemma cmi_split_gap (P : ProbDist (α × β × γ)) (hM : ∀ a, 0 ≤ M a) (hA : ∀ a, 0 ≤ A a)
    (hP : ∀ a, P.pmf a = M a + A a) :
    |condMutualInfo P - (Jcmi M + Jcmi A)| ≤ binaryEntropy (∑ a, A a) := by
  have hsum : ∑ a, M a + ∑ a, A a = 1 := by
    rw [← Finset.sum_add_distrib, ← P.sum_one]
    exact Finset.sum_congr rfl fun a _ => (hP a).symm
  set R := flagDist M A hM hA hsum
  have hfst : R.map Prod.fst = P := by
    refine probDist_ext fun a => ?_
    have := flag_single_pmf (M := M) (A := A) (hM := hM) (hA := hA) (hsum := hsum) id a
    rw [push_id] at this
    rw [hP a, ← this]
    rfl
  have hgap := cmi_flag_gap R
  rw [hfst] at hgap
  have e1 : Hf R (fun ω => (ω.1, ω.2)) = Hf R (fun ω => ((id : α × β × γ → α × β × γ) ω.1, ω.2)) :=
    rfl
  rw [e1, Hf_flag_pair, Hf_flag_pair, Hf_flag_pair, Hf_flag_pair, Hf_flag_snd] at hgap
  unfold Jcmi
  convert hgap using 2
  ring

end Gap

section JcmiBounds

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma Sent_zero {T : Type*} [Fintype T] (g : α → T) : Sent (fun _ : α => (0 : ℝ)) g = 0 := by
  unfold Sent push; simp [nplp_zero]

/-- Upper bounds `I(X;Y|Z) ≤ log₂|α|` and `I(X;Y|Z) ≤ log₂|β|`. -/
lemma condMutualInfo_le_log2_card_fst [Nonempty α] (P : ProbDist (α × β × γ)) :
    condMutualInfo P ≤ log2 (Fintype.card α : ℝ) := by
  have h1 := condEntropy_le_log2_card (P.map (fun t => (t.1, t.2.2)))
  have h2 : shannonEntropy (P.map (fun t => (t.2.1, t.2.2))) ≤ shannonEntropy P := by
    exact shannonEntropy_map_le _ P
  unfold condEntropy at h1
  rw [snd_eq_map_snd, map_comp_eq] at h1
  unfold condMutualInfo
  simp only
  have : (Prod.snd ∘ fun t : α × β × γ => (t.1, t.2.2)) = fun t => t.2.2 := rfl
  rw [this] at h1
  linarith

lemma condMutualInfo_swapXY (P : ProbDist (α × β × γ)) :
    condMutualInfo (P.map (fun t => (t.2.1, t.1, t.2.2))) = condMutualInfo P := by
  unfold condMutualInfo
  simp only [map_comp_eq]
  have e1 : shannonEntropy (P.map ((fun t : β × α × γ => (t.1, t.2.2)) ∘
      fun t : α × β × γ => (t.2.1, t.1, t.2.2))) = shannonEntropy (P.map fun t => (t.2.1, t.2.2)) :=
    rfl
  have e2 : shannonEntropy (P.map ((fun t : β × α × γ => (t.2.1, t.2.2)) ∘
      fun t : α × β × γ => (t.2.1, t.1, t.2.2))) = shannonEntropy (P.map fun t => (t.1, t.2.2)) :=
    rfl
  have e3 : shannonEntropy (P.map ((fun t : β × α × γ => t.2.2) ∘
      fun t : α × β × γ => (t.2.1, t.1, t.2.2))) = shannonEntropy (P.map fun t => t.2.2) :=
    rfl
  have e4 : shannonEntropy (P.map fun t : α × β × γ => (t.2.1, t.1, t.2.2)) = shannonEntropy P :=
    shannonEntropy_map_injective P (fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2))
  rw [e1, e2, e3, e4]
  ring

lemma condMutualInfo_le_log2_card_snd [Nonempty β] (P : ProbDist (α × β × γ)) :
    condMutualInfo P ≤ log2 (Fintype.card β : ℝ) := by
  rw [← condMutualInfo_swapXY]
  exact condMutualInfo_le_log2_card_fst _

/-- For a nonnegative weight `w` of total mass `s`, `0 ≤ J(w) ≤ s log₂|α|` (and `≤ s log₂|β|`). -/
lemma Jcmi_bounds {w : α × β × γ → ℝ} (hw : ∀ a, 0 ≤ w a) :
    0 ≤ Jcmi w ∧ (Nonempty α → Jcmi w ≤ (∑ a, w a) * log2 (Fintype.card α : ℝ)) ∧
      (Nonempty β → Jcmi w ≤ (∑ a, w a) * log2 (Fintype.card β : ℝ)) := by
  set s := ∑ a, w a with hs
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun a _ => hw a : 0 ≤ s) with h0 | hpos
  · have hw0 : ∀ a, w a = 0 := fun a =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hw a)).mp h0.symm a (Finset.mem_univ a)
    have : w = fun _ => 0 := funext hw0
    have hJ : Jcmi w = 0 := by
      rw [this]; unfold Jcmi; simp only [Sent_zero]; ring
    have hs0 : s = 0 := h0.symm
    simp [hJ, hs0]
  · let Pn : ProbDist (α × β × γ) :=
      { pmf := fun a => w a / s
        nonneg := fun a => div_nonneg (hw a) hpos.le
        sum_one := by rw [← Finset.sum_div, ← hs, div_self hpos.ne'] }
    have hJ : Jcmi w = s * condMutualInfo Pn := by
      rw [condMutualInfo_eq_Jcmi, ← Jcmi_smul hpos.le Pn.nonneg]
      congr 1
      funext a
      change w a = s * (w a / s)
      have hs' : s ≠ 0 := hpos.ne'
      field_simp
    refine ⟨?_, fun _ => ?_, fun _ => ?_⟩
    · rw [hJ]; exact mul_nonneg hpos.le (condMutualInfo_nonneg Pn)
    · rw [hJ]; exact mul_le_mul_of_nonneg_left (condMutualInfo_le_log2_card_fst Pn) hpos.le
    · rw [hJ]; exact mul_le_mul_of_nonneg_left (condMutualInfo_le_log2_card_snd Pn) hpos.le

end JcmiBounds

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
