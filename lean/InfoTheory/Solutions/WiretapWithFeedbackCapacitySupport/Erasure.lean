import InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport.FiniteEntropy
import InfoTheory.Problems.WiretapWithFeedbackCapacity

open scoped BigOperators

namespace InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport

open Bridge Known.Operational

set_option maxRecDepth 2000
set_option maxHeartbeats 1000000

variable {Ω A B C D : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem Hc_rows [Nonempty A] (P : ProbDist Ω) (x : Ω → A) (c : Ω → C)
    (f : C → A → D) :
    Hc P (fun s => f (c s) (x s)) c =
      ∑ a, (P.map c).pmf a * shannonEntropy ((row (P.map (fun s => (c s, x s))) a).map (f a)) := by
  let S := P.map (fun s => (c s, x s))
  have hs := map_extend S.fst (row S) id f (fun a => (row S a).map (f a)) (fun _ => rfl)
  rw [extend_row, map_id', fst_map_pair, map_comp_eq] at hs
  have hg := condEntropy_extend (P.map c) (fun a => (row S a).map (f a))
  rw [← hs, map_comp_eq] at hg
  exact hg

theorem Hc_flag_card [Nonempty A] (P : ProbDist Ω) (x : Ω → A) (c : Ω → C)
    (keep : C → Bool) (a₀ : A) :
    Hc P (fun s => if keep (c s) then x s else a₀) c ≤
      (∑ a : C, if keep a then (P.map c).pmf a else 0) * log2 (Fintype.card A) := by
  rw [Hc_rows P x c (fun a x => if keep a then x else a₀), Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  cases h : keep a
  · simp [shannonEntropy_map_const]
  · simp only [ite_true]
    exact mul_le_mul_of_nonneg_left
      (shannonEntropy_le_log2_card ((row (P.map (fun s => (c s, x s))) a).map id))
      ((P.map c).nonneg a)

private theorem Hc_flag_independent [Nonempty A] (P : ProbDist Ω) (x : Ω → A) (c : Ω → C)
    (b : Ω → B) (N : ProbDist B) (h : P.map (fun s => ((c s, x s), b s)) =
      (P.map (fun s => (c s, x s))).prod N) (keep : B → Bool) (a₀ : A) :
    Hc P (fun s => (if keep (b s) then x s else a₀, b s)) c =
      shannonEntropy N + (∑ v : B, if keep v then N.pmf v else 0) * Hc P x c := by
  let S := P.map (fun s => (c s, x s))
  have hb : P.map (fun s => (c s, b s)) = S.fst.prod N := by
    have hm := congrArg (ProbDist.map (fun t : (C × A) × B => (t.1.1, id t.2))) h
    change ((P.map (fun s => ((c s, x s), b s))).map
      (fun t => (Prod.fst t.1, id t.2))) =
      (S.prod N).map (fun t => (Prod.fst t.1, id t.2)) at hm
    rw [map_comp_eq, map_prod', map_id', map_fst_eq_fst] at hm
    exact hm
  have hp : P.map (fun s => ((c s, b s), x s)) =
      extend (S.fst.prod N) (fun t => row S t.1) := by
    let e : ((C × A) × B) ≃ ((C × B) × A) :=
      ⟨fun t => ((t.1.1, t.2), t.1.2), fun t => ((t.1.1, t.2), t.1.2), fun _ => rfl, fun _ => rfl⟩
    rw [show (fun s => ((c s, b s), x s)) = e ∘ (fun s => ((c s, x s), b s)) from rfl,
      ← map_comp_eq, h]
    apply Known.Operational.probDist_eq_of_pmf
    rintro ⟨⟨a, v⟩, u⟩
    rw [map_equiv_pmf, extend_pmf]
    change S.pmf (a, u) * N.pmf v = (S.fst.pmf a * N.pmf v) * (row S a).pmf u
    rw [← extend_row S]
    simp only [extend_pmf, extend_fst]
    rw [extend_row]
    ring
  let F : C × B → ProbDist A := fun t => (row S t.1).map (if keep t.2 then id else fun _ => a₀)
  have hf : P.map (fun s => ((c s, b s), if keep (b s) then x s else a₀)) =
      extend (S.fst.prod N) F := by
    have he := map_extend (S.fst.prod N) (fun t => row S t.1) id
      (fun (t : C × B) a => if keep t.2 then a else a₀) F (fun t => by
        congr 1
        funext a
        cases ht : keep t.2 <;> simp [ht, id])
    rw [map_id', ← hp, map_comp_eq] at he
    exact he
  have hcond := condEntropy_extend (S.fst.prod N) F
  rw [← hf, map_comp_eq] at hcond
  have hkeep : (∑ t : C × B, (S.fst.prod N).pmf t * shannonEntropy (F t)) =
      (∑ v : B, if keep v then N.pmf v else 0) * Hc P x c := by
    rw [Hc_rows P x c (fun _ a => a), Fintype.sum_prod_type, Finset.sum_comm,
      Finset.sum_mul]
    rw [← fst_map_pair P c x]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change _ = (if keep v then N.pmf v else 0) *
      (S.fst.pmf a * shannonEntropy ((row S a).map id))
    cases hv : keep v
    · simp [F, hv, shannonEntropy_map_const]
    · simp [F, hv, ProbDist.prod]
      ring
  have hbH : Hc P b c = shannonEntropy N := by
    have hh := condEntropy_extend S.fst (fun _ => N)
    change condEntropy ((S.fst.prod N).map Prod.swap) = _ at hh
    rw [← hb, map_comp_eq, ← Finset.sum_mul, S.fst.sum_one, one_mul] at hh
    exact hh
  rw [Hc_chain, hbH]
  change condEntropy (P.map (fun s => (if keep (b s) then x s else a₀, (b s, c s)))) + _ = _
  have horder : Hc P (fun s => if keep (b s) then x s else a₀) (fun s => (b s, c s)) =
      Hc P (fun s => if keep (b s) then x s else a₀) (fun s => (c s, b s)) :=
    le_antisymm (Hc_drop P _ _ _ Prod.swap (fun _ _ => rfl))
      (Hc_drop P _ _ _ Prod.swap (fun _ _ => rfl))
  change Hc P (fun s => if keep (b s) then x s else a₀) (fun s => (b s,c s)) + _ = _
  rw [horder]
  have : Hc P (fun s => if keep (b s) then x s else a₀) (fun s => (c s, b s)) = _ := hcond
  rw [this, hkeep, add_comm]

abbrev Symbol := Fin 16
abbrev Output := Fin 17

def erase (x : Symbol) (b : Bool) : Output :=
  if b then 16 else x.castLE (by decide)

def flag (y : Output) : Bool := decide (y = 16)

def readSymbol (y : Output) : Symbol := ⟨y.val % 16, Nat.mod_lt _ (by decide)⟩

@[simp] theorem flag_erase (x : Symbol) (b : Bool) : flag (erase x b) = b := by
  cases b
  · have h : (x.castLE (by decide : 16 ≤ 17) : Output) ≠ 16 :=
      fun he => by
        have hval : x.val = 16 := congrArg Fin.val he
        exact (Nat.ne_of_lt x.isLt) hval
    simp [erase, flag, h]
  · simp [erase, flag]

@[simp] theorem read_erase (x : Symbol) : readSymbol (erase x false) = x := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt x.isLt

@[simp] theorem flag_erasure : flag (16 : Output) = true := by decide

@[simp] theorem erase_true (x : Symbol) : erase x true = 16 := rfl

@[simp] theorem read_erasure : readSymbol (16 : Output) = 0 := by decide

theorem log2_symbol : log2 (Fintype.card Symbol) = 4 := by
  rw [Fintype.card_fin, Nat.cast_ofNat, show (16 : ℝ) = 2 ^ 4 by norm_num, log2, Real.log_pow]
  field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  norm_num

theorem Hc_erase (P : ProbDist Ω) (x : Ω → Symbol) (c : Ω → C) (b : Ω → Bool)
    (h : P.map (fun s => ((c s, x s), b s)) = (P.map (fun s => (c s, x s))).prod fair) :
    Hc P (fun s => erase (x s) (b s)) c = 1 + Hc P x c / 2 := by
  have he : Hc P (fun s => erase (x s) (b s)) c =
      Hc P (fun s => (if !(b s) then x s else 0, b s)) c := by
    apply le_antisymm
    · exact Hc_le_of_fun P _ _ _ (fun t _ => erase t.1 t.2) fun s _ => by
        cases b s <;> simp [erase]
    · exact Hc_le_of_fun P _ _ _ (fun y _ => (readSymbol y, flag y)) fun s _ => by
        cases b s <;> simp [erase_true]
  rw [he, Hc_flag_independent P x c b fair h not 0, fair_entropy, Fintype.sum_bool]
  simp
  ring

theorem Hc_erase_pair (P : ProbDist Ω) (x : Ω → Symbol) (c : Ω → C) (b : Ω → Bool × Bool)
    (h : P.map (fun s => ((c s, x s), b s)) = (P.map (fun s => (c s, x s))).prod (fair.prod fair)) :
    Hc P (fun s => (erase (x s) (b s).1, erase (x s) (b s).2)) c =
      2 + (3 / 4) * Hc P x c := by
  let keep (t : Bool × Bool) := !(t.1 && t.2)
  have he : Hc P (fun s => (erase (x s) (b s).1, erase (x s) (b s).2)) c =
      Hc P (fun s => (if keep (b s) then x s else 0, b s)) c := by
    apply le_antisymm
    · exact Hc_le_of_fun P _ _ _ (fun t _ => (erase t.1 t.2.1, erase t.1 t.2.2)) fun s _ => by
        rcases h : b s with ⟨b₁,b₂⟩
        cases b₁ <;> cases b₂ <;> simp [keep, erase]
    · exact Hc_le_of_fun P _ _ _ (fun y _ =>
        (if flag y.1 then readSymbol y.2 else readSymbol y.1, flag y.1, flag y.2)) fun s _ => by
        rcases h : b s with ⟨b₁,b₂⟩
        cases b₁ <;> cases b₂ <;> simp [keep]
  rw [he, Hc_flag_independent P x c b (fair.prod fair) h keep 0, shannonEntropy_prod, fair_entropy]
  simp [Fintype.sum_prod_type, keep, ProbDist.prod]
  ring

def eraseBlock {n : ℕ} (x : Fin n → Symbol) (b : Mask n) : Fin n → Output :=
  fun i => erase (x i) (b i)

def flags {n : ℕ} (y : Fin n → Output) : Mask n := fun i => flag (y i)

@[simp] theorem flags_eraseBlock {n : ℕ} (x : Fin n → Symbol) (b : Mask n) :
    flags (eraseBlock x b) = b := by funext i; exact flag_erase _ _

/-- The 16-input wiretap channel with independently fair masks. -/
noncomputable def equalErasure : WiretapChannel Symbol Output Output := by
  classical
  let K (x : Symbol) : ProbDist (Output × Output) :=
    (fair.prod fair).map (fun b => (erase x b.1, erase x b.2))
  exact ⟨fun x => (K x).pmf, fun x => (K x).nonneg, fun x => (K x).sum_one⟩

theorem equalErasure_trans (x : Symbol) (y z : Output) :
    equalErasure.trans x (y, z) =
      if erase x (flag y) = y ∧ erase x (flag z) = z then 1 / 4 else 0 := by
  classical
  simp only [equalErasure, ProbDist.map]
  rw [Finset.sum_eq_single (flag y, flag z)]
  · simp [ProbDist.prod]; norm_num
  · intro b _ hb
    apply ite_eq_right
    intro he
    apply hb
    have h := congrArg (fun t : Output × Output => (flag t.1, flag t.2)) he
    simpa using h
  · simp

end InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport
