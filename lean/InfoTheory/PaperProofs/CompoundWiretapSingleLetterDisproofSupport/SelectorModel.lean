import InfoTheory.Solutions.WiretapChannelCompoundSecrecy
import InfoTheory.Known.Certificates.BroadcastChannel

/-! Probability laws for the fixed-state selector channel and its product channel. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.WiretapChannelCompoundSecrecy (map_pmf_of_injective)

namespace InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof

open InfoTheory.Solutions.WiretapChannelCompoundSecrecy (selectorChannel pairCode coord bob)

theorem selector_dist_ext {A : Type*} [Fintype A] {P Q : ProbDist A}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

theorem selector_coord_pair (a b : Fin 2) (s : Fin 2) :
    coord (pairCode (a,b)) s = if s = 0 then a else b := by
  unfold coord
  simp

@[simp] theorem selector_bob_tag (x : Fin 4) (j : Fin 2) :
    (pairCode.symm (bob x j)).1 = j := by
  simp [bob]

@[simp] theorem selector_bob_payload (x : Fin 4) (j : Fin 2) :
    (pairCode.symm (bob x j)).2 = coord x j := by
  simp [bob]

private theorem selector_row (s : Fin 2) (x : Fin 4) (out : Fin 4 × Fin 2) :
    (selectorChannel s).trans x out =
      if (bob x (pairCode.symm out.1).1, coord x s) = out then (1:ℝ)/2 else 0 := by
  classical
  change (ProbDist.uniform.map (fun j : Fin 2 => (bob x j,coord x s))).pmf out = _
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single (pairCode.symm out.1).1]
  · split_ifs <;> rfl
  · intro j _ hj
    refine ite_eq_right fun he => hj ?_
    simpa using congrArg (fun p : Fin 4 × Fin 2 => (pairCode.symm p.1).1) he
  · simp

/-- The output of a block when its selector word is fixed. -/
def selectorOutput {n : ℕ} (s : Fin 2) (x : Fin n → Fin 4) (tags : Fin n → Fin 2) :
    Fin n → Fin 4 × Fin 2 := fun i => (bob (x i) (tags i),coord (x i) s)

theorem selector_uniform_word (n : ℕ) (j : Fin n → Fin 2) :
    (ProbDist.uniform : ProbDist (Fin n → Fin 2)).pmf j = ((1:ℝ)/2)^n := by
  change (1:ℝ)/Fintype.card (Fin n → Fin 2) = _
  simp [one_div, inv_pow]

private theorem selector_power_row {n : ℕ} (s : Fin 2) (x : Fin n → Fin 4)
    (y : Fin n → Fin 4 × Fin 2) :
    ((selectorChannel s).power n).trans x y =
      if selectorOutput s x (fun i => (pairCode.symm (y i).1).1) = y
      then ((1:ℝ)/2)^n else 0 := by
  classical
  change (∏ i : Fin n, (selectorChannel s).trans (x i) (y i)) = _
  simp_rw [selector_row]
  by_cases h : selectorOutput s x (fun i => (pairCode.symm (y i).1).1) = y
  · simp [h, show ∀ i, (bob (x i) (pairCode.symm (y i).1).1,coord (x i) s) = y i
        from fun i => congrFun h i]
  · obtain ⟨i,hi⟩ : ∃ i, (bob (x i) (pairCode.symm (y i).1).1,coord (x i) s) ≠ y i := by
      by_contra! hall
      exact h (funext hall)
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- An arbitrary common prefix law followed by independent fair tags and the selector. -/
noncomputable def selectorTrial {n : ℕ} {V : Type*} [Fintype V]
    (P : ProbDist (V × (Fin n → Fin 4))) (s : Fin 2) :
    ProbDist (V × (Fin n → Fin 4) × (Fin n → Fin 4 × Fin 2)) :=
  (P.prod ProbDist.uniform).map (fun t => (t.1.1,t.1.2,selectorOutput s t.1.2 t.2))

/-- The explicit independent-tag experiment has the exact physical product law. -/
theorem selectorTrial_pmf {n : ℕ} {V : Type*} [Fintype V]
    (P : ProbDist (V × (Fin n → Fin 4))) (s : Fin 2)
    (t : V × (Fin n → Fin 4) × (Fin n → Fin 4 × Fin 2)) :
    (selectorTrial P s).pmf t = P.pmf (t.1,t.2.1) *
      ((selectorChannel s).power n).trans t.2.1 t.2.2 := by
  classical
  obtain ⟨v,x,y⟩ := t
  rw [selector_power_row]
  let j : Fin n → Fin 2 := fun i => (pairCode.symm (y i).1).1
  let f := fun (a : (V × (Fin n → Fin 4)) × (Fin n → Fin 2)) =>
    (a.1.1,a.1.2,selectorOutput s a.1.2 a.2)
  have htags (a : (V × (Fin n → Fin 4)) × (Fin n → Fin 2)) (t : f a = (v,x,y)) :
      a.2 = j := by
    funext i
    have h := congrArg (fun q : V × (Fin n → Fin 4) × (Fin n → Fin 4 × Fin 2) =>
        (pairCode.symm (q.2.2 i).1).1) t
    simpa [f,selectorOutput,j] using h
  simp only [selectorTrial,ProbDist.map,ProbDist.prod]
  rw [Finset.sum_eq_single ((v,x),j)]
  · rw [selector_uniform_word]
    by_cases h : selectorOutput s x j = y <;> simp [j] at h ⊢ <;> simp [h]
  · intro a _ ha
    apply ite_eq_right
    intro h
    apply ha
    have h' : f a = (v,x,y) := h
    exact Prod.ext (congrArg (fun q : V × (Fin n → Fin 4) × (Fin n → Fin 4 × Fin 2) =>
      (q.1,q.2.1)) h') (htags a h')
  · simp

/-- Marginalizing functions on two independent coordinates preserves their product law. -/
theorem selector_prod_map {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (P : ProbDist A) (Q : ProbDist B) (f : A → C) (g : B → D) :
    (P.prod Q).map (fun p => (f p.1,g p.2)) = (P.map f).prod (Q.map g) := by
  classical
  apply selector_dist_ext
  intro c
  obtain ⟨x,y⟩ := c
  simp only [ProbDist.map,ProbDist.prod,Fintype.sum_prod_type,Prod.mk.injEq,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hf : f a = x <;> by_cases hg : g b = y <;> simp [hf,hg]

theorem selector_map_id {A : Type*} [Fintype A] (P : ProbDist A) : P.map id = P :=
  InfoTheory.Known.Certificates.BroadcastChannel.map_id_eq P

/-- A coordinate of the uniform tag word is fair. -/
theorem selector_uniform_tag {n : ℕ} (i : Fin n) :
    (ProbDist.uniform : ProbDist (Fin n → Fin 2)).map (fun t => t i) = ProbDist.uniform := by
  classical
  apply selector_dist_ext
  intro j
  have hcard : Fintype.card {t : Fin n → Fin 2 // t i = j} * 2 = 2^n := by
    let swap : (Fin 2 × {t : Fin n → Fin 2 // t i = j}) ≃ (Fin n → Fin 2) :=
      { toFun := fun p => Function.update p.2.1 i p.1
        invFun := fun t => (t i,⟨Function.update t i j,by simp⟩)
        left_inv := by
          rintro ⟨b,⟨t,ht⟩⟩
          simp only [Function.update_self]
          congr 1
          apply Subtype.ext
          funext k
          by_cases h : k = i
          · subst k; simp [ht]
          · simp [Function.update_of_ne h]
        right_inv := by
          intro t
          funext k
          by_cases h : k = i
          · subst k; simp
          · simp [Function.update_of_ne h] }
    have hc := Fintype.card_congr swap
    simpa [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Nat.mul_comm] using hc
  simp only [ProbDist.map]
  have hreal : (ProbDist.uniform : ProbDist (Fin 2)).pmf j = (1:ℝ)/2 := rfl
  rw [hreal]
  have hc : ((Fintype.card {t : Fin n → Fin 2 // t i = j} : ℕ) : ℝ) * 2 = (2:ℝ)^n := by
    exact_mod_cast hcard
  simp_rw [selector_uniform_word]
  rw [← Finset.sum_filter, Finset.sum_const, ← Fintype.card_subtype]
  simp only [nsmul_eq_mul, div_pow, one_pow]
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).2
  field_simp
  nlinarith only [hc]

end InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof
