import InfoTheory.PaperProofs.CubicFeiSharpSupport.Fourier

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Coeff (ι : Type*) := Finset ι → Bit

def monomial (s : Finset ι) (x : Cube ι) : Bit := ∏ i ∈ s, x i

def evaluate (c : Coeff ι) (x : Cube ι) : Bit := ∑ s, c s * monomial s x

/-- Algebraic degree in the multilinear normal form over the two-element field. -/
def DegreeLE (d : ℕ) (F : Cube ι → Bit) : Prop :=
  ∃ c : Coeff ι, (∀ s, d < s.card → c s = 0) ∧ F = evaluate c

lemma monomial_empty (x : Cube ι) : monomial ∅ x = 1 := by simp [monomial]

lemma monomial_insert {i : ι} {s : Finset ι} (h : i ∉ s) (x : Cube ι) :
    monomial (insert i s) x = x i * monomial s x := Finset.prod_insert h

lemma monomial_union (s t : Finset ι) (x : Cube ι) :
    monomial (s∪t) x = monomial s x * monomial t x := by
  induction s using Finset.induction_on with
  | empty => simp [monomial]
  | insert i s hi ih =>
    rw [insert_union, monomial_insert hi]
    by_cases ht : i ∈ t
    · rw [insert_eq_of_mem (mem_union_right _ ht), ih]
      have hf : x i * monomial t x = monomial t x := by
        rw [← insert_erase ht, monomial_insert (notMem_erase _ _), ← mul_assoc, bit_mul_self]
      calc
        _ = monomial s x * (x i * monomial t x) := congrArg (monomial s x * ·) hf.symm
        _ = _ := by ring
    · rw [monomial_insert (by simp [hi,ht]), ih, mul_assoc]

def subsetInput (s : Finset ι) : Cube ι := fun i => if i ∈ s then 1 else 0

lemma monomial_subsetInput (s t : Finset ι) :
    monomial s (subsetInput t) = if s ⊆ t then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one fun i hi => if_pos (h hi)
  · obtain ⟨i,hi,hit⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hi (if_neg hit)

lemma evaluate_subsetInput (c : Coeff ι) (s : Finset ι) :
    evaluate c (subsetInput s) = ∑ t ∈ s.powerset, c t := by
  simp only [evaluate, monomial_subsetInput, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  congr 1
  ext t
  simp

/-- A multilinear coefficient array is determined by its values on the cube. -/
theorem evaluate_injective : Function.Injective (evaluate (ι := ι)) := by
  intro c d h
  funext s
  induction s using Finset.strongInduction with
  | H s ih =>
    have hs := congrFun h (subsetInput s)
    rw [evaluate_subsetInput, evaluate_subsetInput] at hs
    have hh : s ∈ s.powerset := mem_powerset.mpr (Subset.rfl)
    rw [← Finset.sum_erase_add _ _ hh, ← Finset.sum_erase_add _ _ hh] at hs
    have he : (∑ t ∈ s.powerset.erase s, c t) = ∑ t ∈ s.powerset.erase s, d t := by
      apply Finset.sum_congr rfl
      intro t ht
      apply ih t
      exact Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp (mem_of_mem_erase ht), ne_of_mem_erase ht⟩
    rw [he] at hs
    exact add_left_cancel hs

lemma evaluate_add (c d : Coeff ι) :
    evaluate (c+d) = fun x => evaluate c x + evaluate d x := by
  funext x
  simp [evaluate, add_mul, Finset.sum_add_distrib]

lemma evaluate_const (b : Bit) :
    evaluate (ι := ι) (fun s => if s = ∅ then b else 0) = fun _ => b := by
  funext x
  unfold evaluate
  rw [Finset.sum_eq_single ∅]
  · simp [monomial]
  · intro s _ hs
    simp [hs]
  · simp

lemma degree_add {d : ℕ} {F G : Cube ι → Bit} (hF : DegreeLE d F) (hG : DegreeLE d G) :
    DegreeLE d (fun x => F x+G x) := by
  obtain ⟨c,hc,rfl⟩ := hF
  obtain ⟨b,hb,rfl⟩ := hG
  exact ⟨c+b,fun s hs => by simp [hc s hs,hb s hs], (evaluate_add c b).symm⟩

lemma degree_mul {d e : ℕ} {F G : Cube ι → Bit} (hF : DegreeLE d F) (hG : DegreeLE e G) :
    DegreeLE (d+e) (fun x => F x*G x) := by
  classical
  obtain ⟨a,ha,rfl⟩ := hF
  obtain ⟨b,hb,rfl⟩ := hG
  let c (s : Finset ι) : Bit := ∑ p : Finset ι × Finset ι,
    if s = p.1 ∪ p.2 then a p.1 * b p.2 else 0
  refine ⟨c,?_ ,?_⟩
  · intro s hs
    apply Finset.sum_eq_zero
    intro p _
    split_ifs with he
    swap
    · rfl
    have hu := Finset.card_union_le (s := p.1) (t := p.2)
    rw [he] at hs
    by_cases hh : d < p.1.card
    · simp [ha _ hh]
    · have h' : e < p.2.card := by omega
      simp [hb _ h']
  · funext x
    unfold evaluate
    simp only [c,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type (fun p : Finset ι × Finset ι => (a p.1 * monomial p.1 x) * (b p.2 * monomial p.2 x))]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_eq_single (p.1∪p.2)]
    · simp [monomial_union, mul_assoc, mul_comm, mul_left_comm]
    · intro s _ hs
      simp [hs]
    · simp

def flip (x : Cube ι) (i : ι) : Cube ι := x + bitUnit i

def derivative (F : Cube ι → Bit) (i : ι) (x : Cube ι) : Bit := F (flip x i) + F x

@[simp] lemma flip_apply_self (x : Cube ι) (i : ι) : flip x i i = x i+1 := by simp [flip, bitUnit]

lemma flip_apply_of_ne (x : Cube ι) {i j : ι} (h : j ≠ i) : flip x i j = x j := by
  simp [flip, bitUnit, Pi.single_eq_of_ne h]

lemma derivative_monomial (s : Finset ι) (i : ι) (x : Cube ι) :
    derivative (monomial s) i x = if i ∈ s then monomial (s.erase i) x else 0 := by
  unfold derivative
  have he {t : Finset ι} (hi : i ∉ t) : monomial t (flip x i) = monomial t x := by
    apply Finset.prod_congr rfl
    intro j hj
    exact flip_apply_of_ne x (fun h => hi (h ▸ hj))
  split_ifs with hi
  · nth_rw 1 2 [← insert_erase hi]
    rw [monomial_insert (notMem_erase _ _), monomial_insert (notMem_erase _ _),
      he (notMem_erase _ _), flip_apply_self]
    rw [add_mul, one_mul]
    rw [add_comm (x i * monomial (s.erase i) x), add_assoc, bit_add_self, add_zero]
  · rw [he hi, bit_add_self]

def derivativeCoeff (c : Coeff ι) (i : ι) : Coeff ι := fun s =>
  if i ∈ s then 0 else c (insert i s)

theorem derivative_evaluate (c : Coeff ι) (i : ι) : derivative (evaluate c) i =
    evaluate (derivativeCoeff c i) := by
  funext x
  unfold derivative evaluate derivativeCoeff
  rw [← Finset.sum_add_distrib]
  simp_rw [← mul_add]
  have h (s : Finset ι) : monomial s (flip x i) + monomial s x =
      if i ∈ s then monomial (s.erase i) x else 0 := derivative_monomial s i x
  simp_rw [h, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have hIf (s : Finset ι) :
      (if i ∈ s then 0 else c (insert i s)) * monomial s x =
        if i ∉ s then c (insert i s) * monomial s x else 0 := by
    by_cases hi : i ∈ s <;> simp [hi]
  simp_rw [hIf]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun s _ => s.erase i) (fun s hs => by simp)
    (fun a ha b hb h => ?_) (fun t ht => ?_) (fun s hs => ?_)
  · have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    rw [← insert_erase ha', ← insert_erase hb', h]
  · have ht' := (mem_filter.mp ht).2
    exact ⟨insert i t, by simp, erase_insert ht'⟩
  · rw [insert_erase (mem_filter.mp hs).2]

lemma degree_derivative {d : ℕ} {F : Cube ι → Bit} (hF : DegreeLE (d+1) F) (i : ι) :
    DegreeLE d (derivative F i) := by
  obtain ⟨c,hc,rfl⟩ := hF
  refine ⟨derivativeCoeff c i, fun s hs => ?_, derivative_evaluate c i⟩
  unfold derivativeCoeff
  split_ifs with hi
  · rfl
  · exact hc _ (by rw [Finset.card_insert_of_notMem hi]; omega)

lemma degree_zero_constant {F : Cube ι → Bit} (h : DegreeLE 0 F) :
    ∃ b : Bit, F = fun _ => b := by
  obtain ⟨c,hc,rfl⟩ := h
  refine ⟨c ∅,funext fun x => ?_⟩
  unfold evaluate
  rw [Finset.sum_eq_single ∅]
  · simp [monomial]
  · intro s _ hs
    simp [hc _ (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs))]
  · simp

end InfoTheory.PaperProofs.CubicFeiSharp
