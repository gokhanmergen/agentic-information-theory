import InfoTheory.PaperProofs.CubicFeiSharpSupport.Polynomial

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def affine (c : Bit) (t : Cube ι) (x : Cube ι) : Bit := c + dot t x

lemma evaluate_small (c : Coeff ι) (hc : ∀ s, 1 < s.card → c s = 0) :
    evaluate c = affine (c ∅) (fun i => c {i}) := by
  classical
  funext x
  unfold evaluate affine dot
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset ι)), monomial_empty,mul_one,add_comm]
  have hsub : (Finset.univ : Finset ι).image (fun i => ({i} : Finset ι)) ⊆
      (Finset.univ : Finset (Finset ι)).erase ∅ := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    simp
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · simp [monomial]
    · intro i _ j _ h
      simpa using h
  · intro s hs hne
    have hcard : 1 < s.card := by
      by_contra! h
      have h₀ : 0 < s.card := Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hs))
      obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
      exact hne (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,hi.symm⟩)
    rw [hc _ hcard,zero_mul]

lemma degree_one_affine {F : Cube ι → Bit} (h : DegreeLE 1 F) :
    ∃ c t, F = affine c t := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨_,_,evaluate_small c hc⟩

lemma density_affine_of_ne_zero (c : Bit) {t : Cube ι} (ht : t ≠ 0) :
    density (affine c t) = 1/2 := by
  classical
  have h := avg_character t
  simp only [if_neg ht] at h
  have he := sign_avg (affine c t)
  unfold affine at he
  simp_rw [sign_add,avg_const_mul,h,mul_zero] at he
  change 0 = 1-2*density (affine c t) at he
  linarith only [he]

def reset (s : Finset ι) (x : Cube ι) : Cube ι := fun i => if i ∈ s then 0 else x i

lemma reset_after_flip {s : Finset ι} {i : ι} (hi : i ∈ s) (x : Cube ι) :
    reset s (flip x i) = reset s x := by
  funext j
  by_cases hj : j ∈ s
  · simp [reset,hj]
  · have hji : j ≠ i := fun h => hj (h.symm ▸ hi)
    simp [reset,hj,flip_apply_of_ne x hji]

lemma reset_union (s t : Finset ι) (x : Cube ι) : reset s (reset t x) = reset (s∪t) x := by
  funext i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [reset,hs,ht]

lemma monomial_reset (s t : Finset ι) (x : Cube ι) :
    monomial t (reset s x) = if Disjoint t s then monomial t x else 0 := by
  unfold monomial
  split_ifs with h
  · apply Finset.prod_congr rfl
    intro i hi
    exact if_neg (Finset.disjoint_left.mp h hi)
  · obtain ⟨i,ht,hs⟩ := Finset.not_disjoint_iff.mp h
    exact Finset.prod_eq_zero ht (if_pos hs)

lemma degree_reset {d : ℕ} {F : Cube ι → Bit} (hF : DegreeLE d F) (s : Finset ι) :
    DegreeLE d (fun x => F (reset s x)) := by
  obtain ⟨a,ha,rfl⟩ := hF
  refine ⟨fun t => if Disjoint t s then a t else 0, fun t ht => by simp [ha _ ht], ?_⟩
  funext x
  unfold evaluate
  apply Finset.sum_congr rfl
  intro t _
  rw [monomial_reset]
  by_cases h : Disjoint t s <;> simp [h]

lemma derivative_at_reset (F : Cube ι → Bit) (i : ι) (x : Cube ι) :
    derivative F i (reset {i} x) = derivative F i x := by
  rcases bit_cases (x i) with hx | hx
  · have h : reset {i} x = x := by
      funext j
      by_cases hj : j=i
      · subst j
        simp [reset,hx]
      · simp [reset,hj]
    rw [h]
  · have h : reset {i} x = flip x i := by
      funext j
      by_cases hj : j=i
      · subst j
        simp [reset,hx, show (1 : Bit)+1=0 by decide]
      · simp [reset,hj,flip_apply_of_ne x hj]
    rw [h]
    unfold derivative flip
    rw [add_assoc, cube_add_self, add_zero, add_comm]

lemma reconstruct_one (F : Cube ι → Bit) (i : ι) (x : Cube ι) :
    F x = F (reset {i} x) + x i * derivative F i (reset {i} x) := by
  rcases bit_cases (x i) with hx | hx
  · have h : reset {i} x = x := by
      funext j
      by_cases hj : j=i
      · subst j
        simp [reset,hx]
      · simp [reset,hj]
    simp [hx,h]
  · have h : reset {i} x = flip x i := by
      funext j
      by_cases hj : j=i
      · subst j
        simp [reset,hx, show (1 : Bit)+1=0 by decide]
      · simp [reset,hj,flip_apply_of_ne x hj]
    rw [hx,one_mul,derivative_at_reset,h,derivative, ← add_assoc, bit_add_self,zero_add]

lemma reset_flip_comm (s : Finset ι) {j : ι} (hj : j ∉ s) (x : Cube ι) :
    reset s (flip x j) = flip (reset s x) j := by
  funext i
  by_cases hi : i = j
  · subst i
    simp [reset,hj]
  · simp [reset,flip_apply_of_ne _ hi]

lemma derivative_reset (F : Cube ι → Bit) (s : Finset ι) {j : ι} (hj : j ∉ s) :
    derivative (fun x => F (reset s x)) j = fun x => derivative F j (reset s x) := by
  funext x
  rw [derivative,reset_flip_comm s hj,derivative]

lemma reconstruct_two (F : Cube ι → Bit) {i j : ι} (hij : i ≠ j) (x : Cube ι) :
    let v := reset {i,j} x
    F x = F v + x i * derivative F i v + x j * derivative F j v +
      (x i*x j)*derivative (derivative F i) j v := by
  dsimp only
  have he : reset {i} (reset {j} x) = reset {i,j} x := by rw [reset_union]; simp
  rw [reconstruct_one F i x]
  nth_rw 1 [reconstruct_one (fun z => F (reset {i} z)) j x]
  nth_rw 1 [reconstruct_one (fun z => derivative F i (reset {i} z)) j x]
  have hj : j ∉ ({i} : Finset ι) := by simpa using hij.symm
  simp only [derivative_reset F {i} hj, derivative_reset (derivative F i) {i} hj, he]
  ring

lemma pow_two_coeff_exists {Q : Cube ι → Bit} (hQ : DegreeLE 2 Q) :
    (DegreeLE 1 Q) ∨ ∃ i j : ι, i ≠ j ∧ derivative (derivative Q i) j = fun _ => 1 := by
  classical
  obtain ⟨c,hc,rfl⟩ := hQ
  by_cases h : ∀ s, 1 < s.card → c s = 0
  · exact Or.inl ⟨c,h,rfl⟩
  · push_neg at h
    obtain ⟨s,hs₁,hcS⟩ := h
    have hs₂ : s.card ≤ 2 := le_of_not_gt fun hn => hcS (hc s hn)
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp (by omega : s.card = 2)
    have h₁ : c {i,j} = 1 := (bit_cases _).resolve_left hcS
    refine Or.inr ⟨i,j,hij,?_⟩
    have hD := degree_zero_constant
      (degree_derivative (degree_derivative (F := evaluate c) ⟨c,hc,rfl⟩ i) j)
    obtain ⟨b,hb⟩ := hD
    rw [hb]
    rw [derivative_evaluate,derivative_evaluate, ← evaluate_const b] at hb
    have he := congrFun (evaluate_injective hb) ∅
    simp [derivativeCoeff,hij,hij.symm,h₁] at he
    rw [← he]

end InfoTheory.PaperProofs.CubicFeiSharp
