import InfoTheory.PaperProofs.CubicFeiSharpSupport.CubicPivot
import InfoTheory.PaperProofs.CubicFeiSharpSupport.Components

open scoped BigOperators

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Bits3 := Bit × Bit × Bit

def tripleProduct (v : Bits3) : Bit := v.1 * v.2.1 * v.2.2

private def countOne (b : Bit) : ℕ := if b = 1 then 1 else 0

private def realOne (b : Bit) : ℝ := if b = 1 then 1 else 0

private lemma translated_points (v u : Bits3) (r : Bit) (hu : u ≠ 0) :
    avg (fun t : Bits3 => realOne (tripleProduct (v+t) + tripleProduct (v+t+u) + r)) =
      1/4 + realOne r/2 := by
  have h : ∀ v u : Bits3, ∀ r : Bit, u ≠ 0 →
      (∑ t : Bits3, countOne (tripleProduct (v+t) + tripleProduct (v+t+u) + r)) =
        2 + 4 * countOne r := by decide
  have hc := congrArg (fun n : ℕ => (n : ℝ)) (h v u r hu)
  have hr (b : Bit) : (countOne b : ℝ) = realOne b := by
    by_cases hb : b=1 <;> simp [countOne,realOne,hb]
  push_cast at hc
  simp only [hr] at hc
  unfold avg
  rw [hc]
  norm_num [Fintype.card_prod, ZMod.card]
  ring

private lemma avg_three_translates (f : Cube ι → ℝ) (v : Bits3 → Cube ι) :
    avg f = avg (fun x => avg (fun t => f (x + v t))) := by
  rw [avg_comm]
  have h (t : Bits3) : avg (fun x => f (x + v t)) = avg f :=
    avg_equiv (Equiv.addRight (v t)) f
  simp_rw [h,avg_const]

/-- Shifting the selected point changes two of the eight pivot values.
The residual derivative complements this pattern on precisely its support. -/
theorem cubic_residual_density {F R : Cube ι → Bit} (a : Bits3 → Cube ι)
    (p : Cube ι → Bits3) (i : ι) (u : Bits3) (hu : u ≠ 0)
    (hShift : ∀ x, p (flip x i) = p x + u)
    (hPivots : ∀ x t, p (x + a t) = p x + t)
    (hR : ∀ x t, derivative R i (x + a t) = derivative R i x)
    (hF : ∀ x, F x = tripleProduct (p x) + R x) :
    density (derivative F i) = 1/4 + density (derivative R i)/2 := by
  change avg (fun x => realOne (derivative F i x)) = _
  rw [avg_three_translates _ a]
  have hAt (x : Cube ι) :
      avg (fun t => realOne (derivative F i (x+a t))) =
        1/4 + realOne (derivative R i x)/2 := by
    have hTerm (t : Bits3) : derivative F i (x+a t) =
        tripleProduct (p x+t) + tripleProduct (p x+t+u) + derivative R i x := by
      rw [derivative,hF,hF,hShift,hPivots,← hR x t]
      unfold derivative
      ac_rfl
    simp_rw [hTerm]
    exact translated_points (p x) u (derivative R i x) hu
  simp_rw [hAt,div_eq_mul_inv,mul_comm _ ((2:ℝ)⁻¹),avg_add,avg_const,avg_const_mul]
  rfl

lemma affine_flip_difference (c : Bit) (a : Cube ι) (i : ι) (x : Cube ι) :
    affine c a (flip x i) = affine c a x + a i := by
  change c + dot a (x+bitUnit i) = _
  rw [dot_add_right,dot_bitUnit]
  exact (add_assoc _ _ _).symm

lemma affine_reset_coefficient {s : Finset ι} {c : Bit} {a : Cube ι}
    (h : ∀ x, affine c a (reset s x) = affine c a x) {i : ι} (hi : i ∈ s) :
    a i = 0 := by
  have he := h (flip 0 i)
  rw [reset_after_flip hi, h, affine_flip_difference] at he
  exact (add_left_cancel (he.symm.trans (add_zero _).symm) : a i = 0)

def coordinateTriple (i j k : ι) (a b c : Cube ι) (α β γ : Bit) (x : Cube ι) :
    Bits3 := (x i + affine α a x,x j + affine β b x,x k + affine γ c x)

private def pivotTranslation (i j k : ι) (t : Bits3) : Cube ι :=
  t.1 • bitUnit i + t.2.1 • bitUnit j + t.2.2 • bitUnit k

private lemma pivot_translate_apply {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (t : Bits3) :
    pivotTranslation i j k t i = t.1 ∧ pivotTranslation i j k t j = t.2.1 ∧
      pivotTranslation i j k t k = t.2.2 := by
  simp [pivotTranslation,bitUnit,Pi.single_apply,hij,hij.symm,hik,hik.symm,hjk,hjk.symm]

private lemma pivot_translate_zero {i j k l : ι} (h : l ∉ ({i,j,k} : Finset ι)) (t : Bits3) :
    pivotTranslation i j k t l = 0 := by
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
  simp [pivotTranslation,bitUnit,Pi.single_apply,h.1,h.2.1,h.2.2]

private lemma dot_pivot_translate {i j k : ι} {a : Cube ι}
    (hi : a i = 0) (hj : a j = 0) (hk : a k = 0) (t : Bits3) :
    dot a (pivotTranslation i j k t) = 0 := by
  simp [pivotTranslation,dot_add_right,dot_smul_right,dot_bitUnit,hi,hj,hk]

/-- The pivot decomposition, with its affine rows and the exact influence
identity for every nonpivot whose translations move the selected point. -/
theorem cubic_pivot_affine {F : Cube ι → Bit} (hF : DegreeLE 3 F)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hI : influence F i = 1/4) (hJ : influence F j = 1/4) (hK : influence F k = 1/4)
    (hTriple : third F i j k = fun _ => 1) :
    ∃ (a b c : Cube ι) (α β γ : Bit) (R : Cube ι → Bit),
      (∀ l ∈ ({i,j,k} : Finset ι), a l = 0 ∧ b l = 0 ∧ c l = 0 ∧ derivative R l = 0) ∧
      (∀ x, F x = tripleProduct (coordinateTriple i j k a b c α β γ x) + R x) ∧
      ∀ l ∉ ({i,j,k} : Finset ι), ((a l,b l,c l) : Bits3) ≠ 0 →
        influence F l = 1/4 + density (derivative R l)/2 := by
  obtain ⟨A,B,C,R,hA,hB,hC,hAr,hBr,hCr,hRi,hRj,hRk,hEq⟩ :=
    cubic_pivot_factor hF hij hik hjk hI hJ hK hTriple
  obtain ⟨α,a,rfl⟩ := degree_one_affine hA
  obtain ⟨β,b,rfl⟩ := degree_one_affine hB
  obtain ⟨γ,c,rfl⟩ := degree_one_affine hC
  have hRow (l : ι) (hl : l ∈ ({i,j,k} : Finset ι)) :
      a l = 0 ∧ b l = 0 ∧ c l = 0 ∧ derivative R l = 0 := by
    refine ⟨affine_reset_coefficient hAr hl, affine_reset_coefficient hBr hl,
      affine_reset_coefficient hCr hl, ?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    exacts [hRi,hRj,hRk]
  let p := coordinateTriple i j k a b c α β γ
  refine ⟨a,b,c,α,β,γ,R,hRow,hEq,?_⟩
  intro l hl hu
  rw [influence_eq_density]
  apply cubic_residual_density (pivotTranslation i j k) p l (a l,b l,c l) hu
  · intro x
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hl
    simp [p,coordinateTriple,affine_flip_difference,flip_apply_of_ne _ (Ne.symm hl.1),
      flip_apply_of_ne _ (Ne.symm hl.2.1),flip_apply_of_ne _ (Ne.symm hl.2.2),add_assoc]
  · intro x t
    obtain ⟨hti,htj,htk⟩ := pivot_translate_apply hij hik hjk t
    obtain ⟨hai,hbi,hci,_⟩ := hRow i (by simp)
    obtain ⟨haj,hbj,hcj,_⟩ := hRow j (by simp)
    obtain ⟨hak,hbk,hck,_⟩ := hRow k (by simp)
    simp only [p,coordinateTriple,affine,dot_add_right,dot_pivot_translate hai haj hak,
      dot_pivot_translate hbi hbj hbk,dot_pivot_translate hci hcj hck,add_zero,
      Pi.add_apply,hti,htj,htk,Prod.mk_add_mk]
    apply Prod.ext
    · dsimp only [Prod.fst_add]
      ac_rfl
    · apply Prod.ext <;> dsimp only [Prod.fst_add,Prod.snd_add] <;> ac_rfl
  · intro x t
    apply eq_of_eqOn_of_flip_invariant (derivative R l) (fun k' => k' ∉ ({i,j,k} : Finset ι))
    · intro k' hn
      have hz := (hRow k' (not_not.mp hn)).2.2.2
      have hh : derivative (derivative R l) k' = 0 := by
        rw [derivative_comm R l k', hz]
        rfl
      intro y
      have he : derivative R l (flip y k') + derivative R l y = 0 := congrFun hh y
      rw [add_comm] at he
      exact (add_left_cancel (he.trans (bit_add_self (derivative R l y)).symm))
    · intro k' hk'
      change x k' + pivotTranslation i j k t k' = x k'
      rw [pivot_translate_zero hk',add_zero]
  · exact hEq

end InfoTheory.PaperProofs.CubicFeiSharp
