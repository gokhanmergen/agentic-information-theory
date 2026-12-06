import InfoTheory.PaperProofs.CubicFeiSharpSupport.CubicResidual
import InfoTheory.PaperProofs.CubicFeiSharpSupport.BlockFactor

open scoped BigOperators

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pivotRows (i j k : ι) (a b c : Cube ι) (l : ι) : Bits3 :=
  (bitUnit i l + a l, bitUnit j l + b l, bitUnit k l + c l)

lemma coordinateTriple_flip (i j k : ι) (a b c : Cube ι) (α β γ : Bit)
    (l : ι) (x : Cube ι) :
    coordinateTriple i j k a b c α β γ (flip x l) =
      coordinateTriple i j k a b c α β γ x + pivotRows i j k a b c l := by
  have hu (i : ι) : bitUnit l i = bitUnit i l := by
    by_cases h : i=l
    · subst i
      rfl
    · simp [bitUnit,h,Ne.symm h]
  apply Prod.ext
  · simp only [coordinateTriple,pivotRows,Prod.fst_add,flip,Pi.add_apply,
      affine,dot_add_right,dot_bitUnit, hu]
    ac_rfl
  · apply Prod.ext <;>
      simp only [coordinateTriple,pivotRows,Prod.snd_add,Prod.fst_add,flip,Pi.add_apply,
        affine,dot_add_right,dot_bitUnit, hu] <;> ac_rfl

private def twoDiff (v s t : Bits3) : Bit :=
  (tripleProduct (v+t+s) + tripleProduct (v+t)) + (tripleProduct (v+s) + tripleProduct v)

private lemma pair_difference (v : Bits3) :
    twoDiff v (1,0,0) (0,1,0) = v.2.2 ∧
    twoDiff v (1,0,0) (0,0,1) = v.2.1 ∧
    twoDiff v (0,1,0) (0,0,1) = v.1 := by decide +revert

/-- The cubic component is exactly the set of low-influence coordinates
with nonzero columns in the affine map, including the three pivot columns. -/
theorem cubic_component_form {F : Cube ι → Bit} (hF : DegreeLE 3 F)
    {i j k : Low F} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hTriple : third F i j k = fun _ => 1) :
    ∃ (a b c : Cube ι) (α β γ : Bit) (R : Cube ι → Bit),
      pivotRows i.val j.val k.val a b c i = (1,0,0) ∧
      pivotRows i.val j.val k.val a b c j = (0,1,0) ∧
      pivotRows i.val j.val k.val a b c k = (0,0,1) ∧
      (∀ x, F x = tripleProduct (coordinateTriple i.val j.val k.val a b c α β γ x) + R x) ∧
      (∀ l : Low F, label F l = label F i ↔ pivotRows i.val j.val k.val a b c l ≠ 0) ∧
      (∀ l : Low F, label F l = label F i → derivative R l = 0) ∧
      ∀ l : ι, influence F l = 0 → pivotRows i.val j.val k.val a b c l = 0 := by
  have zij : i.val ≠ j.val := fun h => hij (Subtype.ext h)
  have zik : i.val ≠ k.val := fun h => hik (Subtype.ext h)
  have zjk : j.val ≠ k.val := fun h => hjk (Subtype.ext h)
  obtain ⟨a,b,c,α,β,γ,R,hRow,hEq,hDensity⟩ :=
    cubic_pivot_affine hF zij zik zjk i.property j.property k.property hTriple
  let p := coordinateTriple i.val j.val k.val a b c α β γ
  let d := pivotRows i.val j.val k.val a b c
  let G : Cube ι → Bit := tripleProduct ∘ p
  have hFGR : F = fun x => G x + R x := funext hEq
  have hI : d i = (1,0,0) := by
    obtain ⟨ha,hb,hc,_⟩ := hRow i (by simp)
    simp [d,pivotRows,bitUnit,ha,hb,hc,zij,zik]
  have hJ : d j = (0,1,0) := by
    obtain ⟨ha,hb,hc,_⟩ := hRow j (by simp)
    simp [d,pivotRows,bitUnit,ha,hb,hc,zij.symm,zjk]
  have hK : d k = (0,0,1) := by
    obtain ⟨ha,hb,hc,_⟩ := hRow k (by simp)
    simp [d,pivotRows,bitUnit,ha,hb,hc,zik.symm,zjk.symm]
  have hTranslate (l : ι) (x : Cube ι) : p (flip x l) = p x + d l :=
    coordinateTriple_flip _ _ _ _ _ _ _ _ _ _ _
  have hR (l : Low F) (hd : d l ≠ 0) : derivative R l = 0 := by
    by_cases hl : l.val ∈ ({i.val,j.val,k.val} : Finset ι)
    · exact (hRow l hl).2.2.2
    · have he : d l = (a l,b l,c l) := by
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hl
        simp [d,pivotRows,bitUnit,hl.1,hl.2.1,hl.2.2]
      have h := hDensity l hl (he ▸ hd)
      rw [l.property] at h
      exact (density_eq_zero_iff _).mp (by linarith only [h])
  have hDerivative {l : ι} (hl : derivative R l = 0) : derivative F l = derivative G l := by
    rw [hFGR,derivative_add,hl]
    exact add_zero _
  have hTwo {l : ι} (hl : derivative R l = 0) (m : ι) (x : Cube ι) :
      mixed F l m x = twoDiff (p x) (d l) (d m) := by
    change derivative (derivative F l) m x = _
    rw [hDerivative hl]
    simp only [derivative,G, Function.comp_apply,hTranslate,twoDiff]
  have hIJ (x : Cube ι) : mixed F i j x = (p x).2.2 := by
    rw [hTwo (hRow i (by simp)).2.2.2,hI,hJ]
    exact (pair_difference (p x)).1
  have hIK (x : Cube ι) : mixed F i k x = (p x).2.1 := by
    rw [hTwo (hRow i (by simp)).2.2.2,hI,hK]
    exact (pair_difference (p x)).2.1
  have hJK (x : Cube ι) : mixed F j k x = (p x).1 := by
    rw [hTwo (hRow j (by simp)).2.2.2,hJ,hK]
    exact (pair_difference (p x)).2.2
  have hLink {l m v : Low F} {q : Bits3 → Bit}
      (ha : ∀ x, mixed F l m x = q (p x))
      (hb : q (p 0 + d v) ≠ q (p 0)) : label F v = label F l := by
    apply label_eq_of_mixed_ne_zero
    intro hn
    have he := derivative_comm F v l
    change mixed F v l = mixed F l v at he
    have hzero : mixed F l v = 0 := he.symm.trans hn
    have hThird : third F l m v = 0 := by
      change derivative (derivative (derivative F l) m) v = 0
      rw [derivative_comm (derivative F l) m v]
      change derivative (mixed F l v) m = 0
      rw [hzero]
      rfl
    apply hb
    have hv := (derivative_zero_iff_invariant _ _).mp hThird 0
    rw [ha,ha,hTranslate] at hv
    exact hv
  have hAdd (u v : Bit) (h : v ≠ 0) : u+v ≠ u := by
    intro he
    exact h (add_left_cancel (he.trans (add_zero _).symm))
  have hLabelsJ : label F j = label F i :=
    hLink (q := fun u => u.2.1) hIK (by rw [hJ]; exact hAdd _ (1:Bit) (by decide))
  have hLabel (l : Low F) (hd : d l ≠ 0) : label F l = label F i := by
    by_cases h₁ : (d l).1 = 0
    · by_cases h₂ : (d l).2.1 = 0
      · have h₃ : (d l).2.2 ≠ 0 := by
          intro he
          apply hd
          exact Prod.ext h₁ (Prod.ext h₂ he)
        exact hLink (q := fun u => u.2.2) hIJ (hAdd _ _ h₃)
      · exact hLink (q := fun u => u.2.1) hIK (hAdd _ _ h₂)
    · exact (hLink (q := fun u => u.1) hJK (hAdd _ _ h₁)).trans hLabelsJ
  have hNoEdge {l m : Low F} (hl : d l ≠ 0) (hm : d m = 0) :
      mixed F l m = 0 := by
    have hG : derivative G m = 0 := (derivative_zero_iff_invariant _ _).mpr fun x => by
      simp only [G,Function.comp_apply,hTranslate,hm,add_zero]
    change derivative (derivative F l) m = 0
    rw [hDerivative (hR l hl),derivative_comm G l.val m.val,hG]
    rfl
  have hWalk {l m : Low F} (w : (lowGraph F).Walk l m) (hl : d l ≠ 0) :
      d m ≠ 0 := by
    induction w with
    | nil => exact hl
    | @cons l m _ h _ ih =>
      exact ih (fun hm => h.2 (hNoEdge hl hm))
  have hFrom (l : Low F) (h : label F l = label F i) : d l ≠ 0 := by
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact h.symm
    exact hWalk w (by rw [hI]; decide)
  refine ⟨a,b,c,α,β,γ,R,hI,hJ,hK,hEq,fun l => ⟨hFrom l,hLabel l⟩,
    fun l h => hR l (hFrom l h),?_⟩
  intro l h
  have hl : l ∉ ({i.val,j.val,k.val} : Finset ι) := by
    intro hmem
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with he | he | he
    all_goals rw [he] at h
    exacts [(by linarith only [h,i.property]),(by linarith only [h,j.property]),
      (by linarith only [h,k.property])]
  by_contra hn
  have he : d l = (a l,b l,c l) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hl
    simp [d,pivotRows,bitUnit,hl.1,hl.2.1,hl.2.2]
  have hh := hDensity l hl (he ▸ hn)
  linarith only [hh,h,density_nonneg (derivative R l)]

end InfoTheory.PaperProofs.CubicFeiSharp
