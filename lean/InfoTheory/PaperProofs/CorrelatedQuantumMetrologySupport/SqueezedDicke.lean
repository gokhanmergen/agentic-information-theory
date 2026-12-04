import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedSpinMoments
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators

/-! The Y-eigenbasis and the finite Dicke shells of a noiseless qubit
memory. The local phases make the X transition matrix real and positive. -/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {m : ℕ}

/-- A local Y-eigenvector entry with phases chosen for unsigned X transitions. -/
def logicalYAxisEntry (x y : Bool) : ℂ :=
  (if x=y then 1 else Complex.I) / (Real.sqrt 2 : ℂ)

private theorem sqrtTwo_cast_sq : (Real.sqrt 2 : ℂ)^2 = 2 := by
  exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)

private theorem logicalYAxisEntry_column_norm (s t : Bool) :
    ∑ x, star (logicalYAxisEntry x s) * logicalYAxisEntry x t = if s=t then 1 else 0 := by
  cases s <;> cases t <;> simp [Fintype.sum_bool,logicalYAxisEntry,Complex.star_def,div_mul_div_comm,
    ← pow_two,sqrtTwo_cast_sq,Complex.I_mul_I] <;> ring

/-- The tensor product basis change that sends each label to a joint
Y eigenvector. Neighboring labels are coupled by a positive X entry. -/
def logicalYAxisRotation : LogicalOperator m :=
  Matrix.of fun x y => ∏ i, logicalYAxisEntry (x i) (y i)

/-- The local Y rotation is unitary on the physical memory, including
zero qubits. -/
theorem logicalYAxisRotation_conjTranspose_mul :
    (logicalYAxisRotation (m := m))ᴴ * logicalYAxisRotation = 1 := by
  classical
  ext s t
  unfold logicalYAxisRotation
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,star_prod, ← Finset.prod_mul_distrib]
  let f (i : Fin m) (x : Bool) := star (logicalYAxisEntry x (s i)) * logicalYAxisEntry x (t i)
  have hh : (∑ j : LogicalBits m, ∏ i, f i (j i)) = ∏ i, ∑ x, f i x :=
    (Fintype.prod_sum f).symm
  change (∑ j : LogicalBits m, ∏ i, f i (j i)) = (1 : LogicalOperator m) s t
  rw [hh, Matrix.one_apply]
  simp only [f, logicalYAxisEntry_column_norm]
  by_cases h : s=t
  · simp [h]
  · obtain ⟨i,hi⟩ : ∃ i, s i ≠ t i := by contrapose! h; exact funext h
    refine (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).trans ?_
    simp [h]

/-- The subset of memory sites labelled by the positive local Y mode. -/
def logicalPlusSites (s : LogicalBits m) : Finset (Fin m) := Finset.univ.filter fun i => s i = true

def logicalDickeWeight (s : LogicalBits m) : ℕ := (logicalPlusSites s).card

private def logicalDickeShell (k : ℕ) : Finset (LogicalBits m) :=
  Finset.univ.filter fun s => logicalDickeWeight s = k

private theorem logicalPlusSites_injective : Function.Injective (logicalPlusSites (m := m)) := by
  intro s t h
  funext i
  have he := Finset.ext_iff.mp h i
  simp only [logicalPlusSites,Finset.mem_filter,Finset.mem_univ,true_and] at he
  cases hs : s i <;> cases ht : t i <;> simp_all

/-- The exact number of computational labels in each Y-Dicke shell. -/
theorem logicalDickeShell_card (k : ℕ) : (logicalDickeShell (m := m) k).card = m.choose k := by
  classical
  calc
    _ = ((Finset.univ : Finset (Fin m)).powersetCard k).card := by
      refine Finset.card_bij (fun s _ => logicalPlusSites s) ?_ ?_ ?_
      · intro s hs
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _,(Finset.mem_filter.1 hs).2⟩
      · intro s _ t _ h
        exact logicalPlusSites_injective h
      · intro S hS
        let f : LogicalBits m := fun i => decide (i ∈ S)
        have he : logicalPlusSites f = S := by ext i; simp [logicalPlusSites,f]
        refine ⟨f,Finset.mem_filter.2 ⟨Finset.mem_univ f,?_⟩,he⟩
        exact congrArg Finset.card he |>.trans (Finset.mem_powersetCard.1 hS).2
    _ = _ := by rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

/-- Uniform normalized amplitude on the shell labelled by Y weight k. -/
def logicalDickeVector (k : ℕ) : LogicalBits m → ℂ :=
  fun s => if logicalDickeWeight s=k then (Real.sqrt (m.choose k) : ℂ)⁻¹ else 0

/-- Distinct Dicke shells are orthogonal, and every shell with k≤m is
normalized. -/
theorem logicalDickeVector_overlap (k l : ℕ) (hk : k ≤ m) (hl : l ≤ m) :
    ∑ s, star (logicalDickeVector (m := m) k s) * logicalDickeVector l s = if k=l then 1 else 0 := by
  classical
  by_cases he : k=l
  · subst l
    simp only [logicalDickeVector,apply_ite star,star_zero,ite_mul,zero_mul, mul_ite, mul_zero,ite_self, if_pos]
    rw [← Finset.sum_filter]
    have h : (Finset.univ.filter fun s : LogicalBits m => logicalDickeWeight s = k) = logicalDickeShell k := rfl
    rw [h]
    have hsum : ∑ s ∈ logicalDickeShell (m := m) k,
        (if logicalDickeWeight s=k then star (Real.sqrt (m.choose k) : ℂ)⁻¹ *
          (Real.sqrt (m.choose k) : ℂ)⁻¹ else 0) =
        ∑ _s ∈ logicalDickeShell (m := m) k, star (Real.sqrt (m.choose k) : ℂ)⁻¹ *
          (Real.sqrt (m.choose k) : ℂ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro s hs
      simp [(Finset.mem_filter.1 hs).2]
    rw [hsum,Finset.sum_const,logicalDickeShell_card,nsmul_eq_mul,star_inv₀,Complex.star_def,Complex.conj_ofReal]
    have hk' : (0:ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hk
    have hsq : (Real.sqrt (m.choose k) : ℂ)^2 = (m.choose k : ℂ) := by
      exact_mod_cast Real.sq_sqrt hk'.le
    have hv : (Real.sqrt (m.choose k) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hk').ne'
    field_simp [hv]
    exact hsq.symm
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro s _
    by_cases h : logicalDickeWeight s=k
    · simp [logicalDickeVector,h,he]
    · simp [logicalDickeVector,h]

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
