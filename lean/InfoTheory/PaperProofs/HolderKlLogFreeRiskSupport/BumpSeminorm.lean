import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.SmoothBump
import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.BumpFamily

open MeasureTheory Set
open scoped Function BigOperators ContDiff

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

private theorem norm_sum_sub_le_of_disjoint {ι E X : Type*} [Fintype ι] [NormedAddCommGroup E]
    {A : ι → Set X} (hA : Pairwise (Disjoint on A)) (f : ι → X → E)
    (hz : ∀ i x, x ∉ A i → f i x = 0) (x y : X) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i, ‖f i x - f i y‖ ≤ C) :
    ‖(∑ i, f i x) - (∑ i, f i y)‖ ≤ 2*C := by
  classical
  let J (x : X) := Finset.univ.filter fun i => x ∈ A i
  have hJ (x : X) : (J x).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hij
    exact Set.disjoint_left.mp (hA hij) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hcard : ((J x) ∪ (J y)).card ≤ 2 :=
    (Finset.card_union_le _ _).trans (by linarith only [hJ x, hJ y])
  rw [← Finset.sum_sub_distrib]
  have h_eq : (∑ i, (f i x - f i y)) = ∑ i ∈ J x ∪ J y, (f i x - f i y) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hn (hi : i ∉ J x ∪ J y) : x ∉ A i ∧ y ∉ A i := by
      simpa [J] using hi
    rw [hz i x (hn hi).1, hz i y (hn hi).2, sub_zero]
  rw [h_eq]
  calc
    _ ≤ ∑ i ∈ J x ∪ J y, ‖f i x - f i y‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ J x ∪ J y, C := Finset.sum_le_sum fun i _ => hb i
    _ ≤ 2*C := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC

/-- Disjoint bumps preserve the top-order coordinate bound with a cost of at most
twice the individual bump bound. Only the bumps active at either endpoint
contribute to a derivative increment. -/
theorem holderDensity_add_smoothBumps {d l m : ℕ} {α L₀ L p C : ℝ}
    {base : UnitCube d → ℝ} (hbase : IsHolderDensity l α L₀ base)
    (hL₀ : 0 ≤ L₀) (hC : 0 ≤ C) (hscale : 0 ≤ (m : ℝ)*p ∧ (m : ℝ)*p ≤ 1)
    (hSlack : L₀ + 2*C ≤ L) (bump : Fin m → Bool → Ambient d → ℝ)
    (hSmooth : ∀ i b, ContDiff ℝ ∞ (bump i b))
    (hDisjoint : ∀ b : Mask m, Pairwise (Disjoint on fun i => tsupport (bump i (b i))))
    (hHolder : ∀ i b x y,
      ‖iteratedFDeriv ℝ l (bump i b) x - iteratedFDeriv ℝ l (bump i b) y‖ ≤ C*‖x-y‖^α)
    (b : Mask m) (hDensity : IsDensity (cubeMeasure d)
      (addBumps p base (fun i k (x : UnitCube d) => bump i k x) b)) :
    IsHolderDensity l α L (addBumps p base (fun i k (x : UnitCube d) => bump i k x) b) := by
  obtain ⟨g,hg,hgC,hgH⟩ := hbase.2
  let a := 1-(m : ℝ)*p
  let S : Ambient d → ℝ := fun x => ∑ i, bump i (b i) x
  let G : Ambient d → ℝ := fun x => a * g x + S x
  have hS : ContDiff ℝ ∞ S := ContDiff.sum fun i _ => hSmooth i (b i)
  have hGc : ContDiffOn ℝ l G (cube d) := by
    change ContDiffOn ℝ l (fun x => a • g x + S x) (cube d)
    exact (hgC.const_smul a).add (hS.of_le (by simp)).contDiffOn
  refine ⟨hDensity,G,fun x => by simp only [G, S, addBumps, a, hg x],hGc,?_⟩
  intro u x y
  let v : Fin l → Ambient d := fun j => Pi.single (u j) 1
  have hDiff (x : UnitCube d) :
      coordinateDerivative l G u x =
        a * coordinateDerivative l g u x + iteratedFDeriv ℝ l S x v := by
    change iteratedFDerivWithin ℝ l G (cube d) x v = _
    have hs : ContDiffOn ℝ l S (cube d) := (hS.of_le (show (l : ℕ∞ω) ≤ ∞ by simp)).contDiffOn
    rw [show G = (fun y => a • g y) + S by rfl,
      iteratedFDerivWithin_add_apply ((hgC.const_smul a).contDiffWithinAt x.property)
        (hs.contDiffWithinAt x.property) (uniqueDiffOn_cube d) x.property,
      show iteratedFDerivWithin ℝ l (fun y => a • g y) (cube d) x =
        a • iteratedFDerivWithin ℝ l g (cube d) x from
        iteratedFDerivWithin_const_smul_apply (a := a) (hgC.contDiffWithinAt x.property)
          (uniqueDiffOn_cube d) x.property,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_cube d) ((hS.of_le (by simp)).contDiffAt) x.property]
    rfl
  have hsEq (t : Ambient d) : iteratedFDeriv ℝ l S t =
      ∑ i, iteratedFDeriv ℝ l (bump i (b i)) t := by
    exact iteratedFDeriv_fun_sum_apply (f := fun i => bump i (b i))
      (u := Finset.univ) (n := l) (fun i _ => ((hSmooth i (b i)).of_le (by simp)).contDiffAt)
  have hSbound : ‖iteratedFDeriv ℝ l S x - iteratedFDeriv ℝ l S y‖ ≤
      2 * (C * ‖(x : Ambient d)-y‖^α) := by
    rw [hsEq, hsEq]
    apply norm_sum_sub_le_of_disjoint (hDisjoint b)
    · intro i z hz
      exact Function.notMem_support.mp (fun hx => hz (support_iteratedFDeriv_subset l hx))
    · positivity
    · exact fun i => hHolder i (b i) x y
  have hv (j : Fin l) : ‖v j‖ = 1 := by simp [v, Pi.norm_single]
  have hEv := (iteratedFDeriv ℝ l S x - iteratedFDeriv ℝ l S y).le_opNorm v
  simp only [ContinuousMultilinearMap.sub_apply, hv, Finset.prod_const_one, mul_one,
    Real.norm_eq_abs] at hEv
  rw [hDiff, hDiff]
  rw [show a * coordinateDerivative l g u x + iteratedFDeriv ℝ l S x v -
    (a * coordinateDerivative l g u y + iteratedFDeriv ℝ l S y v) =
    a * (coordinateDerivative l g u x-coordinateDerivative l g u y) +
      (iteratedFDeriv ℝ l S x v - iteratedFDeriv ℝ l S y v) by ring]
  have ha : 0 ≤ a := sub_nonneg.mpr hscale.2
  have ha₁ : a ≤ 1 := sub_le_self _ hscale.1
  have hr := Real.rpow_nonneg (norm_nonneg ((x : Ambient d)-y)) α
  calc
    _ ≤ |a * (coordinateDerivative l g u x-coordinateDerivative l g u y)| +
        |iteratedFDeriv ℝ l S x v - iteratedFDeriv ℝ l S y v| := abs_add_le ..
    _ ≤ L₀*‖(x : Ambient d)-y‖^α + 2*(C*‖(x : Ambient d)-y‖^α) := by
      rw [abs_mul, abs_of_nonneg ha]
      exact add_le_add ((mul_le_mul_of_nonneg_left (hgH u x y) ha).trans
        (by simpa using mul_le_mul_of_nonneg_right ha₁ (mul_nonneg hL₀ hr))) (hEv.trans hSbound)
    _ = (L₀ + 2*C)*‖(x : Ambient d)-y‖^α := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hSlack hr

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
