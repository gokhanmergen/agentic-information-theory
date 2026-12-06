import InfoTheory.PaperProofs.CubicFeiSharpSupport.PointPhase

open Finset
open InfoTheory.Problems.LogSobolevHypercubeSharp

namespace InfoTheory.PaperProofs.CubicFeiSharp

def andThree : Cube (Fin 3) → Bit := monomial Finset.univ

lemma andThree_pointPhase : andThree = pointPhase (fun _ => 1) := by
  funext x
  by_cases h : x = fun _ => 1
  · subst x
    simp [andThree,pointPhase,monomial]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ 1 := by
      by_contra! hx
      exact h (funext hx)
    have hzero : x i = 0 := (bit_cases (x i)).resolve_right hi
    simpa [andThree,pointPhase,h,monomial] using
      (Finset.prod_eq_zero (Finset.mem_univ i) hzero : (∏ i, x i) = 0)

lemma andThree_degree : DegreeLE 3 andThree := by
  classical
  refine ⟨fun s => if s = Finset.univ then 1 else 0, ?_, ?_⟩
  · intro s hs
    have h : s ≠ Finset.univ := by intro h; simpa [h] using hs
    simp [h]
  · funext x
    unfold evaluate
    simp [andThree,ite_mul]

/-- The degree-three monomial attains the proposed coefficient in the frozen
Fourier entropy and influence conventions. -/
theorem andThree_sharpness :
    IsCubic (boolPhase andThree) ∧
    fourierEntropy 3 (boolPhase andThree) =
      (16/3 - (3/4)*Real.logb 2 9) * totalInfluence 3 (boolPhase andThree) ∧
    totalInfluence 3 (boolPhase andThree) = 3/4 := by
  refine ⟨⟨andThree,andThree_degree,rfl⟩,?_⟩
  rw [andThree_pointPhase]
  obtain ⟨hEntropy,hInfluence⟩ := pointPhase_three_exact (fun _ => 1)
  exact ⟨by rw [hInfluence]; exact hEntropy,hInfluence⟩

end InfoTheory.PaperProofs.CubicFeiSharp
