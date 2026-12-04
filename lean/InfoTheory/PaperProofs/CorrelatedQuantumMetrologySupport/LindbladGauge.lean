import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliDistance
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! A Hermitian member of the actual Lindblad span admits the exact
scalar, linear and Hermitian quadratic coefficients used in an
infinitesimal channel-extension gauge. -/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K]

/-- The Hermitian gauge term added to the signal in the
continuous-time channel-extension formulas. -/
def lindbladGaugeTerm (J : K → Matrix S S ℂ) (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) :
    Matrix S S ℂ :=
  (h₀:ℂ) • 1 + (∑ k, (star (a k) • J k + a k • (J k)ᴴ)) +
    ∑ k, ∑ l, η k l • ((J k)ᴴ*(J l))

/-- The auxiliary operators for the fixed Hermitian gauge coefficients. -/
def lindbladGaugeNoise (J : K → Matrix S S ℂ) (a : K → ℂ) (η : Matrix K K ℂ) (k : K) :
    Matrix S S ℂ :=
  Complex.I • (a k • 1 + ∑ l, η k l • J l)

private def indexedLindbladWord (J : K → Matrix S S ℂ) : Option K ⊕ K × K → Matrix S S ℂ
  | Sum.inl none => 1
  | Sum.inl (some k) => J k
  | Sum.inr p => J p.1 * J p.2

private theorem indexedLindbladWord_range (J : K → Matrix S S ℂ) :
    Set.range (indexedLindbladWord J) =
      {1} ∪ Set.range J ∪ Set.range (fun p : K × K => J p.1 * J p.2) := by
  ext B
  constructor
  · rintro ⟨x,rfl⟩
    rcases x with x | ⟨k,l⟩
    · cases x with
      | none => exact Or.inl (Or.inl rfl)
      | some k => exact Or.inl (Or.inr ⟨k,rfl⟩)
    · exact Or.inr ⟨(k,l),rfl⟩
  · rintro ((h|⟨k,rfl⟩)|⟨⟨k,l⟩,rfl⟩)
    · exact ⟨Sum.inl none,h.symm⟩
    · exact ⟨Sum.inl (some k),rfl⟩
    · exact ⟨Sum.inr (k,l),rfl⟩

/-- Every Hermitian member of the matrix Lindblad span of Hermitian
jumps has the real scalar, complex linear and Hermitian quadratic
gauge coefficients. -/
theorem pauliLindbladSpan_has_Hermitian_gauge {n : ℕ}
    (J : K → LogicalOperator n) (hJ : ∀ k, (J k).IsHermitian)
    (B : LogicalOperator n) (hB : B.IsHermitian) (hspan : B ∈ pauliLindbladSpan J) :
    ∃ (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ), η.IsHermitian ∧ B = lindbladGaugeTerm J h₀ a η := by
  classical
  unfold pauliLindbladSpan at hspan
  rw [← indexedLindbladWord_range J] at hspan
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hspan
  let c := v (Sum.inl none)
  let b (k : K) := v (Sum.inl (some k))
  let q : Matrix K K ℂ := Matrix.of fun k l => v (Sum.inr (k,l))
  let a (k : K) := b k/(2:ℂ)
  let η : Matrix K K ℂ := (1/2:ℂ) • (q+qᴴ)
  have hrepr : c • (1 : LogicalOperator n)+(∑ k, b k • J k)+
      ∑ k, ∑ l, q k l • (J k*J l) = B := by
    rw [Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_prod_type] at hv
    exact hv
  have hreprStar : star c • (1 : LogicalOperator n)+(∑ k, star (b k) • J k)+
      ∑ k, ∑ l, star (q l k) • (J k*J l) = B := by
    have hx := congrArg Matrix.conjTranspose hrepr
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,
      Matrix.conjTranspose_one,Matrix.conjTranspose_mul,(hJ _).eq,hB.eq] at hx
    rw [Finset.sum_comm (f := fun k l => star (q k l) • (J l*J k))] at hx
    exact hx
  have htwo : star (2:ℂ)=2 := map_ofNat (starRingEnd ℂ) 2
  have hhalf : star (1/2:ℂ)=1/2 := by
    change (starRingEnd ℂ) (1/2:ℂ)=_
    rw [map_div₀,map_one,show (starRingEnd ℂ) 2=2 from htwo]
  have hη : η.IsHermitian := by
    change ηᴴ=η
    simp only [η,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose,
      hhalf,add_comm]
  refine ⟨c.re,a,η,hη,?_⟩
  have hreal : (1/2:ℂ)*(c+star c) = (c.re:ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.div_re,
      Complex.div_im] <;> ring
  have hlinear (k : K) : (1/2:ℂ) • (b k • J k+star (b k) • J k) =
      star (a k) • J k + a k • (J k)ᴴ := by
    rw [(hJ k).eq,← add_smul,smul_smul,← add_smul]
    congr 1
    change (1/2:ℂ)*(b k+star (b k)) = (starRingEnd ℂ) (b k/2) + b k/2
    rw [map_div₀,show (starRingEnd ℂ) 2=2 from htwo]
    change (1/2:ℂ)*(b k+star (b k)) = star (b k)/2 + b k/2
    ring
  have hquadratic (k l : K) :
      (1/2:ℂ) • (q k l • (J k*J l)+star (q l k) • (J k*J l)) =
        η k l • ((J k)ᴴ*J l) := by
    rw [← add_smul,smul_smul,(hJ k).eq]
    rfl
  have hsymm : B=(1/2:ℂ) • (B+B) := by
    rw [← two_smul ℂ B,smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul]
  have hscalar : (1/2:ℂ) • (c • (1 : LogicalOperator n) + star c • 1) = (c.re:ℂ) • 1 := by
    rw [← add_smul,smul_smul,hreal]
  have hlin : (1/2:ℂ) • ((∑ k, b k • J k)+(∑ k, star (b k) • J k)) =
      ∑ k, (star (a k) • J k+a k • (J k)ᴴ) := by
    simp only [← Finset.sum_add_distrib,Finset.smul_sum,hlinear]
  have hquad : (1/2:ℂ) • ((∑ k, ∑ l, q k l • (J k*J l))+
      (∑ k, ∑ l, star (q l k) • (J k*J l))) = ∑ k, ∑ l, η k l • ((J k)ᴴ*J l) := by
    simp only [← Finset.sum_add_distrib,Finset.smul_sum,hquadratic]
  calc
    B = (1/2:ℂ) • (B+B) := hsymm
    _ = (1/2:ℂ) • (c • 1 + star c • 1) +
        (1/2:ℂ) • ((∑ k, b k • J k)+(∑ k, star (b k) • J k)) +
        (1/2:ℂ) • ((∑ k, ∑ l, q k l • (J k*J l))+(∑ k, ∑ l, star (q l k) • (J k*J l))) := by
      nth_rw 1 [← hrepr]
      rw [← hreprStar]
      simp only [smul_add]
      abel
    _ = _ := by rw [hscalar,hlin,hquad]; rfl

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
