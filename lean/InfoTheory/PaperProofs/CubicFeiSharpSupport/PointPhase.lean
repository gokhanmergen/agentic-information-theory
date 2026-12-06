import InfoTheory.PaperProofs.CubicFeiSharpSupport.Frozen
import InfoTheory.PaperProofs.CubicFeiSharpSupport.Scalars

open scoped BigOperators
open Finset InfoTheory.Problems.LogSobolevHypercubeSharp

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pointPhase (b : Cube ι) (x : Cube ι) : Bit := if x = b then 1 else 0

lemma walsh_pointPhase (b t : Cube ι) : walsh (pointPhase b) t =
    (if t=0 then 1 else 0)-2*sign (dot t b)/(Fintype.card (Cube ι) : ℝ) := by
  unfold walsh
  have he (x : Cube ι) :
      sign (pointPhase b x + dot t x) =
        sign (dot t x) - 2*(if x = b then sign (dot t x) else 0) := by
    rw [sign_add]
    by_cases hx : x = b <;> simp [pointPhase,hx] <;> ring
  simp_rw [he,avg_sub,avg_const_mul,avg_character]
  congr 1
  rw [avg,Finset.sum_ite_eq' Finset.univ b]
  simp
  ring

lemma weight_pointPhase (b t : Cube ι) :
    weight (pointPhase b) t = if t = 0 then
      (1-2/(Fintype.card (Cube ι) : ℝ))^2 else (2/(Fintype.card (Cube ι) : ℝ))^2 := by
  rw [weight,walsh_pointPhase]
  by_cases ht : t=0
  · simp [ht]
  · simp only [ht,ite_false,zero_sub,neg_sq, show 2*sign (dot t b)/(Fintype.card (Cube ι) : ℝ) =
      (2/(Fintype.card (Cube ι) : ℝ))*sign (dot t b) by ring,mul_pow,sign_sq,mul_one]

theorem pointPhase_three_entropy (b : Cube (Fin 3)) :
    (∑ t, InfoTheory.negPLogP (weight (pointPhase b) t)) = 3*quarterCost := by
  have h (t : Cube (Fin 3)) : weight (pointPhase b) t = if t=0 then 9/16 else 1/16 := by
    rw [weight_pointPhase, card_cube, Fintype.card_fin]
    split_ifs <;> norm_num
  simp_rw [h]
  rw [← Finset.sum_erase_add _ _ (mem_univ (0 : Cube (Fin 3)))]
  have he : ∀ t ∈ (Finset.univ : Finset (Cube (Fin 3))).erase 0,
      InfoTheory.negPLogP (if t=0 then 9/16 else 1/16) = InfoTheory.negPLogP (1/16) := by
    intro t ht
    simp [ne_of_mem_erase ht]
  simp only [ite_true]
  rw [Finset.sum_congr rfl he,Finset.sum_const,Finset.card_erase_of_mem (mem_univ _),Finset.card_univ,
    card_cube,Fintype.card_fin]
  norm_num [nsmul_eq_mul]
  linarith only [cubic_mass_entropy]

theorem pointPhase_influence (b : Cube ι) (i : ι) :
    influence (pointPhase b) i = 2/(Fintype.card (Cube ι) : ℝ) := by
  rw [influence_eq_density, density, avg]
  have hne : b+bitUnit i ≠ b := by
    intro h
    have hi := congrFun h i
    simp [bitUnit] at hi
  have he (x : Cube ι) : x+bitUnit i = b ↔ x=b+bitUnit i := by
    constructor <;> intro h
    · rw [← h,add_assoc,cube_add_self,add_zero]
    · rw [h,add_assoc,cube_add_self,add_zero]
  have hd (x : Cube ι) :
      (if pointPhase b (x+bitUnit i)+pointPhase b x = 1 then (1 : ℝ) else 0) =
        (if x=b then 1 else 0) + (if x=b+bitUnit i then 1 else 0) := by
    simp only [pointPhase,he]
    by_cases h₁ : x=b <;> by_cases h₂ : x=b+bitUnit i
    · exact (hne (h₂.symm.trans h₁)).elim
    all_goals simp [h₁,h₂,hne,hne.symm,show (0 : Bit) ≠ 1 by decide]
  simp_rw [hd, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ,mem_univ,ite_true]
  norm_num

theorem pointPhase_three_exact (b : Cube (Fin 3)) :
    fourierEntropy 3 (boolPhase (pointPhase b)) = sharpConstant * (3/4) ∧
      totalInfluence 3 (boolPhase (pointPhase b)) = 3/4 := by
  rw [fourierEntropy_boolPhase, totalInfluence_boolPhase, pointPhase_three_entropy]
  simp_rw [pointPhase_influence, card_cube, Fintype.card_fin]
  unfold quarterCost
  norm_num [nsmul_eq_mul]
  ring

end InfoTheory.PaperProofs.CubicFeiSharp
