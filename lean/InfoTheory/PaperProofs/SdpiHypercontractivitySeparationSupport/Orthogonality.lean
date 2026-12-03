import InfoTheory.PaperProofs.SdpiHypercontractivitySeparationSupport.Cubic

open InfoTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.SdpiHypercontractivitySeparation

open InfoTheory.Problems.SdpiKlVsChisqEquality

noncomputable section

private def expectation {I : Type*} [Fintype I] (Q : ProbDist I) (f : I → ℝ) : ℝ :=
  ∑ i, Q.pmf i * f i

/-- The paper's reversible operator acts by reading each row of the transition matrix. -/
def channelOperator {I : Type*} [Fintype I] (W : DMC I I) (f : I → ℝ) (j : I) : ℝ :=
  ∑ i, W.trans j i * f i

theorem expectation_channel {I : Type*} [Fintype I] (Q : ProbDist I) (W : DMC I I)
    (hrev : ∀ i j, Q.pmf i * W.trans i j = Q.pmf j * W.trans j i)
    (f : I → ℝ) : expectation Q (channelOperator W f) = expectation Q f := by
  change (∑ j, Q.pmf j * ∑ i, W.trans j i * f i) = ∑ j, Q.pmf j * f j
  simp_rw [Finset.mul_sum, ← mul_assoc]
  calc
    (∑ j, ∑ i, Q.pmf j * W.trans j i * f i) =
        ∑ i, ∑ j, Q.pmf j * W.trans j i * f i := Finset.sum_comm
    _ = ∑ i, Q.pmf i * f i := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        (∑ j, Q.pmf j * W.trans j i * f i) = ∑ j, Q.pmf i * (W.trans i j * f i) := by
          exact Finset.sum_congr rfl fun j _ => by rw [hrev j i, mul_assoc]
        _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul, W.sum_one, one_mul]

theorem channel_self_adj {I : Type*} [Fintype I] (Q : ProbDist I) (W : DMC I I)
    (hrev : ∀ i j, Q.pmf i * W.trans i j = Q.pmf j * W.trans j i)
    (f g : I → ℝ) :
    expectation Q (fun i => f i * channelOperator W g i) =
      expectation Q (fun i => channelOperator W f i * g i) := by
  unfold expectation channelOperator
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  calc
    Q.pmf j * (f j * (W.trans j i * g i)) =
        (Q.pmf j * W.trans j i) * (f j * g i) := by ring
    _ = Q.pmf i * (W.trans i j * f j * g i) := by rw [hrev j i]; ring

private theorem cubic_channel {I : Type*} [Fintype I] (Q : ProbDist I) (W : DMC I I)
    (hpos : ∀ i, 0 < Q.pmf i) (hrev : ∀ i j, Q.pmf i * W.trans i j = Q.pmf j * W.trans j i)
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hkl : sdpiKLAt Q W = ρ^2)
    (hchi : sdpiChiSqAt Q W = ρ^2) (f : I → ℝ) (hcenter : expectation Q f = 0)
    (h2 : expectation Q (fun i => channelOperator W f i ^ 2) =
      ρ^2 * expectation Q (fun i => f i ^ 2)) :
    expectation Q (fun i => channelOperator W f i ^ 3) =
      ρ^2 * expectation Q (fun i => f i ^ 3) := by
  have hstationary (j : I) : (W.joint Q).snd.pmf j = Q.pmf j := by
    change (∑ i, Q.pmf i * W.trans i j) = Q.pmf j
    simp_rw [hrev, ← Finset.mul_sum, W.sum_one, mul_one]
  have hop (j : I) : conditionalDirection Q W f j = channelOperator W f j := by
    unfold conditionalDirection channelOperator
    rw [hstationary]
    simp_rw [hrev, mul_assoc, ← Finset.mul_sum]
    field_simp [(hpos j).ne']
  by_cases hz : f = 0
  · subst f
    simp [expectation, channelOperator]
  have hout : ∀ j, 0 < (W.joint Q).snd.pmf j := fun j => by rw [hstationary]; exact hpos j
  have h2' : (∑ j, (W.joint Q).snd.pmf j * conditionalDirection Q W f j ^ 2) =
      ρ ^ 2 * ∑ i, Q.pmf i * f i ^ 2 := by simpa only [hstationary, hop, expectation] using h2
  simpa only [expectation, hstationary, hop] using
    third_order_necessary Q W hpos hout hρ hkl hchi f hz hcenter h2'

private theorem eigenfunction_orthogonality {I : Type*} [Fintype I]
    (Q : ProbDist I) (W : DMC I I) (hpos : ∀ i, 0 < Q.pmf i)
    (hrev : ∀ i j, Q.pmf i * W.trans i j = Q.pmf j * W.trans j i)
    {ρ a b : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hkl : sdpiKLAt Q W = ρ^2)
    (hchi : sdpiChiSqAt Q W = ρ^2) (ha : a = ρ ∨ a = -ρ) (hb : b = ρ ∨ b = -ρ)
    (u v : I → ℝ) (hu : ∀ i, channelOperator W u i = a * u i)
    (hv : ∀ i, channelOperator W v i = b * v i) :
    expectation Q (fun i => u i ^ 2 * v i) = 0 := by
  have ha2 : a^2 = ρ^2 := by rcases ha with rfl | rfl <;> ring
  have hb2 : b^2 = ρ^2 := by rcases hb with rfl | rfl <;> ring
  have ha1 : a < 1 := by rcases ha with rfl | rfl <;> linarith [hρ.1, hρ.2]
  have hb1 : b < 1 := by rcases hb with rfl | rfl <;> linarith [hρ.1, hρ.2]
  have hcenter {r : ℝ} (hr : r < 1) {f : I → ℝ}
      (hf : ∀ i, channelOperator W f i = r * f i) : expectation Q f = 0 := by
    have he := expectation_channel Q W hrev f
    unfold expectation at he ⊢
    simp_rw [hf] at he
    have he' : (∑ i, Q.pmf i * (r * f i)) = r * ∑ i, Q.pmf i * f i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he'] at he
    exact (mul_eq_zero.mp (show (r - 1) * (∑ i, Q.pmf i * f i) = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr hr.ne)
  have hzU := hcenter ha1 hu
  have hzV := hcenter hb1 hv
  have hcross := channel_self_adj Q W hrev u v
  have heCross : (a * b - ρ^2) * expectation Q (fun i => u i * v i) = 0 := by
    have h1 : (b - a) * expectation Q (fun i => u i * v i) = 0 := by
      unfold expectation at hcross ⊢
      simp_rw [hu, hv] at hcross
      have heL : (∑ i, Q.pmf i * (u i * (b * v i))) =
          b * ∑ i, Q.pmf i * (u i * v i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have heR : (∑ i, Q.pmf i * (a * u i * v i)) =
          a * ∑ i, Q.pmf i * (u i * v i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [heL, heR] at hcross
      linarith
    rw [← ha2, show a * b - a ^ 2 = a * (b - a) from by ring, mul_assoc, h1, mul_zero]
  have hmix (t : ℝ) : channelOperator W (fun i => u i + t * v i) =
      fun i => a * u i + t * (b * v i) := by
    funext i
    rw [← hu, ← hv]
    unfold channelOperator
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hmoment3 (t : ℝ) :
      expectation Q (fun i => (a * u i + t * (b * v i)) ^ 3) =
        ρ^2 * expectation Q (fun i => (u i + t * v i)^3) := by
    have hz : expectation Q (fun i => u i + t * v i) = 0 := by
      unfold expectation at *
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hprod : (∑ i, Q.pmf i * (t * v i)) = t * ∑ i, Q.pmf i * v i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hprod, hzU, hzV, mul_zero, add_zero]
    have h2 : expectation Q (fun i => (a * u i + t * (b * v i)) ^ 2) =
        ρ^2 * expectation Q (fun i => (u i + t * v i)^2) := by
      have he : expectation Q (fun i => (a * u i + t * (b * v i)) ^ 2) -
          ρ^2 * expectation Q (fun i => (u i + t * v i)^2) =
          2 * t * ((a * b - ρ^2) * expectation Q (fun i => u i * v i)) := by
        unfold expectation
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← mul_assoc, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        linear_combination (Q.pmf i * u i^2) * ha2 + (Q.pmf i * t^2 * v i^2) * hb2
      rw [heCross, mul_zero, sub_eq_zero] at he
      exact he
    simpa only [hmix] using cubic_channel Q W hpos hrev hρ hkl hchi
      (fun i => u i + t * v i) hz (by simpa only [hmix] using h2)
  have hv3 : expectation Q (fun i => v i ^ 3) = 0 := by
    have h2 : expectation Q (fun i => channelOperator W v i ^ 2) =
        ρ^2 * expectation Q (fun i => v i ^ 2) := by
      unfold expectation
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        dsimp only
        rw [hv, mul_pow, hb2]
        ring
    have h3 := cubic_channel Q W hpos hrev hρ hkl hchi v hzV h2
    have he : expectation Q (fun i => channelOperator W v i ^ 3) =
        b^3 * expectation Q (fun i => v i ^ 3) := by
      unfold expectation
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        dsimp only
        rw [hv]
        ring
    rw [he, show b^3 = b * ρ^2 by rw [← hb2]; ring] at h3
    have hp : (b - 1) * ρ^2 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hb1.ne) (pow_ne_zero _ hρ.1.ne')
    exact (mul_eq_zero.mp (show ((b - 1) * ρ^2) * expectation Q (fun i => v i ^ 3) = 0 by linarith)).resolve_left hp
  have hp := hmoment3 1
  have hn := hmoment3 (-1)
  have he :
      expectation Q (fun i => (a * u i + 1 * (b * v i)) ^ 3) -
      ρ^2 * expectation Q (fun i => (u i + 1 * v i)^3) -
      (expectation Q (fun i => (a * u i + (-1) * (b * v i)) ^ 3) -
      ρ^2 * expectation Q (fun i => (u i + (-1) * v i)^3)) =
      6 * ρ^2 * (b - 1) * expectation Q (fun i => u i ^ 2 * v i) +
      2 * ρ^2 * (b - 1) * expectation Q (fun i => v i ^ 3) := by
    unfold expectation
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    linear_combination (6 * Q.pmf i * b * u i ^ 2 * v i) * ha2 + (2 * Q.pmf i * b * v i^3) * hb2
  rw [hp, hn, hv3, mul_zero, add_zero, sub_self, sub_self, sub_zero] at he
  have hfactor : 6 * ρ^2 * (b - 1) ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hρ.1.ne')) (sub_ne_zero.mpr hb1.ne)
  exact (mul_eq_zero.mp he.symm).resolve_left hfactor

/-- Theorem 3(1), polarization on the direct sum of the two maximal
eigenspaces. A point of their sum is given by its two eigen-components. -/
theorem maximal_eigenfunction_mixed_orthogonality {I : Type*} [Fintype I]
    (Q : ProbDist I) (W : DMC I I) (hpos : ∀ i, 0 < Q.pmf i)
    (hrev : ∀ i j, Q.pmf i * W.trans i j = Q.pmf j * W.trans j i)
    {ρ a : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hkl : sdpiKLAt Q W = ρ^2)
    (hchi : sdpiChiSqAt Q W = ρ^2) (ha : a = ρ ∨ a = -ρ)
    (u vPlus vMinus : I → ℝ) (hu : ∀ i, channelOperator W u i = a * u i)
    (hplus : ∀ i, channelOperator W vPlus i = ρ * vPlus i)
    (hminus : ∀ i, channelOperator W vMinus i = -ρ * vMinus i) :
    ∑ i, Q.pmf i * (u i ^ 2 * (vPlus i + vMinus i)) = 0 := by
  have h₁ := eigenfunction_orthogonality Q W hpos hrev hρ hkl hchi ha (Or.inl rfl)
    u vPlus hu hplus
  have h₂ := eigenfunction_orthogonality Q W hpos hrev hρ hkl hchi ha (Or.inr rfl)
    u vMinus hu hminus
  unfold expectation at h₁ h₂
  simp_rw [mul_add, Finset.sum_add_distrib, h₁, h₂, add_zero]

end

end InfoTheory.PaperProofs.SdpiHypercontractivitySeparation
