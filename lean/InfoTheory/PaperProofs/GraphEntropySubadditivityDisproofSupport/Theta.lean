import InfoTheory.PaperProofs.GraphEntropySubadditivityDisproofSupport.Rates
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Theta
import InfoTheory.Known.Certificates.ShannonCapacityComplementProduct

/-! # Exact Lovász theta for the pentagon OR cube -/

open InfoTheory InfoTheory.Known
open InfoTheory.Problems.GraphEntropySubadditivity
open InfoTheory.Known.Certificates.ShannonCapacityComplementProduct
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
open InfoTheory.Solutions.GraphEntropySubadditivitySupport

namespace InfoTheory.PaperProofs.GraphEntropySubadditivityDisproof

private theorem theta_le_of_nonedge_map {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] {A : SimpleGraph V} {B : SimpleGraph W} (f : V → W)
    (hf : ∀ x y, x ≠ y → ¬ A.Adj x y → f x ≠ f y ∧ ¬ B.Adj (f x) (f y)) :
    lovaszTheta A ≤ lovaszTheta B := by
  unfold lovaszTheta
  refine le_csInf (lovaszTheta_set_nonempty B) ?_
  rintro t ⟨d, u, c, hu, hc, ht⟩
  exact csInf_le (lovaszTheta_set_bddBelow A) ⟨d, u ∘ f, c,
    ⟨fun x => hu.1 (f x), fun x y hne ha =>
      hu.2 _ _ (hf x y hne ha).1 (hf x y hne ha).2⟩, hc, fun x => ht (f x)⟩

private theorem compl_orProd {V W : Type*} (A : SimpleGraph V) (B : SimpleGraph W) :
    (orProd A B)ᶜ = strongProd Aᶜ Bᶜ := by
  ext x y
  change (x ≠ y ∧ ¬ (A.Adj x.1 y.1 ∨ B.Adj x.2 y.2)) ↔
    (x ≠ y ∧ (x.1 = y.1 ∨ (x.1 ≠ y.1 ∧ ¬ A.Adj x.1 y.1)) ∧
      (x.2 = y.2 ∨ (x.2 ≠ y.2 ∧ ¬ B.Adj x.2 y.2)))
  by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2 = y.2 <;> simp [h₁, h₂]

private theorem strongProd_eq_compl_union {V W : Type*} (A : SimpleGraph V)
    (B : SimpleGraph W) :
    strongProd A B = (graphUnion (Aᶜ.comap Prod.fst) (Bᶜ.comap Prod.snd))ᶜ := by
  change strongProd A B = (orProd Aᶜ Bᶜ)ᶜ
  rw [compl_orProd, compl_compl, compl_compl]

private theorem theta_strong_le {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] (A : SimpleGraph V) (B : SimpleGraph W) :
    lovaszTheta (strongProd A B) ≤ lovaszTheta A * lovaszTheta B := by
  have h₁ : lovaszTheta (Aᶜ.comap (Prod.fst : V × W → V))ᶜ ≤ lovaszTheta A := by
    refine theta_le_of_nonedge_map Prod.fst fun x y hne ha => ?_
    have h : x.1 ≠ y.1 ∧ ¬ A.Adj x.1 y.1 := by
      change ¬ (x ≠ y ∧ ¬ (x.1 ≠ y.1 ∧ ¬ A.Adj x.1 y.1)) at ha
      simpa [hne] using ha
    exact h
  have h₂ : lovaszTheta (Bᶜ.comap (Prod.snd : V × W → W))ᶜ ≤ lovaszTheta B := by
    refine theta_le_of_nonedge_map Prod.snd fun x y hne ha => ?_
    have h : x.2 ≠ y.2 ∧ ¬ B.Adj x.2 y.2 := by
      change ¬ (x ≠ y ∧ ¬ (x.2 ≠ y.2 ∧ ¬ B.Adj x.2 y.2)) at ha
      simpa [hne] using ha
    exact h
  rw [strongProd_eq_compl_union]
  exact (lovaszTheta_compl_union_le _ _).trans
    (mul_le_mul h₁ h₂ ((shannonCapacity_nonneg _).trans (shannonCapacity_le_lovaszTheta _))
      ((shannonCapacity_nonneg _).trans (shannonCapacity_le_lovaszTheta _)))

private theorem theta_or_le {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] (A : SimpleGraph V) (B : SimpleGraph W) :
    lovaszTheta (orProd A B) ≤ lovaszTheta A * lovaszTheta B := by
  refine (theta_le_of_nonedge_map (B := strongProd A B) id ?_).trans (theta_strong_le A B)
  intro x y hne hno
  refine ⟨hne, fun h => hno ?_⟩
  rcases h.2.1 with h₁ | h₁
  · rcases h.2.2 with h₂ | h₂
    · exact (hne (Prod.ext h₁ h₂)).elim
    · exact Or.inr h₂
  · exact Or.inl h₁

private theorem theta_pentagon_compl : lovaszTheta (pentagon : SimpleGraph Pentagon)ᶜ =
    Real.sqrt 5 := by
  let e : Pentagon ≃ Pentagon :=
    ⟨fun x => 2 * x, fun x => 3 * x, by decide, by decide⟩
  let E : pentagon ≃g (pentagon : SimpleGraph Pentagon)ᶜ :=
    ⟨e, by
      have h : ∀ a b : Pentagon, (pentagon : SimpleGraph Pentagon)ᶜ.Adj (e a) (e b) ↔
          pentagon.Adj a b := by decide
      exact fun {a b} => h a b⟩
  exact (lovaszTheta_relabel E).symm.trans lovaszTheta_cycle5

private theorem capacity_diagonal_le_theta_product (A : SimpleGraph Alphabet) :
    (125 : ℝ) ≤ lovaszTheta A * lovaszTheta Aᶜ := by
  have h := card_le_shannonCapacity_strongProd_compl A
  change (Fintype.card Alphabet : ℝ) ≤ shannonCapacity (strongProd A Aᶜ) at h
  simpa only [card_alphabet, Nat.cast_ofNat] using
    h.trans ((shannonCapacity_le_lovaszTheta _).trans (theta_strong_le A Aᶜ))

theorem cube_lovaszTheta : lovaszTheta cube = 5 * Real.sqrt 5 := by
  have hs : 0 < Real.sqrt (5 : ℝ) := by positivity
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hA : lovaszTheta cube ≤ 5 * Real.sqrt 5 := by
    refine (theta_or_le pentagon twoPentagons).trans ?_
    have h₂ := theta_or_le pentagon pentagon
    simp only [lovaszTheta_cycle5, ← pow_two, hsq] at h₂
    rw [lovaszTheta_cycle5, mul_comm 5]
    exact mul_le_mul_of_nonneg_left h₂ hs.le
  have hB : lovaszTheta cubeᶜ ≤ 5 * Real.sqrt 5 := by
    change lovaszTheta (orProd pentagon (orProd pentagon pentagon))ᶜ ≤ _
    rw [compl_orProd, compl_orProd]
    refine (theta_strong_le _ _).trans ?_
    have h₂ := theta_strong_le pentagonᶜ pentagonᶜ
    simp only [theta_pentagon_compl, ← pow_two, hsq] at h₂
    rw [theta_pentagon_compl, mul_comm 5]
    exact mul_le_mul_of_nonneg_left h₂ hs.le
  refine hA.antisymm ?_
  have h := (capacity_diagonal_le_theta_product cube).trans
    (mul_le_mul_of_nonneg_left hB ((shannonCapacity_nonneg _).trans (shannonCapacity_le_lovaszTheta _)))
  have hpos : 0 < 5 * Real.sqrt 5 := by positivity
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = 125 := by nlinarith
    _ ≤ _ := h

theorem pentagon_or_cube_capacity_comparison :
    10 ≤ shannonCapacity cube ∧ shannonCapacity cube ≤ 11 ∧
    (11 : ℝ) < 5 * Real.sqrt 5 ∧
    shannonCapacity pentagon * shannonCapacity twoPentagons = 5 * Real.sqrt 5 ∧
    lovaszTheta cube = 5 * Real.sqrt 5 := by
  refine ⟨cube_capacity_ge, cube_capacity_le, eleven_lt_pentagon_product, ?_, cube_lovaszTheta⟩
  rw [shannonCapacity_cycle5, theorem4_shannonCapacity, mul_comm]

end InfoTheory.PaperProofs.GraphEntropySubadditivityDisproof
