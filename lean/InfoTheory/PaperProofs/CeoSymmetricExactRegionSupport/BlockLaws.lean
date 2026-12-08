import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.PaperProofs.CeoSymmetricExactRegionSupport.SingleLetter
import InfoTheory.Known.Certificates.CeoProblemGeneral

namespace InfoTheory.PaperProofs.CeoSymmetricExactRegion

open Finset Bridge Known.Operational
open InfoTheory.Problems.CeoProblemGeneral

noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- Joint law formed from a distribution and a family of conditional distributions. -/
def joinLaw (P : ProbDist A) (K : A → ProbDist B) : ProbDist (A × B) :=
  DMC.joint ⟨fun a b => (K a).pmf b, fun a => (K a).nonneg, fun a => (K a).sum_one⟩ P

@[simp] theorem joinLaw_pmf (P : ProbDist A) (K : A → ProbDist B) (a : A) (b : B) :
    (joinLaw P K).pmf (a, b) = P.pmf a * (K a).pmf b := rfl

@[simp] theorem joinLaw_fst (P : ProbDist A) (K : A → ProbDist B) : (joinLaw P K).fst = P := by
  apply probDist_eq_of_pmf
  intro a
  change (∑ b, P.pmf a * (K a).pmf b) = _
  rw [← mul_sum, (K a).sum_one, mul_one]

@[simp] theorem joinLaw_snd (P : ProbDist A) (K : A → ProbDist B) :
    (joinLaw P K).snd = mixtureDist P K := rfl

theorem shannonEntropy_joinLaw (P : ProbDist A) (K : A → ProbDist B) :
    shannonEntropy (joinLaw P K) = shannonEntropy P + ∑ a, P.pmf a * shannonEntropy (K a) := by
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  simp only [joinLaw_pmf]
  simp_rw [negPLogP_mul (P.nonneg _) ((K _).nonneg _), sum_add_distrib]
  have he (a : A) : (∑ b, P.pmf a * negPLogP ((K a).pmf b)) +
      (∑ b, (K a).pmf b * negPLogP (P.pmf a)) =
      negPLogP (P.pmf a) + P.pmf a * (∑ b, negPLogP ((K a).pmf b)) := by
    rw [← mul_sum, ← sum_mul, (K a).sum_one, one_mul, add_comm]
  rw [← sum_add_distrib]
  calc
    _ = ∑ a, (negPLogP (P.pmf a) + P.pmf a * (∑ b, negPLogP ((K a).pmf b))) :=
      sum_congr rfl fun a _ => he a
    _ = _ := sum_add_distrib

theorem sum_map_apply (P : ProbDist A) (f : A → B) (g : B → ℝ) :
    ∑ b, (P.map f).pmf b * g b = ∑ a, P.pmf a * g (f a) := by
  classical
  change ∑ b, (∑ a, if f a = b then P.pmf a else 0) * g b = _
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by simp

open Classical in
theorem map_pmf_reindex (P : ProbDist A) (f : A → C) (e : B ≃ A) (v : C) :
    (P.map f).pmf v = ∑ b, if f (e b) = v then P.pmf (e b) else 0 := by
  classical
  change (∑ a, if f a = v then P.pmf a else 0) = _
  exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm

theorem fst_map_eq (P : ProbDist A) (f : A → B × C) :
    (P.map f).fst = P.map (fun a => (f a).1) := by
  rw [← map_fst_eq_fst, map_comp_eq]
  rfl

theorem snd_map_eq (P : ProbDist A) (f : A → B × C) :
    (P.map f).snd = P.map (fun a => (f a).2) := by
  rw [← map_snd_eq_snd, map_comp_eq]
  rfl

/-- When a product source is encoded, the sum of the coordinate information
terms is at most the entropy of the description. -/
theorem coordinate_mutualInfo_le_description {n : ℕ} (P : Fin n → ProbDist A)
    (enc : (Fin n → A) → B)
    (hcoord : ∀ i, (piProdDist P).map (fun a => a i) = P i) :
    ∑ i : Fin n, mutualInfo ((piProdDist P).map (fun a => (a i, enc a))) ≤
      shannonEntropy ((piProdDist P).map enc) := by
  let μ := piProdDist P
  let J := μ.map (fun a => (a, enc a))
  have hcond := condEntropy_pi_le_sum n J
  have hcoordJ (i : Fin n) :
      J.map (fun z => (z.1 i, z.2)) = μ.map (fun a => (a i, enc a)) := by
    rw [map_comp_eq]
    rfl
  have hJE : shannonEntropy J = shannonEntropy μ :=
    shannonEntropy_map_injective μ (f := fun a => (a, enc a)) fun _ _ hab => congrArg Prod.fst hab
  have hJrect : J.snd = μ.map enc := snd_map_eq _ _
  simp_rw [hcoordJ, condEntropy, hJrect, hJE, snd_map_eq, sum_sub_distrib] at hcond
  have hsum : shannonEntropy μ = ∑ i, shannonEntropy (P i) := shannonEntropy_piProdDist n P
  simp_rw [mutualInfo, fst_map_eq, snd_map_eq, hcoord, sum_sub_distrib, sum_add_distrib]
  dsimp [μ] at hcond hsum
  linarith only [hcond, hsum]

/-- A row of a binary symmetric channel as a probability distribution. -/
def bscRow (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (x : Bool) : ProbDist Bool :=
  ⟨(bsc p h₀ h₁).trans x, (bsc p h₀ h₁).nonneg x, (bsc p h₀ h₁).sum_one x⟩

theorem descriptionLaw_eq_mixture {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (K : Bool → ProbDist A) (x : Bool) :
    descriptionLaw p h₀ h₁ K x = mixtureDist (bscRow p h₀ h₁ x) K := by
  apply probDist_eq_of_pmf
  intro a
  change (∑ b : Bool, _ * (K b).pmf a) = ∑ b : Bool, _ * (K b).pmf a
  cases x <;> simp [bscRow, bsc, ProbDist.bernoulli]

/-- Block observation law of one sensor, conditional on the source block. -/
def sensorLaw {n : ℕ} (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (x : Fin n → Bool) :
    ProbDist (Fin n → Bool) :=
  piProdDist (fun i => bscRow p h₀ h₁ (x i))

/-- Local encoder channel after fixing the other source coordinates. -/
def localEncoderLaw {n : ℕ} (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (enc : (Fin (n + 1) → Bool) → A) (i : Fin (n + 1))
    (z : Fin n → Bool) (b : Bool) : ProbDist A :=
  (sensorLaw p h₀ h₁ z).map (fun y => enc (i.insertNth b y))

theorem product_coord_joint {n : ℕ} (P : Fin (n + 1) → ProbDist Bool)
    (enc : (Fin (n + 1) → Bool) → A) (i : Fin (n + 1)) :
    (piProdDist P).map (fun y => (y i, enc y)) =
      joinLaw (P i) (fun b =>
        (piProdDist (fun j => P (i.succAbove j))).map (fun z => enc (i.insertNth b z))) := by
  classical
  apply probDist_eq_of_pmf
  rintro ⟨b, a⟩
  rw [map_pmf_reindex _ _ (Fin.insertNthEquiv (fun _ => Bool) i)]
  simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Prod.mk.injEq, Fintype.sum_prod_type,
    joinLaw_pmf]
  rw [sum_eq_single b]
  · change (∑ z : Fin n → Bool,
        if b = b ∧ enc (i.insertNth b z) = a then
          (∏ k, (P k).pmf (i.insertNth (α := fun _ => Bool) b z k)) else 0) =
        (P i).pmf b * ∑ z : Fin n → Bool, if enc (i.insertNth b z) = a then
          ∏ j, (P (i.succAbove j)).pmf (z j) else 0
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    simp only [true_and]
    split_ifs
    · rw [← Fin.mul_prod_removeNth i]
      simp [Fin.removeNth]
    · simp
  · intro b' _ hb
    exact sum_eq_zero fun z _ => by simp [hb]
  · simp

theorem coordinate_description_joint {n : ℕ} (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (enc : (Fin (n + 1) → Bool) → A) (i : Fin (n + 1)) (x : Fin (n + 1) → Bool) :
    (sensorLaw p h₀ h₁ x).map (fun y => (y i, enc y)) =
      joinLaw (bscRow p h₀ h₁ (x i)) (localEncoderLaw p h₀ h₁ enc i (i.removeNth x)) :=
  product_coord_joint _ _ _

theorem coordinate_description_marginal {n : ℕ} (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (enc : (Fin (n + 1) → Bool) → A) (i : Fin (n + 1)) (x : Fin (n + 1) → Bool) :
    (sensorLaw p h₀ h₁ x).map enc =
      descriptionLaw p h₀ h₁ (localEncoderLaw p h₀ h₁ enc i (i.removeNth x)) (x i) := by
  rw [descriptionLaw_eq_mixture, ← joinLaw_snd, ← coordinate_description_joint, snd_map_eq]

theorem iid_uniform_split_sum {n : ℕ} (i : Fin (n + 1)) (f : (Fin (n + 1) → Bool) → ℝ) :
    (∑ x, (iidDist ProbDist.uniform (n + 1)).pmf x * f x) =
      ∑ z : Fin n → Bool, (iidDist ProbDist.uniform n).pmf z *
        ((f (i.insertNth true z) + f (i.insertNth false z)) / 2) := by
  let e := Fin.insertNthEquiv (fun _ => Bool) i
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  simp only [e, Fin.insertNthEquiv_apply, iidDist]
  apply sum_congr rfl
  intro z _
  have h (b : Bool) : (∏ k : Fin (n + 1), (ProbDist.uniform : ProbDist Bool).pmf (i.insertNth (α := fun _ => Bool) b z k)) =
      (1 / 2) * (∏ j : Fin n, (ProbDist.uniform : ProbDist Bool).pmf (z j)) := by
    rw [← Fin.mul_prod_removeNth i]
    simp [Fin.removeNth, Known.Certificates.CeoProblemGeneral.uniform_bool_pmf]
  rw [h, h]
  ring

end

end InfoTheory.PaperProofs.CeoSymmetricExactRegion
