import InfoTheory.Problems.CascadeRateDistortionSideInfo
import InfoTheory.Bridge.CoverThomas

/-!
The product-form witness in Theorem 3 uses the published Cuff–Su–El Gamal outer
region (ISIT 2009, p. 1201, equation (4), Theorem 4.1). This module promotes
the finite witness construction of Claude Opus 5.5 from the cascade disproof attempt.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge
open InfoTheory.Problems.CascadeRateDistortionSideInfo

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private theorem distribution_eq {X : Type*} [Fintype X] {P Q : ProbDist X}
    (h : ∀ x, P.pmf x = Q.pmf x) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

section PmfHelpers

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Value of a pushforward pmf. -/
theorem map_pmf_apply [DecidableEq β] (P : ProbDist α) (f : α → β) (b : β) :
    (P.map f).pmf b = ∑ a : α, if f a = b then P.pmf a else 0 := by
  unfold ProbDist.map
  simp only
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : f a = b <;> simp [h]

/-- Pushforward of a pmf along an injection, evaluated at an image point. -/
theorem map_pmf_apply_of_injective (P : ProbDist α) {f : α → β} (hf : Function.Injective f)
    (a : α) : (P.map f).pmf (f a) = P.pmf a := by
  classical
  rw [map_pmf_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ hne
    rw [ite_eq_right_iff]; intro h; exact absurd (hf h) hne
  · intro h; exact absurd (Finset.mem_univ a) h

/-- `P(a, c) := ∑_b P(a, b, c)`. -/
theorem map_pmf_xz (P : ProbDist (α × β × γ)) (a : α) (c : γ) :
    (P.map (fun t => (t.1, t.2.2))).pmf (a, c) = ∑ b : β, P.pmf (a, b, c) := by
  classical
  rw [map_pmf_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ c) h
  · intro a' _ hne
    refine Finset.sum_eq_zero fun bc _ => ?_
    rw [ite_eq_right_iff]; intro h; exact absurd (congrArg Prod.fst h) hne
  · intro h; exact absurd (Finset.mem_univ a) h

/-- `P(b, c) := ∑_a P(a, b, c)`. -/
theorem map_pmf_yz (P : ProbDist (α × β × γ)) (b : β) (c : γ) :
    (P.map (fun t => (t.2.1, t.2.2))).pmf (b, c) = ∑ a : α, P.pmf (a, b, c) := by
  classical
  rw [map_pmf_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ c) h
  · intro b' _ hne
    refine Finset.sum_eq_zero fun c' _ => ?_
    rw [ite_eq_right_iff]; intro h; exact absurd (congrArg Prod.fst h) hne
  · intro h; exact absurd (Finset.mem_univ b) h

/-- `P(c) := ∑_a ∑_b P(a, b, c)`. -/
theorem map_pmf_z (P : ProbDist (α × β × γ)) (c : γ) :
    (P.map (fun t => t.2.2)).pmf c = ∑ a : α, ∑ b : β, P.pmf (a, b, c) := by
  classical
  rw [map_pmf_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ c) h

/-- **Factorization criterion for conditional independence** (Cover–Thomas §2.8): if
    `P(a, b, c) = F(a, c) · G(b, c)` for all `a, b, c`, then `I(A; B | C) = 0`. -/
theorem condMutualInfo_eq_zero_of_factor (P : ProbDist (α × β × γ)) (F : α → γ → ℝ)
    (G : β → γ → ℝ) (hP : ∀ a b c, P.pmf (a, b, c) = F a c * G b c) :
    condMutualInfo P = 0 := by
  classical
  rw [condMutualInfo_eq_zero_iff]
  refine distribution_eq fun t => ?_
  obtain ⟨a, b, c⟩ := t
  change P.pmf (a, b, c) =
    if (P.map (fun t => t.2.2)).pmf c = 0 then 0 else
      (P.map (fun t => (t.1, t.2.2))).pmf (a, c) * (P.map (fun t => (t.2.1, t.2.2))).pmf (b, c) /
        (P.map (fun t => t.2.2)).pmf c
  rw [map_pmf_z, map_pmf_xz, map_pmf_yz]
  have hz : ∑ a : α, ∑ b : β, P.pmf (a, b, c) = (∑ a : α, F a c) * ∑ b : β, G b c := by
    simp_rw [hP, Finset.sum_mul, Finset.mul_sum]
  have hxz : ∑ b : β, P.pmf (a, b, c) = F a c * ∑ b : β, G b c := by
    simp_rw [hP, Finset.mul_sum]
  have hyz : ∑ a : α, P.pmf (a, b, c) = (∑ a : α, F a c) * G b c := by
    simp_rw [hP, Finset.sum_mul]
  by_cases h0 : ∑ a : α, ∑ b : β, P.pmf (a, b, c) = 0
  · rw [ite_eq_left h0]
    have hnn : ∀ a' ∈ Finset.univ, 0 ≤ ∑ b : β, P.pmf (a', b, c) :=
      fun a' _ => Finset.sum_nonneg fun b _ => P.nonneg _
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 a (Finset.mem_univ a)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => P.nonneg _)).mp h1 b (Finset.mem_univ b)
  · rw [ite_eq_right h0, hxz, hyz, hP]
    rw [hz] at h0 ⊢
    rw [eq_div_iff h0]
    ring

end PmfHelpers

section Witness

variable {X Y Xh : Type*} [Fintype X] [Fintype Y] [Fintype Xh] [DecidableEq Xh]

/-- The product-form witness law `Q(x, y, u, x̂) = P(x, y) · W(x)(u) · 1[x̂ = g u y]`:
    `U` is drawn from the test channel `W` given `X` alone, and the relay reconstructs
    `X̂ = g(U, Y)` deterministically. -/
noncomputable def witnessDist (P : ProbDist (X × Y)) {kU : ℕ} (W : X → ProbDist (Fin kU))
    (g : Fin kU → Y → Xh) : ProbDist (X × Y × Fin kU × Xh) where
  pmf t := P.pmf (t.1, t.2.1) * (W t.1).pmf t.2.2.1 * (if t.2.2.2 = g t.2.2.1 t.2.1 then 1 else 0)
  nonneg t := mul_nonneg (mul_nonneg (P.nonneg _) ((W t.1).nonneg _)) (by split_ifs <;> norm_num)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have h : ∀ (x : X) (y : Y), ∑ u : Fin kU, ∑ xh : Xh,
        P.pmf (x, y) * (W x).pmf u * (if xh = g u y then 1 else 0) = P.pmf (x, y) := by
      intro x y
      simp_rw [← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ, Finset.mem_univ, ite_true,
        mul_one, ← Finset.mul_sum, (W x).sum_one, mul_one]
    simp_rw [h]
    rw [← Fintype.sum_prod_type']
    exact P.sum_one

variable (P : ProbDist (X × Y)) {kU : ℕ} (W : X → ProbDist (Fin kU)) (g : Fin kU → Y → Xh)

theorem witnessDist_pmf (x : X) (y : Y) (u : Fin kU) (xh : Xh) :
    (witnessDist P W g).pmf (x, y, u, xh) =
      P.pmf (x, y) * (W x).pmf u * (if xh = g u y then 1 else 0) := rfl

/-- The `(X, Y)`-marginal of the witness is the source law. -/
theorem witnessDist_map_XY : (witnessDist P W g).map (fun t => (t.1, t.2.1)) = P := by
  classical
  refine distribution_eq fun ⟨x, y⟩ => ?_
  rw [map_pmf_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
    · simp only [ite_true]
      rw [Fintype.sum_prod_type]
      simp_rw [witnessDist_pmf, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ, Finset.mem_univ,
        ite_true, mul_one, ← Finset.mul_sum, (W x).sum_one, mul_one]
    · intro y' _ hne
      refine Finset.sum_eq_zero fun _ _ => ?_
      rw [ite_eq_right_iff]; intro h; exact absurd (congrArg Prod.snd h) hne
    · intro h; exact absurd (Finset.mem_univ y) h
  · intro x' _ hne
    refine Finset.sum_eq_zero fun _ _ => ?_
    rw [ite_eq_right_iff]; intro h; exact absurd (congrArg Prod.fst h) hne
  · intro h; exact absurd (Finset.mem_univ x) h

/-- Markov chain `U - X - Y`: `I(U; Y | X) = 0` for every product-form witness. -/
theorem witness_markov_UXY :
    condMutualInfo ((witnessDist P W g).map (fun t => (t.2.2.1, t.2.1, t.1))) = 0 := by
  classical
  refine condMutualInfo_eq_zero_of_factor _ (fun u x => (W x).pmf u) (fun y x => P.pmf (x, y))
    fun u y x => ?_
  rw [map_pmf_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · simp_rw [witnessDist_pmf]
        simp only [ite_true]
        rw [← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ]
        simp [mul_comm]
      · intro u' _ hne
        refine Finset.sum_eq_zero fun _ _ => ?_
        rw [ite_eq_right_iff]; intro h; exact absurd (congrArg Prod.fst h) hne
      · intro h; exact absurd (Finset.mem_univ u) h
    · intro y' _ hne
      refine Finset.sum_eq_zero fun _ _ => ?_
      rw [ite_eq_right_iff]; intro h; exact absurd (congrArg (fun t => t.2.1) h) hne
    · intro h; exact absurd (Finset.mem_univ y) h
  · intro x' _ hne
    refine Finset.sum_eq_zero fun _ _ => ?_
    rw [ite_eq_right_iff]; intro h; exact absurd (congrArg (fun t => t.2.2) h) hne
  · intro h; exact absurd (Finset.mem_univ x) h

/-- Markov chain `X - (U, Y) - X̂`: `I(X; X̂ | U, Y) = 0` for every product-form witness
    (`X̂` is a deterministic function of `(U, Y)`). -/
theorem witness_markov_XUYXh :
    condMutualInfo ((witnessDist P W g).map (fun t => (t.1, t.2.2.2, (t.2.2.1, t.2.1)))) = 0 := by
  classical
  have hinj : Function.Injective
      (fun t : X × Y × Fin kU × Xh => (t.1, t.2.2.2, (t.2.2.1, t.2.1))) := by
    rintro ⟨x, y, u, xh⟩ ⟨x', y', u', xh'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    subst h1 h2 h3 h4; rfl
  refine condMutualInfo_eq_zero_of_factor _ (fun x uy => P.pmf (x, uy.2) * (W x).pmf uy.1)
    (fun xh uy => if xh = g uy.1 uy.2 then 1 else 0) fun x xh uy => ?_
  obtain ⟨u, y⟩ := uy
  have := map_pmf_apply_of_injective (witnessDist P W g) hinj (x, y, u, xh)
  simp only at this
  rw [this, witnessDist_pmf]

/-- The witness distortion is the triple sum `∑ₓ ∑ᵧ ∑ᵤ P(x, y) W(x)(u) d(x, g u y)`. -/
theorem witnessDist_distortion (d : Distortion X Xh) :
    (∑ t : X × Y × Fin kU × Xh, (witnessDist P W g).pmf t * d.dist t.1 t.2.2.2) =
      ∑ x : X, ∑ y : Y, ∑ u : Fin kU, P.pmf (x, y) * (W x).pmf u * d.dist x (g u y) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [witnessDist_pmf, mul_assoc, ← Finset.mul_sum]
  congr 2
  simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq' Finset.univ, Finset.mem_univ, ite_true]

/-- **Outer-bound membership of a product-form witness.** -/
theorem mem_cascadeOuterBound_of_witness (hkU : 0 < kU) (d : Distortion X Xh) {D R₁ R₂ : ℝ}
    (h_dist : ∑ x : X, ∑ y : Y, ∑ u : Fin kU, P.pmf (x, y) * (W x).pmf u * d.dist x (g u y) ≤ D)
    (h_R₁ : condMutualInfo ((witnessDist P W g).map (fun t => (t.1, t.2.2.1, t.2.1))) ≤ R₁)
    (h_R₂ : mutualInfo ((witnessDist P W g).map (fun t => ((t.1, t.2.1), t.2.2.2))) ≤ R₂) :
    (R₁, R₂) ∈ cascadeOuterBound P d D := by
  refine ⟨le_trans (condMutualInfo_nonneg _) h_R₁, le_trans (mutualInfo_nonneg _) h_R₂,
    kU, witnessDist P W g, hkU, witnessDist_map_XY P W g, witness_markov_UXY P W g,
    witness_markov_XUYXh P W g, ?_, h_R₁, h_R₂⟩
  rw [witnessDist_distortion P W g d]
  exact h_dist

end Witness


/-- The membership assertion of Theorem 3, with the finite test channel and reconstruction
map as parameters. Their induced law sets both rates and the distortion at equality.
In the manuscript, the test channel is obtained by quantizing the shifted independent
Gaussian noise, and the reconstruction map is the prescribed grid map. -/
theorem finite_witness_in_outer {X Y Xh : Type*} [Fintype X] [Fintype Y] [Fintype Xh]
    [DecidableEq Xh] (P : ProbDist (X × Y)) {kU : ℕ} (hkU : 0 < kU)
    (W : X → ProbDist (Fin kU)) (g : Fin kU → Y → Xh) (d : Distortion X Xh) :
    (condMutualInfo ((witnessDist P W g).map (fun t => (t.1, t.2.2.1, t.2.1))),
     mutualInfo ((witnessDist P W g).map (fun t => ((t.1, t.2.1), t.2.2.2)))) ∈
      cascadeOuterBound P d
        (∑ t : X × Y × Fin kU × Xh, (witnessDist P W g).pmf t * d.dist t.1 t.2.2.2) := by
  apply mem_cascadeOuterBound_of_witness P W g hkU d
  · rw [witnessDist_distortion]
  · exact le_rfl
  · exact le_rfl

end InfoTheory.PaperProofs.CascadeRateDistortion
