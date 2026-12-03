import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.SatAttain
import InfoTheory.Bridge.Coding

/-!
# Lemma 1 (classical part): stability reduction to exact extremizers

If `|X| = d ≥ 2`, `I(X;Y|Z)_P ≥ log₂ d - η` and `I(X;Y|Z)_Q ≤ η`, then on the augmented
alphabet `X × (Y ⊔ X) × Z` (fresh symbols `y*_x`, here `Sum.inr x`) there are `P̃, Q̃` with
`I(X;Y|Z)_{P̃} = log₂ d`, `I(X;Y|Z)_{Q̃} = 0` and
`TV(P̃, Q̃) ≤ TV(P, Q) + 2 (ln 2) η + √(2 (ln 2) η)`.

The construction is the paper's:
* `Q̃ = Q_Z Q_{X|Z} Q_{Y|Z}` (Bridge `condIndepDist`), with Pinsker and `D(Q ‖ Q̃) = I_Q`;
* `P' ` = MAP-decoder projection of `P` (`mapProj`), with `TV(P, P') ≤ (ln 2) H(X|Y,Z)_P`;
* `P̃ = lift P'`: over-represented fibres are scaled down and the deficit is placed on the fresh
  symbols, so that `P̃_{XZ} = U_d × P_Z` and `X` is a function of `(Y, Z)` under `P̃`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

section Helpers

lemma tv_triangle {ι : Type*} [Fintype ι] (P Q R : ProbDist ι) :
    tvDistance P R ≤ tvDistance P Q + tvDistance Q R := by
  unfold tvDistance
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => abs_sub_le _ _ _) (by norm_num)

/-- Pinsker in the form `TV ≤ √((ln 2 / 2) η)` when `D(P ‖ Q) ≤ η` (bits). -/
lemma tv_le_sqrt_of_kl {ι : Type*} [Fintype ι] (P Q : ProbDist ι) (hac : AbsCont P Q) {η : ℝ}
    (hη : klDivergence P Q ≤ η) : tvDistance P Q ≤ Real.sqrt (Real.log 2 / 2 * η) := by
  have h := pinsker_inequality P Q hac
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  nlinarith [mul_le_mul_of_nonneg_left hη hl.le]

lemma nplp_eq_log {p : ℝ} (hp : 0 ≤ p) : negPLogP p = -(p * Real.log p) / Real.log 2 := by
  unfold negPLogP log2
  split_ifs with h
  · have : p = 0 := le_antisymm h hp
    subst this; simp
  · ring

variable {α : Type*} [Fintype α]

/-- A weight vector with at most one nonzero entry has `G(v) = 0`. -/
lemma Gu_eq_zero_of_single {v : α → ℝ} (h : ∀ a b, a ≠ b → v a = 0 ∨ v b = 0) : Gu v = 0 := by
  classical
  by_cases hall : ∀ x, v x = 0
  · have : v = fun _ => 0 := funext hall
    rw [this, Gu_zero]
  · push Not at hall
    obtain ⟨a, ha⟩ := hall
    have hoth : ∀ x, x ≠ a → v x = 0 := fun x hx => by
      rcases h x a hx with h1 | h1
      · exact h1
      · exact absurd h1 ha
    unfold Gu
    rw [Finset.sum_eq_single a (fun x _ hx => by rw [hoth x hx, nplp_zero])
        (fun h => absurd (Finset.mem_univ a) h),
      Finset.sum_eq_single a (fun x _ hx => hoth x hx) (fun h => absurd (Finset.mem_univ a) h),
      sub_self]

/-- `G(c, …, c) = d c log₂ d` written with `c = m / d`. -/
lemma Gu_const_div (hd : 2 ≤ Fintype.card α) {m : ℝ} (hm : 0 ≤ m) :
    Gu (fun _ : α => m / Fintype.card α) = m * log2 (Fintype.card α : ℝ) := by
  have hd0 : (0 : ℝ) < Fintype.card α := by exact_mod_cast (show 0 < Fintype.card α by omega)
  unfold Gu
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_nplp_div hd0 hm, mul_div_cancel₀ _ hd0.ne']
  ring

/-- MAP-decoding error versus entropy: `∑ v - max v ≤ (ln 2) G(v)`. -/
lemma mass_sub_max_le_Gu {v : α → ℝ} (hv : ∀ x, 0 ≤ v x) (x0 : α) (hmax : ∀ x, v x ≤ v x0) :
    (∑ x, v x) - v x0 ≤ Real.log 2 * Gu v := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hG0 : 0 ≤ Gu v := Gu_nonneg hv
  rcases eq_or_lt_of_le (hv x0) with h0 | hpos
  · have hz : ∀ x, v x = 0 := fun x => le_antisymm (h0 ▸ hmax x) (hv x)
    simp only [hz, Finset.sum_const_zero, sub_self]
    positivity
  · set s := ∑ x, v x with hs
    have hsx : v x0 ≤ s := Finset.single_le_sum (fun x _ => hv x) (Finset.mem_univ x0)
    have hspos : 0 < s := lt_of_lt_of_le hpos hsx
    -- `(ln 2) G(v) = ∑ v_x (ln s - ln v_x) ≥ s (ln s - ln v_{x0})`
    have hG : Real.log 2 * Gu v = ∑ x, v x * (Real.log s - Real.log (v x)) := by
      have e1 : ∀ x, Real.log 2 * negPLogP (v x) = -(v x * Real.log (v x)) := by
        intro x; rw [nplp_eq_log (hv x)]; field_simp
      have e2 : Real.log 2 * negPLogP s = -(s * Real.log s) := by
        rw [nplp_eq_log hspos.le]; field_simp
      unfold Gu
      rw [← hs, mul_sub, Finset.mul_sum, e2]
      simp_rw [e1]
      rw [show s * Real.log s = ∑ x, v x * Real.log s by rw [← Finset.sum_mul, ← hs],
        sub_neg_eq_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    have hterm : ∀ x, v x * (Real.log s - Real.log (v x0)) ≤ v x * (Real.log s - Real.log (v x)) := by
      intro x
      rcases eq_or_lt_of_le (hv x) with hx0 | hxpos
      · rw [← hx0]; simp
      · exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_log hxpos (hmax x)]) (hv x)
    have hsum : s * (Real.log s - Real.log (v x0)) ≤ Real.log 2 * Gu v := by
      rw [hG, hs, Finset.sum_mul]
      exact Finset.sum_le_sum fun x _ => hterm x
    have hlog : 1 - v x0 / s ≤ Real.log s - Real.log (v x0) := by
      rw [← Real.log_div hspos.ne' hpos.ne']
      have := Real.one_sub_inv_le_log_of_pos (div_pos hspos hpos)
      rwa [inv_div] at this
    have : s - v x0 ≤ s * (Real.log s - Real.log (v x0)) := by
      have := mul_le_mul_of_nonneg_left hlog hspos.le
      rwa [mul_sub, mul_one, mul_div_cancel₀ _ hspos.ne'] at this
    linarith

end Helpers

section Embed

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Embedding `(x, y, z) ↦ (x, inl y, z)` into the augmented alphabet `X × (Y ⊔ X) × Z`. -/
def embL : α × β × γ → α × (β ⊕ α) × γ := fun t => (t.1, Sum.inl t.2.1, t.2.2)

omit [Fintype α] [Fintype β] [Fintype γ] in
lemma embL_injective : Function.Injective (embL (α := α) (β := β) (γ := γ)) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [embL, Prod.mk.injEq, Sum.inl.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

lemma cmi_map_embL (P : ProbDist (α × β × γ)) :
    condMutualInfo (P.map embL) = condMutualInfo P := by
  unfold condMutualInfo
  simp only [map_comp_eq]
  have e2 : ((fun t : α × (β ⊕ α) × γ => (t.2.1, t.2.2)) ∘ embL) =
      (fun w : β × γ => ((Sum.inl w.1 : β ⊕ α), w.2)) ∘ (fun t : α × β × γ => (t.2.1, t.2.2)) :=
    rfl
  have hinj : Function.Injective (fun w : β × γ => ((Sum.inl w.1 : β ⊕ α), w.2)) := by
    rintro ⟨b, c⟩ ⟨b', c'⟩ h
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  rw [e2, ← map_comp_eq P (fun t : α × β × γ => (t.2.1, t.2.2))
      (fun w : β × γ => ((Sum.inl w.1 : β ⊕ α), w.2)), shannonEntropy_map_injective _ hinj,
    shannonEntropy_map_injective _ embL_injective]
  rfl

lemma embL_pmf_inl (P : ProbDist (α × β × γ)) (x : α) (y : β) (z : γ) :
    (P.map embL).pmf (x, Sum.inl y, z) = P.pmf (x, y, z) := by
  classical
  rw [map_pmf_eq_push]
  unfold push
  rw [Finset.sum_eq_single (x, y, z)]
  · simp [embL]
  · rintro ⟨a, b, c⟩ _ hne
    have : embL (a, b, c) ≠ (x, (Sum.inl y : β ⊕ α), z) := fun h =>
      hne (embL_injective (h.trans rfl))
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma embL_pmf_inr (P : ProbDist (α × β × γ)) (x x' : α) (z : γ) :
    (P.map embL).pmf (x, Sum.inr x', z) = 0 := by
  classical
  rw [map_pmf_eq_push]
  unfold push
  refine Finset.sum_eq_zero fun t _ => ?_
  simp [embL]

end Embed

section CondIndep

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma condIndepDist_pmf' (R : ProbDist (α × β × γ)) (a : α) (b : β) (c : γ) :
    (condIndepDist R).pmf (a, b, c) =
      if (∑ x, ∑ y, R.pmf (x, y, c)) = 0 then 0
      else (∑ y, R.pmf (a, y, c)) * (∑ x, R.pmf (x, b, c)) / ∑ x, ∑ y, R.pmf (x, y, c) := by
  have h : (condIndepDist R).pmf (a, b, c) =
      if (R.map (fun t => t.2.2)).pmf c = 0 then 0
      else (R.map (fun t => (t.1, t.2.2))).pmf (a, c) * (R.map (fun t => (t.2.1, t.2.2))).pmf (b, c) /
        (R.map (fun t => t.2.2)).pmf c := rfl
  rw [h, pZ_pmf, pXZ_pmf, pYZ_pmf]

lemma sum_xz_le_z (R : ProbDist (α × β × γ)) (a : α) (c : γ) :
    ∑ y, R.pmf (a, y, c) ≤ ∑ x, ∑ y, R.pmf (x, y, c) :=
  Finset.single_le_sum (f := fun x => ∑ y, R.pmf (x, y, c))
    (fun _ _ => Finset.sum_nonneg fun _ _ => R.nonneg _) (Finset.mem_univ a)

lemma sum_yz_le_z (R : ProbDist (α × β × γ)) (b : β) (c : γ) :
    ∑ x, R.pmf (x, b, c) ≤ ∑ x, ∑ y, R.pmf (x, y, c) := by
  rw [Finset.sum_comm]
  exact Finset.single_le_sum (f := fun y => ∑ x, R.pmf (x, y, c))
    (fun y _ => Finset.sum_nonneg fun x _ => R.nonneg _) (Finset.mem_univ b)

/-- `Q̃ = Q_Z Q_{X|Z} Q_{Y|Z}` is conditionally independent: `I(X;Y|Z)_{Q̃} = 0`. -/
lemma cmi_condIndepDist (R : ProbDist (α × β × γ)) : condMutualInfo (condIndepDist R) = 0 := by
  set S := condIndepDist R with hS
  have hxz : ∀ a c, ∑ y, S.pmf (a, y, c) = ∑ y, R.pmf (a, y, c) := by
    intro a c
    simp_rw [hS, condIndepDist_pmf']
    by_cases h0 : (∑ x, ∑ y, R.pmf (x, y, c)) = 0
    · simp only [h0, ↓reduceIte, Finset.sum_const_zero]
      have := sum_xz_le_z R a c
      linarith [Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) => R.nonneg (a, y, c)]
    · simp only [h0, ↓reduceIte]
      rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm (f := fun y x => R.pmf (x, y, c)),
        mul_div_assoc, div_self h0, mul_one]
  have hyz : ∀ b c, ∑ x, S.pmf (x, b, c) = ∑ x, R.pmf (x, b, c) := by
    intro b c
    simp_rw [hS, condIndepDist_pmf']
    by_cases h0 : (∑ x, ∑ y, R.pmf (x, y, c)) = 0
    · simp only [h0, ↓reduceIte, Finset.sum_const_zero]
      have := sum_yz_le_z R b c
      linarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => R.nonneg (x, b, c)]
    · simp only [h0, ↓reduceIte]
      rw [← Finset.sum_div, ← Finset.sum_mul, mul_comm, mul_div_assoc, div_self h0, mul_one]
  have hz : ∀ c, ∑ x, ∑ y, S.pmf (x, y, c) = ∑ x, ∑ y, R.pmf (x, y, c) := fun c =>
    Finset.sum_congr rfl fun a _ => hxz a c
  have hfix : S = condIndepDist S := by
    refine probDist_ext fun t => ?_
    obtain ⟨a, b, c⟩ := t
    rw [condIndepDist_pmf' S, hz, hxz, hyz, hS, condIndepDist_pmf']
  exact (condMutualInfo_eq_zero_iff S).mpr hfix

end CondIndep

section MAP

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Nonempty α]

/-- A MAP decoder `x̂(y, z) ∈ argmaxₓ P(x, y, z)`. -/
noncomputable def mapDec (P : ProbDist (α × β × γ)) (w : β × γ) : α :=
  Classical.choose
    (Finset.exists_max_image Finset.univ (fun x => P.pmf (x, w)) Finset.univ_nonempty)

lemma mapDec_max (P : ProbDist (α × β × γ)) (w : β × γ) (x : α) :
    P.pmf (x, w) ≤ P.pmf (mapDec P w, w) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ (fun x => P.pmf (x, w))
    Finset.univ_nonempty)).2 x (Finset.mem_univ x)

variable [DecidableEq α]

/-- `P'(x, y, z) = P_{YZ}(y, z) 1{x = x̂(y, z)}`. -/
noncomputable def mapProj (P : ProbDist (α × β × γ)) : ProbDist (α × β × γ) where
  pmf t := if t.1 = mapDec P t.2 then ∑ x, P.pmf (x, t.2) else 0
  nonneg t := by
    split_ifs
    · exact Finset.sum_nonneg fun _ _ => P.nonneg _
    · exact le_rfl
  sum_one := by
    rw [Fintype.sum_prod_type_right]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Fintype.sum_prod_type_right]
    exact P.sum_one

lemma mapProj_pmf (P : ProbDist (α × β × γ)) (x : α) (w : β × γ) :
    (mapProj P).pmf (x, w) = if x = mapDec P w then ∑ x', P.pmf (x', w) else 0 := rfl

lemma mapProj_single (P : ProbDist (α × β × γ)) (w : β × γ) (a b : α) (hab : a ≠ b) :
    (mapProj P).pmf (a, w) = 0 ∨ (mapProj P).pmf (b, w) = 0 := by
  rw [mapProj_pmf, mapProj_pmf]
  by_cases ha : a = mapDec P w
  · right
    have : b ≠ mapDec P w := fun hb => hab (ha.trans hb.symm)
    simp [this]
  · left; simp [ha]

lemma mapProj_Z (P : ProbDist (α × β × γ)) (c : γ) :
    ∑ x, ∑ y, (mapProj P).pmf (x, y, c) = ∑ x, ∑ y, P.pmf (x, y, c) := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x y => P.pmf (x, y, c))]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [mapProj_pmf]
  simp [Finset.sum_ite_eq']

/-- `TV(P, P') = ∑_{y,z} (P_{YZ}(y,z) - maxₓ P(x,y,z)) ≤ (ln 2) H(X | Y, Z)_P`. -/
lemma tv_mapProj_le (P : ProbDist (α × β × γ)) :
    tvDistance P (mapProj P) ≤ Real.log 2 * condEntropy P := by
  have hw : ∀ w : β × γ, ∑ x, |P.pmf (x, w) - (mapProj P).pmf (x, w)| =
      2 * ((∑ x, P.pmf (x, w)) - P.pmf (mapDec P w, w)) := by
    intro w
    simp_rw [mapProj_pmf]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (mapDec P w))]
    have hrest : ∑ x ∈ Finset.univ.erase (mapDec P w),
        |P.pmf (x, w) - (if x = mapDec P w then ∑ x', P.pmf (x', w) else 0)| =
        ∑ x ∈ Finset.univ.erase (mapDec P w), P.pmf (x, w) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.ne_of_mem_erase hx, ↓reduceIte, sub_zero, abs_of_nonneg (P.nonneg _)]
    rw [hrest, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    simp only [↓reduceIte]
    have hle : P.pmf (mapDec P w, w) ≤ ∑ x', P.pmf (x', w) :=
      Finset.single_le_sum (fun x _ => P.nonneg (x, w)) (Finset.mem_univ _)
    rw [abs_of_nonpos (by linarith)]
    ring
  unfold tvDistance
  rw [Fintype.sum_prod_type_right]
  simp_rw [hw]
  rw [condEntropy_eq_sum_Gu, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have := mass_sub_max_le_Gu (fun x => P.nonneg (x, w)) (mapDec P w) (mapDec_max P w)
  linarith

end MAP

section Lift

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- `P_{XZ}(x, z)` as a sum. -/
noncomputable def cXZ (R : ProbDist (α × β × γ)) (x : α) (z : γ) : ℝ := ∑ y, R.pmf (x, y, z)
/-- `P_Z(z) / d`. -/
noncomputable def tgt (R : ProbDist (α × β × γ)) (z : γ) : ℝ :=
  (∑ x, ∑ y, R.pmf (x, y, z)) / Fintype.card α
/-- Scaling factor `min(1, (P_Z(z)/d) / P_{XZ}(x,z))`. -/
noncomputable def scl (R : ProbDist (α × β × γ)) (x : α) (z : γ) : ℝ :=
  if cXZ R x z ≤ tgt R z then 1 else tgt R z / cXZ R x z

lemma cXZ_nonneg (R : ProbDist (α × β × γ)) (x : α) (z : γ) : 0 ≤ cXZ R x z :=
  Finset.sum_nonneg fun _ _ => R.nonneg _

lemma tgt_nonneg (R : ProbDist (α × β × γ)) (z : γ) : 0 ≤ tgt R z :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => R.nonneg _)
    (Nat.cast_nonneg _)

lemma scl_bounds (R : ProbDist (α × β × γ)) (x : α) (z : γ) :
    0 ≤ scl R x z ∧ scl R x z ≤ 1 := by
  unfold scl
  split_ifs with h
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h
    have hc : 0 < cXZ R x z := lt_of_le_of_lt (tgt_nonneg R z) h
    exact ⟨div_nonneg (tgt_nonneg R z) hc.le, (div_le_one hc).mpr h.le⟩

lemma scl_key (R : ProbDist (α × β × γ)) (x : α) (z : γ) :
    scl R x z * cXZ R x z + max 0 (tgt R z - cXZ R x z) = tgt R z := by
  unfold scl
  split_ifs with h
  · rw [max_eq_right (by linarith)]; ring
  · push Not at h
    have hc : 0 < cXZ R x z := lt_of_le_of_lt (tgt_nonneg R z) h
    rw [max_eq_left (by linarith), div_mul_cancel₀ _ hc.ne']
    ring

lemma one_sub_scl_mul (R : ProbDist (α × β × γ)) (x : α) (z : γ) :
    (1 - scl R x z) * cXZ R x z = max 0 (cXZ R x z - tgt R z) := by
  unfold scl
  split_ifs with h
  · rw [max_eq_left (by linarith)]; ring
  · push Not at h
    have hc : 0 < cXZ R x z := lt_of_le_of_lt (tgt_nonneg R z) h
    rw [max_eq_right (by linarith), sub_mul, div_mul_cancel₀ _ hc.ne']
    ring

variable [DecidableEq α]

/-- The lifted weights: scaled `R` on `Y`, deficit `max(0, P_Z/d - P_{XZ})` on the fresh symbol
`y*_x = inr x`. -/
noncomputable def liftF (R : ProbDist (α × β × γ)) (t : α × (β ⊕ α) × γ) : ℝ :=
  Sum.elim (fun y => scl R t.1 t.2.2 * R.pmf (t.1, y, t.2.2))
    (fun x' => if t.1 = x' then max 0 (tgt R t.2.2 - cXZ R t.1 t.2.2) else 0) t.2.1

lemma liftF_nonneg (R : ProbDist (α × β × γ)) (t : α × (β ⊕ α) × γ) : 0 ≤ liftF R t := by
  obtain ⟨x, y', z⟩ := t
  cases y' with
  | inl y => exact mul_nonneg (scl_bounds R x z).1 (R.nonneg _)
  | inr x' =>
    change 0 ≤ if x = x' then max 0 (tgt R z - cXZ R x z) else 0
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl

lemma liftF_fibre (R : ProbDist (α × β × γ)) (x : α) (z : γ) :
    ∑ y', liftF R (x, y', z) = tgt R z := by
  rw [Fintype.sum_sum_type]
  change ∑ y, scl R x z * R.pmf (x, y, z) +
    ∑ x', (if x = x' then max 0 (tgt R z - cXZ R x z) else 0) = tgt R z
  rw [← Finset.mul_sum, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  exact scl_key R x z

omit [DecidableEq α] in
lemma sum_cZ (R : ProbDist (α × β × γ)) : ∑ z, ∑ x, ∑ y, R.pmf (x, y, z) = 1 := by
  rw [← R.sum_one, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

omit [DecidableEq α] in
lemma sum_tgt [Nonempty α] (R : ProbDist (α × β × γ)) : ∑ _x : α, ∑ z, tgt R z = 1 := by
  have hd : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, tgt]
  simp_rw [mul_div_cancel₀ _ hd]
  exact sum_cZ R

omit [DecidableEq α] in
lemma sum_triple (F : α × (β ⊕ α) × γ → ℝ) :
    ∑ t, F t = ∑ x, ∑ z, ∑ y', F (x, y', z) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- `P̃` as a distribution on `X × (Y ⊔ X) × Z`. -/
noncomputable def liftD [Nonempty α] (R : ProbDist (α × β × γ)) :
    ProbDist (α × (β ⊕ α) × γ) where
  pmf := liftF R
  nonneg := liftF_nonneg R
  sum_one := by
    rw [sum_triple]
    simp_rw [liftF_fibre]
    exact sum_tgt R

variable [Nonempty α]

lemma liftD_XZ (R : ProbDist (α × β × γ)) (x : α) (z : γ) :
    ((liftD R).map (fun t => (t.1, t.2.2))).pmf (x, z) = tgt R z := by
  rw [pXZ_pmf]
  exact liftF_fibre R x z

lemma condEntropy_liftD (R : ProbDist (α × β × γ))
    (hR : ∀ (w : β × γ) (a b : α), a ≠ b → R.pmf (a, w) = 0 ∨ R.pmf (b, w) = 0) :
    condEntropy (liftD R) = 0 := by
  rw [condEntropy_eq_sum_Gu]
  refine Finset.sum_eq_zero fun w _ => Gu_eq_zero_of_single ?_
  obtain ⟨y', z⟩ := w
  intro a b hab
  cases y' with
  | inl y =>
    change scl R a z * R.pmf (a, y, z) = 0 ∨ scl R b z * R.pmf (b, y, z) = 0
    rcases hR (y, z) a b hab with h | h
    · left; rw [h, mul_zero]
    · right; rw [h, mul_zero]
  | inr x' =>
    change (if a = x' then max 0 (tgt R z - cXZ R a z) else 0) = 0 ∨
      (if b = x' then max 0 (tgt R z - cXZ R b z) else 0) = 0
    by_cases ha : a = x'
    · right; have : b ≠ x' := fun hb => hab (ha.trans hb.symm); simp [this]
    · left; simp [ha]

lemma cmi_liftD (hd : 2 ≤ Fintype.card α) (R : ProbDist (α × β × γ))
    (hR : ∀ (w : β × γ) (a b : α), a ≠ b → R.pmf (a, w) = 0 ∨ R.pmf (b, w) = 0) :
    condMutualInfo (liftD R) = log2 (Fintype.card α : ℝ) := by
  rw [cmi_eq_condEntropy_sub, condEntropy_liftD R hR, sub_zero, condEntropy_eq_sum_Gu]
  simp_rw [liftD_XZ]
  have : ∀ z : γ, Gu (fun _ : α => tgt R z) =
      (∑ x, ∑ y, R.pmf (x, y, z)) * log2 (Fintype.card α : ℝ) := fun z =>
    Gu_const_div hd (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => R.nonneg _)
  simp_rw [this]
  rw [← Finset.sum_mul]
  rw [sum_cZ R, one_mul]

lemma tv_liftD (R : ProbDist (α × β × γ)) :
    tvDistance (liftD R) (R.map embL) = (1 / 2) * ∑ x, ∑ z, |cXZ R x z - tgt R z| := by
  unfold tvDistance
  congr 1
  rw [sum_triple]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_sum_type]
  simp_rw [embL_pmf_inl, embL_pmf_inr]
  change ∑ y, |scl R x z * R.pmf (x, y, z) - R.pmf (x, y, z)| +
    ∑ x', |(if x = x' then max 0 (tgt R z - cXZ R x z) else 0) - 0| = _
  have h1 : ∀ y, |scl R x z * R.pmf (x, y, z) - R.pmf (x, y, z)| =
      (1 - scl R x z) * R.pmf (x, y, z) := by
    intro y
    rw [abs_of_nonpos (by nlinarith [(scl_bounds R x z).2, R.nonneg (x, y, z)])]
    ring
  simp_rw [h1, sub_zero]
  rw [← Finset.mul_sum]
  change (1 - scl R x z) * cXZ R x z + _ = _
  rw [one_sub_scl_mul, Finset.sum_eq_single x]
  · simp only [↓reduceIte]
    rw [abs_of_nonneg (le_max_left (0 : ℝ) _)]
    rcases le_total (cXZ R x z) (tgt R z) with h | h
    · rw [max_eq_left (show cXZ R x z - tgt R z ≤ 0 by linarith),
        max_eq_right (show (0 : ℝ) ≤ tgt R z - cXZ R x z by linarith),
        abs_of_nonpos (show cXZ R x z - tgt R z ≤ 0 by linarith)]
      ring
    · rw [max_eq_right (show (0 : ℝ) ≤ cXZ R x z - tgt R z by linarith),
        max_eq_left (show tgt R z - cXZ R x z ≤ 0 by linarith),
        abs_of_nonneg (show (0 : ℝ) ≤ cXZ R x z - tgt R z by linarith)]
      ring
  · intro x' _ hx'; simp [Ne.symm hx']
  · intro h; exact absurd (Finset.mem_univ _) h

end Lift

section Main

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- `D(A ‖ U_d × A_Z) = log₂ d - H(X | Z)_A`. -/
lemma kl_uniform_prod [Nonempty α] (A : ProbDist (α × γ)) :
    klDivergence A ((ProbDist.uniform : ProbDist α).prod A.snd) =
      log2 (Fintype.card α : ℝ) - condEntropy A := by
  have hd : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hterm : ∀ t : α × γ, (if A.pmf t ≤ 0 then 0 else
      A.pmf t * log2 (A.pmf t / ((ProbDist.uniform : ProbDist α).prod A.snd).pmf t)) =
      A.pmf t * log2 (Fintype.card α : ℝ) - negPLogP (A.pmf t) -
        A.pmf t * log2 (A.snd.pmf t.2) := by
    rintro ⟨x, z⟩
    change (if A.pmf (x, z) ≤ 0 then 0 else
      A.pmf (x, z) * log2 (A.pmf (x, z) / (1 / (Fintype.card α : ℝ) * A.snd.pmf z))) = _
    rw [nplp_eq_log (A.nonneg _)]
    split_ifs with h
    · have h0 : A.pmf (x, z) = 0 := le_antisymm h (A.nonneg _)
      rw [h0]; ring
    · push Not at h
      have hs : A.pmf (x, z) ≤ A.snd.pmf z :=
        Finset.single_le_sum (f := fun a => A.pmf (a, z)) (fun a _ => A.nonneg _)
          (Finset.mem_univ x)
      have hspos : 0 < A.snd.pmf z := lt_of_lt_of_le h hs
      unfold log2
      rw [show A.pmf (x, z) / (1 / (Fintype.card α : ℝ) * A.snd.pmf z) =
          A.pmf (x, z) * Fintype.card α / A.snd.pmf z by field_simp,
        Real.log_div (by positivity) hspos.ne', Real.log_mul h.ne' hd.ne']
      field_simp
      ring
  unfold klDivergence condEntropy
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, A.sum_one, one_mul]
  have hZ : ∑ t : α × γ, A.pmf t * log2 (A.snd.pmf t.2) = -shannonEntropy A.snd := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type_right, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    change ∑ x, A.pmf (x, z) * log2 (A.snd.pmf z) = _
    rw [← Finset.sum_mul]
    change (A.snd.pmf z) * log2 (A.snd.pmf z) = -negPLogP (A.snd.pmf z)
    rw [nplp_eq_log (A.snd.nonneg z)]
    unfold log2
    field_simp
  rw [hZ]
  unfold shannonEntropy
  ring

/-- **Lemma 1 (classical part)**: if `|X| = d ≥ 2`, `I(X;Y|Z)_P ≥ log₂ d - η` and
`I(X;Y|Z)_Q ≤ η`, then on `X × (Y ⊔ X) × Z` there are `P̃, Q̃` with `I(X;Y|Z)_{P̃} = log₂ d`,
`I(X;Y|Z)_{Q̃} = 0` and `TV(P̃, Q̃) ≤ TV(P, Q) + 2 (ln 2) η + √(2 (ln 2) η)`. -/
theorem stability_classical (hd : 2 ≤ Fintype.card α) {η : ℝ} (hη : 0 ≤ η)
    (P Q : ProbDist (α × β × γ)) (hP : log2 (Fintype.card α : ℝ) - η ≤ condMutualInfo P)
    (hQ : condMutualInfo Q ≤ η) :
    ∃ P' Q' : ProbDist (α × (β ⊕ α) × γ),
      condMutualInfo P' = log2 (Fintype.card α : ℝ) ∧ condMutualInfo Q' = 0 ∧
      tvDistance P' Q' ≤
        tvDistance P Q + 2 * Real.log 2 * η + Real.sqrt (2 * Real.log 2 * η) := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A : ProbDist (α × γ) := P.map (fun t => (t.1, t.2.2)) with hA
  set U : ProbDist (α × γ) := (ProbDist.uniform : ProbDist α).prod A.snd with hU
  have hsplit := cmi_eq_condEntropy_sub P
  have hA1 := condEntropy_le_log2_card A
  have hP0 := condEntropy_nonneg P
  have hCEP : condEntropy P ≤ η := by rw [← hA] at hsplit; linarith
  have hKL : klDivergence A U ≤ η := by rw [hU, kl_uniform_prod]; linarith
  have hac : AbsCont A U := by
    rintro ⟨x, z⟩ h0
    change 1 / (Fintype.card α : ℝ) * A.snd.pmf z = 0 at h0
    have hd0 : (1 / (Fintype.card α : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
      positivity
    have hs0 : A.snd.pmf z = 0 := (mul_eq_zero.mp h0).resolve_left hd0
    have hs : A.pmf (x, z) ≤ A.snd.pmf z :=
      Finset.single_le_sum (f := fun a => A.pmf (a, z)) (fun a _ => A.nonneg _)
        (Finset.mem_univ x)
    linarith [A.nonneg (x, z)]
  have hTVA : tvDistance A U ≤ Real.sqrt (Real.log 2 / 2 * η) := tv_le_sqrt_of_kl A U hac hKL
  set P1 := mapProj P with hP1
  have h1 : tvDistance P P1 ≤ Real.log 2 * η :=
    (tv_mapProj_le P).trans (mul_le_mul_of_nonneg_left hCEP hl.le)
  -- the lift step
  have htgt : ∀ z, tgt P1 z = tgt P z := fun z => by unfold tgt; rw [hP1, mapProj_Z]
  have hAeq : tvDistance A U = (1 / 2) * ∑ x, ∑ z, |cXZ P x z - tgt P z| := by
    unfold tvDistance
    rw [Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    change |A.pmf (x, z) - 1 / (Fintype.card α : ℝ) * ∑ x', A.pmf (x', z)| = _
    simp_rw [hA, pXZ_pmf]
    unfold cXZ tgt
    rw [one_div_mul_eq_div]
  have hcP : (1 / 2) * ∑ x, ∑ z, |cXZ P1 x z - cXZ P x z| ≤ tvDistance P P1 := by
    rw [tvDistance_comm]
    unfold tvDistance
    rw [Fintype.sum_prod_type]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_le_sum fun z _ => ?_
    unfold cXZ
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hlift : tvDistance (liftD P1) (P1.map embL) ≤ tvDistance P P1 + tvDistance A U := by
    rw [tv_liftD, hAeq]
    have : ∀ x z, |cXZ P1 x z - tgt P1 z| ≤ |cXZ P1 x z - cXZ P x z| + |cXZ P x z - tgt P z| :=
      fun x z => by rw [htgt]; exact abs_sub_le _ _ _
    have hs : (1 / 2) * ∑ x, ∑ z, |cXZ P1 x z - tgt P1 z| ≤
        (1 / 2) * ∑ x, ∑ z, |cXZ P1 x z - cXZ P x z| +
          (1 / 2) * ∑ x, ∑ z, |cXZ P x z - tgt P z| := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun z _ => this x z
    linarith
  refine ⟨liftD P1, condIndepDist (Q.map embL), cmi_liftD hd P1 (mapProj_single P),
    cmi_condIndepDist _, ?_⟩
  have hQe : tvDistance (Q.map embL) (condIndepDist (Q.map embL)) ≤
      Real.sqrt (Real.log 2 / 2 * η) :=
    tv_le_sqrt_of_kl _ _ (absCont_condIndepDist _)
      (by rw [← condMutualInfo_eq_klDivergence, cmi_map_embL]; exact hQ)
  have hPQ := tvDistance_map_le embL P Q
  have hP1P := tvDistance_map_le embL P1 P
  have hsq : Real.sqrt (Real.log 2 / 2 * η) + Real.sqrt (Real.log 2 / 2 * η) =
      Real.sqrt (2 * Real.log 2 * η) := by
    have h0 : 0 ≤ Real.sqrt (Real.log 2 / 2 * η) := Real.sqrt_nonneg _
    have hsq' := Real.sq_sqrt (show 0 ≤ Real.log 2 / 2 * η by positivity)
    rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt (Real.log 2 / 2 * η) +
      Real.sqrt (Real.log 2 / 2 * η) by positivity)]
    congr 1
    nlinarith
  have t1 := tv_triangle (liftD P1) (P1.map embL) (condIndepDist (Q.map embL))
  have t2 := tv_triangle (P1.map embL) (P.map embL) (condIndepDist (Q.map embL))
  have t3 := tv_triangle (P.map embL) (Q.map embL) (condIndepDist (Q.map embL))
  rw [tvDistance_comm P P1] at h1
  have := tvDistance_comm P P1
  linarith

end Main

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
