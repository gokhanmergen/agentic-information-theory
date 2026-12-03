import InfoTheory.Solutions.MrsGerberGeneral
import InfoTheory.Bridge
import Mathlib.GroupTheory.Nilpotent

/-!
# Sum-entropy extremal functions on a finite abelian group

Basic objects of the manuscript `paper/mrs-gerber-cyclic-groups-disproof/main.tex`
for an arbitrary finite abelian group `G` (written additively):

* `sumDist P Q` — the law of `X + Y` for independent `X ~ P`, `Y ~ Q`;
* `fGe G u v` — the paper's `f_G(u, v) = inf { H(X+Y) : H(X) ≥ u, H(Y) ≥ v }`, eq. (1);
* `fEq G u v` — the paper's `f̃_G(u, v) = min { H(X+Y) : H(X) = u, H(Y) = v }`, eq. (2)
  (Jog–Anantharam's own function); the infimum is taken with `sInf`, which equals the
  minimum whenever the feasible set is nonempty (the minimum is attained by compactness).

Proved here:
* the max bound `H(X + Y) ≥ max (H X) (H Y)` (paper eq. (3));
* existence of subgroups of every order `d ∣ |G|`;
* Remark 1 (exact values outside the competing interval), for every subgroup `K ≤ G`;
* Proposition 1 (subgroup endpoint bounds and the secant line), for every finite abelian `G`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.PaperProofs.MrsGerberCyclicGroups

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ### Generic `ProbDist` helpers -/

section Generic

variable {α β : Type*} [Fintype α] [Fintype β]

lemma pd_ext {P Q : ProbDist α} (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; funext a; exact h a

lemma pmf_map (f : α → β) (P : ProbDist α) (b : β) :
    (P.map f).pmf b = ∑ a : α, if f a = b then P.pmf a else 0 :=
  InfoTheory.Solutions.MrsGerberGeneral.pmf_map_apply f P b

lemma fst_eq_map_fst' (U : ProbDist (α × β)) : U.fst = U.map Prod.fst := by
  apply pd_ext; intro a
  rw [pmf_map, Fintype.sum_prod_type]
  simp only [ProbDist.fst]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'; simp [ha']
  · simp

lemma snd_eq_map_snd' (U : ProbDist (α × β)) : U.snd = U.map Prod.snd := by
  apply pd_ext; intro b
  rw [pmf_map, Fintype.sum_prod_type]
  simp only [ProbDist.snd]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; simp [hb']
  · simp

lemma prod_snd' (P : ProbDist α) (Q : ProbDist β) : (P.prod Q).snd = Q := by
  apply pd_ext; intro b
  simp only [ProbDist.snd, ProbDist.prod]
  rw [← Finset.sum_mul, P.sum_one, one_mul]

/-- `negPLogP` is continuous on all of `ℝ`. -/
lemma continuous_negPLogP' : Continuous negPLogP := by
  have h : negPLogP = fun p => Real.negMulLog (max p 0) / Real.log 2 := by
    funext p
    rcases le_or_gt p 0 with hp | hp
    · simp [negPLogP, hp, max_eq_right hp]
    · rw [max_eq_left hp.le, negPLogP_eq_negMulLog hp.le]
  rw [h]
  exact (Real.continuous_negMulLog.comp (continuous_id.max continuous_const)).div_const _

/-- The mixture `(1 - s) P₀ + s P₁` for `s ∈ [0, 1]`. -/
def mixDist (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (P₀ P₁ : ProbDist α) : ProbDist α where
  pmf a := (1 - s) * P₀.pmf a + s * P₁.pmf a
  nonneg a := add_nonneg (mul_nonneg (by linarith) (P₀.nonneg a)) (mul_nonneg hs0 (P₁.nonneg a))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P₀.sum_one, P₁.sum_one]
    ring

/-- Intermediate value property of entropy along a segment. -/
lemma exists_mix_entropy_eq (P₀ P₁ : ProbDist α) {h : ℝ}
    (h0 : shannonEntropy P₀ ≤ h) (h1 : h ≤ shannonEntropy P₁) :
    ∃ (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1), shannonEntropy (mixDist s hs0 hs1 P₀ P₁) = h := by
  let F : ℝ → ℝ := fun s => ∑ a : α, negPLogP ((1 - s) * P₀.pmf a + s * P₁.pmf a)
  have hF : Continuous F := by
    exact continuous_finsetSum _ fun a _ => continuous_negPLogP'.comp (by fun_prop)
  have hF0 : F 0 = shannonEntropy P₀ := by simp [F, shannonEntropy]
  have hF1 : F 1 = shannonEntropy P₁ := by simp [F, shannonEntropy]
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ :=
    intermediate_value_Icc (zero_le_one' ℝ) hF.continuousOn (show h ∈ Set.Icc (F 0) (F 1) by
      rw [hF0, hF1]; exact ⟨h0, h1⟩)
  exact ⟨s, hs0, hs1, hs⟩

/-- Point mass. -/
def pointMass (a₀ : α) : ProbDist α where
  pmf a := if a = a₀ then 1 else 0
  nonneg a := by split_ifs <;> norm_num
  sum_one := by simp

lemma shannonEntropy_pointMass (a₀ : α) : shannonEntropy (pointMass a₀) = 0 := by
  unfold shannonEntropy
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [pointMass]
  split_ifs
  · simp [negPLogP, log2]
  · exact negPLogP_zero

end Generic

/-! ### Sum laws and the extremal functions -/

section Group

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Law of `X + Y` for independent `X ~ P`, `Y ~ Q` on `G` (the group convolution `P * Q`). -/
def sumDist (P Q : ProbDist G) : ProbDist G :=
  (P.prod Q).map (fun z : G × G => z.1 + z.2)

variable (G) in
/-- The paper's `f_G(u, v)`, eq. (1): `inf { H(X + Y) : X, Y independent, H(X) ≥ u, H(Y) ≥ v }`. -/
def fGe (u v : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ P Q : ProbDist G, u ≤ shannonEntropy P ∧ v ≤ shannonEntropy Q ∧
    r = shannonEntropy (sumDist P Q) }

variable (G) in
/-- The paper's `f̃_G(u, v)`, eq. (2) (Jog–Anantharam, arXiv:1207.6355, eq. (3)):
`min { H(X + Y) : X, Y independent, H(X) = u, H(Y) = v }`. -/
def fEq (u v : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ P Q : ProbDist G, shannonEntropy P = u ∧ shannonEntropy Q = v ∧
    r = shannonEntropy (sumDist P Q) }

lemma fGe_bddBelow (u v : ℝ) : BddBelow { r : ℝ | ∃ P Q : ProbDist G, u ≤ shannonEntropy P ∧
    v ≤ shannonEntropy Q ∧ r = shannonEntropy (sumDist P Q) } :=
  ⟨0, by rintro r ⟨P, Q, -, -, rfl⟩; exact shannonEntropy_nonneg _⟩

lemma fEq_bddBelow (u v : ℝ) : BddBelow { r : ℝ | ∃ P Q : ProbDist G, shannonEntropy P = u ∧
    shannonEntropy Q = v ∧ r = shannonEntropy (sumDist P Q) } :=
  ⟨0, by rintro r ⟨P, Q, -, -, rfl⟩; exact shannonEntropy_nonneg _⟩

lemma fGe_le_of_mem {u v : ℝ} {P Q : ProbDist G} (hP : u ≤ shannonEntropy P)
    (hQ : v ≤ shannonEntropy Q) : fGe G u v ≤ shannonEntropy (sumDist P Q) :=
  csInf_le (fGe_bddBelow u v) ⟨P, Q, hP, hQ, rfl⟩

lemma fEq_le_of_mem {u v : ℝ} {P Q : ProbDist G} (hP : shannonEntropy P = u)
    (hQ : shannonEntropy Q = v) : fEq G u v ≤ shannonEntropy (sumDist P Q) :=
  csInf_le (fEq_bddBelow u v) ⟨P, Q, hP, hQ, rfl⟩

lemma le_fGe {u v b : ℝ} (hne : ∃ P Q : ProbDist G, u ≤ shannonEntropy P ∧ v ≤ shannonEntropy Q)
    (h : ∀ P Q : ProbDist G, u ≤ shannonEntropy P → v ≤ shannonEntropy Q →
      b ≤ shannonEntropy (sumDist P Q)) : b ≤ fGe G u v := by
  obtain ⟨P, Q, hP, hQ⟩ := hne
  exact le_csInf ⟨_, P, Q, hP, hQ, rfl⟩ (by rintro r ⟨P, Q, hP, hQ, rfl⟩; exact h P Q hP hQ)

lemma le_fEq {u v b : ℝ} (hne : ∃ P Q : ProbDist G, shannonEntropy P = u ∧ shannonEntropy Q = v)
    (h : ∀ P Q : ProbDist G, shannonEntropy P = u → shannonEntropy Q = v →
      b ≤ shannonEntropy (sumDist P Q)) : b ≤ fEq G u v := by
  obtain ⟨P, Q, hP, hQ⟩ := hne
  exact le_csInf ⟨_, P, Q, hP, hQ, rfl⟩ (by rintro r ⟨P, Q, hP, hQ, rfl⟩; exact h P Q hP hQ)

/-- `f_G ≤ f̃_G` wherever the equality-constrained feasible set is nonempty. -/
lemma fGe_le_fEq {u v : ℝ}
    (hne : ∃ P Q : ProbDist G, shannonEntropy P = u ∧ shannonEntropy Q = v) :
    fGe G u v ≤ fEq G u v :=
  le_fEq hne fun _ _ hP hQ => fGe_le_of_mem hP.ge hQ.ge

lemma sumDist_pmf (P Q : ProbDist G) (z : G) :
    (sumDist P Q).pmf z = ∑ x : G, P.pmf x * Q.pmf (z - x) := by
  unfold sumDist
  rw [pmf_map, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ProbDist.prod]
  rw [Finset.sum_eq_single (z - x)]
  · simp
  · intro y _ hy
    rw [if_neg]
    intro h; apply hy; rw [← h]; abel
  · simp

lemma sumDist_comm (P Q : ProbDist G) : sumDist P Q = sumDist Q P := by
  apply pd_ext; intro z
  rw [sumDist_pmf, sumDist_pmf]
  exact Fintype.sum_equiv (Equiv.subLeft z) _ _ (fun x => by
    simp [Equiv.subLeft, mul_comm])

/-- `H(X) ≤ H(X + Y)` for independent `X, Y` (paper eq. (3)). -/
lemma entropy_le_sumDist_left (P Q : ProbDist G) :
    shannonEntropy P ≤ shannonEntropy (sumDist P Q) := by
  let e : G × G ≃ G × G :=
    { toFun := fun z => (z.1 + z.2, z.2)
      invFun := fun w => (w.1 - w.2, w.2)
      left_inv := fun z => by simp
      right_inv := fun w => by simp }
  let U := (P.prod Q).map e
  have hU : shannonEntropy U = shannonEntropy P + shannonEntropy Q := by
    rw [shannonEntropy_map_equiv e, shannonEntropy_prod]
  have hfst : U.fst = sumDist P Q := by
    rw [fst_eq_map_fst', map_comp_eq]; rfl
  have hsnd : U.snd = Q := by
    rw [snd_eq_map_snd', map_comp_eq]
    show (P.prod Q).map Prod.snd = Q
    rw [← snd_eq_map_snd']
    exact prod_snd' P Q
  have h := shannonEntropy_subadd U
  rw [hU, hfst, hsnd] at h
  linarith

/-- `H(Y) ≤ H(X + Y)` for independent `X, Y` (paper eq. (3)). -/
lemma entropy_le_sumDist_right (P Q : ProbDist G) :
    shannonEntropy Q ≤ shannonEntropy (sumDist P Q) := by
  rw [sumDist_comm]; exact entropy_le_sumDist_left Q P

/-! ### Subgroups: uniform laws, supported and invariant laws -/

/-- Uniform law `U_K` on a subgroup `K`. -/
def unifOn (K : AddSubgroup G) : ProbDist G where
  pmf x := if x ∈ K then 1 / (Nat.card K : ℝ) else 0
  nonneg x := by
    split_ifs
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl
  sum_one := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun x : G => x ∈ K)).card = Nat.card K := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard]
    have hpos : (0 : ℝ) < Nat.card K := by exact_mod_cast Nat.card_pos
    field_simp

lemma card_filter_mem (K : AddSubgroup G) :
    (Finset.univ.filter (fun x : G => x ∈ K)).card = Nat.card K := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma shannonEntropy_unifOn (K : AddSubgroup G) :
    shannonEntropy (unifOn K) = log2 (Nat.card K) := by
  unfold shannonEntropy unifOn
  have hpos : (0 : ℝ) < Nat.card K := by exact_mod_cast Nat.card_pos
  simp only
  have : ∀ x : G, negPLogP (if x ∈ K then 1 / (Nat.card K : ℝ) else 0) =
      if x ∈ K then negPLogP (1 / (Nat.card K : ℝ)) else 0 := by
    intro x; split_ifs <;> simp [negPLogP_zero]
  simp_rw [this]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_filter_mem]
  unfold negPLogP log2
  rw [if_neg (not_le.mpr (by positivity)), one_div, Real.log_inv]
  field_simp

/-- `P` is supported on the subgroup `K`. -/
def SupportedOn (K : AddSubgroup G) (P : ProbDist G) : Prop := ∀ x, x ∉ K → P.pmf x = 0

/-- `Q` is `K`-invariant: `Q(z + k) = Q(z)` for all `k ∈ K`. -/
def InvariantUnder (K : AddSubgroup G) (Q : ProbDist G) : Prop :=
  ∀ z k, k ∈ K → Q.pmf (z + k) = Q.pmf z

lemma unifOn_supported (K : AddSubgroup G) : SupportedOn K (unifOn K) := by
  intro x hx; simp [unifOn, hx]

lemma unifOn_invariant (K : AddSubgroup G) : InvariantUnder K (unifOn K) := by
  intro z k hk
  simp only [unifOn, K.add_mem_cancel_right hk]

lemma uniform_invariant (K : AddSubgroup G) : InvariantUnder K (ProbDist.uniform : ProbDist G) := by
  intro z k _; rfl

lemma pointMass_supported (K : AddSubgroup G) : SupportedOn K (pointMass (0 : G)) := by
  intro x hx
  have : x ≠ 0 := fun h => hx (h ▸ K.zero_mem)
  simp [pointMass, this]

lemma mix_supported (K : AddSubgroup G) {P₀ P₁ : ProbDist G} (h0 : SupportedOn K P₀)
    (h1 : SupportedOn K P₁) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    SupportedOn K (mixDist s hs0 hs1 P₀ P₁) := by
  intro x hx; simp [mixDist, h0 x hx, h1 x hx]

lemma mix_invariant (K : AddSubgroup G) {P₀ P₁ : ProbDist G} (h0 : InvariantUnder K P₀)
    (h1 : InvariantUnder K P₁) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    InvariantUnder K (mixDist s hs0 hs1 P₀ P₁) := by
  intro z k hk; simp [mixDist, h0 z k hk, h1 z k hk]

lemma card_subgroup_le (K : AddSubgroup G) : (Nat.card K : ℝ) ≤ Fintype.card G := by
  rw [← Nat.card_eq_fintype_card]
  exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective

lemma log2_card_subgroup_le (K : AddSubgroup G) :
    log2 (Nat.card K) ≤ log2 (Fintype.card G) := by
  unfold log2
  have hpos : (0 : ℝ) < Nat.card K := by exact_mod_cast Nat.card_pos
  exact div_le_div_of_nonneg_right (Real.log_le_log hpos (card_subgroup_le K))
    (Real.log_pos one_lt_two).le

lemma log2_card_subgroup_nonneg (K : AddSubgroup G) : 0 ≤ log2 (Nat.card K) := by
  unfold log2
  have h1 : (1 : ℝ) ≤ Nat.card K := by exact_mod_cast Nat.card_pos
  exact div_nonneg (Real.log_nonneg h1) (Real.log_pos one_lt_two).le

/-- Every value in `[0, log₂ |K|]` is the entropy of a law supported on `K`. -/
lemma exists_supported_entropy_eq (K : AddSubgroup G) {h : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ log2 (Nat.card K)) : ∃ P : ProbDist G, SupportedOn K P ∧ shannonEntropy P = h := by
  obtain ⟨s, hs0, hs1, hs⟩ := exists_mix_entropy_eq (h := h) (pointMass (0 : G)) (unifOn K)
    (by rw [shannonEntropy_pointMass]; exact h0) (by rw [shannonEntropy_unifOn]; exact h1)
  exact ⟨_, mix_supported K (pointMass_supported K) (unifOn_supported K) s hs0 hs1, hs⟩

/-- Every value in `[log₂ |K|, log₂ |G|]` is the entropy of a `K`-invariant law. -/
lemma exists_invariant_entropy_eq (K : AddSubgroup G) {h : ℝ} (h0 : log2 (Nat.card K) ≤ h)
    (h1 : h ≤ log2 (Fintype.card G)) :
    ∃ Q : ProbDist G, InvariantUnder K Q ∧ shannonEntropy Q = h := by
  have : Nonempty G := ⟨0⟩
  obtain ⟨s, hs0, hs1, hs⟩ := exists_mix_entropy_eq (h := h) (unifOn K) (ProbDist.uniform : ProbDist G)
    (by rw [shannonEntropy_unifOn]; exact h0) (by rw [shannonEntropy_uniform]; exact h1)
  exact ⟨_, mix_invariant K (unifOn_invariant K) (uniform_invariant K) s hs0 hs1, hs⟩

/-- If `P` is supported on `K` and `Q` is `K`-invariant, then `P * Q = Q`. -/
lemma sumDist_eq_right (K : AddSubgroup G) {P Q : ProbDist G} (hP : SupportedOn K P)
    (hQ : InvariantUnder K Q) : sumDist P Q = Q := by
  apply pd_ext; intro z
  rw [sumDist_pmf]
  have h : ∀ x, P.pmf x * Q.pmf (z - x) = P.pmf x * Q.pmf z := by
    intro x
    by_cases hx : x ∈ K
    · rw [sub_eq_add_neg, hQ z (-x) (K.neg_mem hx)]
    · rw [hP x hx]; simp
  simp_rw [h, ← Finset.sum_mul, P.sum_one, one_mul]

/-- If `P` is `K`-invariant and `Q` is supported on `K`, then `P * Q = P`. -/
lemma sumDist_eq_left (K : AddSubgroup G) {P Q : ProbDist G} (hP : InvariantUnder K P)
    (hQ : SupportedOn K Q) : sumDist P Q = P := by
  rw [sumDist_comm]; exact sumDist_eq_right K hQ hP

/-! ### Remark 1 and Proposition 1 -/

/-- **Remark 1 (general form), first half.** For a subgroup `K ≤ G`, `u ∈ [0, log₂|K|]` and
`v ∈ [log₂|K|, log₂|G|]`: `f_G(u, v) = f̃_G(u, v) = v`. -/
theorem remark1_left (K : AddSubgroup G) {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ log2 (Nat.card K))
    (hv0 : log2 (Nat.card K) ≤ v) (hv1 : v ≤ log2 (Fintype.card G)) :
    fGe G u v = v ∧ fEq G u v = v := by
  obtain ⟨P, hPs, hP⟩ := exists_supported_entropy_eq K hu0 hu1
  obtain ⟨Q, hQi, hQ⟩ := exists_invariant_entropy_eq K hv0 hv1
  have hsum : sumDist P Q = Q := sumDist_eq_right K hPs hQi
  have hub : fEq G u v ≤ v := by
    have := fEq_le_of_mem hP hQ; rwa [hsum, hQ] at this
  have hlb : v ≤ fGe G u v :=
    le_fGe ⟨P, Q, hP.ge, hQ.ge⟩ fun P' Q' _ hQ' => hQ'.trans (entropy_le_sumDist_right P' Q')
  have hle := fGe_le_fEq ⟨P, Q, hP, hQ⟩
  exact ⟨le_antisymm (hle.trans hub) hlb, le_antisymm hub (hlb.trans hle)⟩

/-- **Remark 1 (general form), second half.** For a subgroup `K ≤ G`,
`u ∈ [log₂|K|, log₂|G|]` and `v ∈ [0, log₂|K|]`: `f_G(u, v) = f̃_G(u, v) = u`. -/
theorem remark1_right (K : AddSubgroup G) {u v : ℝ} (hu0 : log2 (Nat.card K) ≤ u)
    (hu1 : u ≤ log2 (Fintype.card G)) (hv0 : 0 ≤ v) (hv1 : v ≤ log2 (Nat.card K)) :
    fGe G u v = u ∧ fEq G u v = u := by
  obtain ⟨P, hPi, hP⟩ := exists_invariant_entropy_eq K hu0 hu1
  obtain ⟨Q, hQs, hQ⟩ := exists_supported_entropy_eq K hv0 hv1
  have hsum : sumDist P Q = P := sumDist_eq_left K hPi hQs
  have hub : fEq G u v ≤ u := by
    have := fEq_le_of_mem hP hQ; rwa [hsum, hP] at this
  have hlb : u ≤ fGe G u v :=
    le_fGe ⟨P, Q, hP.ge, hQ.ge⟩ fun P' Q' hP' _ => hP'.trans (entropy_le_sumDist_left P' Q')
  have hle := fGe_le_fEq ⟨P, Q, hP, hQ⟩
  exact ⟨le_antisymm (hle.trans hub) hlb, le_antisymm hub (hlb.trans hle)⟩

/-- A finite abelian group has a subgroup of every order dividing `|G|`. -/
theorem exists_addSubgroup_card_eq {d : ℕ} (hd : d ∣ Nat.card G) :
    ∃ K : AddSubgroup G, Nat.card K = d := by
  have hd' : d ∣ Nat.card (Multiplicative G) := by
    rwa [Nat.card_congr Multiplicative.toAdd]
  obtain ⟨H, hH, -⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card hd'
  refine ⟨AddSubgroup.toSubgroup.symm H, ?_⟩
  rw [← hH]
  exact Nat.card_congr (Equiv.subtypeEquiv Multiplicative.ofAdd (fun x => Iff.rfl))

lemma log2_natCast_pos {n : ℕ} (hn : 2 ≤ n) : 0 < log2 (n : ℝ) := by
  unfold log2
  exact div_pos (Real.log_pos (by exact_mod_cast hn)) (Real.log_pos one_lt_two)

lemma log2_natCast_le_of_dvd {d n : ℕ} (hn : 0 < n) (hd : d ∣ n) (hd0 : 0 < d) :
    log2 (d : ℝ) ≤ log2 (n : ℝ) := by
  unfold log2
  refine div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hd0) ?_)
    (Real.log_pos one_lt_two).le
  exact_mod_cast Nat.le_of_dvd hn hd

/-- **Proposition 1 (subgroup endpoint bounds).** Let `G` be a finite abelian group and
`d₁, d₂ ∣ |G|` with `2 ≤ d₁ < d₂`. For every `v ∈ (log₂ d₁, log₂ d₂)`:
1. `f_G(log₂ d₁, v) ≤ f̃_G(log₂ d₁, v) ≤ v`;
2. `f_G(log₂ d₂, v) ≤ f̃_G(log₂ d₂, v) ≤ log₂ d₂`. -/
theorem proposition1 {d₁ d₂ : ℕ} (h₁ : d₁ ∣ Nat.card G) (h₂ : d₂ ∣ Nat.card G) (hd₁ : 2 ≤ d₁)
    (hd₁₂ : d₁ < d₂) {v : ℝ} (hv₁ : log2 (d₁ : ℝ) < v) (hv₂ : v < log2 (d₂ : ℝ)) :
    (fGe G (log2 d₁) v ≤ fEq G (log2 d₁) v ∧ fEq G (log2 d₁) v ≤ v) ∧
    (fGe G (log2 d₂) v ≤ fEq G (log2 d₂) v ∧ fEq G (log2 d₂) v ≤ log2 d₂) := by
  obtain ⟨K₁, hK₁⟩ := exists_addSubgroup_card_eq h₁
  obtain ⟨K₂, hK₂⟩ := exists_addSubgroup_card_eq h₂
  have hG : 0 < Nat.card G := Nat.card_pos
  have hcardG : (Nat.card G : ℝ) = Fintype.card G := by rw [Nat.card_eq_fintype_card]
  have hv0 : 0 ≤ v := (log2_natCast_pos hd₁).le.trans hv₁.le
  have hvG : v ≤ log2 (Fintype.card G) := by
    rw [← hcardG]; exact hv₂.le.trans (log2_natCast_le_of_dvd hG h₂ (by omega))
  have hd₂G : log2 (d₂ : ℝ) ≤ log2 (Fintype.card G) := by
    rw [← hcardG]; exact log2_natCast_le_of_dvd hG h₂ (by omega)
  have r1 := remark1_left K₁ (u := log2 d₁) (v := v) (log2_natCast_pos hd₁).le
    (by rw [hK₁]) (by rw [hK₁]; exact hv₁.le) hvG
  have r2 := remark1_right K₂ (u := log2 d₂) (v := v) (by rw [hK₂]) hd₂G hv0
    (by rw [hK₂]; exact hv₂.le)
  exact ⟨⟨by rw [r1.1, r1.2], r1.2.le⟩, ⟨by rw [r2.1, r2.2], r2.2.le⟩⟩

/-- **Proposition 1, secant line.** With `v = log₂ d₂ - ε`, `ε ∈ (0, log₂(d₂/d₁))` and
`λ = ε / log₂(d₂/d₁)`: `λ ∈ (0, 1)`, `λ log₂ d₁ + (1 - λ) log₂ d₂ = v`, and
`λ f_G(log₂ d₁, v) + (1-λ) f_G(log₂ d₂, v) ≤ λ f̃_G(log₂ d₁, v) + (1-λ) f̃_G(log₂ d₂, v)
  ≤ log₂ d₂ - ε² / log₂(d₂/d₁)`. -/
theorem proposition1_secant {d₁ d₂ : ℕ} (h₁ : d₁ ∣ Nat.card G) (h₂ : d₂ ∣ Nat.card G)
    (hd₁ : 2 ≤ d₁) (hd₁₂ : d₁ < d₂) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < log2 ((d₂ : ℝ) / d₁)) :
    let v := log2 (d₂ : ℝ) - ε
    let lam := ε / log2 ((d₂ : ℝ) / d₁)
    0 < lam ∧ lam < 1 ∧ lam * log2 (d₁ : ℝ) + (1 - lam) * log2 (d₂ : ℝ) = v ∧
    lam * fGe G (log2 d₁) v + (1 - lam) * fGe G (log2 d₂) v ≤
      lam * fEq G (log2 d₁) v + (1 - lam) * fEq G (log2 d₂) v ∧
    lam * fEq G (log2 d₁) v + (1 - lam) * fEq G (log2 d₂) v ≤
      log2 (d₂ : ℝ) - ε ^ 2 / log2 ((d₂ : ℝ) / d₁) := by
  intro v lam
  have hd1pos : (0 : ℝ) < d₁ := by exact_mod_cast (by omega : 0 < d₁)
  have hd2pos : (0 : ℝ) < d₂ := by exact_mod_cast (by omega : 0 < d₂)
  have hdiv : log2 ((d₂ : ℝ) / d₁) = log2 (d₂ : ℝ) - log2 (d₁ : ℝ) := by
    unfold log2; rw [Real.log_div hd2pos.ne' hd1pos.ne']; ring
  have hL : 0 < log2 ((d₂ : ℝ) / d₁) := hε0.trans hε1
  have hlam0 : 0 < lam := div_pos hε0 hL
  have hlam1 : lam < 1 := (div_lt_one hL).mpr hε1
  have hlin : lam * log2 (d₁ : ℝ) + (1 - lam) * log2 (d₂ : ℝ) = v := by
    have : lam * log2 ((d₂ : ℝ) / d₁) = ε := div_mul_cancel₀ ε hL.ne'
    simp only [v]; rw [hdiv] at this; linarith
  have hv₁ : log2 (d₁ : ℝ) < v := by simp only [v]; rw [hdiv] at hε1; linarith
  have hv₂ : v < log2 (d₂ : ℝ) := by simp only [v]; linarith
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := proposition1 (G := G) h₁ h₂ hd₁ hd₁₂ hv₁ hv₂
  refine ⟨hlam0, hlam1, hlin, ?_, ?_⟩
  · nlinarith
  · have hsec : lam * v + (1 - lam) * log2 (d₂ : ℝ) =
        log2 (d₂ : ℝ) - ε ^ 2 / log2 ((d₂ : ℝ) / d₁) := by
      simp only [v, lam]; field_simp; ring
    nlinarith

end Group

end

end InfoTheory.PaperProofs.MrsGerberCyclicGroups
