import InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport.Channel
import InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport.BinaryEntropyCert
import InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport.NumericCertificate

/-!
# Single-Letter Upper Bound on `PhiM`

Proves `phiM_le_cert`: for all finite alphabets `V₁, V₂, V₃` and every joint distribution
`P₃ : ProbDist (V₁ × V₂ × V₃ × Fin 4)`,
`PhiM P₃ ≤ 2035 / 1000`.

The proof establishes two analytic bounds via finite MAP estimators `A = xhat₂(V₂)` and
`C = xhat₃(V₃)` with `a = min(P(A=0), P(A=1))`, `x₃ = min(P(X₃=0), P(X₃=1))`:
1. `phiM_le_B1`: `PhiM P₃ ≤ B1 a x₃` (binary dirty-paper bound using `psiHat`),
2. `phiM_le_B2A`: `PhiM P₃ ≤ B2A a x₃` (Lipschitz perturbation + additive conditioning identity),
and concludes via the certified 12-strip 2D bound `min_B1_B2A_le`.
-/

open scoped BigOperators Classical
open Set InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Known.Certificates.BroadcastChannelThreeReceivers (ent_congr map_pair_fst map_pair_snd)

namespace InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport

/-! ### 1. General Shannon-Inequality Helpers -/

lemma condEntropy_map_equiv_fiber {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × γ)) (e : γ → (α ≃ β)) :
    condEntropy (P.map fun t => (e t.2 t.1, t.2)) = condEntropy P := by
  let E : α × γ ≃ β × γ :=
    { toFun := fun t => (e t.2 t.1, t.2)
      invFun := fun t => ((e t.2).symm t.1, t.2)
      left_inv := fun ⟨a, z⟩ => by simp
      right_inv := fun ⟨b, z⟩ => by simp }
  unfold condEntropy
  have h1 : shannonEntropy (P.map fun t => (e t.2 t.1, t.2)) = shannonEntropy P :=
    shannonEntropy_map_equiv E P
  have h2 : (P.map fun t => (e t.2 t.1, t.2)).snd = P.snd := by
    rw [map_pair_snd, map_snd_eq']
  rw [h1, h2]

lemma condEntropy_le_condEntropy_map {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β)) (f : β → γ) :
    condEntropy P ≤ condEntropy (P.map fun t => (t.1, f t.2)) := by
  let Q : ProbDist (α × β × γ) := P.map fun t => (t.1, (t.2, f t.2))
  have hcmi : 0 ≤ condMutualInfo Q := condMutualInfo_nonneg Q
  have h1 : Q.map (fun t => (t.1, t.2.2)) = P.map (fun t => (t.1, f t.2)) := by
    rw [map_comp_eq]; rfl
  have h2 : shannonEntropy (Q.map fun t => (t.2.1, t.2.2)) = shannonEntropy P.snd := by
    have hcomp : Q.map (fun t => (t.2.1, t.2.2)) = P.snd.map (fun b => (b, f b)) := by
      have ha : Q.map (fun t => (t.2.1, t.2.2)) = P.map (fun t => (t.2, f t.2)) := by
        rw [map_comp_eq]; rfl
      rw [ha, ← map_snd_eq' P, map_comp_eq]; rfl
    rw [hcomp]
    let e : (P.snd.map fun b => (b, f b)) = P.snd.map (fun b => (b, f b)) := rfl
    have heq : shannonEntropy (P.snd.map fun b => (b, f b)) = shannonEntropy P.snd := by
      have hge := shannonEntropy_map_le Prod.fst (P.snd.map fun b => (b, f b))
      have hfst : (P.snd.map fun b => (b, f b)).map Prod.fst = P.snd := by
        rw [map_comp_eq]; exact map_id_eq' P.snd
      rw [hfst] at hge
      exact le_antisymm (shannonEntropy_map_le (fun b => (b, f b)) P.snd) hge
    exact heq
  have h3 : shannonEntropy Q = shannonEntropy P := by
    have hge := shannonEntropy_map_le (fun t : α × β × γ => (t.1, t.2.1)) Q
    have hback : Q.map (fun t => (t.1, t.2.1)) = P := by
      rw [map_comp_eq]; exact map_id_eq' P
    rw [hback] at hge
    exact le_antisymm (shannonEntropy_map_le (fun t : α × β => (t.1, (t.2, f t.2))) P) hge
  have h4 : Q.map (fun t => t.2.2) = (P.map fun t => (t.1, f t.2)).snd := by
    rw [map_pair_snd, map_comp_eq]; rfl
  unfold condMutualInfo at hcmi
  dsimp only at hcmi
  unfold condEntropy
  rw [h1, h2, h3, h4] at hcmi
  linarith

lemma mutualInfo_map_right_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β)) (f : β → γ) :
    mutualInfo (P.map fun t => (t.1, f t.2)) ≤ mutualInfo P := by
  have hce := condEntropy_le_condEntropy_map P f
  have hfst : (P.map fun t => (t.1, f t.2)).fst = P.fst := by
    rw [map_pair_fst, map_fst_eq']
  have hmi1 : mutualInfo P = shannonEntropy P.fst - condEntropy P := by
    unfold mutualInfo condEntropy; ring
  have hmi2 : mutualInfo (P.map fun t => (t.1, f t.2)) =
      shannonEntropy P.fst - condEntropy (P.map fun t => (t.1, f t.2)) := by
    unfold mutualInfo condEntropy; rw [hfst]; ring
  linarith

lemma mutualInfo_map_left_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β)) (f : α → γ) :
    mutualInfo (P.map fun t => (f t.1, t.2)) ≤ mutualInfo P := by
  rw [← mutualInfo_swap (P.map fun t => (f t.1, t.2)), ← mutualInfo_swap P]
  have h : (P.map fun t => (f t.1, t.2)).map Prod.swap = (P.map Prod.swap).map fun t => (t.1, f t.2) := by
    rw [map_comp_eq, map_comp_eq]; rfl
  rw [h]
  exact mutualInfo_map_right_le (P.map Prod.swap) f

lemma mutualInfo_sub_le_condEntropy_sub {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (a : Ω → α) (b : Ω → β) (c : Ω → γ) :
    mutualInfo (P.map fun ω => (a ω, c ω)) - mutualInfo (P.map fun ω => (a ω, b ω)) ≤
      condEntropy (P.map fun ω => (c ω, b ω)) - condEntropy (P.map fun ω => (c ω, (a ω, b ω))) := by
  have hcmi : 0 ≤ condMutualInfo (P.map fun ω => (a ω, (b ω, c ω))) := condMutualInfo_nonneg _
  have h1 : (P.map fun ω => (a ω, (b ω, c ω))).map (fun t => (t.1, t.2.2)) =
      P.map (fun ω => (a ω, c ω)) := by rw [map_comp_eq]; rfl
  have h2 : (P.map fun ω => (a ω, (b ω, c ω))).map (fun t => (t.2.1, t.2.2)) =
      P.map (fun ω => (b ω, c ω)) := by rw [map_comp_eq]; rfl
  have h3 : (P.map fun ω => (a ω, (b ω, c ω))).map (fun t => t.2.2) = P.map c := by
    rw [map_comp_eq]; rfl
  have hbc : shannonEntropy (P.map fun ω => (b ω, c ω)) =
      shannonEntropy (P.map fun ω => (c ω, b ω)) :=
    ent_congr P _ _ (Equiv.prodComm γ β) (fun _ => rfl)
  have habc : shannonEntropy (P.map fun ω => (a ω, (b ω, c ω))) =
      shannonEntropy (P.map fun ω => (c ω, (a ω, b ω))) :=
    ent_congr P _ _ ((Equiv.prodComm γ (α × β)).trans (Equiv.prodAssoc α β γ)) (fun _ => rfl)
  have hfst_ac : (P.map fun ω => (a ω, c ω)).fst = P.map a := map_pair_fst P a c
  have hsnd_ac : (P.map fun ω => (a ω, c ω)).snd = P.map c := map_pair_snd P a c
  have hfst_ab : (P.map fun ω => (a ω, b ω)).fst = P.map a := map_pair_fst P a b
  have hsnd_ab : (P.map fun ω => (a ω, b ω)).snd = P.map b := map_pair_snd P a b
  have hsnd_cb : (P.map fun ω => (c ω, b ω)).snd = P.map b := map_pair_snd P c b
  have hsnd_cab : (P.map fun ω => (c ω, (a ω, b ω))).snd = P.map (fun ω => (a ω, b ω)) :=
    map_pair_snd P c (fun ω => (a ω, b ω))
  unfold condMutualInfo at hcmi
  dsimp only at hcmi
  rw [h1, h2, h3, hbc, habc] at hcmi
  unfold mutualInfo condEntropy
  rw [hfst_ac, hsnd_ac, hfst_ab, hsnd_ab, hsnd_cb, hsnd_cab]
  linarith

lemma mutualInfo_sub_bound1 {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : ProbDist Ω) (v₁ : Ω → α) (y₁ : Ω → β) (v₃ : Ω → γ) (b : Ω → δ) :
    mutualInfo (P.map fun ω => (v₁ ω, y₁ ω)) - mutualInfo (P.map fun ω => (v₁ ω, (v₃ ω, b ω))) ≤
      shannonEntropy (P.map y₁) - condEntropy (P.map fun ω => (b ω, v₃ ω)) +
      (condEntropy (P.map fun ω => (b ω, (v₁ ω, v₃ ω))) -
       condEntropy (P.map fun ω => (y₁ ω, (v₁ ω, v₃ ω)))) := by
  have hmi1 : mutualInfo (P.map fun ω => (v₁ ω, y₁ ω)) =
      shannonEntropy (P.map y₁) - condEntropy (P.map fun ω => (y₁ ω, v₁ ω)) := by
    unfold mutualInfo condEntropy
    rw [map_pair_fst, map_pair_snd, map_pair_snd,
      ent_congr P (fun ω => (v₁ ω, y₁ ω)) (fun ω => (y₁ ω, v₁ ω)) (Equiv.prodComm α β) (fun _ => rfl)]
    ring
  have hce1 : condEntropy (P.map fun ω => (y₁ ω, (v₁ ω, v₃ ω))) ≤
      condEntropy (P.map fun ω => (y₁ ω, v₁ ω)) := by
    have h := condEntropy_le_condEntropy_map (P.map fun ω => (y₁ ω, (v₁ ω, v₃ ω))) Prod.fst
    rw [map_comp_eq] at h
    exact h
  have hmi_v3 : 0 ≤ mutualInfo (P.map fun ω => (v₁ ω, v₃ ω)) := mutualInfo_nonneg _
  have hchain : mutualInfo (P.map fun ω => (v₁ ω, (v₃ ω, b ω))) =
      mutualInfo (P.map fun ω => (v₁ ω, v₃ ω)) +
      (condEntropy (P.map fun ω => (b ω, v₃ ω)) - condEntropy (P.map fun ω => (b ω, (v₁ ω, v₃ ω)))) := by
    unfold mutualInfo condEntropy
    rw [map_pair_fst, map_pair_snd, map_pair_fst, map_pair_snd, map_pair_snd, map_pair_snd]
    have hbv3 : shannonEntropy (P.map fun ω => (v₃ ω, b ω)) =
        shannonEntropy (P.map fun ω => (b ω, v₃ ω)) :=
      ent_congr P _ _ (Equiv.prodComm δ γ) (fun _ => rfl)
    have hv1v3b : shannonEntropy (P.map fun ω => (v₁ ω, (v₃ ω, b ω))) =
        shannonEntropy (P.map fun ω => (b ω, (v₁ ω, v₃ ω))) :=
      ent_congr P _ _ ((Equiv.prodComm δ (α × γ)).trans (Equiv.prodAssoc α γ δ)) (fun _ => rfl)
    rw [hbv3, hv1v3b]
    ring
  linarith

/-! ### 2. Binary Probabilities, MAP Estimators, and BSC Entropy Formulas -/

def probTrue {α : Type*} [Fintype α] (P : ProbDist α) (s : α → Bool) : ℝ :=
  ∑ a : α, if s a then P.pmf a else 0

def probNe {α : Type*} [Fintype α] (P : ProbDist α) (s₁ s₂ : α → Bool) : ℝ :=
  ∑ a : α, if s₁ a ≠ s₂ a then P.pmf a else 0

noncomputable def minProb {α : Type*} [Fintype α] (P : ProbDist α) (s : α → Bool) : ℝ :=
  min (probTrue P s) (1 - probTrue P s)

lemma probTrue_nonneg {α : Type*} [Fintype α] (P : ProbDist α) (s : α → Bool) :
    0 ≤ probTrue P s :=
  Finset.sum_nonneg fun a _ => by split_ifs <;> [exact P.nonneg a; exact le_rfl]

lemma probTrue_le_one {α : Type*} [Fintype α] (P : ProbDist α) (s : α → Bool) :
    probTrue P s ≤ 1 := by
  calc probTrue P s ≤ ∑ a : α, P.pmf a :=
        Finset.sum_le_sum fun a _ => by split_ifs <;> [exact le_rfl; exact P.nonneg a]
    _ = 1 := P.sum_one

lemma probTrue_not {α : Type*} [Fintype α] (P : ProbDist α) (s : α → Bool) :
    probTrue P (fun a => !(s a)) = 1 - probTrue P s := by
  have hsum : probTrue P (fun a => !(s a)) + probTrue P s = 1 := by
    unfold probTrue
    rw [← Finset.sum_add_distrib]
    calc ∑ a : α, ((if !(s a) then P.pmf a else 0) + (if s a then P.pmf a else 0))
        = ∑ a : α, P.pmf a := Finset.sum_congr rfl fun a _ => by cases s a <;> simp
      _ = 1 := P.sum_one
  linarith

lemma probNe_nonneg {α : Type*} [Fintype α] (P : ProbDist α) (s₁ s₂ : α → Bool) :
    0 ≤ probNe P s₁ s₂ :=
  Finset.sum_nonneg fun a _ => by split_ifs <;> [exact P.nonneg a; exact le_rfl]

lemma probNe_le_one {α : Type*} [Fintype α] (P : ProbDist α) (s₁ s₂ : α → Bool) :
    probNe P s₁ s₂ ≤ 1 := by
  calc probNe P s₁ s₂ ≤ ∑ a : α, P.pmf a :=
        Finset.sum_le_sum fun a _ => by split_ifs <;> [exact le_rfl; exact P.nonneg a]
    _ = 1 := P.sum_one

lemma probNe_not_right {α : Type*} [Fintype α] (P : ProbDist α) (s₁ s₂ : α → Bool) :
    probNe P s₁ (fun a => !(s₂ a)) = 1 - probNe P s₁ s₂ := by
  have hsum : probNe P s₁ (fun a => !(s₂ a)) + probNe P s₁ s₂ = 1 := by
    unfold probNe
    rw [← Finset.sum_add_distrib]
    calc ∑ a : α, ((if s₁ a ≠ !(s₂ a) then P.pmf a else 0) + (if s₁ a ≠ s₂ a then P.pmf a else 0))
        = ∑ a : α, P.pmf a := Finset.sum_congr rfl fun a _ => by cases s₁ a <;> cases s₂ a <;> simp
      _ = 1 := P.sum_one
  linarith

lemma minProb_nonneg {α : Type*} [Fintype α] (P : ProbDist α) (s : α → Bool) :
    0 ≤ minProb P s :=
  le_min (probTrue_nonneg P s) (by linarith [probTrue_le_one P s])

lemma minProb_le_half {α : Type*} [Fintype α] (P : ProbDist α) (s : α → Bool) :
    minProb P s ≤ 1 / 2 := by
  unfold minProb
  rcases le_total (probTrue P s) (1 / 2) with h | h
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by linarith)

lemma minProb_not {α : Type*} [Fintype α] (P : ProbDist α) (s : α → Bool) :
    minProb P (fun a => !(s a)) = minProb P s := by
  unfold minProb
  rw [probTrue_not, sub_sub_cancel, min_comm]

lemma abs_probTrue_sub_le_probNe {α : Type*} [Fintype α] (P : ProbDist α) (s₁ s₂ : α → Bool) :
    |probTrue P s₁ - probTrue P s₂| ≤ probNe P s₁ s₂ := by
  have h1 : probTrue P s₁ - probTrue P s₂ ≤ probNe P s₁ s₂ := by
    unfold probTrue probNe
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun a _ => by cases s₁ a <;> cases s₂ a <;> simp [P.nonneg a]
  have h2 : probTrue P s₂ - probTrue P s₁ ≤ probNe P s₁ s₂ := by
    unfold probTrue probNe
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun a _ => by cases s₁ a <;> cases s₂ a <;> simp [P.nonneg a]
  exact abs_le.mpr ⟨by linarith, h1⟩

lemma probNe_triangle {α : Type*} [Fintype α] (P : ProbDist α) (s₁ s₂ s₃ : α → Bool) :
    probNe P s₁ s₃ ≤ probNe P s₁ s₂ + probNe P s₂ s₃ := by
  unfold probNe
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    cases s₁ a <;> cases s₂ a <;> cases s₃ a <;> simp [P.nonneg a]

lemma minProb_le_add_min_probNe {α : Type*} [Fintype α] (P : ProbDist α) (s₁ s₂ : α → Bool) :
    minProb P s₂ ≤ min (1 / 2) (minProb P s₁ + min (probNe P s₁ s₂) (1 - probNe P s₁ s₂)) := by
  have hbase : ∀ u : α → Bool, minProb P u ≤ minProb P s₁ + probNe P s₁ u := fun u => by
    have hdiff := abs_le.mp (abs_probTrue_sub_le_probNe P s₁ u)
    unfold minProb
    rcases le_total (probTrue P s₁) (1 - probTrue P s₁) with h | h
    · rw [min_eq_left h]
      exact le_trans (min_le_left _ _) (by linarith [hdiff.1])
    · rw [min_eq_right h]
      exact le_trans (min_le_right _ _) (by linarith [hdiff.2])
  have h1 := hbase s₂
  have h2 := hbase (fun a => !(s₂ a))
  rw [minProb_not, probNe_not_right] at h2
  refine le_min (minProb_le_half P s₂) ?_
  rcases le_total (probNe P s₁ s₂) (1 - probNe P s₁ s₂) with h | h
  · rw [min_eq_left h]; exact h1
  · rw [min_eq_right h]; exact h2

lemma binaryConv_one_sub (p δ : ℝ) : binaryConv (1 - p) δ = 1 - binaryConv p δ := by
  unfold binaryConv; ring

lemma binaryEntropy_minProb {α : Type*} [Fintype α] (P : ProbDist α) (s : α → Bool) :
    binaryEntropy (minProb P s) = binaryEntropy (probTrue P s) := by
  unfold minProb
  rcases le_total (probTrue P s) (1 - probTrue P s) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, binaryEntropy_symm, sub_sub_cancel]

lemma binaryEntropy_conv_minProb {α : Type*} [Fintype α] (P : ProbDist α) (s : α → Bool) (δ : ℝ) :
    binaryEntropy (binaryConv (minProb P s) δ) = binaryEntropy (binaryConv (probTrue P s) δ) := by
  unfold minProb
  rcases le_total (probTrue P s) (1 - probTrue P s) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, binaryConv_one_sub, binaryEntropy_symm, sub_sub_cancel]

lemma xor_ne_xor_iff (a b c : Bool) : (xor a c ≠ xor b c) ↔ (a ≠ b) := by
  cases a <;> cases b <;> cases c <;> decide

lemma shannonEntropy_map_bool {α : Type*} [Fintype α] (P : ProbDist α) (s : α → Bool) :
    shannonEntropy (P.map s) = binaryEntropy (minProb P s) := by
  rw [binaryEntropy_minProb]
  unfold shannonEntropy
  rw [Fintype.sum_bool]
  have htrue : (P.map s).pmf true = probTrue P s := by
    unfold ProbDist.map probTrue; refine Finset.sum_congr rfl fun a _ => by cases s a <;> simp
  have hfalse : (P.map s).pmf false = 1 - probTrue P s := by
    have hsum : (P.map s).pmf true + (P.map s).pmf false = 1 := by
      have := (P.map s).sum_one; rwa [Fintype.sum_bool] at this
    linarith
  rw [htrue, hfalse]
  unfold binaryEntropy
  ring

lemma shannonEntropy_bsc_of_pmf {α : Type*} [Fintype α] (P : ProbDist α) (s : α → Bool) (δ : ℝ)
    (Q : ProbDist (Fin 2))
    (hQ : ∀ y : Fin 2, Q.pmf y = ∑ a : α, P.pmf a * bscProb δ (s a) (boolEquivFin2.symm y)) :
    shannonEntropy Q = binaryEntropy (binaryConv (probTrue P s) δ) := by
  have hsum_true : ∑ a : α, P.pmf a * bscProb δ (s a) true = binaryConv (probTrue P s) δ := by
    have hterm : ∀ a : α, P.pmf a * bscProb δ (s a) true =
        (if s a then P.pmf a else 0) * (1 - δ) + (if !(s a) then P.pmf a else 0) * δ := fun a => by
      cases s a <;> simp [bscProb]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    have h1 : (∑ a : α, if s a then P.pmf a else 0) = probTrue P s := rfl
    have h2 : (∑ a : α, if !(s a) then P.pmf a else 0) = 1 - probTrue P s := probTrue_not P s
    rw [h1, h2]
    unfold binaryConv; ring
  have hQ_true : Q.pmf (boolEquivFin2 true) = binaryConv (probTrue P s) δ := by
    rw [hQ, Equiv.symm_apply_apply, hsum_true]
  have hQ_false : Q.pmf (boolEquivFin2 false) = 1 - binaryConv (probTrue P s) δ := by
    have hsum : Q.pmf (boolEquivFin2 true) + Q.pmf (boolEquivFin2 false) = 1 := by
      have := Q.sum_one
      rw [Fintype.sum_equiv boolEquivFin2.symm _ (fun b => Q.pmf (boolEquivFin2 b))
        (fun y => by simp), Fintype.sum_bool] at this
      exact this
    linarith
  unfold shannonEntropy
  rw [Fintype.sum_equiv boolEquivFin2.symm _ (fun b => negPLogP (Q.pmf (boolEquivFin2 b)))
    (fun y => by simp), Fintype.sum_bool, hQ_true, hQ_false]
  unfold binaryEntropy
  ring

lemma condEntropy_map_bool {α γ : Type*} [Fintype α] [Fintype γ]
    (P : ProbDist α) (s : α → Bool) (g : α → γ) :
    condEntropy (P.map fun a => (s a, g a)) =
      ∑ z : γ, (P.map g).pmf z * binaryEntropy (minProb (condDist (P.map fun a => (a, g a)) z) s) := by
  rw [condEntropy_eq_sum_condDist, map_pair_snd]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : (P.map g).pmf z = 0
  · simp [hz]
  · have hz' : (P.map fun a => (a, g a)).snd.pmf z ≠ 0 := by rw [map_pair_snd]; exact hz
    have hcomp : P.map (fun a => (s a, g a)) = (P.map fun a => (a, g a)).map (fun t => (s t.1, t.2)) := by
      rw [map_comp_eq]; rfl
    rw [hcomp, condDist_map _ s hz', shannonEntropy_map_bool]

lemma condEntropy_bsc_given {α γ : Type*} [Fintype α] [Fintype γ]
    (P : ProbDist α) (s : α → Bool) (g : α → γ) (δ : ℝ)
    (Q : ProbDist (Fin 2 × γ))
    (hQ : ∀ y z, Q.pmf (y, z) =
      ∑ a : α, if g a = z then P.pmf a * bscProb δ (s a) (boolEquivFin2.symm y) else 0) :
    condEntropy Q =
      ∑ z : γ, (P.map g).pmf z *
        binaryEntropy (binaryConv (minProb (condDist (P.map fun a => (a, g a)) z) s) δ) := by
  have hsnd : ∀ z, Q.snd.pmf z = (P.map g).pmf z := fun z => by
    unfold ProbDist.snd ProbDist.map
    simp_rw [hQ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : g a = z
    · simp only [h, ↓reduceIte, ← Finset.mul_sum, sum_bscProb_fin2, mul_one]
    · simp [h]
  rw [condEntropy_eq_sum_condDist]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hsnd z]
  by_cases hz : (P.map g).pmf z = 0
  · simp [hz]
  · congr 1
    rw [binaryEntropy_conv_minProb]
    have hzQ : Q.snd.pmf z ≠ 0 := by rw [hsnd z]; exact hz
    have hzP : (P.map fun a => (a, g a)).snd.pmf z ≠ 0 := by rw [map_pair_snd]; exact hz
    refine shannonEntropy_bsc_of_pmf (condDist (P.map fun a => (a, g a)) z) s δ (condDist Q z) fun y => ?_
    rw [condDist_pmf_of_ne_zero Q hzQ, hsnd z, hQ y z, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [condDist_pmf_of_ne_zero _ hzP, map_pair_snd]
    have hpa : (P.map fun a' => (a', g a')).pmf (a, z) = if g a = z then P.pmf a else 0 := by
      unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single a]
      · by_cases h : g a = z <;> simp [h]
      · intro a' _ ha'; simp [ha']
      · simp
    rw [hpa]
    by_cases h : g a = z <;> simp [h, mul_div_right_comm]

/-- Finite MAP estimator `xhat(z) ∈ argmax_{b ∈ Bool} P(s(A) = b | g(A) = z)`. -/
noncomputable def mapEst {α γ : Type*} [Fintype α] [Fintype γ]
    (P : ProbDist α) (s : α → Bool) (g : α → γ) (z : γ) : Bool :=
  decide ((1 / 2 : ℝ) ≤ probTrue (condDist (P.map fun a => (a, g a)) z) s)

lemma probNe_condDist_mapEst {α γ : Type*} [Fintype α] [Fintype γ]
    (P : ProbDist α) (s : α → Bool) (g : α → γ) (z : γ) :
    probNe (condDist (P.map fun a => (a, g a)) z) s (fun _ => mapEst P s g z) =
      minProb (condDist (P.map fun a => (a, g a)) z) s := by
  set C := condDist (P.map fun a => (a, g a)) z
  unfold mapEst minProb
  by_cases h : (1 / 2 : ℝ) ≤ probTrue C s
  · have hd : decide ((1 / 2 : ℝ) ≤ probTrue C s) = true := decide_eq_true h
    rw [hd, min_eq_right (by linarith)]
    have heq : probNe C s (fun _ => true) = probTrue C (fun a => !(s a)) := by
      unfold probNe probTrue; refine Finset.sum_congr rfl fun a _ => by cases hs : s a <;> simp [hs]
    rw [heq, probTrue_not]
  · have hd : decide ((1 / 2 : ℝ) ≤ probTrue C s) = false := decide_eq_false h
    rw [hd, min_eq_left (by linarith)]
    unfold probNe probTrue
    refine Finset.sum_congr rfl fun a _ => by cases hs : s a <;> simp [hs]

lemma sum_probNe_condDist {α γ : Type*} [Fintype α] [Fintype γ]
    (P : ProbDist α) (s₁ s₂ : α → Bool) (g : α → γ) :
    ∑ z : γ, (P.map g).pmf z * probNe (condDist (P.map fun a => (a, g a)) z) s₁ s₂ =
      probNe P s₁ s₂ := by
  have hterm : ∀ z : γ, (P.map g).pmf z * probNe (condDist (P.map fun a => (a, g a)) z) s₁ s₂ =
      ∑ a : α, if g a = z then (if s₁ a ≠ s₂ a then P.pmf a else 0) else 0 := fun z => by
    by_cases hz : (P.map g).pmf z = 0
    · rw [hz, zero_mul]
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases hga : g a = z
      · have hle : P.pmf a ≤ (P.map g).pmf z := by
          unfold ProbDist.map; dsimp only
          have h1 : (if g a = z then P.pmf a else 0) ≤
              ∑ a' : α, if g a' = z then P.pmf a' else 0 :=
            Finset.single_le_sum (f := fun a' => if g a' = z then P.pmf a' else 0)
              (fun a' _ => by split_ifs <;> [exact P.nonneg a'; exact le_rfl])
              (Finset.mem_univ a)
          simpa [hga] using h1
        have hpa : P.pmf a = 0 := le_antisymm (by linarith) (P.nonneg a)
        simp [hga, hpa]
      · simp [hga]
    · have hzP : (P.map fun a => (a, g a)).snd.pmf z ≠ 0 := by rw [map_pair_snd]; exact hz
      unfold probNe
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [condDist_pmf_of_ne_zero _ hzP, map_pair_snd]
      have hpa : (P.map fun a' => (a', g a')).pmf (a, z) = if g a = z then P.pmf a else 0 := by
        unfold ProbDist.map; dsimp only
        rw [Finset.sum_eq_single a]
        · by_cases h : g a = z <;> simp [h]
        · intro a' _ ha'; simp [ha']
        · simp
      rw [hpa]
      by_cases hga : g a = z
      · by_cases hs : s₁ a ≠ s₂ a
        · simp [hga, hs, mul_div_cancel₀ _ hz]
        · simp [hga, hs]
      · simp [hga]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  unfold probNe
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (g a)]
  · simp
  · intro z _ hz; simp [hz.symm]
  · simp

lemma sum_probNe_condDist_mapEst {α γ : Type*} [Fintype α] [Fintype γ]
    (P : ProbDist α) (s : α → Bool) (g : α → γ) :
    ∑ z : γ, (P.map g).pmf z * minProb (condDist (P.map fun a => (a, g a)) z) s =
      probNe P s (fun a => mapEst P s g (g a)) := by
  have h1 : ∀ z : γ, (P.map g).pmf z * minProb (condDist (P.map fun a => (a, g a)) z) s =
      (P.map g).pmf z * probNe (condDist (P.map fun a => (a, g a)) z) s (fun a => mapEst P s g (g a)) := by
    intro z
    by_cases hz : (P.map g).pmf z = 0
    · simp [hz]
    · congr 1
      rw [← probNe_condDist_mapEst P s g z]
      have hzP : (P.map fun a => (a, g a)).snd.pmf z ≠ 0 := by rw [map_pair_snd]; exact hz
      unfold probNe
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [condDist_pmf_of_ne_zero _ hzP, map_pair_snd]
      have hpa : (P.map fun a' => (a', g a')).pmf (a, z) = if g a = z then P.pmf a else 0 := by
        unfold ProbDist.map; dsimp only
        rw [Finset.sum_eq_single a]
        · by_cases h : g a = z <;> simp [h]
        · intro a' _ ha'; simp [ha']
        · simp
      rw [hpa]
      by_cases hga : g a = z <;> simp [hga]
  simp_rw [h1]
  exact sum_probNe_condDist P s (fun a => mapEst P s g (g a)) g

/-! ### 3. Marginal `jointW3` Output PMFs and Augmented Noise Space `augDist` -/

private lemma map_pmf_eq {α β : Type*} [Fintype α] [Fintype β]
    (R : ProbDist α) (h : α → β) (b : β) :
    (R.map h).pmf b = ∑ a : α, if h a = b then R.pmf a else 0 := rfl

lemma jointW3_y1_given_pmf {α γ : Type*} [Fintype α] [Fintype γ]
    (P : ProbDist α) (f : α → Fin 4) (g : α → γ) (y₁ : Fin 2) (z : γ) :
    ((jointW3 P f).map fun t => (t.2.1, g t.1)).pmf (y₁, z) =
      ∑ a : α, if g a = z then
        P.pmf a * bscProb δ₁ (xor (bit2 (f a)) (bit3 (f a))) (boolEquivFin2.symm y₁) else 0 := by
  set Q := (jointW3 P f).map fun t => (t.1, t.2.1)
  have hcomp : (jointW3 P f).map (fun t => (t.2.1, g t.1)) = Q.map (fun u => (u.2, g u.1)) := by
    rw [map_comp_eq]; rfl
  rw [hcomp, map_pmf_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single y₁]
  · simp only [Prod.mk.injEq, true_and]; rw [jointW3_map_y1_pmf]
  · intro y' _ hy'; simp [hy']
  · simp

lemma jointW3_y2_given_pmf {α γ : Type*} [Fintype α] [Fintype γ]
    (P : ProbDist α) (f : α → Fin 4) (g : α → γ) (y₂ : Fin 2) (z : γ) :
    ((jointW3 P f).map fun t => (t.2.2.1, g t.1)).pmf (y₂, z) =
      ∑ a : α, if g a = z then
        P.pmf a * bscProb δ₂ (bit2 (f a)) (boolEquivFin2.symm y₂) else 0 := by
  set Q := (jointW3 P f).map fun t => (t.1, t.2.2.1)
  have hcomp : (jointW3 P f).map (fun t => (t.2.2.1, g t.1)) = Q.map (fun u => (u.2, g u.1)) := by
    rw [map_comp_eq]; rfl
  rw [hcomp, map_pmf_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single y₂]
  · simp only [Prod.mk.injEq, true_and]; rw [jointW3_map_y2_pmf]
  · intro y' _ hy'; simp [hy']
  · simp

lemma jointW3_y3_given_pmf {α γ : Type*} [Fintype α] [Fintype γ]
    (P : ProbDist α) (f : α → Fin 4) (g : α → γ) (y₃ : Fin 2) (z : γ) :
    ((jointW3 P f).map fun t => (t.2.2.2, g t.1)).pmf (y₃, z) =
      ∑ a : α, if g a = z then
        P.pmf a * bscProb δ₂ (bit3 (f a)) (boolEquivFin2.symm y₃) else 0 := by
  set Q := (jointW3 P f).map fun t => (t.1, t.2.2.2)
  have hcomp : (jointW3 P f).map (fun t => (t.2.2.2, g t.1)) = Q.map (fun u => (u.2, g u.1)) := by
    rw [map_comp_eq]; rfl
  rw [hcomp, map_pmf_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single y₃]
  · simp only [Prod.mk.injEq, true_and]; rw [jointW3_map_y3_pmf]
  · intro y' _ hy'; simp [hy']
  · simp

lemma jointW3_y1_pmf {α : Type*} [Fintype α] (P : ProbDist α) (f : α → Fin 4) (y₁ : Fin 2) :
    ((jointW3 P f).map fun t => t.2.1).pmf y₁ =
      ∑ a : α, P.pmf a * bscProb δ₁ (xor (bit2 (f a)) (bit3 (f a))) (boolEquivFin2.symm y₁) := by
  set Q := (jointW3 P f).map fun t => (t.1, t.2.1)
  have hcomp : (jointW3 P f).map (fun t => t.2.1) = Q.map Prod.snd := by rw [map_comp_eq]; rfl
  rw [hcomp, map_pmf_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single y₁]
  · simp only [↓reduceIte]; exact jointW3_map_y1_pmf P f a y₁
  · intro y' _ hy'; simp [hy']
  · simp

lemma jointW3_y2_pmf {α : Type*} [Fintype α] (P : ProbDist α) (f : α → Fin 4) (y₂ : Fin 2) :
    ((jointW3 P f).map fun t => t.2.2.1).pmf y₂ =
      ∑ a : α, P.pmf a * bscProb δ₂ (bit2 (f a)) (boolEquivFin2.symm y₂) := by
  set Q := (jointW3 P f).map fun t => (t.1, t.2.2.1)
  have hcomp : (jointW3 P f).map (fun t => t.2.2.1) = Q.map Prod.snd := by rw [map_comp_eq]; rfl
  rw [hcomp, map_pmf_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single y₂]
  · simp only [↓reduceIte]; exact jointW3_map_y2_pmf P f a y₂
  · intro y' _ hy'; simp [hy']
  · simp

lemma jointW3_y3_pmf {α : Type*} [Fintype α] (P : ProbDist α) (f : α → Fin 4) (y₃ : Fin 2) :
    ((jointW3 P f).map fun t => t.2.2.2).pmf y₃ =
      ∑ a : α, P.pmf a * bscProb δ₂ (bit3 (f a)) (boolEquivFin2.symm y₃) := by
  set Q := (jointW3 P f).map fun t => (t.1, t.2.2.2)
  have hcomp : (jointW3 P f).map (fun t => t.2.2.2) = Q.map Prod.snd := by rw [map_comp_eq]; rfl
  rw [hcomp, map_pmf_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single y₃]
  · simp only [↓reduceIte]; exact jointW3_map_y3_pmf P f a y₃
  · intro y' _ hy'; simp [hy']
  · simp

/-- Product distribution `P × Bern(δ₁)` coupling `P` with an independent `N₁ ~ Bern(δ₁)`. -/
noncomputable def augDist {α : Type*} [Fintype α] (P : ProbDist α) : ProbDist (α × Bool) where
  pmf t := P.pmf t.1 * bscProb δ₁ false t.2
  nonneg t := mul_nonneg (P.nonneg t.1) (bscProb_nonneg δ₁_pos.le (by linarith [δ₁_lt_half]) _ _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_bscProb, mul_one, P.sum_one]

lemma bscProb_false_xor (δ : ℝ) (a b : Bool) : bscProb δ false (xor a b) = bscProb δ a b := by
  cases a <;> cases b <;> simp [bscProb]

lemma augDist_bsc_pmf {α : Type*} [Fintype α] (P : ProbDist α) (s : α → Bool) (y : Fin 2) :
    ((augDist P).map fun t => boolEquivFin2 (xor (s t.1) t.2)).pmf y =
      ∑ a : α, P.pmf a * bscProb δ₁ (s a) (boolEquivFin2.symm y) := by
  unfold ProbDist.map augDist; dsimp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (xor (s a) (boolEquivFin2.symm y))]
  · have heq : boolEquivFin2 (xor (s a) (xor (s a) (boolEquivFin2.symm y))) = y := by
      cases s a <;> cases h : boolEquivFin2.symm y <;> simp [← h]
    rw [if_pos heq, bscProb_false_xor]
  · intro n _ hn
    have hne : boolEquivFin2 (xor (s a) n) ≠ y := by
      intro heq
      apply hn
      have h1 : xor (s a) n = boolEquivFin2.symm y := by rw [← heq, Equiv.symm_apply_apply]
      rw [← h1]; cases s a <;> cases n <;> decide
    simp [hne]
  · simp

lemma augDist_bsc_given_pmf {α γ : Type*} [Fintype α] [Fintype γ]
    (P : ProbDist α) (s : α → Bool) (g : α → γ) (y : Fin 2) (z : γ) :
    ((augDist P).map fun t => (boolEquivFin2 (xor (s t.1) t.2), g t.1)).pmf (y, z) =
      ∑ a : α, if g a = z then P.pmf a * bscProb δ₁ (s a) (boolEquivFin2.symm y) else 0 := by
  unfold ProbDist.map augDist; dsimp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hga : g a = z
  · rw [if_pos hga, Finset.sum_eq_single (xor (s a) (boolEquivFin2.symm y))]
    · have heq : (boolEquivFin2 (xor (s a) (xor (s a) (boolEquivFin2.symm y))), g a) = (y, z) := by
        refine Prod.ext ?_ hga
        cases s a <;> cases h : boolEquivFin2.symm y <;> simp [← h]
      rw [if_pos heq, bscProb_false_xor]
    · intro n _ hn
      have hne : (boolEquivFin2 (xor (s a) n), g a) ≠ (y, z) := by
        intro heq
        apply hn
        have h1 : xor (s a) n = boolEquivFin2.symm y := by
          have hfst : boolEquivFin2 (xor (s a) n) = y := congrArg Prod.fst heq
          rw [← hfst, Equiv.symm_apply_apply]
        rw [← h1]; cases s a <;> cases n <;> decide
      simp [hne]
    · simp
  · rw [if_neg hga]
    exact Finset.sum_eq_zero fun n _ => by simp [hga]

lemma augDist_map_fst {α : Type*} [Fintype α] (P : ProbDist α) :
    (augDist P).map Prod.fst = P := by
  refine probDist_ext' fun a => ?_
  unfold ProbDist.map augDist; dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp only [↓reduceIte, ← Finset.mul_sum, sum_bscProb, mul_one]
  · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [ha']
  · simp

/-! ### 4. Bound 1 (`PhiM P₃ ≤ B1 a x₃`) and Bound 2A (`PhiM P₃ ≤ B2A a x₃`) -/

section Bounds

variable {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]

/-- **Bound 1 (Binary Dirty-Paper Bound):** `PhiM P₃ ≤ B1 a x₃`. -/
theorem phiM_le_B1 (P₃ : ProbDist (V₁ × V₂ × V₃ × Fin 4)) :
    let X₂ := fun t : V₁ × V₂ × V₃ × Fin 4 => bit2 t.2.2.2
    let X₃ := fun t : V₁ × V₂ × V₃ × Fin 4 => bit3 t.2.2.2
    let A := fun t : V₁ × V₂ × V₃ × Fin 4 => mapEst P₃ X₂ (fun u => u.2.1) t.2.1
    PhiM P₃ ≤ B1 (minProb P₃ A) (minProb P₃ X₃) := by
  intro X₂ X₃ A
  set J := jointW3 P₃ (fun t => t.2.2.2)
  set S : V₁ × V₂ × V₃ × Fin 4 → Bool := fun t => xor (X₂ t) (X₃ t)
  set v₂ : V₁ × V₂ × V₃ × Fin 4 → V₂ := fun t => t.2.1
  set v₃ : V₁ × V₂ × V₃ × Fin 4 → V₃ := fun t => t.2.2.1
  set xhat₂ : V₂ → Bool := mapEst P₃ X₂ (fun u => u.2.1)
  set xhat₃ : V₃ → Bool := mapEst P₃ X₃ v₃
  set C : V₁ × V₂ × V₃ × Fin 4 → Bool := fun t => xhat₃ t.2.2.1
  set B : V₁ × V₂ × V₃ × Fin 4 → Bool := fun t => xor (A t) (C t)
  set a : ℝ := minProb P₃ A
  set x₃ : ℝ := minProb P₃ X₃
  set q₂ : ℝ := probNe P₃ X₂ A
  set t₃_at : V₃ → ℝ := fun w => minProb (condDist (P₃.map fun t => (t, v₃ t)) w) X₃
  have hC1 : 0 < C₁ := C1_pos
  have hC2 : 0 < C₂ := C2_pos
  have hq2_nn : 0 ≤ q₂ := probNe_nonneg P₃ X₂ A
  -- 1. Common Y₂ bounds
  have hHY2 : shannonEntropy (J.map fun z => z.2.2.1) ≤
      binaryEntropy (binaryConv a δ₂) + L₂ * q₂ := by
    have h1 : shannonEntropy (J.map fun z => z.2.2.1) =
        binaryEntropy (binaryConv (probTrue P₃ X₂) δ₂) :=
      shannonEntropy_bsc_of_pmf P₃ X₂ δ₂ _ (jointW3_y2_pmf P₃ (fun t => t.2.2.2))
    have h2 : binaryEntropy (binaryConv a δ₂) = binaryEntropy (binaryConv (probTrue P₃ A) δ₂) :=
      binaryEntropy_conv_minProb P₃ A δ₂
    have hlip := binaryEntropy_conv_lipschitz (probTrue_nonneg P₃ X₂) (probTrue_le_one P₃ X₂)
      (probTrue_nonneg P₃ A) (probTrue_le_one P₃ A) δ₂_pos δ₂_lt_half
    have habs := abs_probTrue_sub_le_probNe P₃ X₂ A
    have hL2_nn : 0 ≤ L₂ := by
      unfold L₂ log2
      have h12 : 0 ≤ 1 - 2 * δ₂ := by linarith [δ₂_lt_half]
      have hlog : 0 ≤ Real.log ((1 - δ₂) / δ₂) :=
        Real.log_nonneg ((one_le_div δ₂_pos).mpr (by linarith [δ₂_lt_half]))
      exact mul_nonneg h12 (div_nonneg hlog (Real.log_pos one_lt_two).le)
    have hle : binaryEntropy (binaryConv (probTrue P₃ X₂) δ₂) -
        binaryEntropy (binaryConv (probTrue P₃ A) δ₂) ≤ L₂ * q₂ := by
      calc _ ≤ |binaryEntropy (binaryConv (probTrue P₃ X₂) δ₂) -
                binaryEntropy (binaryConv (probTrue P₃ A) δ₂)| := le_abs_self _
        _ ≤ L₂ * |probTrue P₃ X₂ - probTrue P₃ A| := hlip
        _ ≤ L₂ * q₂ := mul_le_mul_of_nonneg_left habs hL2_nn
    linarith
  have hHY2_cond : 2 * C₂ * q₂ ≤ condEntropy (J.map fun z => (z.2.2.1, z.1.2.1)) - binaryEntropy δ₂ := by
    have hce : condEntropy (J.map fun z => (z.2.2.1, z.1.2.1)) =
        ∑ u : V₂, (P₃.map v₂).pmf u *
          binaryEntropy (binaryConv (minProb (condDist (P₃.map fun t => (t, v₂ t)) u) X₂) δ₂) :=
      condEntropy_bsc_given P₃ X₂ v₂ δ₂ _ (jointW3_y2_given_pmf P₃ (fun t => t.2.2.2) v₂)
    rw [hce, ← one_mul (binaryEntropy δ₂), ← (P₃.map v₂).sum_one, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hq2_eq : q₂ = ∑ u : V₂, (P₃.map v₂).pmf u * minProb (condDist (P₃.map fun t => (t, v₂ t)) u) X₂ :=
      (sum_probNe_condDist_mapEst P₃ X₂ v₂).symm
    rw [hq2_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have hch := binaryEntropy_conv_chord_ge
      (minProb_nonneg (condDist (P₃.map fun t => (t, v₂ t)) u) X₂)
      (minProb_le_half (condDist (P₃.map fun t => (t, v₂ t)) u) X₂)
      δ₂_pos.le δ₂_lt_half.le
    have hpmf := (P₃.map v₂).nonneg u
    have hmul := mul_le_mul_of_nonneg_left hch hpmf
    have hC2_def : 1 - binaryEntropy δ₂ = C₂ := rfl
    rw [hC2_def] at hmul
    linarith [show 2 * C₂ * ((P₃.map v₂).pmf u * minProb (condDist (P₃.map fun t => (t, v₂ t)) u) X₂) =
        (P₃.map v₂).pmf u * (2 * C₂ * minProb (condDist (P₃.map fun t => (t, v₂ t)) u) X₂) by ring,
      show (P₃.map v₂).pmf u * binaryEntropy (binaryConv (minProb (condDist (P₃.map fun t => (t, v₂ t)) u) X₂) δ₂) -
        (P₃.map v₂).pmf u * binaryEntropy δ₂ =
        (P₃.map v₂).pmf u * (binaryEntropy (binaryConv (minProb (condDist (P₃.map fun t => (t, v₂ t)) u) X₂) δ₂) -
          binaryEntropy δ₂) by ring]
  -- 2. Exact Y₃ formulas
  have hHY3 : shannonEntropy (J.map fun z => z.2.2.2) = binaryEntropy (binaryConv x₃ δ₂) := by
    rw [shannonEntropy_bsc_of_pmf P₃ X₃ δ₂ _ (jointW3_y3_pmf P₃ (fun t => t.2.2.2)),
      ← binaryEntropy_conv_minProb P₃ X₃ δ₂]
  have hHY3_cond : condEntropy (J.map fun z => (z.2.2.2, z.1.2.2.1)) =
      ∑ w : V₃, (P₃.map v₃).pmf w * binaryEntropy (binaryConv (t₃_at w) δ₂) :=
    condEntropy_bsc_given P₃ X₃ v₃ δ₂ _ (jointW3_y3_given_pmf P₃ (fun t => t.2.2.2) v₃)
  -- 3. Bound 1 elimination of I(V₁; Y₁) - I(V₁; V₂, V₃)
  have hJ_fst : J.map Prod.fst = P₃ := by
    refine probDist_ext' fun t => ?_
    unfold ProbDist.map J jointW3; dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
    · simp [← Finset.mul_sum, W3.sum_one]
    · intro t' _ ht'; exact Finset.sum_eq_zero fun _ _ => by simp [ht']
    · simp
  have hdp_v1 : mutualInfo (P₃.map fun t => (t.1, (t.2.2.1, B t))) ≤
      mutualInfo (P₃.map fun t => (t.1, (t.2.1, t.2.2.1))) := by
    let fB : V₂ × V₃ → V₃ × Bool := fun p => (p.2, xor (xhat₂ p.1) (xhat₃ p.2))
    have hcomp : (P₃.map fun t => (t.1, (t.2.1, t.2.2.1))).map (fun u => (u.1, fB u.2)) =
        P₃.map (fun t => (t.1, (t.2.2.1, B t))) := by
      rw [map_comp_eq]; congr 1
    have hle := mutualInfo_map_right_le (P₃.map fun t => (t.1, (t.2.1, t.2.2.1))) fB
    rwa [hcomp] at hle
  have hb1_split : mutualInfo (J.map fun z => (z.1.1, z.2.1)) -
        mutualInfo (P₃.map fun t => (t.1, (t.2.1, t.2.2.1))) ≤
      shannonEntropy (J.map fun z => z.2.1) - condEntropy (P₃.map fun t => (B t, v₃ t)) +
      (condEntropy (P₃.map fun t => (B t, (t.1, v₃ t))) -
       condEntropy (J.map fun z => (z.2.1, (z.1.1, z.1.2.2.1)))) := by
    have h1 := mutualInfo_sub_bound1 J (fun z => z.1.1) (fun z => z.2.1) (fun z => z.1.2.2.1) (fun z => B z.1)
    have h2 : J.map (fun z => (z.1.1, (z.1.2.2.1, B z.1))) = P₃.map (fun t => (t.1, (t.2.2.1, B t))) := by
      rw [← hJ_fst, map_comp_eq]; rfl
    have h3 : J.map (fun z => (B z.1, z.1.2.2.1)) = P₃.map (fun t => (B t, v₃ t)) := by
      rw [← hJ_fst, map_comp_eq]; rfl
    have h4 : J.map (fun z => (B z.1, (z.1.1, z.1.2.2.1))) = P₃.map (fun t => (B t, (t.1, v₃ t))) := by
      rw [← hJ_fst, map_comp_eq]; rfl
    rw [h2, h3, h4] at h1
    linarith
  -- 4. Lower bound on H(B | V₃) ≥ h(a) - I(V₂; V₃)
  have hHB_v3 : binaryEntropy a - mutualInfo (P₃.map fun t => (t.2.1, t.2.2.1)) ≤
      condEntropy (P₃.map fun t => (B t, v₃ t)) := by
    have hxor : condEntropy (P₃.map fun t => (B t, v₃ t)) = condEntropy (P₃.map fun t => (A t, v₃ t)) := by
      have hcomp : P₃.map (fun t => (B t, v₃ t)) =
          (P₃.map fun t => (A t, v₃ t)).map (fun u => (xor u.1 (xhat₃ u.2), u.2)) := by
        rw [map_comp_eq]; rfl
      rw [hcomp]
      let e : V₃ → (Bool ≃ Bool) := fun w =>
        { toFun := fun b => xor b (xhat₃ w)
          invFun := fun b => xor b (xhat₃ w)
          left_inv := fun b => by cases b <;> cases xhat₃ w <;> decide
          right_inv := fun b => by cases b <;> cases xhat₃ w <;> decide }
      exact condEntropy_map_equiv_fiber (P₃.map fun t => (A t, v₃ t)) e
    have hmi_eq : condEntropy (P₃.map fun t => (A t, v₃ t)) =
        shannonEntropy (P₃.map A) - mutualInfo (P₃.map fun t => (A t, v₃ t)) := by
      unfold mutualInfo condEntropy
      rw [map_pair_fst, map_pair_snd]
      ring
    have hdp_a : mutualInfo (P₃.map fun t => (A t, v₃ t)) ≤
        mutualInfo (P₃.map fun t => (t.2.1, t.2.2.1)) := by
      have hcomp : (P₃.map fun t => (t.2.1, t.2.2.1)).map (fun u => (xhat₂ u.1, u.2)) =
          P₃.map (fun t => (A t, v₃ t)) := by
        rw [map_comp_eq]; rfl
      have hle := mutualInfo_map_left_le (P₃.map fun t => (t.2.1, t.2.2.1)) xhat₂
      rwa [hcomp] at hle
    rw [hxor, hmi_eq, shannonEntropy_map_bool]
    linarith
  -- 5. Dirty-paper bound on H(B | V₁, V₃) - H(Y₁ | V₁, V₃) ≤ E[psiHat(t₃)] + L₁ * q₂
  have hdp_bound : condEntropy (P₃.map fun t => (B t, (t.1, v₃ t))) -
        condEntropy (J.map fun z => (z.2.1, (z.1.1, z.1.2.2.1))) ≤
      (∑ w : V₃, (P₃.map v₃).pmf w * psiHat (t₃_at w)) + L₁ * q₂ := by
    set g₁₃ : V₁ × V₂ × V₃ × Fin 4 → V₁ × V₃ := fun t => (t.1, t.2.2.1)
    have hB_ce := condEntropy_map_bool P₃ B g₁₃
    have hY_ce := condEntropy_bsc_given P₃ S g₁₃ δ₁ _ (jointW3_y1_given_pmf P₃ (fun t => t.2.2.2) g₁₃)
    rw [hB_ce, hY_ce, ← Finset.sum_sub_distrib, Fintype.sum_prod_type_right]
    -- Bound inner sum for each w : V₃
    have hinner : ∀ w : V₃,
        ∑ u₁ : V₁, ((P₃.map g₁₃).pmf (u₁, w) *
          binaryEntropy (minProb (condDist (P₃.map fun t => (t, g₁₃ t)) (u₁, w)) B) -
          (P₃.map g₁₃).pmf (u₁, w) *
          binaryEntropy (binaryConv (minProb (condDist (P₃.map fun t => (t, g₁₃ t)) (u₁, w)) S) δ₁)) ≤
        (P₃.map v₃).pmf w * psiHat (t₃_at w) +
          L₁ * ((P₃.map v₃).pmf w * probNe (condDist (P₃.map fun t => (t, v₃ t)) w) X₂ A) := by
      intro w
      by_cases hw : (P₃.map v₃).pmf w = 0
      · have hzero : ∀ u₁ : V₁, (P₃.map g₁₃).pmf (u₁, w) = 0 := fun u₁ => by
          have hsum : ∑ u₁' : V₁, (P₃.map g₁₃).pmf (u₁', w) = (P₃.map v₃).pmf w := by
            have := map_pair_snd P₃ (fun t => t.1) v₃
            exact congrArg (fun D => D.pmf w) this
          have hle : (P₃.map g₁₃).pmf (u₁, w) ≤ (P₃.map v₃).pmf w := by
            rw [← hsum]
            exact Finset.single_le_sum (fun u₁' _ => (P₃.map g₁₃).nonneg (u₁', w)) (Finset.mem_univ u₁)
          exact le_antisymm (by linarith) ((P₃.map g₁₃).nonneg (u₁, w))
        simp [hw, hzero]
      · have hw_pos : 0 < (P₃.map v₃).pmf w := lt_of_le_of_ne ((P₃.map v₃).nonneg w) (Ne.symm hw)
        -- Step 5a: pointwise dirty-paper on each (u₁, w)
        have hpt : ∀ u₁ : V₁,
            (P₃.map g₁₃).pmf (u₁, w) *
              binaryEntropy (minProb (condDist (P₃.map fun t => (t, g₁₃ t)) (u₁, w)) B) -
            (P₃.map g₁₃).pmf (u₁, w) *
              binaryEntropy (binaryConv (minProb (condDist (P₃.map fun t => (t, g₁₃ t)) (u₁, w)) S) δ₁) ≤
            (P₃.map g₁₃).pmf (u₁, w) * psiHat (probNe (condDist (P₃.map fun t => (t, g₁₃ t)) (u₁, w)) S B) := by
          intro u₁
          set C₁₃ := condDist (P₃.map fun t => (t, g₁₃ t)) (u₁, w)
          set p := minProb C₁₃ S
          set q := probNe C₁₃ S B
          set qt := min q (1 - q)
          have hqt0 : 0 ≤ qt := le_min (probNe_nonneg C₁₃ S B) (by linarith [probNe_le_one C₁₃ S B])
          have hqt1 : qt ≤ 1 / 2 := by
            dsimp [qt]
            rcases le_total q (1 / 2) with h | h
            · exact le_trans (min_le_left _ _) h
            · exact le_trans (min_le_right _ _) (by linarith)
          have hminB := minProb_le_add_min_probNe C₁₃ S B
          have hmono := binaryEntropy_monoOn
            ⟨minProb_nonneg C₁₃ B, minProb_le_half C₁₃ B⟩
            ⟨le_min (by norm_num) (by linarith [minProb_nonneg C₁₃ S]), min_le_left _ _⟩
            hminB
          have hdp := psiHat_dirty_paper_cert (minProb_nonneg C₁₃ S) (minProb_le_half C₁₃ S) hqt0 hqt1
          have hpsi_mono := psiHat_monoOn hqt0 (probNe_nonneg C₁₃ S B) (min_le_left _ _)
          have hineq : binaryEntropy (minProb C₁₃ B) - binaryEntropy (binaryConv p δ₁) ≤ psiHat q := by
            linarith
          have hmul := mul_le_mul_of_nonneg_left hineq ((P₃.map g₁₃).nonneg (u₁, w))
          linarith [show (P₃.map g₁₃).pmf (u₁, w) * (binaryEntropy (minProb C₁₃ B) -
              binaryEntropy (binaryConv p δ₁)) =
            (P₃.map g₁₃).pmf (u₁, w) * binaryEntropy (minProb C₁₃ B) -
            (P₃.map g₁₃).pmf (u₁, w) * binaryEntropy (binaryConv p δ₁) by ring]
        -- Step 5b: Jensen's inequality over u₁ given w
        have hsum_w : ∑ u₁ : V₁, (P₃.map g₁₃).pmf (u₁, w) = (P₃.map v₃).pmf w :=
          congrArg (fun D => D.pmf w) (map_pair_snd P₃ (fun t => t.1) v₃)
        have hjensen :
            ∑ u₁ : V₁, ((P₃.map g₁₃).pmf (u₁, w) / (P₃.map v₃).pmf w) *
              psiHat (probNe (condDist (P₃.map fun t => (t, g₁₃ t)) (u₁, w)) S B) ≤
            psiHat (∑ u₁ : V₁, ((P₃.map g₁₃).pmf (u₁, w) / (P₃.map v₃).pmf w) *
              probNe (condDist (P₃.map fun t => (t, g₁₃ t)) (u₁, w)) S B) := by
          simpa only [smul_eq_mul] using psiHat_concaveOn.le_map_sum
            (t := Finset.univ)
            (w := fun u₁ => (P₃.map g₁₃).pmf (u₁, w) / (P₃.map v₃).pmf w)
            (p := fun u₁ => probNe (condDist (P₃.map fun t => (t, g₁₃ t)) (u₁, w)) S B)
            (fun u₁ _ => div_nonneg ((P₃.map g₁₃).nonneg (u₁, w)) hw_pos.le)
            (by rw [← Finset.sum_div, hsum_w, div_self hw])
            (fun u₁ _ => probNe_nonneg _ S B)
        -- Step 5c: Average of P(S ≠ B | u₁, w) over u₁ equals P(S ≠ B | w)
        have havg :
            ∑ u₁ : V₁, ((P₃.map g₁₃).pmf (u₁, w) / (P₃.map v₃).pmf w) *
              probNe (condDist (P₃.map fun t => (t, g₁₃ t)) (u₁, w)) S B =
            probNe (condDist (P₃.map fun t => (t, v₃ t)) w) S B := by
          have hmul_eq : (P₃.map v₃).pmf w *
              (∑ u₁ : V₁, ((P₃.map g₁₃).pmf (u₁, w) / (P₃.map v₃).pmf w) *
                probNe (condDist (P₃.map fun t => (t, g₁₃ t)) (u₁, w)) S B) =
              (P₃.map v₃).pmf w * probNe (condDist (P₃.map fun t => (t, v₃ t)) w) S B := by
            rw [Finset.mul_sum]
            have hlhs : ∀ u₁ : V₁,
                (P₃.map v₃).pmf w * (((P₃.map g₁₃).pmf (u₁, w) / (P₃.map v₃).pmf w) *
                  probNe (condDist (P₃.map fun t => (t, g₁₃ t)) (u₁, w)) S B) =
                ∑ t : V₁ × V₂ × V₃ × Fin 4,
                  if g₁₃ t = (u₁, w) then (if S t ≠ B t then P₃.pmf t else 0) else 0 := fun u₁ => by
              rw [← mul_assoc, mul_div_cancel₀ _ hw]
              by_cases hu : (P₃.map g₁₃).pmf (u₁, w) = 0
              · rw [hu, zero_mul]
                symm
                refine Finset.sum_eq_zero fun t _ => ?_
                by_cases hgt : g₁₃ t = (u₁, w)
                · have hle : P₃.pmf t ≤ (P₃.map g₁₃).pmf (u₁, w) := by
                    unfold ProbDist.map; dsimp only
                    have h1 := Finset.single_le_sum
                      (f := fun t' => if g₁₃ t' = (u₁, w) then P₃.pmf t' else 0)
                      (fun t' _ => by split_ifs <;> [exact P₃.nonneg t'; exact le_rfl])
                      (Finset.mem_univ t)
                    rw [if_pos hgt] at h1
                    convert h1
                  have hpt0 : P₃.pmf t = 0 := le_antisymm (by linarith) (P₃.nonneg t)
                  simp [hgt, hpt0]
                · simp [hgt]
              · have huP : (P₃.map fun t => (t, g₁₃ t)).snd.pmf (u₁, w) ≠ 0 := by
                  rw [map_pair_snd]; exact hu
                unfold probNe
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [condDist_pmf_of_ne_zero _ huP, map_pair_snd]
                have hpt : (P₃.map fun t' => (t', g₁₃ t')).pmf (t, (u₁, w)) =
                    if g₁₃ t = (u₁, w) then P₃.pmf t else 0 := by
                  unfold ProbDist.map; dsimp only
                  rw [Finset.sum_eq_single t]
                  · by_cases h : g₁₃ t = (u₁, w) <;> simp [h]
                  · intro t' _ ht'; simp [ht']
                  · simp
                rw [hpt]
                by_cases hgt : g₁₃ t = (u₁, w)
                · by_cases hs : S t ≠ B t
                  · simp [hgt, hs, mul_div_cancel₀ _ hu]
                  · simp [hgt, hs]
                · simp [hgt]
            simp_rw [hlhs]
            rw [Finset.sum_comm]
            have hrhs : (P₃.map v₃).pmf w * probNe (condDist (P₃.map fun t => (t, v₃ t)) w) S B =
                ∑ t : V₁ × V₂ × V₃ × Fin 4,
                  if v₃ t = w then (if S t ≠ B t then P₃.pmf t else 0) else 0 := by
              have hwP : (P₃.map fun t => (t, v₃ t)).snd.pmf w ≠ 0 := by rw [map_pair_snd]; exact hw
              unfold probNe
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [condDist_pmf_of_ne_zero _ hwP, map_pair_snd]
              have hpt : (P₃.map fun t' => (t', v₃ t')).pmf (t, w) = if v₃ t = w then P₃.pmf t else 0 := by
                unfold ProbDist.map; dsimp only
                rw [Finset.sum_eq_single t]
                · by_cases h : v₃ t = w <;> simp [h]
                · intro t' _ ht'; simp [ht']
                · simp
              rw [hpt]
              by_cases hvt : v₃ t = w
              · by_cases hs : S t ≠ B t
                · simp [hvt, hs, mul_div_cancel₀ _ hw]
                · simp [hvt, hs]
              · simp [hvt]
            rw [hrhs]
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases hvt : v₃ t = w
            · rw [if_pos hvt, Finset.sum_eq_single t.1]
              · simp [g₁₃, v₃, hvt]
              · intro u₁ _ hu₁; simp [g₁₃, hu₁.symm]
              · simp
            · rw [if_neg hvt]
              refine Finset.sum_eq_zero fun u₁ _ => ?_
              have hne : g₁₃ t ≠ (u₁, w) := fun h => hvt (congrArg Prod.snd h)
              simp [hne]
          exact mul_left_cancel₀ hw hmul_eq
        -- Step 5d: Union bound P(S ≠ B | w) ≤ t₃_at w + P(X₂ ≠ A | w)
        set Cw := condDist (P₃.map fun t => (t, v₃ t)) w
        have hunion : probNe Cw S B ≤ t₃_at w + probNe Cw X₂ A := by
          have ht3_eq : t₃_at w = probNe Cw X₃ (fun _ => xhat₃ w) := (probNe_condDist_mapEst P₃ X₃ v₃ w).symm
          have hC_eq : probNe Cw X₃ C = probNe Cw X₃ (fun _ => xhat₃ w) := by
            have hwP : (P₃.map fun t => (t, v₃ t)).snd.pmf w ≠ 0 := by rw [map_pair_snd]; exact hw
            unfold probNe
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [condDist_pmf_of_ne_zero _ hwP, map_pair_snd]
            have hpt : (P₃.map fun t' => (t', v₃ t')).pmf (t, w) = if v₃ t = w then P₃.pmf t else 0 := by
              unfold ProbDist.map; dsimp only
              rw [Finset.sum_eq_single t]
              · by_cases h : v₃ t = w <;> simp [h]
              · intro t' _ ht'; simp [ht']
              · simp
            rw [hpt]
            by_cases hvt : v₃ t = w
            · simp [C, v₃] at hvt ⊢; simp [hvt]
            · simp [hvt]
          rw [ht3_eq, ← hC_eq]
          unfold probNe
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun t _ => ?_
          dsimp only [S, B]
          by_cases h2 : X₂ t = A t <;> by_cases h3 : X₃ t = C t <;>
            simp [h2, h3] <;> split_ifs <;> linarith [Cw.nonneg t]
        have hpsi_ub : psiHat (probNe Cw S B) ≤ psiHat (t₃_at w) + L₁ * probNe Cw X₂ A :=
          le_trans (psiHat_monoOn (probNe_nonneg Cw S B)
            (add_nonneg (minProb_nonneg Cw X₃) (probNe_nonneg Cw X₂ A)) hunion)
            (psiHat_add_le (minProb_nonneg Cw X₃) (probNe_nonneg Cw X₂ A))
        -- Combine 5a, 5b, 5c, 5d
        calc ∑ u₁ : V₁, ((P₃.map g₁₃).pmf (u₁, w) *
                binaryEntropy (minProb (condDist (P₃.map fun t => (t, g₁₃ t)) (u₁, w)) B) -
                (P₃.map g₁₃).pmf (u₁, w) *
                binaryEntropy (binaryConv (minProb (condDist (P₃.map fun t => (t, g₁₃ t)) (u₁, w)) S) δ₁))
            ≤ ∑ u₁ : V₁, (P₃.map g₁₃).pmf (u₁, w) *
                psiHat (probNe (condDist (P₃.map fun t => (t, g₁₃ t)) (u₁, w)) S B) :=
              Finset.sum_le_sum fun u₁ _ => hpt u₁
          _ = (P₃.map v₃).pmf w *
                (∑ u₁ : V₁, ((P₃.map g₁₃).pmf (u₁, w) / (P₃.map v₃).pmf w) *
                  psiHat (probNe (condDist (P₃.map fun t => (t, g₁₃ t)) (u₁, w)) S B)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u₁ _ => ?_
              rw [← mul_assoc, mul_div_cancel₀ _ hw]
          _ ≤ (P₃.map v₃).pmf w * psiHat (probNe Cw S B) := by
              rw [← havg]
              exact mul_le_mul_of_nonneg_left hjensen hw_pos.le
          _ ≤ (P₃.map v₃).pmf w * (psiHat (t₃_at w) + L₁ * probNe Cw X₂ A) :=
              mul_le_mul_of_nonneg_left hpsi_ub hw_pos.le
          _ = (P₃.map v₃).pmf w * psiHat (t₃_at w) +
                L₁ * ((P₃.map v₃).pmf w * probNe Cw X₂ A) := by ring
    calc _ ≤ ∑ w : V₃, ((P₃.map v₃).pmf w * psiHat (t₃_at w) +
                L₁ * ((P₃.map v₃).pmf w * probNe (condDist (P₃.map fun t => (t, v₃ t)) w) X₂ A)) :=
          Finset.sum_le_sum fun w _ => hinner w
      _ = (∑ w : V₃, (P₃.map v₃).pmf w * psiHat (t₃_at w)) +
            L₁ * (∑ w : V₃, (P₃.map v₃).pmf w * probNe (condDist (P₃.map fun t => (t, v₃ t)) w) X₂ A) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ w : V₃, (P₃.map v₃).pmf w * psiHat (t₃_at w)) + L₁ * q₂ := by
          rw [sum_probNe_condDist P₃ X₂ A v₃]
  -- 6. Combine all terms into B1 a x₃
  have hHY1_le_one : shannonEntropy (J.map fun z => z.2.1) ≤ 1 := shannonEntropy_fin2_le_one _
  have hcoeff_Y1 : 0 ≤ 1 / C₁ - 1 / (2 * C₂) := by
    have hlt := C1_lt_two_C2
    have h1 : 1 / (2 * C₂) ≤ 1 / C₁ := one_div_le_one_div_of_le hC1 hlt.le
    linarith
  have hcoeff_I23 : 1 / C₁ - 1 / C₂ ≤ 0 := by
    have hlt := C2_lt_C1
    have h1 : 1 / C₁ ≤ 1 / C₂ := one_div_le_one_div_of_le hC2 hlt.le
    linarith
  have hI23_nn : 0 ≤ mutualInfo (P₃.map fun t => (t.2.1, t.2.2.1)) := mutualInfo_nonneg _
  have hterm_Y1 : (1 / C₁ - 1 / (2 * C₂)) * shannonEntropy (J.map fun z => z.2.1) ≤
      1 / C₁ - 1 / (2 * C₂) := by
    nlinarith
  have hterm_I23 : (1 / C₁ - 1 / C₂) * mutualInfo (P₃.map fun t => (t.2.1, t.2.2.1)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoeff_I23 hI23_nn
  have heta1 : ∑ w : V₃, (P₃.map v₃).pmf w *
      (psiHat (t₃_at w) / C₁ + (1 - binaryEntropy (binaryConv (t₃_at w) δ₂)) / C₂ - 1) ≤ η₁ := by
    calc ∑ w : V₃, (P₃.map v₃).pmf w *
          (psiHat (t₃_at w) / C₁ + (1 - binaryEntropy (binaryConv (t₃_at w) δ₂)) / C₂ - 1)
        ≤ ∑ w : V₃, (P₃.map v₃).pmf w * η₁ :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (psiHat_eta1_cert (minProb_nonneg _ X₃) (minProb_le_half _ X₃))
              ((P₃.map v₃).nonneg w)
      _ = η₁ := by rw [← Finset.sum_mul, (P₃.map v₃).sum_one, one_mul]
  have heta1_expand :
      (∑ w : V₃, (P₃.map v₃).pmf w * psiHat (t₃_at w)) / C₁ +
      (1 - ∑ w : V₃, (P₃.map v₃).pmf w * binaryEntropy (binaryConv (t₃_at w) δ₂)) / C₂ - 1 =
      ∑ w : V₃, (P₃.map v₃).pmf w *
        (psiHat (t₃_at w) / C₁ + (1 - binaryEntropy (binaryConv (t₃_at w) δ₂)) / C₂ - 1) := by
    have hsum1 : ∑ w : V₃, (P₃.map v₃).pmf w = 1 := (P₃.map v₃).sum_one
    have hrew : ∀ w : V₃, (P₃.map v₃).pmf w *
        (psiHat (t₃_at w) / C₁ + (1 - binaryEntropy (binaryConv (t₃_at w) δ₂)) / C₂ - 1) =
        ((P₃.map v₃).pmf w * psiHat (t₃_at w)) / C₁ +
        ((P₃.map v₃).pmf w * (1 - binaryEntropy (binaryConv (t₃_at w) δ₂))) / C₂ -
        (P₃.map v₃).pmf w := fun w => by ring
    simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
      mul_sub, mul_one, Finset.sum_sub_distrib, hsum1]
  have hq2_kill : (L₁ / C₁ + L₂ / (2 * C₂) - 2 * M_wt) * q₂ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [q2_coeff_B1_le]) hq2_nn
  have hdiv_b1 := div_le_div_of_nonneg_right hb1_split hC1.le
  have hdiv_dp := div_le_div_of_nonneg_right hdp_bound hC1.le
  have hdiv_hb := div_le_div_of_nonneg_right hHB_v3 hC1.le
  have hdiv_y2 := div_le_div_of_nonneg_right (sub_le_sub_right hHY2 (binaryEntropy δ₂)) (by positivity : (0 : ℝ) ≤ 2 * C₂)
  have hdiv_y2c : (M_wt / C₂) * (2 * C₂ * q₂) ≤
      (M_wt / C₂) * (condEntropy (J.map fun z => (z.2.2.1, z.1.2.1)) - binaryEntropy δ₂) :=
    mul_le_mul_of_nonneg_left hHY2_cond (by unfold M_wt; positivity)
  have hM_simp : (M_wt / C₂) * (2 * C₂ * q₂) = 2 * M_wt * q₂ := by
    field_simp [hC2.ne']
  rw [hM_simp] at hdiv_y2c
  -- Exact algebraic identity tying PhiM pieces to B1
  have hC1_id : (1 - binaryEntropy δ₁) / (2 * C₂) = C₁ / (2 * C₂) := rfl
  have hC2_id : (1 - binaryEntropy δ₂) / C₂ = 1 := div_self hC2.ne'
  have hC2_id2 : (1 - binaryEntropy δ₂) / (2 * C₂) = 1 / 2 := by
    have : 1 - binaryEntropy δ₂ = C₂ := rfl
    rw [this]; field_simp [hC2.ne']
  unfold PhiM B1 B1_a B1_x
  dsimp only [J] at hHY2 hHY2_cond hHY3 hHY3_cond hb1_split hHY1_le_one hterm_Y1 hdiv_b1 hdiv_y2 hdiv_y2c ⊢
  rw [hHY3, hHY3_cond]
  have halg :
      (1 + C₁ / (2 * C₂)) +
      (shannonEntropy (J.map fun z => z.2.1) - (binaryEntropy a - mutualInfo (P₃.map fun t => (t.2.1, t.2.2.1))) +
        ((∑ w : V₃, (P₃.map v₃).pmf w * psiHat (t₃_at w)) + L₁ * q₂)) / C₁ -
      (1 / (2 * C₂)) * (shannonEntropy (J.map fun z => z.2.1) - binaryEntropy δ₁) +
      (binaryEntropy (binaryConv a δ₂) + L₂ * q₂ - binaryEntropy δ₂) / (2 * C₂) -
      2 * M_wt * q₂ +
      (1 / (2 * C₂)) * (binaryEntropy (binaryConv x₃ δ₂) - binaryEntropy δ₂) +
      (1 / C₂) * (binaryEntropy δ₂ - ∑ w : V₃, (P₃.map v₃).pmf w * binaryEntropy (binaryConv (t₃_at w) δ₂)) -
      (1 / C₂) * mutualInfo (P₃.map fun t => (t.2.1, t.2.2.1)) =
      2 + (1 - binaryEntropy a) / C₁ - (1 - binaryEntropy (binaryConv a δ₂)) / (2 * C₂) -
      (1 - binaryEntropy (binaryConv x₃ δ₂)) / (2 * C₂) +
      ((1 / C₁ - 1 / (2 * C₂)) * shannonEntropy (J.map fun z => z.2.1) - (1 / C₁ - 1 / (2 * C₂))) +
      (1 / C₁ - 1 / C₂) * mutualInfo (P₃.map fun t => (t.2.1, t.2.2.1)) +
      ((∑ w : V₃, (P₃.map v₃).pmf w * psiHat (t₃_at w)) / C₁ +
        (1 - ∑ w : V₃, (P₃.map v₃).pmf w * binaryEntropy (binaryConv (t₃_at w) δ₂)) / C₂ - 1) +
      (L₁ / C₁ + L₂ / (2 * C₂) - 2 * M_wt) * q₂ := by
    have h1 : C₁ = 1 - binaryEntropy δ₁ := rfl
    have h2 : C₂ = 1 - binaryEntropy δ₂ := rfl
    have hC1ne : C₁ ≠ 0 := hC1.ne'
    have hC2ne : C₂ ≠ 0 := hC2.ne'
    field_simp [hC1ne, hC2ne]
    rw [h1, h2]
    ring
  have h1_eq : (1 / C₁) * (mutualInfo (J.map fun z => (z.1.1, z.2.1)) -
        mutualInfo (P₃.map fun t => (t.1, (t.2.1, t.2.2.1)))) =
      (mutualInfo (J.map fun z => (z.1.1, z.2.1)) -
        mutualInfo (P₃.map fun t => (t.1, (t.2.1, t.2.2.1)))) / C₁ := by ring
  have h2_eq : (1 / (2 * C₂)) * (shannonEntropy (J.map fun z => z.2.2.1) - binaryEntropy δ₂) =
      (shannonEntropy (J.map fun z => z.2.2.1) - binaryEntropy δ₂) / (2 * C₂) := by ring
  have h3_eq : (shannonEntropy (J.map fun z => z.2.1) - condEntropy (P₃.map fun t => (B t, v₃ t)) +
        (condEntropy (P₃.map fun t => (B t, (t.1, v₃ t))) -
          condEntropy (J.map fun z => (z.2.1, (z.1.1, z.1.2.2.1))))) / C₁ ≤
      (shannonEntropy (J.map fun z => z.2.1) - (binaryEntropy a - mutualInfo (P₃.map fun t => (t.2.1, t.2.2.1))) +
        ((∑ w : V₃, (P₃.map v₃).pmf w * psiHat (t₃_at w)) + L₁ * q₂)) / C₁ :=
    div_le_div_of_nonneg_right (by linarith [hHB_v3, hdp_bound]) hC1.le
  dsimp only [J] at halg h1_eq h2_eq h3_eq
  have hneg_x3 : -(1 - binaryEntropy (binaryConv x₃ δ₂)) / (2 * C₂) =
      -((1 - binaryEntropy (binaryConv x₃ δ₂)) / (2 * C₂)) := by ring
  linarith [halg, h1_eq, h2_eq, h3_eq, hdiv_b1, hdiv_y2, hdiv_y2c, hterm_Y1, hterm_I23,
    heta1, heta1_expand, hq2_kill, hneg_x3]

/-- **Bound 2A (Lipschitz Perturbation + Additive Conditioning Identity):**
    `PhiM P₃ ≤ B2A a x₃`. -/
theorem phiM_le_B2A (P₃ : ProbDist (V₁ × V₂ × V₃ × Fin 4)) :
    let X₂ := fun t : V₁ × V₂ × V₃ × Fin 4 => bit2 t.2.2.2
    let X₃ := fun t : V₁ × V₂ × V₃ × Fin 4 => bit3 t.2.2.2
    let A := fun t : V₁ × V₂ × V₃ × Fin 4 => mapEst P₃ X₂ (fun u => u.2.1) t.2.1
    PhiM P₃ ≤ B2A (minProb P₃ A) (minProb P₃ X₃) := by
  intro X₂ X₃ A
  set J := jointW3 P₃ (fun t => t.2.2.2)
  set Q := augDist P₃
  set S : V₁ × V₂ × V₃ × Fin 4 → Bool := fun t => xor (X₂ t) (X₃ t)
  set Stilde : V₁ × V₂ × V₃ × Fin 4 → Bool := fun t => xor (A t) (X₃ t)
  set v₂ : V₁ × V₂ × V₃ × Fin 4 → V₂ := fun t => t.2.1
  set v₃ : V₁ × V₂ × V₃ × Fin 4 → V₃ := fun t => t.2.2.1
  set v₂₃ : V₁ × V₂ × V₃ × Fin 4 → V₂ × V₃ := fun t => (t.2.1, t.2.2.1)
  set xhat₂ : V₂ → Bool := mapEst P₃ X₂ (fun u => u.2.1)
  set a : ℝ := minProb P₃ A
  set x₃ : ℝ := minProb P₃ X₃
  set q₂ : ℝ := probNe P₃ X₂ A
  set t₃_at : V₃ → ℝ := fun w => minProb (condDist (P₃.map fun t => (t, v₃ t)) w) X₃
  set y1_Q : (V₁ × V₂ × V₃ × Fin 4) × Bool → Fin 2 := fun u => boolEquivFin2 (xor (S u.1) u.2)
  set y1t_Q : (V₁ × V₂ × V₃ × Fin 4) × Bool → Fin 2 := fun u => boolEquivFin2 (xor (Stilde u.1) u.2)
  set z3_Q : (V₁ × V₂ × V₃ × Fin 4) × Bool → Fin 2 := fun u => boolEquivFin2 (xor (X₃ u.1) u.2)
  have hC1 : 0 < C₁ := C1_pos
  have hC2 : 0 < C₂ := C2_pos
  have hq2_nn : 0 ≤ q₂ := probNe_nonneg P₃ X₂ A
  have hL1pp_nn : 0 ≤ L₁'' := by
    unfold L₁'' log2
    exact mul_nonneg (by linarith [δ₁_lt_half])
      (div_nonneg (Real.log_nonneg ((one_le_div δ₁_pos).mpr (by linarith [δ₁_lt_half])))
        (Real.log_pos one_lt_two).le)
  -- 1. Common Y₂ bounds
  have hHY2 : shannonEntropy (J.map fun z => z.2.2.1) ≤
      binaryEntropy (binaryConv a δ₂) + L₂ * q₂ := by
    have h1 := shannonEntropy_bsc_of_pmf P₃ X₂ δ₂ _ (jointW3_y2_pmf P₃ (fun t => t.2.2.2))
    have h2 := binaryEntropy_conv_minProb P₃ A δ₂
    have hlip := binaryEntropy_conv_lipschitz (probTrue_nonneg P₃ X₂) (probTrue_le_one P₃ X₂)
      (probTrue_nonneg P₃ A) (probTrue_le_one P₃ A) δ₂_pos δ₂_lt_half
    have habs := abs_probTrue_sub_le_probNe P₃ X₂ A
    have hL2_nn : 0 ≤ L₂ := by
      unfold L₂ log2
      exact mul_nonneg (by linarith [δ₂_lt_half])
        (div_nonneg (Real.log_nonneg ((one_le_div δ₂_pos).mpr (by linarith [δ₂_lt_half])))
          (Real.log_pos one_lt_two).le)
    have hle : binaryEntropy (binaryConv (probTrue P₃ X₂) δ₂) -
        binaryEntropy (binaryConv (probTrue P₃ A) δ₂) ≤ L₂ * q₂ :=
      le_trans (le_abs_self _) (le_trans hlip (mul_le_mul_of_nonneg_left habs hL2_nn))
    linarith
  have hHY2_cond : 2 * C₂ * q₂ ≤ condEntropy (J.map fun z => (z.2.2.1, z.1.2.1)) - binaryEntropy δ₂ := by
    have hce := condEntropy_bsc_given P₃ X₂ v₂ δ₂ _ (jointW3_y2_given_pmf P₃ (fun t => t.2.2.2) v₂)
    rw [hce, ← one_mul (binaryEntropy δ₂), ← (P₃.map v₂).sum_one, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hq2_eq : q₂ = ∑ u : V₂, (P₃.map v₂).pmf u * minProb (condDist (P₃.map fun t => (t, v₂ t)) u) X₂ :=
      (sum_probNe_condDist_mapEst P₃ X₂ v₂).symm
    rw [hq2_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have hch := binaryEntropy_conv_chord_ge
      (minProb_nonneg (condDist (P₃.map fun t => (t, v₂ t)) u) X₂)
      (minProb_le_half (condDist (P₃.map fun t => (t, v₂ t)) u) X₂)
      δ₂_pos.le δ₂_lt_half.le
    have hmul := mul_le_mul_of_nonneg_left hch ((P₃.map v₂).nonneg u)
    have hC2_def : 1 - binaryEntropy δ₂ = C₂ := rfl
    rw [hC2_def] at hmul
    linarith [show 2 * C₂ * ((P₃.map v₂).pmf u * minProb (condDist (P₃.map fun t => (t, v₂ t)) u) X₂) =
        (P₃.map v₂).pmf u * (2 * C₂ * minProb (condDist (P₃.map fun t => (t, v₂ t)) u) X₂) by ring,
      show (P₃.map v₂).pmf u * binaryEntropy (binaryConv (minProb (condDist (P₃.map fun t => (t, v₂ t)) u) X₂) δ₂) -
        (P₃.map v₂).pmf u * binaryEntropy δ₂ =
        (P₃.map v₂).pmf u * (binaryEntropy (binaryConv (minProb (condDist (P₃.map fun t => (t, v₂ t)) u) X₂) δ₂) -
          binaryEntropy δ₂) by ring]
  -- 2. Exact Y₃ formulas
  have hHY3 : shannonEntropy (J.map fun z => z.2.2.2) = binaryEntropy (binaryConv x₃ δ₂) := by
    rw [shannonEntropy_bsc_of_pmf P₃ X₃ δ₂ _ (jointW3_y3_pmf P₃ (fun t => t.2.2.2)),
      ← binaryEntropy_conv_minProb P₃ X₃ δ₂]
  have hHY3_cond : condEntropy (J.map fun z => (z.2.2.2, z.1.2.2.1)) =
      ∑ w : V₃, (P₃.map v₃).pmf w * binaryEntropy (binaryConv (t₃_at w) δ₂) :=
    condEntropy_bsc_given P₃ X₃ v₃ δ₂ _ (jointW3_y3_given_pmf P₃ (fun t => t.2.2.2) v₃)
  -- 3. Eliminate V₁: I(V₁; Y₁) - I(V₁; V₂, V₃) ≤ H(Y₁ | V₂, V₃) - h(δ₁)
  have hJ_fst : J.map Prod.fst = P₃ := by
    refine probDist_ext' fun t => ?_
    unfold ProbDist.map J jointW3; dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
    · simp [← Finset.mul_sum, W3.sum_one]
    · intro t' _ ht'; exact Finset.sum_eq_zero fun _ _ => by simp [ht']
    · simp
  have hV1_elim : mutualInfo (J.map fun z => (z.1.1, z.2.1)) -
        mutualInfo (P₃.map fun t => (t.1, (t.2.1, t.2.2.1))) ≤
      condEntropy (J.map fun z => (z.2.1, v₂₃ z.1)) - binaryEntropy δ₁ := by
    have h1 := mutualInfo_sub_le_condEntropy_sub J (fun z => z.1.1) (fun z => v₂₃ z.1) (fun z => z.2.1)
    have h2 : J.map (fun z => (z.1.1, v₂₃ z.1)) = P₃.map (fun t => (t.1, (t.2.1, t.2.2.1))) := by
      rw [← hJ_fst, map_comp_eq]; rfl
    have h3 : binaryEntropy δ₁ ≤ condEntropy (J.map fun z => (z.2.1, (z.1.1, v₂₃ z.1))) := by
      have hce_full : condEntropy (J.map fun z => (z.2.1, z.1)) = binaryEntropy δ₁ := by
        refine condEntropy_bsc_of_pmf P₃ S δ₁_pos.le (by linarith [δ₁_lt_half]) _ fun y t => ?_
        have hcomp : J.map (fun z => (z.2.1, z.1)) = (J.map fun z => (z.1, z.2.1)).map Prod.swap := by
          rw [map_comp_eq]; rfl
        rw [hcomp]
        have hswap : ((J.map fun z => (z.1, z.2.1)).map Prod.swap).pmf (y, t) =
            (J.map fun z => (z.1, z.2.1)).pmf (t, y) := by
          unfold ProbDist.map; dsimp only
          rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
          · rw [Finset.sum_eq_single y]
            · simp
            · intro y' _ hy'; simp [hy']
            · simp
          · intro t' _ ht'; exact Finset.sum_eq_zero fun _ _ => by simp [ht']
          · simp
        rw [hswap, jointW3_map_y1_pmf]
      have hle := condEntropy_le_condEntropy_map (J.map fun z => (z.2.1, z.1)) (fun t => (t.1, v₂₃ t))
      rw [map_comp_eq] at hle
      dsimp only [Function.comp_def] at hle
      linarith
    rw [h2] at h1
    linarith
  -- 4. Lipschitz perturbation: |H(Y₁) - H(Ỹ₁)| ≤ L₁'' q₂ and |H(Y₁|V₂,V₃) - H(Ỹ₁|V₂,V₃)| ≤ L₁'' q₂
  have hS_ne : ∀ (R : ProbDist (V₁ × V₂ × V₃ × Fin 4)), probNe R S Stilde = probNe R X₂ A := fun R => by
    unfold probNe
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [S, Stilde]
    simp only [xor_ne_xor_iff]
  have hLip_uncond : shannonEntropy (Q.map y1t_Q) - shannonEntropy (J.map fun z => z.2.1) ≤ L₁'' * q₂ := by
    have h1 := shannonEntropy_bsc_of_pmf P₃ S δ₁ _ (jointW3_y1_pmf P₃ (fun t => t.2.2.2))
    have h2 := shannonEntropy_bsc_of_pmf P₃ Stilde δ₁ _ (augDist_bsc_pmf P₃ Stilde)
    have hlip := binaryEntropy_conv_lipschitz (probTrue_nonneg P₃ Stilde) (probTrue_le_one P₃ Stilde)
      (probTrue_nonneg P₃ S) (probTrue_le_one P₃ S) δ₁_pos δ₁_lt_half
    have habs : |probTrue P₃ Stilde - probTrue P₃ S| ≤ q₂ := by
      rw [abs_sub_comm]
      simpa only [hS_ne P₃] using abs_probTrue_sub_le_probNe P₃ S Stilde
    have hle : binaryEntropy (binaryConv (probTrue P₃ Stilde) δ₁) -
        binaryEntropy (binaryConv (probTrue P₃ S) δ₁) ≤ L₁'' * q₂ :=
      le_trans (le_abs_self _) (le_trans hlip (mul_le_mul_of_nonneg_left habs hL1pp_nn))
    linarith
  have hLip_cond : condEntropy (J.map fun z => (z.2.1, v₂₃ z.1)) -
        condEntropy (Q.map fun u => (y1t_Q u, v₂₃ u.1)) ≤ L₁'' * q₂ := by
    have h1 := condEntropy_bsc_given P₃ S v₂₃ δ₁ _ (jointW3_y1_given_pmf P₃ (fun t => t.2.2.2) v₂₃)
    have h2 := condEntropy_bsc_given P₃ Stilde v₂₃ δ₁ _ (augDist_bsc_given_pmf P₃ Stilde v₂₃)
    rw [h1, h2, ← Finset.sum_sub_distrib]
    have hq2_sum : q₂ = ∑ z : V₂ × V₃, (P₃.map v₂₃).pmf z *
        probNe (condDist (P₃.map fun t => (t, v₂₃ t)) z) X₂ A := (sum_probNe_condDist P₃ X₂ A v₂₃).symm
    rw [hq2_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    set Cz := condDist (P₃.map fun t => (t, v₂₃ t)) z
    rw [binaryEntropy_conv_minProb Cz S δ₁, binaryEntropy_conv_minProb Cz Stilde δ₁]
    have hlip := binaryEntropy_conv_lipschitz (probTrue_nonneg Cz S) (probTrue_le_one Cz S)
      (probTrue_nonneg Cz Stilde) (probTrue_le_one Cz Stilde) δ₁_pos δ₁_lt_half
    have habs : |probTrue Cz S - probTrue Cz Stilde| ≤ probNe Cz X₂ A := by
      rw [← hS_ne Cz]; exact abs_probTrue_sub_le_probNe Cz S Stilde
    have hpt : binaryEntropy (binaryConv (probTrue Cz S) δ₁) -
        binaryEntropy (binaryConv (probTrue Cz Stilde) δ₁) ≤ L₁'' * probNe Cz X₂ A :=
      le_trans (le_abs_self _) (le_trans hlip (mul_le_mul_of_nonneg_left habs hL1pp_nn))
    have hmul := mul_le_mul_of_nonneg_left hpt ((P₃.map v₂₃).nonneg z)
    linarith [show (P₃.map v₂₃).pmf z * binaryEntropy (binaryConv (probTrue Cz S) δ₁) -
        (P₃.map v₂₃).pmf z * binaryEntropy (binaryConv (probTrue Cz Stilde) δ₁) =
        (P₃.map v₂₃).pmf z * (binaryEntropy (binaryConv (probTrue Cz S) δ₁) -
          binaryEntropy (binaryConv (probTrue Cz Stilde) δ₁)) by ring,
      show L₁'' * ((P₃.map v₂₃).pmf z * probNe Cz X₂ A) =
        (P₃.map v₂₃).pmf z * (L₁'' * probNe Cz X₂ A) by ring]
  -- 5. Additive conditioning identity on Q:
  --    H(Ỹ₁) + I(V₂; V₃) ≥ H(Z₃) - H(Z₃ | V₃) + H(Ỹ₁ | V₂, V₃)
  have hQ_fst : Q.map Prod.fst = P₃ := augDist_map_fst P₃
  have h_add_cond :
      shannonEntropy (Q.map z3_Q) - condEntropy (Q.map fun u => (z3_Q u, v₃ u.1)) +
        condEntropy (Q.map fun u => (y1t_Q u, v₂₃ u.1)) ≤
      shannonEntropy (Q.map y1t_Q) + mutualInfo (P₃.map fun t => (t.2.1, t.2.2.1)) := by
    -- 5a: H(Ỹ₁) ≥ H(Ỹ₁ | A) = H(Z₃ | A) = H(Z₃) - I(A; Z₃)
    have h1 : condEntropy (Q.map fun u => (y1t_Q u, A u.1)) ≤ shannonEntropy (Q.map y1t_Q) := by
      have := condEntropy_le_shannonEntropy (Q.map fun u => (y1t_Q u, A u.1))
      rwa [map_pair_fst] at this
    have h2 : condEntropy (Q.map fun u => (y1t_Q u, A u.1)) =
        condEntropy (Q.map fun u => (z3_Q u, A u.1)) := by
      let e : Bool → (Fin 2 ≃ Fin 2) := fun b =>
        { toFun := fun y => boolEquivFin2 (xor b (boolEquivFin2.symm y))
          invFun := fun y => boolEquivFin2 (xor b (boolEquivFin2.symm y))
          left_inv := fun y => by
            cases b <;> cases hy : boolEquivFin2.symm y <;> simp [← hy]
          right_inv := fun y => by
            cases b <;> cases hy : boolEquivFin2.symm y <;> simp [← hy] }
      have hcomp : Q.map (fun u => (y1t_Q u, A u.1)) =
          (Q.map fun u => (z3_Q u, A u.1)).map (fun w => (e w.2 w.1, w.2)) := by
        rw [map_comp_eq]
        congr 1; funext u
        refine Prod.ext ?_ rfl
        dsimp only [Function.comp_def, y1t_Q, z3_Q, Stilde, e, Equiv.coe_fn_mk]
        rw [Equiv.symm_apply_apply]
        congr 1
        cases A u.1 <;> cases X₃ u.1 <;> cases u.2 <;> decide
      rw [hcomp]
      exact condEntropy_map_equiv_fiber _ e
    have h3 : condEntropy (Q.map fun u => (z3_Q u, A u.1)) =
        shannonEntropy (Q.map z3_Q) - mutualInfo (Q.map fun u => (A u.1, z3_Q u)) := by
      unfold mutualInfo condEntropy
      rw [map_pair_fst, map_pair_snd, map_pair_snd,
        ent_congr Q (fun u => (A u.1, z3_Q u)) (fun u => (z3_Q u, A u.1)) (Equiv.prodComm Bool (Fin 2)) (fun _ => rfl)]
      ring
    -- 5b: I(A; Z₃) ≤ I(A; V₃, Z₃) = I(A; V₃) + H(Z₃ | V₃) - H(Z₃ | A, V₃)
    have h4 : mutualInfo (Q.map fun u => (A u.1, z3_Q u)) ≤
        mutualInfo (Q.map fun u => (A u.1, (v₃ u.1, z3_Q u))) := by
      have hcomp : (Q.map fun u => (A u.1, (v₃ u.1, z3_Q u))).map (fun w => (w.1, Prod.snd w.2)) =
          Q.map (fun u => (A u.1, z3_Q u)) := by
        rw [map_comp_eq]; rfl
      have hle := mutualInfo_map_right_le (Q.map fun u => (A u.1, (v₃ u.1, z3_Q u))) Prod.snd
      rwa [hcomp] at hle
    have h5 : mutualInfo (Q.map fun u => (A u.1, (v₃ u.1, z3_Q u))) =
        mutualInfo (Q.map fun u => (A u.1, v₃ u.1)) +
        condEntropy (Q.map fun u => (z3_Q u, v₃ u.1)) -
        condEntropy (Q.map fun u => (z3_Q u, (A u.1, v₃ u.1))) := by
      unfold mutualInfo condEntropy
      rw [map_pair_fst, map_pair_snd, map_pair_fst, map_pair_snd, map_pair_snd, map_pair_snd]
      have ha1 : shannonEntropy (Q.map fun u => (v₃ u.1, z3_Q u)) =
          shannonEntropy (Q.map fun u => (z3_Q u, v₃ u.1)) :=
        ent_congr Q _ _ (Equiv.prodComm (Fin 2) V₃) (fun _ => rfl)
      have ha2 : shannonEntropy (Q.map fun u => (A u.1, (v₃ u.1, z3_Q u))) =
          shannonEntropy (Q.map fun u => (z3_Q u, (A u.1, v₃ u.1))) :=
        ent_congr Q _ _ ((Equiv.prodComm (Fin 2) (Bool × V₃)).trans (Equiv.prodAssoc Bool V₃ (Fin 2))) (fun _ => rfl)
      rw [ha1, ha2]; ring
    -- 5c: I(A; V₃) ≤ I(V₂; V₃)
    have h6 : mutualInfo (Q.map fun u => (A u.1, v₃ u.1)) ≤
        mutualInfo (P₃.map fun t => (t.2.1, t.2.2.1)) := by
      have hcomp : (P₃.map fun t => (t.2.1, t.2.2.1)).map (fun w => (xhat₂ w.1, w.2)) =
          Q.map (fun u => (A u.1, v₃ u.1)) := by
        rw [← hQ_fst, map_comp_eq, map_comp_eq]; rfl
      have hle := mutualInfo_map_left_le (P₃.map fun t => (t.2.1, t.2.2.1)) xhat₂
      rwa [hcomp] at hle
    -- 5d: H(Z₃ | A, V₃) = H(Ỹ₁ | A, V₃) ≥ H(Ỹ₁ | V₂, V₃)
    have h7 : condEntropy (Q.map fun u => (z3_Q u, (A u.1, v₃ u.1))) =
        condEntropy (Q.map fun u => (y1t_Q u, (A u.1, v₃ u.1))) := by
      let e : Bool × V₃ → (Fin 2 ≃ Fin 2) := fun p =>
        { toFun := fun y => boolEquivFin2 (xor p.1 (boolEquivFin2.symm y))
          invFun := fun y => boolEquivFin2 (xor p.1 (boolEquivFin2.symm y))
          left_inv := fun y => by
            cases p.1 <;> cases hy : boolEquivFin2.symm y <;> simp [← hy]
          right_inv := fun y => by
            cases p.1 <;> cases hy : boolEquivFin2.symm y <;> simp [← hy] }
      have hcomp : Q.map (fun u => (y1t_Q u, (A u.1, v₃ u.1))) =
          (Q.map fun u => (z3_Q u, (A u.1, v₃ u.1))).map (fun w => (e w.2 w.1, w.2)) := by
        rw [map_comp_eq]
        congr 1; funext u
        refine Prod.ext ?_ rfl
        dsimp only [Function.comp_def, y1t_Q, z3_Q, Stilde, e, Equiv.coe_fn_mk]
        rw [Equiv.symm_apply_apply]
        congr 1
        cases A u.1 <;> cases X₃ u.1 <;> cases u.2 <;> decide
      rw [hcomp]
      exact (condEntropy_map_equiv_fiber _ e).symm
    have h8 : condEntropy (Q.map fun u => (y1t_Q u, v₂₃ u.1)) ≤
        condEntropy (Q.map fun u => (y1t_Q u, (A u.1, v₃ u.1))) := by
      have hle := condEntropy_le_condEntropy_map (Q.map fun u => (y1t_Q u, v₂₃ u.1))
        (fun w => (xhat₂ w.1, w.2))
      rw [map_comp_eq] at hle
      exact hle
    linarith
  -- 6. Upper bound H(Ỹ₁ | V₂, V₃) = H(Z₃ | V₂, V₃) ≤ H(Z₃ | V₃)
  have hY1t_le_Z3 : condEntropy (Q.map fun u => (y1t_Q u, v₂₃ u.1)) ≤
      condEntropy (Q.map fun u => (z3_Q u, v₃ u.1)) := by
    have hxor : condEntropy (Q.map fun u => (y1t_Q u, v₂₃ u.1)) =
        condEntropy (Q.map fun u => (z3_Q u, v₂₃ u.1)) := by
      let e : V₂ × V₃ → (Fin 2 ≃ Fin 2) := fun p =>
        { toFun := fun y => boolEquivFin2 (xor (xhat₂ p.1) (boolEquivFin2.symm y))
          invFun := fun y => boolEquivFin2 (xor (xhat₂ p.1) (boolEquivFin2.symm y))
          left_inv := fun y => by
            cases xhat₂ p.1 <;> cases hy : boolEquivFin2.symm y <;> simp [← hy]
          right_inv := fun y => by
            cases xhat₂ p.1 <;> cases hy : boolEquivFin2.symm y <;> simp [← hy] }
      have hcomp : Q.map (fun u => (y1t_Q u, v₂₃ u.1)) =
          (Q.map fun u => (z3_Q u, v₂₃ u.1)).map (fun w => (e w.2 w.1, w.2)) := by
        rw [map_comp_eq]
        congr 1; funext u
        refine Prod.ext ?_ rfl
        dsimp only [Function.comp_def, y1t_Q, z3_Q, Stilde, e, Equiv.coe_fn_mk, v₂₃]
        rw [Equiv.symm_apply_apply]
        congr 1
        change xor (xor (xhat₂ u.1.2.1) (X₃ u.1)) u.2 = xor (xhat₂ u.1.2.1) (xor (X₃ u.1) u.2)
        cases xhat₂ u.1.2.1 <;> cases X₃ u.1 <;> cases u.2 <;> decide
      rw [hcomp]
      exact condEntropy_map_equiv_fiber _ e
    rw [hxor]
    have hle := condEntropy_le_condEntropy_map (Q.map fun u => (z3_Q u, v₂₃ u.1)) Prod.snd
    rw [map_comp_eq] at hle
    exact hle
  -- 7. Exact Z₃ entropies and F_env bound
  have hHZ3 : shannonEntropy (Q.map z3_Q) = binaryEntropy (binaryConv x₃ δ₁) := by
    rw [shannonEntropy_bsc_of_pmf P₃ X₃ δ₁ _ (augDist_bsc_pmf P₃ X₃),
      ← binaryEntropy_conv_minProb P₃ X₃ δ₁]
  have hHZ3_cond : condEntropy (Q.map fun u => (z3_Q u, v₃ u.1)) =
      ∑ w : V₃, (P₃.map v₃).pmf w * binaryEntropy (binaryConv (t₃_at w) δ₁) :=
    condEntropy_bsc_given P₃ X₃ v₃ δ₁ _ (augDist_bsc_given_pmf P₃ X₃ v₃)
  have hHX3_cond_le : ∑ w : V₃, (P₃.map v₃).pmf w * binaryEntropy (t₃_at w) ≤ binaryEntropy x₃ := by
    rw [← condEntropy_map_bool P₃ X₃ v₃, ← shannonEntropy_map_bool P₃ X₃]
    have h := condEntropy_le_shannonEntropy (P₃.map fun t => (X₃ t, v₃ t))
    rwa [map_pair_fst] at h
  have hF_env : ∑ w : V₃, (P₃.map v₃).pmf w * fFun (t₃_at w) ≤ F_env x₃ := by
    unfold F_env
    refine le_min ?_ ?_
    · calc ∑ w : V₃, (P₃.map v₃).pmf w * fFun (t₃_at w)
          ≤ ∑ w : V₃, (P₃.map v₃).pmf w * (-1218 / 1000) :=
            Finset.sum_le_sum fun w _ =>
              mul_le_mul_of_nonneg_left (fFun_le_line0 (minProb_nonneg _ X₃) (minProb_le_half _ X₃))
                ((P₃.map v₃).nonneg w)
        _ = -1218 / 1000 := by rw [← Finset.sum_mul, (P₃.map v₃).sum_one, one_mul]
    · calc ∑ w : V₃, (P₃.map v₃).pmf w * fFun (t₃_at w)
          ≤ ∑ w : V₃, (P₃.map v₃).pmf w * (-1257 / 1000 + (1 / 4) * binaryEntropy (t₃_at w)) :=
            Finset.sum_le_sum fun w _ =>
              mul_le_mul_of_nonneg_left (fFun_le_line1 (minProb_nonneg _ X₃) (minProb_le_half _ X₃))
                ((P₃.map v₃).nonneg w)
        _ = -1257 / 1000 + (1 / 4) * (∑ w : V₃, (P₃.map v₃).pmf w * binaryEntropy (t₃_at w)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (P₃.map v₃).sum_one, one_mul]
            congr 1
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun w _ => by ring
        _ ≤ -1257 / 1000 + (1 / 4) * binaryEntropy x₃ := by linarith
  -- 8. Combine everything into B2A a x₃
  have hcoeff_pos : 0 ≤ 1 / C₁ - 1 / (2 * C₂) := by
    have := one_div_le_one_div_of_le hC1 C1_lt_two_C2.le; linarith
  have hI23_nn : 0 ≤ mutualInfo (P₃.map fun t => (t.2.1, t.2.2.1)) := mutualInfo_nonneg _
  have hq2_kill : ((1 / C₁ + 1 / (2 * C₂)) * L₁'' + L₂ / (2 * C₂) - 2 * M_wt) * q₂ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [q2_coeff_B2_le]) hq2_nn
  have hsum_f :
      (∑ w : V₃, (P₃.map v₃).pmf w * binaryEntropy (binaryConv (t₃_at w) δ₁) - binaryEntropy δ₁) / C₁ -
      (∑ w : V₃, (P₃.map v₃).pmf w * binaryEntropy (binaryConv (t₃_at w) δ₂)) / C₂ =
      ∑ w : V₃, (P₃.map v₃).pmf w * fFun (t₃_at w) := by
    have hsum1 : ∑ w : V₃, (P₃.map v₃).pmf w = 1 := (P₃.map v₃).sum_one
    unfold fFun
    have hrew : ∀ w : V₃, (P₃.map v₃).pmf w *
        ((binaryEntropy (binaryConv (t₃_at w) δ₁) - binaryEntropy δ₁) / C₁ -
          binaryEntropy (binaryConv (t₃_at w) δ₂) / C₂) =
        ((P₃.map v₃).pmf w * binaryEntropy (binaryConv (t₃_at w) δ₁) -
          (P₃.map v₃).pmf w * binaryEntropy δ₁) / C₁ -
        ((P₃.map v₃).pmf w * binaryEntropy (binaryConv (t₃_at w) δ₂)) / C₂ := fun w => by ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hsum1, one_mul]
  have hstep1 : (1 / C₁) * (condEntropy (J.map fun z => (z.2.1, v₂₃ z.1)) - binaryEntropy δ₁) -
        (1 / (2 * C₂)) * (shannonEntropy (J.map fun z => z.2.1) - binaryEntropy δ₁) -
        (1 / C₂) * mutualInfo (P₃.map fun t => (t.2.1, t.2.2.1)) ≤
      (1 / C₁) * (condEntropy (Q.map fun u => (y1t_Q u, v₂₃ u.1)) - binaryEntropy δ₁) -
        (1 / (2 * C₂)) * (shannonEntropy (Q.map y1t_Q) - binaryEntropy δ₁) -
        (1 / C₂) * mutualInfo (P₃.map fun t => (t.2.1, t.2.2.1)) +
        (1 / C₁ + 1 / (2 * C₂)) * L₁'' * q₂ := by
    have h1 := mul_le_mul_of_nonneg_left hLip_cond (by positivity : (0 : ℝ) ≤ 1 / C₁)
    have h2 := mul_le_mul_of_nonneg_left hLip_uncond (by positivity : (0 : ℝ) ≤ 1 / (2 * C₂))
    linarith
  have hstep2 : (1 / C₁) * (condEntropy (Q.map fun u => (y1t_Q u, v₂₃ u.1)) - binaryEntropy δ₁) -
        (1 / (2 * C₂)) * (shannonEntropy (Q.map y1t_Q) - binaryEntropy δ₁) -
        (1 / C₂) * mutualInfo (P₃.map fun t => (t.2.1, t.2.2.1)) ≤
      (1 / C₁ - 1 / (2 * C₂)) * (condEntropy (Q.map fun u => (z3_Q u, v₃ u.1)) - binaryEntropy δ₁) -
        (1 / (2 * C₂)) * (shannonEntropy (Q.map z3_Q) - condEntropy (Q.map fun u => (z3_Q u, v₃ u.1))) := by
    have h_ac := mul_le_mul_of_nonneg_left h_add_cond (by positivity : (0 : ℝ) ≤ 1 / (2 * C₂))
    have h_y1t := mul_le_mul_of_nonneg_left hY1t_le_Z3 hcoeff_pos
    have h_i23 : 0 ≤ (1 / (2 * C₂)) * mutualInfo (P₃.map fun t => (t.2.1, t.2.2.1)) := by positivity
    linarith [show (1 / C₂) * mutualInfo (P₃.map fun t => (t.2.1, t.2.2.1)) =
        (1 / (2 * C₂)) * mutualInfo (P₃.map fun t => (t.2.1, t.2.2.1)) +
        (1 / (2 * C₂)) * mutualInfo (P₃.map fun t => (t.2.1, t.2.2.1)) by ring]
  have hdiv_v1 := mul_le_mul_of_nonneg_left hV1_elim (by positivity : (0 : ℝ) ≤ 1 / C₁)
  have hdiv_y2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hHY2 (binaryEntropy δ₂))
    (by positivity : (0 : ℝ) ≤ 1 / (2 * C₂))
  have hdiv_y2c : 2 * M_wt * q₂ ≤
      (M_wt / C₂) * (condEntropy (J.map fun z => (z.2.2.1, z.1.2.1)) - binaryEntropy δ₂) := by
    have hM_nn : 0 ≤ M_wt / C₂ := div_nonneg (by unfold M_wt; norm_num) hC2.le
    have h := mul_le_mul_of_nonneg_left hHY2_cond hM_nn
    have hsimp : (M_wt / C₂) * (2 * C₂ * q₂) = 2 * M_wt * q₂ := by field_simp [hC2.ne']
    linarith
  unfold PhiM B2A
  dsimp only [J] at hHY2 hHY2_cond hHY3 hHY3_cond hV1_elim hstep1 hdiv_v1 hdiv_y2 hdiv_y2c ⊢
  rw [hHY3, hHY3_cond]
  rw [hHZ3, hHZ3_cond] at hstep2
  have halg :
      (1 + C₁ / (2 * C₂)) +
      ((1 / C₁ - 1 / (2 * C₂)) *
          ((∑ w : V₃, (P₃.map v₃).pmf w * binaryEntropy (binaryConv (t₃_at w) δ₁)) - binaryEntropy δ₁) -
        (1 / (2 * C₂)) *
          (binaryEntropy (binaryConv x₃ δ₁) -
            ∑ w : V₃, (P₃.map v₃).pmf w * binaryEntropy (binaryConv (t₃_at w) δ₁))) +
      (1 / C₁ + 1 / (2 * C₂)) * L₁'' * q₂ +
      (1 / (2 * C₂)) * (binaryEntropy (binaryConv a δ₂) + L₂ * q₂ - binaryEntropy δ₂) -
      2 * M_wt * q₂ +
      (1 / (2 * C₂)) * (binaryEntropy (binaryConv x₃ δ₂) - binaryEntropy δ₂) +
      (1 / C₂) * (binaryEntropy δ₂ - ∑ w : V₃, (P₃.map v₃).pmf w * binaryEntropy (binaryConv (t₃_at w) δ₂)) =
      (1 + C₁ / (2 * C₂)) +
      (binaryEntropy (binaryConv a δ₂) - binaryEntropy δ₂) / (2 * C₂) +
      (binaryEntropy (binaryConv x₃ δ₂) - binaryEntropy (binaryConv x₃ δ₁) +
        binaryEntropy δ₁ + binaryEntropy δ₂) / (2 * C₂) +
      ((∑ w : V₃, (P₃.map v₃).pmf w * binaryEntropy (binaryConv (t₃_at w) δ₁) - binaryEntropy δ₁) / C₁ -
        (∑ w : V₃, (P₃.map v₃).pmf w * binaryEntropy (binaryConv (t₃_at w) δ₂)) / C₂) +
      ((1 / C₁ + 1 / (2 * C₂)) * L₁'' + L₂ / (2 * C₂) - 2 * M_wt) * q₂ := by
    ring
  linarith [halg, hdiv_v1, hstep1, hstep2, hdiv_y2, hdiv_y2c, hsum_f, hF_env, hq2_kill]

/-- **Main Single-Letter Bound:** for every finite-alphabet 3-auxiliary distribution `P₃`,
    `PhiM P₃ ≤ 2035 / 1000`. -/
theorem phiM_le_cert (P₃ : ProbDist (V₁ × V₂ × V₃ × Fin 4)) :
    PhiM P₃ ≤ 2035 / 1000 := by
  let X₂ := fun t : V₁ × V₂ × V₃ × Fin 4 => bit2 t.2.2.2
  let X₃ := fun t : V₁ × V₂ × V₃ × Fin 4 => bit3 t.2.2.2
  let A := fun t : V₁ × V₂ × V₃ × Fin 4 => mapEst P₃ X₂ (fun u => u.2.1) t.2.1
  have h1 := phiM_le_B1 P₃
  have h2 := phiM_le_B2A P₃
  have hmin : PhiM P₃ ≤ min (B1 (minProb P₃ A) (minProb P₃ X₃)) (B2A (minProb P₃ A) (minProb P₃ X₃)) :=
    le_min h1 h2
  exact le_trans hmin (min_B1_B2A_le (minProb_nonneg P₃ A) (minProb_le_half P₃ A)
    (minProb_nonneg P₃ X₃) (minProb_le_half P₃ X₃))

end Bounds

end InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport
