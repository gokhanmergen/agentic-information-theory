import InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport.Channel
import InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport.NumericCertificate

/-!
# Exact 9-Constraint LP Dual Reduction of `umRegion W3` to `PhiM`

Proves Claim 3: for any upper bound `U : ℝ` such that `PhiM P₃ ≤ U` for every finite-alphabet
`P₃ : ProbDist (Fin k × Fin k × Fin k × Fin 4)`, every rate triple `r ∈ umRegion W3` satisfies
`sepFun r ≤ (M_wt - 1) + U`.

Structure:
1. Elementary conditional-entropy / CMI identities (chain rule, Han's inequality for 3 variables,
   `I(V; Y | Z) - I(V; U | Z) ≤ I(V; Y | Z, U)`, symmetry of 3-variable multi-information `TCV`,
   and binary cloud bound `I(A; Y | Q) ≤ 1 - H(Y | Q, A)`).
2. Exact 9-constraint nonnegative linear combination of the frozen `umCoveringConstraints` and
   `umDecodingConstraints` eliminating `(Q, W, U₁₂, U₂₃, U₃₁)` completely.
3. Conditioning on `Z = (Q, W, U)` via `condDist_jointW3` to express the reduced RHS as
   `(M_wt - 1) + ∑ z, P_Z(z) * PhiM (P₃ z)`.
4. Closed convex hull lifting (`closure_minimal`, `convexHull_min`) to all of `umRegion W3`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.BroadcastChannelThreeReceivers
open InfoTheory.Known.Certificates.BroadcastChannelThreeReceivers (ent_congr map_pair_fst map_pair_snd
  condMutualInfo_swap)

namespace InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport

/-! ### 1. Pure Shannon Identities on Arbitrary Finite Joint Distributions -/

section ShannonIdentities

variable {Ω A B C V U Y Z Z₁ Z₂ : Type*}
  [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype V] [Fintype U]
  [Fintype Y] [Fintype Z] [Fintype Z₁] [Fintype Z₂]

/-- Chain rule for conditional mutual information: `I((A, B); Y | Z) = I(A; Y | Z) + I(B; Y | (Z, A))`. -/
lemma cmi_chain_left (J : ProbDist Ω) (a : Ω → A) (b : Ω → B) (y : Ω → Y) (z : Ω → Z) :
    condMutualInfo (J.map fun t => ((a t, b t), y t, z t)) =
      condMutualInfo (J.map fun t => (a t, y t, z t)) +
      condMutualInfo (J.map fun t => (b t, y t, (z t, a t))) := by
  unfold condMutualInfo
  dsimp only
  simp only [map_comp_eq, Function.comp_def]
  have e1 : shannonEntropy (J.map fun t => (b t, (z t, a t))) =
      shannonEntropy (J.map fun t => ((a t, b t), z t)) :=
    ent_congr J _ _
      { toFun := fun p => (p.1.2, (p.2, p.1.1))
        invFun := fun q => ((q.2.2, q.1), q.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } (fun _ => rfl)
  have e2 : shannonEntropy (J.map fun t => (y t, (z t, a t))) =
      shannonEntropy (J.map fun t => (a t, y t, z t)) :=
    ent_congr J _ _
      { toFun := fun p => (p.2.1, (p.2.2, p.1))
        invFun := fun q => (q.2.2, q.1, q.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } (fun _ => rfl)
  have e3 : shannonEntropy (J.map fun t => (b t, y t, (z t, a t))) =
      shannonEntropy (J.map fun t => ((a t, b t), y t, z t)) :=
    ent_congr J _ _
      { toFun := fun p => (p.1.2, p.2.1, (p.2.2, p.1.1))
        invFun := fun q => ((q.2.2.2, q.1), q.2.1, q.2.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } (fun _ => rfl)
  have e4 : shannonEntropy (J.map fun t => (z t, a t)) =
      shannonEntropy (J.map fun t => (a t, z t)) :=
    ent_congr J _ _ (Equiv.prodComm A Z) (fun _ => rfl)
  rw [e1, e2, e3, e4]
  ring

/-- Conditional Han's inequality for 3 variables:
    `I(A; B | Z) + I(B; C | Z) + I(C; A | Z) ≤ 2 * (I(A; B | Z) + I((A, B); C | Z))`. -/
lemma cmi_han_three (J : ProbDist Ω) (a : Ω → A) (b : Ω → B) (c : Ω → C) (z : Ω → Z) :
    condMutualInfo (J.map fun t => (a t, b t, z t)) +
    condMutualInfo (J.map fun t => (b t, c t, z t)) +
    condMutualInfo (J.map fun t => (c t, a t, z t)) ≤
      2 * (condMutualInfo (J.map fun t => (a t, b t, z t)) +
           condMutualInfo (J.map fun t => ((a t, b t), c t, z t))) := by
  have h1 := condMutualInfo_nonneg (J.map fun t => (a t, c t, (b t, z t)))
  have h2 := condMutualInfo_nonneg (J.map fun t => (b t, (a t, c t), z t))
  unfold condMutualInfo at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  simp only [map_comp_eq, Function.comp_def] at h1 h2 ⊢
  have e_abz : shannonEntropy (J.map fun t => (a t, (b t, z t))) =
      shannonEntropy (J.map fun t => (a t, b t, z t)) := rfl
  have e_cbz : shannonEntropy (J.map fun t => (c t, (b t, z t))) =
      shannonEntropy (J.map fun t => (b t, c t, z t)) :=
    ent_congr J _ _
      { toFun := fun p => (p.2.1, (p.1, p.2.2))
        invFun := fun q => (q.2.1, q.1, q.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } (fun _ => rfl)
  have e_acbz : shannonEntropy (J.map fun t => (a t, c t, (b t, z t))) =
      shannonEntropy (J.map fun t => ((a t, b t), c t, z t)) :=
    ent_congr J _ _
      { toFun := fun p => (p.1.1, p.2.1, (p.1.2, p.2.2))
        invFun := fun q => ((q.1, q.2.2.1), q.2.1, q.2.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } (fun _ => rfl)
  have e_bac : shannonEntropy (J.map fun t => (b t, (a t, c t), z t)) =
      shannonEntropy (J.map fun t => ((a t, b t), c t, z t)) :=
    ent_congr J _ _
      { toFun := fun p => (p.1.2, (p.1.1, p.2.1), p.2.2)
        invFun := fun q => ((q.2.1.1, q.1), q.2.1.2, q.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } (fun _ => rfl)
  have e_acz : shannonEntropy (J.map fun t => ((a t, c t), z t)) =
      shannonEntropy (J.map fun t => (c t, a t, z t)) :=
    ent_congr J _ _
      { toFun := fun p => ((p.2.1, p.1), p.2.2)
        invFun := fun q => (q.1.2, q.1.1, q.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } (fun _ => rfl)
  have e_abz2 : shannonEntropy (J.map fun t => ((a t, b t), z t)) =
      shannonEntropy (J.map fun t => (a t, b t, z t)) :=
    ent_congr J _ _ (Equiv.prodAssoc A B Z).symm (fun _ => rfl)
  rw [e_abz, e_cbz, e_acbz] at h1
  rw [e_acz, e_bac] at h2
  rw [e_abz2]
  linarith

/-- Eliminating `J_i`: `I(V; Y | Z) - I(V; U | Z) ≤ I(V; Y | (Z, U))`. -/
lemma cmi_sub_cmi_le (J : ProbDist Ω) (v : Ω → V) (y : Ω → Y) (u : Ω → U) (z : Ω → Z) :
    condMutualInfo (J.map fun t => (v t, y t, z t)) -
    condMutualInfo (J.map fun t => (v t, u t, z t)) ≤
      condMutualInfo (J.map fun t => (v t, y t, (z t, u t))) := by
  have hnn := condMutualInfo_nonneg (J.map fun t => (v t, u t, (z t, y t)))
  unfold condMutualInfo at hnn ⊢
  dsimp only at hnn ⊢
  simp only [map_comp_eq, Function.comp_def] at hnn ⊢
  have e1 : shannonEntropy (J.map fun t => (v t, (z t, y t))) =
      shannonEntropy (J.map fun t => (v t, y t, z t)) :=
    ent_congr J _ _
      { toFun := fun p => (p.1, (p.2.2, p.2.1))
        invFun := fun q => (q.1, q.2.2, q.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } (fun _ => rfl)
  have e2 : shannonEntropy (J.map fun t => (u t, (z t, y t))) =
      shannonEntropy (J.map fun t => (y t, (z t, u t))) :=
    ent_congr J _ _
      { toFun := fun p => (p.2.2, (p.2.1, p.1))
        invFun := fun q => (q.2.2, (q.2.1, q.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } (fun _ => rfl)
  have e3 : shannonEntropy (J.map fun t => (v t, u t, (z t, y t))) =
      shannonEntropy (J.map fun t => (v t, y t, (z t, u t))) :=
    ent_congr J _ _
      { toFun := fun p => (p.1, p.2.2.2, (p.2.2.1, p.2.1))
        invFun := fun q => (q.1, q.2.2.2, (q.2.2.1, q.2.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } (fun _ => rfl)
  have e4 : shannonEntropy (J.map fun t => (z t, y t)) =
      shannonEntropy (J.map fun t => (y t, z t)) :=
    ent_congr J _ _ (Equiv.prodComm Y Z) (fun _ => rfl)
  have e5 : shannonEntropy (J.map fun t => (v t, (z t, u t))) =
      shannonEntropy (J.map fun t => (v t, u t, z t)) :=
    ent_congr J _ _
      { toFun := fun p => (p.1, (p.2.2, p.2.1))
        invFun := fun q => (q.1, q.2.2, q.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } (fun _ => rfl)
  have e6 : shannonEntropy (J.map fun t => (z t, u t)) =
      shannonEntropy (J.map fun t => (u t, z t)) :=
    ent_congr J _ _ (Equiv.prodComm U Z) (fun _ => rfl)
  rw [e1, e2, e3, e4] at hnn
  rw [e5, e6]
  linarith

/-- Symmetry of three-variable conditional multi-information:
    `I(A; B | Z) + I((A, B); C | Z) = I(B; C | Z) + I(A; (B, C) | Z)`. -/
lemma cmi_tcv_symm (J : ProbDist Ω) (a : Ω → A) (b : Ω → B) (c : Ω → C) (z : Ω → Z) :
    condMutualInfo (J.map fun t => (a t, b t, z t)) +
    condMutualInfo (J.map fun t => ((a t, b t), c t, z t)) =
      condMutualInfo (J.map fun t => (b t, c t, z t)) +
      condMutualInfo (J.map fun t => (a t, (b t, c t), z t)) := by
  unfold condMutualInfo
  dsimp only
  simp only [map_comp_eq, Function.comp_def]
  have e1 : shannonEntropy (J.map fun t => ((a t, b t), z t)) =
      shannonEntropy (J.map fun t => (a t, b t, z t)) :=
    ent_congr J _ _ (Equiv.prodAssoc A B Z).symm (fun _ => rfl)
  have e2 : shannonEntropy (J.map fun t => ((b t, c t), z t)) =
      shannonEntropy (J.map fun t => (b t, c t, z t)) :=
    ent_congr J _ _ (Equiv.prodAssoc B C Z).symm (fun _ => rfl)
  have e3 : shannonEntropy (J.map fun t => (a t, (b t, c t), z t)) =
      shannonEntropy (J.map fun t => ((a t, b t), c t, z t)) :=
    ent_congr J _ _
      { toFun := fun p => (p.1.1, (p.1.2, p.2.1), p.2.2)
        invFun := fun q => ((q.1, q.2.1.1), q.2.1.2, q.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } (fun _ => rfl)
  rw [e1, e2, e3]
  ring

/-- Relabeling the conditioning variable by an equivalence preserves `condMutualInfo`. -/
lemma cmi_relabel_cond (J : ProbDist Ω) (a : Ω → A) (b : Ω → B)
    (z1 : Ω → Z₁) (z2 : Ω → Z₂) (e : Z₁ ≃ Z₂) (h : ∀ t, z2 t = e (z1 t)) :
    condMutualInfo (J.map fun t => (a t, b t, z2 t)) =
      condMutualInfo (J.map fun t => (a t, b t, z1 t)) := by
  unfold condMutualInfo
  dsimp only
  simp only [map_comp_eq, Function.comp_def]
  have e1 : shannonEntropy (J.map fun t => (a t, z2 t)) =
      shannonEntropy (J.map fun t => (a t, z1 t)) :=
    ent_congr J _ _ ((Equiv.refl A).prodCongr e) (fun t => Prod.ext rfl (h t))
  have e2 : shannonEntropy (J.map fun t => (b t, z2 t)) =
      shannonEntropy (J.map fun t => (b t, z1 t)) :=
    ent_congr J _ _ ((Equiv.refl B).prodCongr e) (fun t => Prod.ext rfl (h t))
  have e3 : shannonEntropy (J.map fun t => (a t, b t, z2 t)) =
      shannonEntropy (J.map fun t => (a t, b t, z1 t)) :=
    ent_congr J _ _ ((Equiv.refl A).prodCongr ((Equiv.refl B).prodCongr e))
      (fun t => Prod.ext rfl (Prod.ext rfl (h t)))
  have e4 : shannonEntropy (J.map z2) = shannonEntropy (J.map z1) :=
    ent_congr J _ _ e h
  rw [e1, e2, e3, e4]

/-- Relabeling the conditioning variable in `condEntropy` by an equivalence. -/
lemma condEntropy_relabel_cond (J : ProbDist Ω) (y : Ω → Y)
    (z1 : Ω → Z₁) (z2 : Ω → Z₂) (e : Z₁ ≃ Z₂) (h : ∀ t, z2 t = e (z1 t)) :
    condEntropy (J.map fun t => (y t, z2 t)) = condEntropy (J.map fun t => (y t, z1 t)) := by
  unfold condEntropy
  rw [map_pair_snd, map_pair_snd]
  have e1 : shannonEntropy (J.map fun t => (y t, z2 t)) =
      shannonEntropy (J.map fun t => (y t, z1 t)) :=
    ent_congr J _ _ ((Equiv.refl Y).prodCongr e) (fun t => Prod.ext rfl (h t))
  have e2 : shannonEntropy (J.map z2) = shannonEntropy (J.map z1) :=
    ent_congr J _ _ e h
  rw [e1, e2]

/-- `I(A; Y | Z) = H(Y | Z) - H(Y | (Z, A))`. -/
lemma cmi_eq_condEntropy_sub (J : ProbDist Ω) (a : Ω → A) (y : Ω → Y) (z : Ω → Z) :
    condMutualInfo (J.map fun t => (a t, y t, z t)) =
      condEntropy (J.map fun t => (y t, z t)) -
      condEntropy (J.map fun t => (y t, (z t, a t))) := by
  unfold condMutualInfo condEntropy
  dsimp only
  simp only [map_pair_snd, map_comp_eq, Function.comp_def]
  have e1 : shannonEntropy (J.map fun t => (y t, (z t, a t))) =
      shannonEntropy (J.map fun t => (a t, y t, z t)) :=
    ent_congr J _ _
      { toFun := fun p => (p.2.1, (p.2.2, p.1))
        invFun := fun q => (q.2.2, q.1, q.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } (fun _ => rfl)
  have e2 : shannonEntropy (J.map fun t => (z t, a t)) =
      shannonEntropy (J.map fun t => (a t, z t)) :=
    ent_congr J _ _ (Equiv.prodComm A Z) (fun _ => rfl)
  rw [e1, e2]
  ring

/-- Binary cloud bound: if `Y : Ω → Fin 2` and `a` is a function of `a'`, then
    `I(a; Y | Z) ≤ 1 - H(Y | (Z, a'))`. -/
lemma cmi_le_one_sub_condEntropy_fin2 (J : ProbDist Ω) (a : Ω → A) (b : Ω → B)
    (y : Ω → Fin 2) (z : Ω → Z) :
    condMutualInfo (J.map fun t => (a t, y t, z t)) ≤
      1 - condEntropy (J.map fun t => (y t, (z t, (a t, b t)))) := by
  have hch := cmi_chain_left J a b y z
  have hnn := condMutualInfo_nonneg (J.map fun t => (b t, y t, (z t, a t)))
  have hdiff := cmi_eq_condEntropy_sub J (fun t => (a t, b t)) y z
  have hle1 := condEntropy_fin2_le_one (J.map fun t => (y t, z t))
  linarith

end ShannonIdentities

/-! ### 2. Exact Dual Reduction for Any Pre-Closure UM Point -/

/-- Equivalence packing `(q, w)` and `(u 0, u 1, u 2)` into `(Fin k × Fin k) × (Fin 3 → Fin k)`. -/
private def equivFin3Fun (k : ℕ) : (Fin 3 → Fin k) ≃ Fin k × Fin k × Fin k where
  toFun u := (u 0, u 1, u 2)
  invFun p i := match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2.1
    | ⟨2, _⟩ => p.2.2
  left_inv u := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, c⟩; rfl

/-- Core dual reduction for any single feasible UM auxiliary tuple `(k, P, K, Ks, L, S, T, Sv)` on `W3`:
    if `∀ P₃, PhiM P₃ ≤ U`, then `sepFun r ≤ (M_wt - 1) + U`. -/
theorem dual_reduction_pre {k : ℕ} (P : ProbDist (UMAux k (Fin 4)))
    (K Ks L S T Sv : Fin 3 → ℝ)
    (hnn : ∀ i, 0 ≤ K i ∧ 0 ≤ Ks i ∧ 0 ≤ L i ∧ 0 ≤ S i ∧ 0 ≤ T i ∧ 0 ≤ Sv i)
    (hcov : umCoveringConstraints P S Sv)
    (hdec0 : umDecodingConstraints ((jointW3 P (fun t => t.2.2.2.2)).map fun z => (z.1, z.2.1)) 0 K Ks L S T Sv)
    (hdec1 : umDecodingConstraints ((jointW3 P (fun t => t.2.2.2.2)).map fun z => (z.1, z.2.2.1)) 1 K Ks L S T Sv)
    (hdec2 : umDecodingConstraints ((jointW3 P (fun t => t.2.2.2.2)).map fun z => (z.1, z.2.2.2)) 2 K Ks L S T Sv)
    {U : ℝ}
    (hPhi : ∀ P₃ : ProbDist (Fin k × Fin k × Fin k × Fin 4), PhiM P₃ ≤ U) :
    sepFun (T 0 + Ks 0 + L 2 + K 0, T 1 + Ks 1 + L 0 + K 1, T 2 + Ks 2 + L 1 + K 2) ≤
      (M_wt - 1) + U := by
  -- Weights
  set w1 : ℝ := 1 / C₁
  set w2 : ℝ := 1 / C₂
  set α : ℝ := 1 / (2 * C₂)
  set β : ℝ := w1 - α
  have hC1 : 0 < C₁ := C1_pos
  have hC2 : 0 < C₂ := C2_pos
  have hw1_pos : 0 < w1 := by dsimp [w1]; positivity
  have hw2_pos : 0 < w2 := by dsimp [w2]; positivity
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hβ_pos : 0 < β := by
    dsimp [β, w1, α]
    rw [sub_pos, div_lt_div_iff₀ (by positivity) hC1]
    linarith [C1_lt_two_C2]
  have hw21_pos : 0 < w2 - w1 := by
    dsimp [w1, w2]
    rw [sub_pos, div_lt_div_iff₀ hC1 hC2]
    linarith [C2_lt_C1]
  have hM1_pos : 0 < (M_wt - 1) * w2 := by unfold M_wt; positivity
  have h2α : 2 * α = w2 := by dsimp [α, w2]; field_simp [hC2.ne']
  have hαβ : α + β = w1 := by dsimp [β]; ring
  -- Abbreviations on `J = jointW3 P (fun t => t.2.2.2.2)`
  set J := jointW3 P (fun t => t.2.2.2.2)
  have hJ_fst : J.map Prod.fst = P := by
    refine probDist_ext' fun a => ?_
    unfold ProbDist.map J jointW3; dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp [← Finset.mul_sum, W3.sum_one]
    · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [ha']
    · simp
  let q : UMAux k (Fin 4) × (Fin 2 × Fin 2 × Fin 2) → Fin k := fun z => z.1.1
  let w : UMAux k (Fin 4) × (Fin 2 × Fin 2 × Fin 2) → Fin k := fun z => z.1.2.1
  let qw : UMAux k (Fin 4) × (Fin 2 × Fin 2 × Fin 2) → Fin k × Fin k := fun z => (z.1.1, z.1.2.1)
  let u : UMAux k (Fin 4) × (Fin 2 × Fin 2 × Fin 2) → Fin 3 → Fin k := fun z => z.1.2.2.1
  let v : UMAux k (Fin 4) × (Fin 2 × Fin 2 × Fin 2) → Fin 3 → Fin k := fun z => z.1.2.2.2.1
  let y1 : UMAux k (Fin 4) × (Fin 2 × Fin 2 × Fin 2) → Fin 2 := fun z => z.2.1
  let y2 : UMAux k (Fin 4) × (Fin 2 × Fin 2 × Fin 2) → Fin 2 := fun z => z.2.2.1
  let y3 : UMAux k (Fin 4) × (Fin 2 × Fin 2 × Fin 2) → Fin 2 := fun z => z.2.2.2
  let qwu : UMAux k (Fin 4) × (Fin 2 × Fin 2 × Fin 2) → (Fin k × Fin k) × (Fin 3 → Fin k) :=
    fun z => (qw z, u z)
  -- Extract the 6 decoding inequalities
  have rx1_7 := hdec0.1
  have rx1_11 := hdec0.2.2.2.2
  have rx2_7 := hdec1.1
  have rx2_11 := hdec1.2.2.2.2
  have rx3_7 := hdec2.1
  have rx3_10 := hdec2.2.2.2.1
  simp only [map_comp_eq, Function.comp_def] at rx1_7 rx1_11 rx2_7 rx2_11 rx3_7 rx3_10
  -- Extract the 3 covering inequalities
  have cov2_0 := (hcov.1 0).1
  have cov5_1 := (hcov.1 1).2.2
  have cov6 := hcov.2.2
  rw [← hJ_fst] at cov2_0 cov5_1 cov6
  simp only [map_comp_eq, Function.comp_def] at cov2_0 cov5_1 cov6
  -- Fin 3 arithmetic simplifications
  have h02 : (0 : Fin 3) + 2 = 2 := by decide
  have h12 : (1 : Fin 3) + 2 = 0 := by decide
  have h22 : (2 : Fin 3) + 2 = 1 := by decide
  have h01 : (0 : Fin 3) + 1 = 1 := by decide
  have h11 : (1 : Fin 3) + 1 = 2 := by decide
  have h21 : (2 : Fin 3) + 1 = 0 := by decide
  simp only [h01, h02, h11, h12, h21, h22] at rx1_7 rx1_11 rx2_7 rx2_11 rx3_7 rx3_10 cov2_0 cov5_1 cov6
  -- Step 1: Nonnegative linear combination of the 9 rate inequalities!
  have hnn0 := hnn 0; have hnn1 := hnn 1; have hnn2 := hnn 2
  have hLHS :
      sepFun (T 0 + Ks 0 + L 2 + K 0, T 1 + Ks 1 + L 0 + K 1, T 2 + Ks 2 + L 1 + K 2) ≤
      β * (T 0 + Sv 0) +
      α * (K 0 + K 1 + K 2 + Ks 0 + L 0 + S 0 + Ks 2 + L 2 + S 2 + T 0 + Sv 0) +
      α * (T 1 + Sv 1) +
      (α + (M_wt - 1) * w2) * (K 0 + K 1 + K 2 + Ks 1 + L 1 + S 1 + Ks 0 + L 0 + S 0 + T 1 + Sv 1) +
      α * (T 2 + Sv 2) +
      α * (Ks 2 + L 2 + S 2 + Ks 1 + L 1 + S 1 + T 2 + Sv 2) -
      w1 * (Sv 0 + Sv 1 + Sv 2 + (S 0 + S 1 + S 2)) -
      (w2 - w1) * (Sv 1 + Sv 2 + (S 0 + S 1 + S 2)) -
      (M_wt - 1) * w2 * (S 0 + S 1) := by
    have hsep : sepFun (T 0 + Ks 0 + L 2 + K 0, T 1 + Ks 1 + L 0 + K 1, T 2 + Ks 2 + L 1 + K 2) =
        w1 * (T 0 + Ks 0 + L 2 + K 0) + M_wt * w2 * (T 1 + Ks 1 + L 0 + K 1) +
        w2 * (T 2 + Ks 2 + L 1 + K 2) := by
      unfold sepFun; dsimp only [w1, w2]; ring
    rw [hsep]
    have hdiff :
        β * (T 0 + Sv 0) +
        α * (K 0 + K 1 + K 2 + Ks 0 + L 0 + S 0 + Ks 2 + L 2 + S 2 + T 0 + Sv 0) +
        α * (T 1 + Sv 1) +
        (α + (M_wt - 1) * w2) * (K 0 + K 1 + K 2 + Ks 1 + L 1 + S 1 + Ks 0 + L 0 + S 0 + T 1 + Sv 1) +
        α * (T 2 + Sv 2) +
        α * (Ks 2 + L 2 + S 2 + Ks 1 + L 1 + S 1 + T 2 + Sv 2) -
        w1 * (Sv 0 + Sv 1 + Sv 2 + (S 0 + S 1 + S 2)) -
        (w2 - w1) * (Sv 1 + Sv 2 + (S 0 + S 1 + S 2)) -
        (M_wt - 1) * w2 * (S 0 + S 1) -
        (w1 * (T 0 + Ks 0 + L 2 + K 0) + M_wt * w2 * (T 1 + Ks 1 + L 0 + K 1) +
          w2 * (T 2 + Ks 2 + L 1 + K 2)) =
        (M_wt * w2 - w1) * (K 0 + Ks 0) +
        (M_wt - 1) * w2 * (K 2 + L 1 + Sv 1) +
        (w2 - w1) * L 2 := by
      dsimp only [β]
      rw [← h2α]
      ring
    have hMw2_ge : 0 ≤ M_wt * w2 - w1 := by unfold M_wt; linarith only [hw2_pos, hw21_pos]
    have hslack : 0 ≤ (M_wt * w2 - w1) * (K 0 + Ks 0) +
        (M_wt - 1) * w2 * (K 2 + L 1 + Sv 1) + (w2 - w1) * L 2 := by
      have s1 : 0 ≤ (M_wt * w2 - w1) * (K 0 + Ks 0) :=
        mul_nonneg hMw2_ge (add_nonneg hnn0.1 hnn0.2.1)
      have s2 : 0 ≤ (M_wt - 1) * w2 * (K 2 + L 1 + Sv 1) :=
        mul_nonneg hM1_pos.le (add_nonneg (add_nonneg hnn2.1 hnn1.2.2.1) hnn1.2.2.2.2.2)
      have s3 : 0 ≤ (w2 - w1) * L 2 := mul_nonneg hw21_pos.le hnn2.2.2.1
      linarith only [s1, s2, s3]
    linarith only [hdiff, hslack]
  -- Now substitute the 9 inequalities (scaled by nonnegative dual multipliers)
  have hRHS_dual :
      sepFun (T 0 + Ks 0 + L 2 + K 0, T 1 + Ks 1 + L 0 + K 1, T 2 + Ks 2 + L 1 + K 2) ≤
      β * condMutualInfo (J.map fun z => (v z 0, y1 z, (qw z, u z 0, u z 2))) +
      α * (condMutualInfo (J.map fun z => ((w z, u z 0, u z 2, v z 0), y1 z, q z)) +
           condMutualInfo (J.map fun z => (u z 0, u z 2, qw z))) +
      α * condMutualInfo (J.map fun z => (v z 1, y2 z, (qw z, u z 1, u z 0))) +
      (α + (M_wt - 1) * w2) *
          (condMutualInfo (J.map fun z => ((w z, u z 1, u z 0, v z 1), y2 z, q z)) +
           condMutualInfo (J.map fun z => (u z 1, u z 0, qw z))) +
      α * condMutualInfo (J.map fun z => (v z 2, y3 z, (qw z, u z 2, u z 1))) +
      α * (condMutualInfo (J.map fun z => ((u z 2, u z 1, v z 2), y3 z, qw z)) +
           condMutualInfo (J.map fun z => (u z 2, u z 1, qw z))) -
      w1 * (condMutualInfo (J.map fun z => (v z 0, u z 1, (qw z, u z 0, u z 2))) +
            condMutualInfo (J.map fun z => (v z 1, u z 2, (qw z, u z 1, u z 0))) +
            condMutualInfo (J.map fun z => (v z 2, u z 0, (qw z, u z 2, u z 1))) +
            (condMutualInfo (J.map fun z => (v z 0, v z 1, qwu z)) +
             condMutualInfo (J.map fun z => ((v z 0, v z 1), v z 2, qwu z))) +
            (condMutualInfo (J.map fun z => (u z 0, u z 1, qw z)) +
             condMutualInfo (J.map fun z => ((u z 0, u z 1), u z 2, qw z)))) -
      (w2 - w1) * (condMutualInfo (J.map fun z => (v z 1, u z 2, (qw z, u z 1, u z 0))) +
                   condMutualInfo (J.map fun z => (v z 2, u z 0, (qw z, u z 2, u z 1))) +
                   (condMutualInfo (J.map fun z => (u z 0, u z 1, qw z)) +
                    condMutualInfo (J.map fun z => ((u z 0, u z 1), u z 2, qw z))) +
                   condMutualInfo (J.map fun z => (v z 1, v z 2, qwu z))) -
      (M_wt - 1) * w2 * condMutualInfo (J.map fun z => (u z 0, u z 1, qw z)) := by
    have m1 := mul_le_mul_of_nonneg_left rx1_7 hβ_pos.le
    have m2 := mul_le_mul_of_nonneg_left rx1_11 hα_pos.le
    have m3 := mul_le_mul_of_nonneg_left rx2_7 hα_pos.le
    have m4 := mul_le_mul_of_nonneg_left rx2_11 (add_nonneg hα_pos.le hM1_pos.le)
    have m5 := mul_le_mul_of_nonneg_left rx3_7 hα_pos.le
    have m6 := mul_le_mul_of_nonneg_left rx3_10 hα_pos.le
    have m7 := mul_le_mul_of_nonneg_left cov6 hw1_pos.le
    have m8 := mul_le_mul_of_nonneg_left cov5_1 hw21_pos.le
    have m9 := mul_le_mul_of_nonneg_left cov2_0 hM1_pos.le
    linarith
  -- Step 2: Chain rules on the 3 multi-layer decoding terms!
  -- 2a. Rx1(11): I((w, u0, u2, v0); y1 | q) = I((w, u0, u2); y1 | q) + I(v0; y1 | (qw, u0, u2))
  have hch1 : condMutualInfo (J.map fun z => ((w z, u z 0, u z 2, v z 0), y1 z, q z)) =
      condMutualInfo (J.map fun z => ((w z, u z 0, u z 2), y1 z, q z)) +
      condMutualInfo (J.map fun z => (v z 0, y1 z, (qw z, u z 0, u z 2))) := by
    have hre1 : condMutualInfo (J.map fun z => ((w z, u z 0, u z 2, v z 0), y1 z, q z)) =
        condMutualInfo (J.map fun z => (((w z, u z 0, u z 2), v z 0), y1 z, q z)) := by
      unfold condMutualInfo; dsimp only; simp only [map_comp_eq, Function.comp_def]
      let e : (Fin k × Fin k × Fin k × Fin k) ≃ ((Fin k × Fin k × Fin k) × Fin k) :=
        { toFun := fun p => ((p.1, p.2.1, p.2.2.1), p.2.2.2)
          invFun := fun p => (p.1.1, p.1.2.1, p.1.2.2, p.2)
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [ent_congr J (fun z => ((w z, u z 0, u z 2, v z 0), q z))
            (fun z => (((w z, u z 0, u z 2), v z 0), q z)) (e.prodCongr (Equiv.refl _)) (fun _ => rfl),
          ent_congr J (fun z => ((w z, u z 0, u z 2, v z 0), y1 z, q z))
            (fun z => (((w z, u z 0, u z 2), v z 0), y1 z, q z))
            (e.prodCongr (Equiv.refl _)) (fun _ => rfl)]
    rw [hre1, cmi_chain_left]
    congr 1
    exact cmi_relabel_cond J (fun z => v z 0) y1
      (fun z => (qw z, u z 0, u z 2)) (fun z => (q z, (w z, u z 0, u z 2)))
      { toFun := fun p => (p.1.1, (p.1.2, p.2.1, p.2.2))
        invFun := fun p => ((p.1, p.2.1), p.2.2.1, p.2.2.2)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl } (fun _ => rfl)
  -- 2b. Rx2(11): I((w, u1, u0, v1); y2 | q) = I((w, u1, u0); y2 | q) + I(v1; y2 | (qw, u1, u0))
  have hch2 : condMutualInfo (J.map fun z => ((w z, u z 1, u z 0, v z 1), y2 z, q z)) =
      condMutualInfo (J.map fun z => ((w z, u z 1, u z 0), y2 z, q z)) +
      condMutualInfo (J.map fun z => (v z 1, y2 z, (qw z, u z 1, u z 0))) := by
    have hre1 : condMutualInfo (J.map fun z => ((w z, u z 1, u z 0, v z 1), y2 z, q z)) =
        condMutualInfo (J.map fun z => (((w z, u z 1, u z 0), v z 1), y2 z, q z)) := by
      unfold condMutualInfo; dsimp only; simp only [map_comp_eq, Function.comp_def]
      let e : (Fin k × Fin k × Fin k × Fin k) ≃ ((Fin k × Fin k × Fin k) × Fin k) :=
        { toFun := fun p => ((p.1, p.2.1, p.2.2.1), p.2.2.2)
          invFun := fun p => (p.1.1, p.1.2.1, p.1.2.2, p.2)
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [ent_congr J (fun z => ((w z, u z 1, u z 0, v z 1), q z))
            (fun z => (((w z, u z 1, u z 0), v z 1), q z)) (e.prodCongr (Equiv.refl _)) (fun _ => rfl),
          ent_congr J (fun z => ((w z, u z 1, u z 0, v z 1), y2 z, q z))
            (fun z => (((w z, u z 1, u z 0), v z 1), y2 z, q z))
            (e.prodCongr (Equiv.refl _)) (fun _ => rfl)]
    rw [hre1, cmi_chain_left]
    congr 1
    exact cmi_relabel_cond J (fun z => v z 1) y2
      (fun z => (qw z, u z 1, u z 0)) (fun z => (q z, (w z, u z 1, u z 0)))
      { toFun := fun p => (p.1.1, (p.1.2, p.2.1, p.2.2))
        invFun := fun p => ((p.1, p.2.1), p.2.2.1, p.2.2.2)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl } (fun _ => rfl)
  -- 2c. Rx3(10): I((u2, u1, v2); y3 | qw) = I((u2, u1); y3 | qw) + I(v2; y3 | (qw, u2, u1))
  have hch3 : condMutualInfo (J.map fun z => ((u z 2, u z 1, v z 2), y3 z, qw z)) =
      condMutualInfo (J.map fun z => ((u z 2, u z 1), y3 z, qw z)) +
      condMutualInfo (J.map fun z => (v z 2, y3 z, (qw z, u z 2, u z 1))) := by
    have hre1 : condMutualInfo (J.map fun z => ((u z 2, u z 1, v z 2), y3 z, qw z)) =
        condMutualInfo (J.map fun z => (((u z 2, u z 1), v z 2), y3 z, qw z)) := by
      unfold condMutualInfo; dsimp only; simp only [map_comp_eq, Function.comp_def]
      let e := (Equiv.prodAssoc (Fin k) (Fin k) (Fin k)).symm
      rw [ent_congr J (fun z => ((u z 2, u z 1, v z 2), qw z))
            (fun z => (((u z 2, u z 1), v z 2), qw z)) (e.prodCongr (Equiv.refl _)) (fun _ => rfl),
          ent_congr J (fun z => ((u z 2, u z 1, v z 2), y3 z, qw z))
            (fun z => (((u z 2, u z 1), v z 2), y3 z, qw z))
            (e.prodCongr (Equiv.refl _)) (fun _ => rfl)]
    rw [hre1, cmi_chain_left]
  -- Step 3: `(M-1)*w2` term: `I((w, u1, u0, v1); y2 | q) ≤ 1 - H(y2 | (qwu, v1))`
  have hM1_bound :
      condMutualInfo (J.map fun z => ((w z, u z 1, u z 0, v z 1), y2 z, q z)) ≤
        C₂ - (condEntropy (J.map fun z => (y2 z, (qwu z, v z 1))) - binaryEntropy δ₂) := by
    have h := cmi_le_one_sub_condEntropy_fin2 J
      (fun z => (w z, u z 1, u z 0, v z 1)) (fun z => u z 2) y2 q
    have hce : condEntropy (J.map fun z => (y2 z, (q z, ((w z, u z 1, u z 0, v z 1), u z 2)))) =
        condEntropy (J.map fun z => (y2 z, (qwu z, v z 1))) := by
      refine condEntropy_relabel_cond J y2
        (fun z => (qwu z, v z 1)) (fun z => (q z, ((w z, u z 1, u z 0, v z 1), u z 2)))
        { toFun := fun p => (p.1.1.1, ((p.1.1.2, p.1.2 1, p.1.2 0, p.2), p.1.2 2))
          invFun := fun q => (((q.1, q.2.1.1), (equivFin3Fun k).symm (q.2.1.2.2.1, q.2.1.2.1, q.2.2)), q.2.1.2.2.2)
          left_inv := fun p => by
            rcases p with ⟨⟨⟨q', w'⟩, u'⟩, v'⟩
            ext <;> try rfl
            rename_i i; fin_cases i <;> rfl
          right_inv := fun q => by
            rcases q with ⟨q', ⟨w', u1', u0', v1'⟩, u2'⟩; rfl } (fun _ => rfl)
    rw [hce] at h
    unfold C₂; linarith
  -- Step 4: Symmetry of `I(u 1; u 0 | qw)`, `I(u 2; u 1 | qw)`, `I(u 0; u 2 | qw)` + Han's inequality!
  have hsym10 : condMutualInfo (J.map fun z => (u z 1, u z 0, qw z)) =
      condMutualInfo (J.map fun z => (u z 0, u z 1, qw z)) :=
    condMutualInfo_swap J (fun z => u z 0) (fun z => u z 1) qw
  have hsym21 : condMutualInfo (J.map fun z => (u z 2, u z 1, qw z)) =
      condMutualInfo (J.map fun z => (u z 1, u z 2, qw z)) :=
    condMutualInfo_swap J (fun z => u z 1) (fun z => u z 2) qw
  have hsym02 : condMutualInfo (J.map fun z => (u z 0, u z 2, qw z)) =
      condMutualInfo (J.map fun z => (u z 2, u z 0, qw z)) :=
    condMutualInfo_swap J (fun z => u z 2) (fun z => u z 0) qw
  have hHan := cmi_han_three J (fun z => u z 0) (fun z => u z 1) (fun z => u z 2) qw
  -- Step 5: Eliminating `J_0, J_1, J_2` into conditioning on `qwu`!
  have hJ0 : condMutualInfo (J.map fun z => (v z 0, y1 z, (qw z, u z 0, u z 2))) -
      condMutualInfo (J.map fun z => (v z 0, u z 1, (qw z, u z 0, u z 2))) ≤
      condMutualInfo (J.map fun z => (v z 0, y1 z, qwu z)) := by
    refine le_trans (cmi_sub_cmi_le J (fun z => v z 0) y1 (fun z => u z 1)
      (fun z => (qw z, u z 0, u z 2))) (le_of_eq ?_)
    exact cmi_relabel_cond J (fun z => v z 0) y1 qwu (fun z => ((qw z, u z 0, u z 2), u z 1))
      { toFun := fun p => ((p.1, p.2 0, p.2 2), p.2 1)
        invFun := fun q => (q.1.1, (equivFin3Fun k).symm (q.1.2.1, q.2, q.1.2.2))
        left_inv := fun p => by
          rcases p with ⟨qw', u'⟩; ext <;> try rfl
          rename_i i; fin_cases i <;> rfl
        right_inv := fun q => by rcases q with ⟨⟨qw', u0', u2'⟩, u1'⟩; rfl } (fun _ => rfl)
  have hJ1 : condMutualInfo (J.map fun z => (v z 1, y2 z, (qw z, u z 1, u z 0))) -
      condMutualInfo (J.map fun z => (v z 1, u z 2, (qw z, u z 1, u z 0))) ≤
      condMutualInfo (J.map fun z => (v z 1, y2 z, qwu z)) := by
    refine le_trans (cmi_sub_cmi_le J (fun z => v z 1) y2 (fun z => u z 2)
      (fun z => (qw z, u z 1, u z 0))) (le_of_eq ?_)
    exact cmi_relabel_cond J (fun z => v z 1) y2 qwu (fun z => ((qw z, u z 1, u z 0), u z 2))
      { toFun := fun p => ((p.1, p.2 1, p.2 0), p.2 2)
        invFun := fun q => (q.1.1, (equivFin3Fun k).symm (q.1.2.2, q.1.2.1, q.2))
        left_inv := fun p => by
          rcases p with ⟨qw', u'⟩; ext <;> try rfl
          rename_i i; fin_cases i <;> rfl
        right_inv := fun q => by rcases q with ⟨⟨qw', u1', u0'⟩, u2'⟩; rfl } (fun _ => rfl)
  have hJ2 : condMutualInfo (J.map fun z => (v z 2, y3 z, (qw z, u z 2, u z 1))) -
      condMutualInfo (J.map fun z => (v z 2, u z 0, (qw z, u z 2, u z 1))) ≤
      condMutualInfo (J.map fun z => (v z 2, y3 z, qwu z)) := by
    refine le_trans (cmi_sub_cmi_le J (fun z => v z 2) y3 (fun z => u z 0)
      (fun z => (qw z, u z 2, u z 1))) (le_of_eq ?_)
    exact cmi_relabel_cond J (fun z => v z 2) y3 qwu (fun z => ((qw z, u z 2, u z 1), u z 0))
      { toFun := fun p => ((p.1, p.2 2, p.2 1), p.2 0)
        invFun := fun q => (q.1.1, (equivFin3Fun k).symm (q.2, q.1.2.2, q.1.2.1))
        left_inv := fun p => by
          rcases p with ⟨qw', u'⟩; ext <;> try rfl
          rename_i i; fin_cases i <;> rfl
        right_inv := fun q => by rcases q with ⟨⟨qw', u2', u1'⟩, u0'⟩; rfl } (fun _ => rfl)
  -- Step 6: Symmetry of TCV
  have hTCV := cmi_tcv_symm J (fun z => v z 0) (fun z => v z 1) (fun z => v z 2) qwu
  -- Step 7: Cloud bounds for the 3 receivers!
  have hcl1 : condMutualInfo (J.map fun z => ((w z, u z 0, u z 2), y1 z, q z)) ≤
      C₁ - (condEntropy (J.map fun z => (y1 z, qwu z)) - binaryEntropy δ₁) := by
    have h := cmi_le_one_sub_condEntropy_fin2 J (fun z => (w z, u z 0, u z 2)) (fun z => u z 1) y1 q
    have hce : condEntropy (J.map fun z => (y1 z, (q z, ((w z, u z 0, u z 2), u z 1)))) =
        condEntropy (J.map fun z => (y1 z, qwu z)) :=
      condEntropy_relabel_cond J y1 qwu (fun z => (q z, ((w z, u z 0, u z 2), u z 1)))
        { toFun := fun p => (p.1.1, ((p.1.2, p.2 0, p.2 2), p.2 1))
          invFun := fun q => ((q.1, q.2.1.1), (equivFin3Fun k).symm (q.2.1.2.1, q.2.2, q.2.1.2.2))
          left_inv := fun p => by
            rcases p with ⟨⟨q', w'⟩, u'⟩; ext <;> try rfl
            rename_i i; fin_cases i <;> rfl
          right_inv := fun q => by rcases q with ⟨q', ⟨w', u0', u2'⟩, u1'⟩; rfl } (fun _ => rfl)
    rw [hce] at h
    unfold C₁; linarith
  have hcl2 : condMutualInfo (J.map fun z => ((w z, u z 1, u z 0), y2 z, q z)) ≤
      C₂ - (condEntropy (J.map fun z => (y2 z, qwu z)) - binaryEntropy δ₂) := by
    have h := cmi_le_one_sub_condEntropy_fin2 J (fun z => (w z, u z 1, u z 0)) (fun z => u z 2) y2 q
    have hce : condEntropy (J.map fun z => (y2 z, (q z, ((w z, u z 1, u z 0), u z 2)))) =
        condEntropy (J.map fun z => (y2 z, qwu z)) :=
      condEntropy_relabel_cond J y2 qwu (fun z => (q z, ((w z, u z 1, u z 0), u z 2)))
        { toFun := fun p => (p.1.1, ((p.1.2, p.2 1, p.2 0), p.2 2))
          invFun := fun q => ((q.1, q.2.1.1), (equivFin3Fun k).symm (q.2.1.2.2, q.2.1.2.1, q.2.2))
          left_inv := fun p => by
            rcases p with ⟨⟨q', w'⟩, u'⟩; ext <;> try rfl
            rename_i i; fin_cases i <;> rfl
          right_inv := fun q => by rcases q with ⟨q', ⟨w', u1', u0'⟩, u2'⟩; rfl } (fun _ => rfl)
    rw [hce] at h
    unfold C₂; linarith
  have hcl3 : condMutualInfo (J.map fun z => ((u z 2, u z 1), y3 z, qw z)) ≤
      C₂ - (condEntropy (J.map fun z => (y3 z, qwu z)) - binaryEntropy δ₂) := by
    have h := cmi_le_one_sub_condEntropy_fin2 J (fun z => (u z 2, u z 1)) (fun z => u z 0) y3 qw
    have hce : condEntropy (J.map fun z => (y3 z, (qw z, ((u z 2, u z 1), u z 0)))) =
        condEntropy (J.map fun z => (y3 z, qwu z)) :=
      condEntropy_relabel_cond J y3 qwu (fun z => (qw z, ((u z 2, u z 1), u z 0)))
        { toFun := fun p => (p.1, ((p.2 2, p.2 1), p.2 0))
          invFun := fun q => (q.1, (equivFin3Fun k).symm (q.2.2, q.2.1.2, q.2.1.1))
          left_inv := fun p => by
            rcases p with ⟨qw', u'⟩; ext <;> try rfl
            rename_i i; fin_cases i <;> rfl
          right_inv := fun q => by rcases q with ⟨qw', ⟨u2', u1'⟩, u0'⟩; rfl } (fun _ => rfl)
    rw [hce] at h
    unfold C₂; linarith
  -- Expand `I(v 1; y2 | qwu)` and `I(v 2; y3 | qwu)` as conditional entropy differences:
  have hI2 := cmi_eq_condEntropy_sub J (fun z => v z 1) y2 qwu
  have hI3 := cmi_eq_condEntropy_sub J (fun z => v z 2) y3 qwu
  -- Combine everything into a single inequality with `qwu`-conditioned terms!
  have hcond_bound :
      sepFun (T 0 + Ks 0 + L 2 + K 0, T 1 + Ks 1 + L 0 + K 1, T 2 + Ks 2 + L 1 + K 2) ≤
      (M_wt - 1) +
      ((1 + C₁ / (2 * C₂))
      + w1 * (condMutualInfo (J.map fun z => (v z 0, y1 z, qwu z)) -
              condMutualInfo (J.map fun z => (v z 0, (v z 1, v z 2), qwu z)))
      - α * (condEntropy (J.map fun z => (y1 z, qwu z)) - binaryEntropy δ₁)
      + α * (condEntropy (J.map fun z => (y2 z, qwu z)) - binaryEntropy δ₂)
      - (M_wt * w2) * (condEntropy (J.map fun z => (y2 z, (qwu z, v z 1))) - binaryEntropy δ₂)
      + α * (condEntropy (J.map fun z => (y3 z, qwu z)) - binaryEntropy δ₂)
      + w2 * (binaryEntropy δ₂ - condEntropy (J.map fun z => (y3 z, (qwu z, v z 2))))
      - w2 * condMutualInfo (J.map fun z => (v z 1, v z 2, qwu z))) := by
    -- Scale all sub-bounds by nonnegative multipliers and combine via `linarith`!
    have hconst : α * (C₁ + C₂ + C₂) = 1 + C₁ / (2 * C₂) := by
      dsimp [α]; field_simp [hC2.ne']; ring
    have hM1C2 : (M_wt - 1) * w2 * C₂ = M_wt - 1 := by
      dsimp [w2]; field_simp [hC2.ne']
    have hRx2_split :
        (α + (M_wt - 1) * w2) * condMutualInfo (J.map fun z => ((w z, u z 1, u z 0, v z 1), y2 z, q z)) =
        α * condMutualInfo (J.map fun z => ((w z, u z 1, u z 0), y2 z, q z)) +
        α * condMutualInfo (J.map fun z => (v z 1, y2 z, (qw z, u z 1, u z 0))) +
        (M_wt - 1) * w2 * condMutualInfo (J.map fun z => ((w z, u z 1, u z 0, v z 1), y2 z, q z)) := by
      rw [add_mul, hch2]; ring
    have sM1 := mul_le_mul_of_nonneg_left hM1_bound hM1_pos.le
    have sHan := mul_le_mul_of_nonneg_left hHan hα_pos.le
    have sJ0 := mul_le_mul_of_nonneg_left hJ0 hw1_pos.le
    have sJ1 := mul_le_mul_of_nonneg_left hJ1 hw2_pos.le
    have sJ2 := mul_le_mul_of_nonneg_left hJ2 hw2_pos.le
    have scl1 := mul_le_mul_of_nonneg_left hcl1 hα_pos.le
    have scl2 := mul_le_mul_of_nonneg_left hcl2 hα_pos.le
    have scl3 := mul_le_mul_of_nonneg_left hcl3 hα_pos.le
    have hTCV_s := congrArg (w1 * ·) hTCV
    rw [hI2] at sJ1
    rw [hI3] at sJ2
    rw [hch1, hch3, hsym10, hsym21, hsym02, mul_add (α + (M_wt - 1) * w2)] at hRHS_dual
    rw [hRx2_split] at hRHS_dual
    dsimp only [β] at hRHS_dual
    simp only [← h2α] at hRHS_dual sM1 sJ1 sJ2 hM1C2 ⊢
    ring_nf at hRHS_dual sM1 sHan sJ0 sJ1 sJ2 scl1 scl2 scl3 hTCV_s hconst hM1C2 ⊢
    linarith only [hRHS_dual, sM1, sHan, sJ0, sJ1, sJ2, scl1, scl2, scl3, hTCV_s,
      hconst, hM1C2]
  -- Step 8: Decompose the `qwu`-conditioned terms as `∑ z, P_Z(z) * PhiM (P₃ z)`!
  let Ztype := (Fin k × Fin k) × (Fin 3 → Fin k)
  let gZ : UMAux k (Fin 4) → Ztype := fun t => ((t.1, t.2.1), t.2.2.1)
  let PZ : ProbDist Ztype := P.map gZ
  have hPZ_J : J.map qwu = PZ := by
    dsimp only [PZ]; rw [← hJ_fst, map_comp_eq]; rfl
  let proj3 : UMAux k (Fin 4) → Fin k × Fin k × Fin k × Fin 4 :=
    fun t => (t.2.2.2.1 0, t.2.2.2.1 1, t.2.2.2.1 2, t.2.2.2.2)
  let P3_at : Ztype → ProbDist (Fin k × Fin k × Fin k × Fin 4) :=
    fun z => (condDist (P.map fun t => (t, gZ t)) z).map proj3
  -- Express every conditional term on `J` as a `PZ`-weighted sum over `z : Ztype`
  have hsum_eq :
      ((1 + C₁ / (2 * C₂))
      + w1 * (condMutualInfo (J.map fun z => (v z 0, y1 z, qwu z)) -
              condMutualInfo (J.map fun z => (v z 0, (v z 1, v z 2), qwu z)))
      - α * (condEntropy (J.map fun z => (y1 z, qwu z)) - binaryEntropy δ₁)
      + α * (condEntropy (J.map fun z => (y2 z, qwu z)) - binaryEntropy δ₂)
      - (M_wt * w2) * (condEntropy (J.map fun z => (y2 z, (qwu z, v z 1))) - binaryEntropy δ₂)
      + α * (condEntropy (J.map fun z => (y3 z, qwu z)) - binaryEntropy δ₂)
      + w2 * (binaryEntropy δ₂ - condEntropy (J.map fun z => (y3 z, (qwu z, v z 2))))
      - w2 * condMutualInfo (J.map fun z => (v z 1, v z 2, qwu z))) =
      ∑ z : Ztype, PZ.pmf z * PhiM (P3_at z) := by
    -- Helper: for any `z` with `PZ.pmf z ≠ 0`, relate `condDist (J.map fun t => (t, qwu t)) z` to `jointW3 (P3_at z)`!
    have hJz : ∀ z : Ztype, PZ.pmf z ≠ 0 →
        (condDist (J.map fun t => (t, qwu t)) z).map (fun t => (proj3 t.1, t.2)) =
          jointW3 (P3_at z) (fun s => s.2.2.2) := by
      intro z hz
      have hc := condDist_jointW3 P (fun t => t.2.2.2.2) gZ hz
      change condDist (J.map fun t => (t, qwu t)) z =
          jointW3 (condDist (P.map fun a => (a, gZ a)) z) (fun t => t.2.2.2.2) at hc
      rw [hc]
      refine probDist_ext' fun ⟨s, y⟩ => ?_
      classical
      set C := condDist (P.map fun t => (t, gZ t)) z
      have hP3 : P3_at z = C.map proj3 := rfl
      rw [hP3]
      unfold ProbDist.map jointW3
      dsimp only
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single y]
      · by_cases h : proj3 a = s
        · simp only [h, ↓reduceIte]
          have hx : a.2.2.2.2 = s.2.2.2 := congrArg (fun p => p.2.2.2) h
          rw [hx]
        · simp [h]
      · intro y' _ hy'; simp [hy']
      · simp
    -- Rewrite each of the 8 conditional quantities as `∑ z, PZ.pmf z * ...`
    have hPZ_ne_J : ∀ z : Ztype, PZ.pmf z ≠ 0 → (J.map fun t => (t, qwu t)).snd.pmf z ≠ 0 := fun z hz => by
      rw [map_pair_snd, hPZ_J]; exact hz
    have h_mi_v0y1 : condMutualInfo (J.map fun t => (v t 0, y1 t, qwu t)) =
        ∑ z : Ztype, PZ.pmf z * mutualInfo ((jointW3 (P3_at z) (fun s => s.2.2.2)).map fun t => (t.1.1, t.2.1)) := by
      rw [condMutualInfo_eq_sum_condDist]
      have h1 : (J.map fun t => (v t 0, y1 t, qwu t)).map (fun t => t.2.2) = PZ := by
        rw [map_comp_eq]; exact hPZ_J
      have h2 : (J.map fun t => (v t 0, y1 t, qwu t)).map (fun t => ((t.1, t.2.1), t.2.2)) =
          (J.map fun t => (t, qwu t)).map (fun p => ((v p.1 0, y1 p.1), p.2)) := by
        rw [map_comp_eq, map_comp_eq]; rfl
      rw [h1, h2]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : PZ.pmf z = 0
      · simp [hz]
      · congr 2
        rw [condDist_map (J.map fun t => (t, qwu t)) (fun t => (v t 0, y1 t)) (hPZ_ne_J z hz),
          ← hJz z hz, map_comp_eq]; rfl
    have h_mi_v0v12 : condMutualInfo (J.map fun t => (v t 0, (v t 1, v t 2), qwu t)) =
        ∑ z : Ztype, PZ.pmf z * mutualInfo ((P3_at z).map fun s => (s.1, (s.2.1, s.2.2.1))) := by
      rw [condMutualInfo_eq_sum_condDist]
      have h1 : (J.map fun t => (v t 0, (v t 1, v t 2), qwu t)).map (fun t => t.2.2) = PZ := by
        rw [map_comp_eq]; exact hPZ_J
      have h2 : (J.map fun t => (v t 0, (v t 1, v t 2), qwu t)).map (fun t => ((t.1, t.2.1), t.2.2)) =
          (P.map fun t => (t, gZ t)).map (fun p => ((p.1.2.2.2.1 0, (p.1.2.2.2.1 1, p.1.2.2.2.1 2)), p.2)) := by
        rw [map_comp_eq, map_comp_eq, ← hJ_fst, map_comp_eq]; rfl
      rw [h1, h2]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : PZ.pmf z = 0
      · simp [hz]
      · congr 2
        have hzP : (P.map fun t => (t, gZ t)).snd.pmf z ≠ 0 := by rw [map_pair_snd]; exact hz
        rw [condDist_map (P.map fun t => (t, gZ t))
              (fun a => (a.2.2.2.1 0, (a.2.2.2.1 1, a.2.2.2.1 2))) hzP]
        dsimp only [P3_at]; rw [map_comp_eq]; rfl
    have h_mi_v1v2 : condMutualInfo (J.map fun t => (v t 1, v t 2, qwu t)) =
        ∑ z : Ztype, PZ.pmf z * mutualInfo ((P3_at z).map fun s => (s.2.1, s.2.2.1)) := by
      rw [condMutualInfo_eq_sum_condDist]
      have h1 : (J.map fun t => (v t 1, v t 2, qwu t)).map (fun t => t.2.2) = PZ := by
        rw [map_comp_eq]; exact hPZ_J
      have h2 : (J.map fun t => (v t 1, v t 2, qwu t)).map (fun t => ((t.1, t.2.1), t.2.2)) =
          (P.map fun t => (t, gZ t)).map (fun p => ((p.1.2.2.2.1 1, p.1.2.2.2.1 2), p.2)) := by
        rw [map_comp_eq, map_comp_eq, ← hJ_fst, map_comp_eq]; rfl
      rw [h1, h2]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : PZ.pmf z = 0
      · simp [hz]
      · congr 2
        have hzP : (P.map fun t => (t, gZ t)).snd.pmf z ≠ 0 := by rw [map_pair_snd]; exact hz
        rw [condDist_map (P.map fun t => (t, gZ t)) (fun a => (a.2.2.2.1 1, a.2.2.2.1 2)) hzP]
        dsimp only [P3_at]; rw [map_comp_eq]; rfl
    have h_H_y1 : condEntropy (J.map fun t => (y1 t, qwu t)) =
        ∑ z : Ztype, PZ.pmf z * shannonEntropy ((jointW3 (P3_at z) (fun s => s.2.2.2)).map fun t => t.2.1) := by
      rw [condEntropy_eq_sum_condDist, map_pair_snd, hPZ_J]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : PZ.pmf z = 0
      · simp [hz]
      · congr 2
        have hcomp : (J.map fun t => (y1 t, qwu t)) =
            (J.map fun t => (t, qwu t)).map (fun p => (y1 p.1, p.2)) := by rw [map_comp_eq]; rfl
        rw [hcomp, condDist_map _ _ (hPZ_ne_J z hz), ← hJz z hz, map_comp_eq]; rfl
    have h_H_y2 : condEntropy (J.map fun t => (y2 t, qwu t)) =
        ∑ z : Ztype, PZ.pmf z * shannonEntropy ((jointW3 (P3_at z) (fun s => s.2.2.2)).map fun t => t.2.2.1) := by
      rw [condEntropy_eq_sum_condDist, map_pair_snd, hPZ_J]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : PZ.pmf z = 0
      · simp [hz]
      · congr 2
        have hcomp : (J.map fun t => (y2 t, qwu t)) =
            (J.map fun t => (t, qwu t)).map (fun p => (y2 p.1, p.2)) := by rw [map_comp_eq]; rfl
        rw [hcomp, condDist_map _ _ (hPZ_ne_J z hz), ← hJz z hz, map_comp_eq]; rfl
    have h_H_y3 : condEntropy (J.map fun t => (y3 t, qwu t)) =
        ∑ z : Ztype, PZ.pmf z * shannonEntropy ((jointW3 (P3_at z) (fun s => s.2.2.2)).map fun t => t.2.2.2) := by
      rw [condEntropy_eq_sum_condDist, map_pair_snd, hPZ_J]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : PZ.pmf z = 0
      · simp [hz]
      · congr 2
        have hcomp : (J.map fun t => (y3 t, qwu t)) =
            (J.map fun t => (t, qwu t)).map (fun p => (y3 p.1, p.2)) := by rw [map_comp_eq]; rfl
        rw [hcomp, condDist_map _ _ (hPZ_ne_J z hz), ← hJz z hz, map_comp_eq]; rfl
    have h_H_y2v1 : condEntropy (J.map fun t => (y2 t, (qwu t, v t 1))) =
        ∑ z : Ztype, PZ.pmf z * condEntropy ((jointW3 (P3_at z) (fun s => s.2.2.2)).map fun t => (t.2.2.1, t.1.2.1)) := by
      have hsplit : condEntropy (J.map fun t => (y2 t, (qwu t, v t 1))) =
          condEntropy (J.map fun t => ((y2 t, v t 1), qwu t)) -
          condEntropy (J.map fun t => (v t 1, qwu t)) := by
        unfold condEntropy
        simp only [map_pair_snd]
        have e1 : shannonEntropy (J.map fun t => (y2 t, (qwu t, v t 1))) =
            shannonEntropy (J.map fun t => ((y2 t, v t 1), qwu t)) :=
          ent_congr J _ _
            { toFun := fun p => (p.1.1, (p.2, p.1.2))
              invFun := fun q => ((q.1, q.2.2), q.2.1)
              left_inv := fun _ => rfl, right_inv := fun _ => rfl } (fun _ => rfl)
        have e2 : shannonEntropy (J.map fun t => (qwu t, v t 1)) =
            shannonEntropy (J.map fun t => (v t 1, qwu t)) :=
          ent_congr J _ _ (Equiv.prodComm _ _) (fun _ => rfl)
        rw [e1, e2]; ring
      rw [hsplit, condEntropy_eq_sum_condDist, condEntropy_eq_sum_condDist,
        map_pair_snd, map_pair_snd, hPZ_J, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : PZ.pmf z = 0
      · simp [hz]
      · rw [← mul_sub]
        congr 1
        unfold condEntropy
        have hcomp1 : (J.map fun t => ((y2 t, v t 1), qwu t)) =
            (J.map fun t => (t, qwu t)).map (fun p => ((y2 p.1, v p.1 1), p.2)) := by rw [map_comp_eq]; rfl
        have hcomp2 : (J.map fun t => (v t 1, qwu t)) =
            (J.map fun t => (t, qwu t)).map (fun p => (v p.1 1, p.2)) := by rw [map_comp_eq]; rfl
        rw [hcomp1, hcomp2,
            condDist_map (J.map fun t => (t, qwu t)) (fun t => (y2 t, v t 1)) (hPZ_ne_J z hz),
            condDist_map (J.map fun t => (t, qwu t)) (fun t => v t 1) (hPZ_ne_J z hz),
            ← hJz z hz, map_pair_snd, map_comp_eq, map_comp_eq]
        rfl
    have h_H_y3v2 : condEntropy (J.map fun t => (y3 t, (qwu t, v t 2))) =
        ∑ z : Ztype, PZ.pmf z * condEntropy ((jointW3 (P3_at z) (fun s => s.2.2.2)).map fun t => (t.2.2.2, t.1.2.2.1)) := by
      have hsplit : condEntropy (J.map fun t => (y3 t, (qwu t, v t 2))) =
          condEntropy (J.map fun t => ((y3 t, v t 2), qwu t)) -
          condEntropy (J.map fun t => (v t 2, qwu t)) := by
        unfold condEntropy
        simp only [map_pair_snd]
        have e1 : shannonEntropy (J.map fun t => (y3 t, (qwu t, v t 2))) =
            shannonEntropy (J.map fun t => ((y3 t, v t 2), qwu t)) :=
          ent_congr J _ _
            { toFun := fun p => (p.1.1, (p.2, p.1.2))
              invFun := fun q => ((q.1, q.2.2), q.2.1)
              left_inv := fun _ => rfl, right_inv := fun _ => rfl } (fun _ => rfl)
        have e2 : shannonEntropy (J.map fun t => (qwu t, v t 2)) =
            shannonEntropy (J.map fun t => (v t 2, qwu t)) :=
          ent_congr J _ _ (Equiv.prodComm _ _) (fun _ => rfl)
        rw [e1, e2]; ring
      rw [hsplit, condEntropy_eq_sum_condDist, condEntropy_eq_sum_condDist,
        map_pair_snd, map_pair_snd, hPZ_J, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : PZ.pmf z = 0
      · simp [hz]
      · rw [← mul_sub]
        congr 1
        unfold condEntropy
        have hcomp1 : (J.map fun t => ((y3 t, v t 2), qwu t)) =
            (J.map fun t => (t, qwu t)).map (fun p => ((y3 p.1, v p.1 2), p.2)) := by rw [map_comp_eq]; rfl
        have hcomp2 : (J.map fun t => (v t 2, qwu t)) =
            (J.map fun t => (t, qwu t)).map (fun p => (v p.1 2, p.2)) := by rw [map_comp_eq]; rfl
        rw [hcomp1, hcomp2,
            condDist_map (J.map fun t => (t, qwu t)) (fun t => (y3 t, v t 2)) (hPZ_ne_J z hz),
            condDist_map (J.map fun t => (t, qwu t)) (fun t => v t 2) (hPZ_ne_J z hz),
            ← hJz z hz, map_pair_snd, map_comp_eq, map_comp_eq]
        rfl
    have hconst_sum : ∀ c : ℝ, c = ∑ z : Ztype, PZ.pmf z * c := fun c => by
      rw [← Finset.sum_mul, PZ.sum_one, one_mul]
    rw [h_mi_v0y1, h_mi_v0v12, h_mi_v1v2, h_H_y1, h_H_y2, h_H_y3, h_H_y2v1, h_H_y3v2]
    -- Rewrite all constants as `∑ z, PZ.pmf z * c` and combine sums!
    have h_rhs_expand : ∑ z : Ztype, PZ.pmf z * PhiM (P3_at z) =
        (∑ z : Ztype, PZ.pmf z * (1 + C₁ / (2 * C₂)))
        + w1 * ((∑ z : Ztype, PZ.pmf z * mutualInfo ((jointW3 (P3_at z) (fun s => s.2.2.2)).map fun t => (t.1.1, t.2.1))) -
                (∑ z : Ztype, PZ.pmf z * mutualInfo ((P3_at z).map fun s => (s.1, (s.2.1, s.2.2.1)))))
        - α * ((∑ z : Ztype, PZ.pmf z * shannonEntropy ((jointW3 (P3_at z) (fun s => s.2.2.2)).map fun t => t.2.1)) -
               (∑ z : Ztype, PZ.pmf z * binaryEntropy δ₁))
        + α * ((∑ z : Ztype, PZ.pmf z * shannonEntropy ((jointW3 (P3_at z) (fun s => s.2.2.2)).map fun t => t.2.2.1)) -
               (∑ z : Ztype, PZ.pmf z * binaryEntropy δ₂))
        - (M_wt * w2) * ((∑ z : Ztype, PZ.pmf z * condEntropy ((jointW3 (P3_at z) (fun s => s.2.2.2)).map fun t => (t.2.2.1, t.1.2.1))) -
                         (∑ z : Ztype, PZ.pmf z * binaryEntropy δ₂))
        + α * ((∑ z : Ztype, PZ.pmf z * shannonEntropy ((jointW3 (P3_at z) (fun s => s.2.2.2)).map fun t => t.2.2.2)) -
               (∑ z : Ztype, PZ.pmf z * binaryEntropy δ₂))
        + w2 * ((∑ z : Ztype, PZ.pmf z * binaryEntropy δ₂) -
                (∑ z : Ztype, PZ.pmf z * condEntropy ((jointW3 (P3_at z) (fun s => s.2.2.2)).map fun t => (t.2.2.2, t.1.2.2.1))))
        - w2 * (∑ z : Ztype, PZ.pmf z * mutualInfo ((P3_at z).map fun s => (s.2.1, s.2.2.1))) := by
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      unfold PhiM
      dsimp only [w1, w2, α]
      ring
    rw [h_rhs_expand]
    simp_rw [← hconst_sum]
  -- Finish using `∀ z, PhiM (P3_at z) ≤ U`
  have hsum_le : ∑ z : Ztype, PZ.pmf z * PhiM (P3_at z) ≤ U := by
    calc ∑ z : Ztype, PZ.pmf z * PhiM (P3_at z)
      _ ≤ ∑ z : Ztype, PZ.pmf z * U :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hPhi (P3_at z)) (PZ.nonneg z)
      _ = U := by rw [← Finset.sum_mul, PZ.sum_one, one_mul]
  linarith

/-! ### 3. Closed Convex Hull Lifting to All of `umRegion W3` -/

/-- **Claim 3 (Global UM Dual Upper Bound):**
    if `PhiM P₃ ≤ U` for every finite-alphabet `P₃`, then every `r ∈ umRegion W3` satisfies
    `sepFun r ≤ (M_wt - 1) + U`. -/
theorem sepFun_le_of_umRegion {U : ℝ}
    (hPhi : ∀ (k : ℕ) (P₃ : ProbDist (Fin k × Fin k × Fin k × Fin 4)), PhiM P₃ ≤ U)
    {r : ℝ × ℝ × ℝ} (hr : r ∈ umRegion W3) :
    sepFun r ≤ (M_wt - 1) + U := by
  let H : Set (ℝ × ℝ × ℝ) := { p | sepFun p ≤ (M_wt - 1) + U }
  have hclosed : IsClosed H := by
    have hcont : Continuous sepFun := by
      unfold sepFun
      exact ((continuous_fst.div_const C₁).add
        (continuous_const.mul ((continuous_fst.comp continuous_snd).div_const C₂))).add
        ((continuous_snd.comp continuous_snd).div_const C₂)
    exact isClosed_le hcont continuous_const
  have hconv : Convex ℝ H := by
    intro p hp q hq a b ha hb hab
    change sepFun (a • p + b • q) ≤ (M_wt - 1) + U
    have hlin : sepFun (a • p + b • q) = a * sepFun p + b * sepFun q := by
      unfold sepFun
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      ring
    rw [hlin]
    have hp' : sepFun p ≤ (M_wt - 1) + U := hp
    have hq' : sepFun q ≤ (M_wt - 1) + U := hq
    calc a * sepFun p + b * sepFun q
        ≤ a * ((M_wt - 1) + U) + b * ((M_wt - 1) + U) :=
          add_le_add (mul_le_mul_of_nonneg_left hp' ha) (mul_le_mul_of_nonneg_left hq' hb)
      _ = (a + b) * ((M_wt - 1) + U) := by ring
      _ = (M_wt - 1) + U := by rw [hab, one_mul]
  have hsub : umRegion W3 ⊆ H := by
    refine closure_minimal (convexHull_min ?_ hconv) hclosed
    rintro p ⟨k, P, K, Ks, L, S, T, Sv, hnn, rfl, hcov, d0, d1, d2⟩
    exact dual_reduction_pre P K Ks L S T Sv hnn hcov d0 d1 d2 (hPhi k)
  exact hsub hr

end InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport
