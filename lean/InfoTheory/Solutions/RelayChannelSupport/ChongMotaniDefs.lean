import InfoTheory.Problems.RelayChannel
import InfoTheory.Bridge.CoverThomas
import InfoTheory.Bridge.RelayCoding

/-!
# Chong–Motani (2011) Theorem 2 Rate and Core Entropy Helpers

This module defines the Chong–Motani (2011, Theorem 2) achievable rate functional for a discrete
memoryless relay channel `W : RelayChannel X Xr Y Yr` in both:

1. **El Gamal–Gohari–Nair form (7)** (`chongMotaniRate`), over arbitrary finite auxiliary
   alphabets `(Fin kS, Fin kU, Fin kV)` with joint law
   `p(s) p(u | s) p(x | s, u) p(x_r | s) W(y, y_r | x, x_r) p(v | s, u, x_r, y_r)` and constraints
   * `c₁ = I(X, X_r; Y) - I(Y_r; V | S, U, X, X_r, Y)`,
   * `c₂ = I(X; V, Y | S, U, X_r) + I(U; Y_r | S, X_r)`,
   * `c₃ = I(X; Y | S, U, X_r) + I(U; Y_r | S, X_r) + I(X_r; Y | S, U) - I(Y_r; V | S, U, X, X_r, Y)`.
2. **Original Chong–Motani (2011) Theorem 2** (`chongMotaniOrigRate`), using the same joint law
   `thm7Joint` as Cover–El Gamal Theorem 7 with `I(X_r; Y | U, W, Q)` in the third constraint.

Main structural theorems proved here:
* `chongMotaniOrigRate_eq_chongMotaniRate`: exact equality of original CM11 Theorem 2 and EGN form (7).
* `coverElGamalTheorem7Rate_le_chongMotaniRate`: Cover–El Gamal Theorem 7 is always `≤` CM11 Theorem 2.
* Alphabet-equivalence invariance of `chongMotaniRate` and `relayCapacity`.
* `relayCapacity_le_of_mi_le`: Fano-inequality wrapper turning an `n`-letter mutual information upper
  bound `I(M; Y^n) ≤ n * C` into `relayCapacity W ≤ C`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.RelayChannel

namespace InfoTheory.Solutions.RelayChannelSupport.ChongMotani

/-! ### 1. Reusable `ProbDist` entropy and conditioning helpers -/

section EntropyHelpers

variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

lemma probDist_ext {P Q : ProbDist α} (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; exact funext h

lemma map_comp_probDist (P : ProbDist Ω) (f : Ω → α) (g : α → β) :
    (P.map f).map g = P.map (g ∘ f) := by
  classical
  refine probDist_ext fun b => ?_
  simp only [ProbDist.map, Function.comp_apply]
  trans ∑ a : α, ∑ ω : Ω, (if g a = b then (if f ω = a then P.pmf ω else 0) else 0)
  · refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (f ω)]
    · simp
    · intro a _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma map_id_probDist (P : ProbDist Ω) : P.map id = P := by
  classical
  refine probDist_ext fun ω => ?_
  simp only [ProbDist.map, id_eq]
  rw [Finset.sum_eq_single ω]
  · simp
  · intro ω' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sum_map_mul (P : ProbDist Ω) (f : Ω → α) (g : α → ℝ) :
    ∑ a : α, (P.map f).pmf a * g a = ∑ ω : Ω, P.pmf ω * g (f ω) := by
  classical
  simp only [ProbDist.map, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (f ω)]
  · simp
  · intro a _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma shannonEntropy_map_fibres (P : ProbDist Ω) (f : Ω → α) :
    shannonEntropy (P.map f) =
      ∑ ω : Ω, P.pmf ω * (if (P.map f).pmf (f ω) ≤ 0 then 0 else -log2 ((P.map f).pmf (f ω))) := by
  rw [← sum_map_mul P f (fun a => if (P.map f).pmf a ≤ 0 then 0 else -log2 ((P.map f).pmf a))]
  unfold shannonEntropy negPLogP
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

lemma shannonEntropy_map_eq_of_iff (P : ProbDist Ω) (f : Ω → α) (g : Ω → β)
    (h : ∀ ω₁ ω₂, f ω₁ = f ω₂ ↔ g ω₁ = g ω₂) :
    shannonEntropy (P.map f) = shannonEntropy (P.map g) := by
  classical
  rw [shannonEntropy_map_fibres P f, shannonEntropy_map_fibres P g]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hpmf : (P.map f).pmf (f ω) = (P.map g).pmf (g ω) := by
    simp only [ProbDist.map]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    simp [h ω' ω]
  rw [hpmf]

lemma shannonEntropy_map_injective (P : ProbDist Ω) {f : Ω → α} (hf : Function.Injective f) :
    shannonEntropy (P.map f) = shannonEntropy P := by
  calc shannonEntropy (P.map f)
    _ = shannonEntropy (P.map id) :=
        shannonEntropy_map_eq_of_iff P f id (fun _ _ => ⟨fun h => hf h, fun h => congrArg f h⟩)
    _ = shannonEntropy P := by rw [map_id_probDist]

lemma shannonEntropy_le_of_determined (P : ProbDist Ω) (f : Ω → α) (g : Ω → β)
    (h : ∀ ω₁ ω₂, g ω₁ = g ω₂ → f ω₁ = f ω₂) :
    shannonEntropy (P.map f) ≤ shannonEntropy (P.map g) := by
  have hfg : shannonEntropy (P.map fun ω => (f ω, g ω)) = shannonEntropy (P.map g) :=
    shannonEntropy_map_eq_of_iff P (fun ω => (f ω, g ω)) g fun ω₁ ω₂ =>
      ⟨fun he => (Prod.mk.inj he).2, fun he => Prod.ext (h ω₁ ω₂ he) he⟩
  have hle : shannonEntropy ((P.map fun ω => (f ω, g ω)).map Prod.fst) ≤
      shannonEntropy (P.map fun ω => (f ω, g ω)) :=
    shannonEntropy_map_le Prod.fst _
  rw [map_comp_probDist, hfg] at hle
  exact hle

/-- Entropy of a pair `P(x, y) = p(x) * k(x, y)` expands as `H(p) + ∑_x p(x) H(k(x))`. -/
lemma shannonEntropy_dmc_joint (P : ProbDist α) (K : DMC α β) :
    shannonEntropy (K.joint P) =
      shannonEntropy P + ∑ a : α, P.pmf a * shannonEntropy ⟨K.trans a, K.nonneg a, K.sum_one a⟩ := by
  unfold shannonEntropy DMC.joint
  rw [Fintype.sum_prod_type]
  have hterm : ∀ a : α,
      ∑ b : β, negPLogP (P.pmf a * K.trans a b) =
        negPLogP (P.pmf a) + P.pmf a * ∑ b : β, negPLogP (K.trans a b) := by
    intro a
    by_cases ha : P.pmf a ≤ 0
    · have ha0 : P.pmf a = 0 := le_antisymm ha (P.nonneg a)
      simp [ha0, negPLogP]
    · have hapos : 0 < P.pmf a := lt_of_not_ge ha
      have hsplit : ∀ b : β,
          negPLogP (P.pmf a * K.trans a b) =
            K.trans a b * negPLogP (P.pmf a) + P.pmf a * negPLogP (K.trans a b) := by
        intro b
        by_cases hb : K.trans a b ≤ 0
        · have hb0 : K.trans a b = 0 := le_antisymm hb (K.nonneg a b)
          simp [hb0, negPLogP]
        · have hbpos : 0 < K.trans a b := lt_of_not_ge hb
          have habpos : 0 < P.pmf a * K.trans a b := mul_pos hapos hbpos
          simp only [negPLogP, not_le.mpr habpos, not_le.mpr hapos, not_le.mpr hbpos, ↓reduceIte]
          rw [log2_mul_pos hapos hbpos]
          ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, K.sum_one a,
        one_mul]
  simp_rw [hterm, Finset.sum_add_distrib]

/-- Conditional entropy `H(Y | X)` for `(X, Y) ~ K.joint P` equals `∑_x P(x) H(K(x))`. -/
lemma condEntropy_dmc_joint_swap (P : ProbDist α) (K : DMC α β) :
    shannonEntropy (K.joint P) - shannonEntropy P =
      ∑ a : α, P.pmf a * shannonEntropy ⟨K.trans a, K.nonneg a, K.sum_one a⟩ := by
  rw [shannonEntropy_dmc_joint P K]
  ring

/-- Conditional entropy via explicit kernel: if `P(x, y) = P_X(x) * K(x, y)` then
    `H(X, Y) - H(X) = ∑_x P_X(x) H(K(x))`. -/
lemma shannonEntropy_pair_sub_fst_of_kernel (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (K : DMC α β)
    (h : ∀ a b, (P.map fun ω => (f ω, g ω)).pmf (a, b) = (P.map f).pmf a * K.trans a b) :
    shannonEntropy (P.map fun ω => (f ω, g ω)) - shannonEntropy (P.map f) =
      ∑ a : α, (P.map f).pmf a * shannonEntropy ⟨K.trans a, K.nonneg a, K.sum_one a⟩ := by
  have heq : P.map (fun ω => (f ω, g ω)) = K.joint (P.map f) :=
    probDist_ext fun ⟨a, b⟩ => h a b
  rw [heq, condEntropy_dmc_joint_swap]

/-- Conditional entropy `H(X | Z) = H(X, Z) - H(Z)` vanishes when `Z` determines `X`. -/
lemma shannonEntropy_pair_sub_of_determined (P : ProbDist Ω) (f : Ω → α) (g : Ω → β)
    (h : ∀ ω₁ ω₂, g ω₁ = g ω₂ → f ω₁ = f ω₂) :
    shannonEntropy (P.map fun ω => (f ω, g ω)) - shannonEntropy (P.map g) = 0 := by
  have heq : shannonEntropy (P.map fun ω => (f ω, g ω)) = shannonEntropy (P.map g) :=
    shannonEntropy_map_eq_of_iff P (fun ω => (f ω, g ω)) g fun ω₁ ω₂ =>
      ⟨fun he => (Prod.mk.inj he).2, fun he => Prod.ext (h ω₁ ω₂ he) he⟩
  linarith

/-- Conditional entropy `H(X | Z)` in terms of any sample-space `P : ProbDist Ω`. -/
noncomputable def cEnt (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : ℝ :=
  shannonEntropy (P.map fun ω => (f ω, g ω)) - shannonEntropy (P.map g)

/-- Conditional mutual information `I(X; Y | Z)` on a sample-space `P : ProbDist Ω`. -/
noncomputable def cMI (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) : ℝ :=
  condMutualInfo (P.map fun ω => (f ω, g ω, h ω))

lemma cEnt_eq_condEntropy (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    cEnt P f g = condEntropy (P.map fun ω => (f ω, g ω)) := by
  unfold cEnt condEntropy
  congr 2
  classical
  refine probDist_ext fun b => ?_
  simp only [ProbDist.snd, ProbDist.map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (f ω)]
  · simp
  · intro a _ hne; simp [Prod.mk.injEq, Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma cEnt_nonneg (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : 0 ≤ cEnt P f g := by
  rw [cEnt_eq_condEntropy]
  exact condEntropy_nonneg _

lemma cEnt_le_log2_card [Nonempty α] (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    cEnt P f g ≤ log2 (Fintype.card α : ℝ) := by
  rw [cEnt_eq_condEntropy]
  exact condEntropy_le_log2_card _

lemma cMI_nonneg (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    0 ≤ cMI P f g h :=
  condMutualInfo_nonneg _

lemma cMI_eq_cEnt_sub (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    cMI P f g h = cEnt P g h - cEnt P g (fun ω => (f ω, h ω)) := by
  unfold cMI condMutualInfo cEnt
  simp only [map_comp_probDist, Function.comp_def]
  have h1 : shannonEntropy (P.map fun ω => (g ω, f ω, h ω)) =
      shannonEntropy (P.map fun ω => (f ω, g ω, h ω)) :=
    shannonEntropy_map_eq_of_iff P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
  linarith

lemma cMI_eq_cEnt_sub_left (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    cMI P f g h = cEnt P f h - cEnt P f (fun ω => (g ω, h ω)) := by
  unfold cMI condMutualInfo cEnt
  simp only [map_comp_probDist, Function.comp_def]
  linarith

lemma cEnt_congr_cond (P : ProbDist Ω) (f : Ω → α) (g₁ : Ω → β) (g₂ : Ω → γ)
    (h : ∀ ω₁ ω₂, g₁ ω₁ = g₁ ω₂ ↔ g₂ ω₁ = g₂ ω₂) :
    cEnt P f g₁ = cEnt P f g₂ := by
  unfold cEnt
  rw [shannonEntropy_map_eq_of_iff P (fun ω => (f ω, g₁ ω)) (fun ω => (f ω, g₂ ω))
      (fun ω₁ ω₂ => by simp only [Prod.mk.injEq, h]),
    shannonEntropy_map_eq_of_iff P g₁ g₂ h]

lemma cEnt_congr_left (P : ProbDist Ω) (f₁ : Ω → α) (f₂ : Ω → δ) (g : Ω → β)
    (h : ∀ ω₁ ω₂, f₁ ω₁ = f₁ ω₂ ↔ f₂ ω₁ = f₂ ω₂) :
    cEnt P f₁ g = cEnt P f₂ g := by
  unfold cEnt
  rw [shannonEntropy_map_eq_of_iff P (fun ω => (f₁ ω, g ω)) (fun ω => (f₂ ω, g ω))
      (fun ω₁ ω₂ => by simp only [Prod.mk.injEq, h])]

lemma cEnt_chain (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    cEnt P (fun ω => (f ω, g ω)) h = cEnt P f h + cEnt P g (fun ω => (f ω, h ω)) := by
  unfold cEnt
  have h1 : shannonEntropy (P.map fun ω => ((f ω, g ω), h ω)) =
      shannonEntropy (P.map fun ω => (g ω, (f ω, h ω))) :=
    shannonEntropy_map_eq_of_iff P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
  linarith

/-- Conditioning reduces conditional entropy: `H(X | Y, Z) ≤ H(X | Z)`. -/
lemma cEnt_le_cEnt_drop (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    cEnt P f (fun ω => (g ω, h ω)) ≤ cEnt P f h := by
  have hmi := cMI_nonneg P f g h
  rw [cMI_eq_cEnt_sub_left] at hmi
  linarith

/-- `H(X | Z) ≤ H(X)`. -/
lemma cEnt_le_shannonEntropy (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    cEnt P f g ≤ shannonEntropy (P.map f) := by
  rw [cEnt_eq_condEntropy]
  have h := condEntropy_le_shannonEntropy (P.map fun ω => (f ω, g ω))
  have hfst : (P.map fun ω => (f ω, g ω)).fst = P.map f := by
    classical
    refine probDist_ext fun a => ?_
    simp only [ProbDist.fst, ProbDist.map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (g ω)]
    · simp
    · intro b _ hne; simp [Prod.mk.injEq, Ne.symm hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  rw [hfst] at h
  exact h

/-- `I(X, Y; Z | W) = I(X; Z | W) + I(Y; Z | X, W)`. -/
lemma cMI_pair_left (P : ProbDist Ω) (x : Ω → α) (y : Ω → β) (z : Ω → γ) (w : Ω → δ) :
    cMI P (fun ω => (x ω, y ω)) z w = cMI P x z w + cMI P y z (fun ω => (x ω, w ω)) := by
  rw [cMI_eq_cEnt_sub, cMI_eq_cEnt_sub, cMI_eq_cEnt_sub]
  have h1 : cEnt P z (fun ω => ((x ω, y ω), w ω)) = cEnt P z (fun ω => (y ω, x ω, w ω)) :=
    cEnt_congr_cond P z _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
  linarith

/-- `I(X; Y) = H(Y) - H(Y | X)`. -/
lemma mutualInfo_eq_shannonEntropy_sub_cEnt (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    mutualInfo (P.map fun ω => (f ω, g ω)) = shannonEntropy (P.map g) - cEnt P g f := by
  unfold mutualInfo cEnt
  have hfst : (P.map fun ω => (f ω, g ω)).fst = P.map f := by
    classical
    refine probDist_ext fun a => ?_
    simp only [ProbDist.fst, ProbDist.map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (g ω)]
    · simp
    · intro b _ hne; simp [Prod.mk.injEq, Ne.symm hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hsnd : (P.map fun ω => (f ω, g ω)).snd = P.map g := by
    classical
    refine probDist_ext fun b => ?_
    simp only [ProbDist.snd, ProbDist.map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (f ω)]
    · simp
    · intro a _ hne; simp [Prod.mk.injEq, Ne.symm hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hswap : shannonEntropy (P.map fun ω => (g ω, f ω)) =
      shannonEntropy (P.map fun ω => (f ω, g ω)) :=
    shannonEntropy_map_eq_of_iff P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
  rw [hfst, hsnd, hswap]
  ring

/-- Conditional independence via factorization: if `P(a, b, c) = f(a, c) * g(b, c)` with
    `f, g ≥ 0`, then `I(A; B | C) = 0`. -/
lemma condMutualInfo_eq_zero_of_factor (P : ProbDist (α × β × γ))
    (f : α → γ → ℝ) (g : β → γ → ℝ)
    (hf : ∀ a c, 0 ≤ f a c) (hg : ∀ b c, 0 ≤ g b c)
    (hfac : ∀ a b c, P.pmf (a, b, c) = f a c * g b c) :
    condMutualInfo P = 0 := by
  rw [condMutualInfo_eq_zero_iff]
  refine probDist_ext fun ⟨a, b, c⟩ => ?_
  have hPxz : (P.map fun t => (t.1, t.2.2)).pmf (a, c) = f a c * ∑ b' : β, g b' c := by
    classical
    simp only [ProbDist.map]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · rw [Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_eq_single c]
      · simp [hfac]
      · intro c' _ hne; simp [Prod.mk.injEq, hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro a' _ hne
      rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hPyz : (P.map fun t => (t.2.1, t.2.2)).pmf (b, c) = (∑ a' : α, f a' c) * g b c := by
    classical
    simp only [ProbDist.map]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single c]
      · simp [hfac]
      · intro c' _ hne; simp [Prod.mk.injEq, hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro b' _ hne
      exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hPz : (P.map fun t => t.2.2).pmf c = (∑ a' : α, f a' c) * (∑ b' : β, g b' c) := by
    classical
    simp only [ProbDist.map]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_eq_single c]
    · simp [hfac]
    · intro c' _ hne; simp [hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  unfold condIndepDist
  dsimp only
  split_ifs with hcz
  · rw [hPz, mul_eq_zero] at hcz
    rcases hcz with hfa | hgb
    · have hfa0 : f a c = 0 := by
        have hle := Finset.single_le_sum (fun a' _ => hf a' c) (Finset.mem_univ a)
        linarith [hf a c]
      rw [hfac, hfa0, zero_mul]
    · have hgb0 : g b c = 0 := by
        have hle := Finset.single_le_sum (fun b' _ => hg b' c) (Finset.mem_univ b)
        linarith [hg b c]
      rw [hfac, hgb0, mul_zero]
  · rw [hfac, hPxz, hPyz, hPz]
    rw [hPz] at hcz
    rw [eq_div_iff hcz]
    ring

lemma condMutualInfo_map_congr {Ω₁ Ω₂ α₁ β₁ γ₁ α₂ β₂ γ₂ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype α₁] [Fintype β₁] [Fintype γ₁]
    [Fintype α₂] [Fintype β₂] [Fintype γ₂]
    (J : ProbDist Ω₁) (e : Ω₁ → Ω₂)
    (f₁ : Ω₁ → α₁) (g₁ : Ω₁ → β₁) (h₁ : Ω₁ → γ₁)
    (f₂ : Ω₂ → α₂) (g₂ : Ω₂ → β₂) (h₂ : Ω₂ → γ₂)
    (hf : ∀ t₁ t₂, f₁ t₁ = f₁ t₂ ↔ f₂ (e t₁) = f₂ (e t₂))
    (hg : ∀ t₁ t₂, g₁ t₁ = g₁ t₂ ↔ g₂ (e t₁) = g₂ (e t₂))
    (hh : ∀ t₁ t₂, h₁ t₁ = h₁ t₂ ↔ h₂ (e t₁) = h₂ (e t₂)) :
    condMutualInfo ((J.map e).map fun t => (f₂ t, g₂ t, h₂ t)) =
    condMutualInfo (J.map fun t => (f₁ t, g₁ t, h₁ t)) := by
  rw [map_comp_probDist]
  unfold condMutualInfo
  simp only [map_comp_probDist, Function.comp_def]
  rw [shannonEntropy_map_eq_of_iff J (fun t => (f₂ (e t), h₂ (e t))) (fun t => (f₁ t, h₁ t))
      (fun t₁ t₂ => by simp only [Prod.mk.injEq, hf, hh]),
    shannonEntropy_map_eq_of_iff J (fun t => (g₂ (e t), h₂ (e t))) (fun t => (g₁ t, h₁ t))
      (fun t₁ t₂ => by simp only [Prod.mk.injEq, hg, hh]),
    shannonEntropy_map_eq_of_iff J (fun t => (f₂ (e t), g₂ (e t), h₂ (e t)))
      (fun t => (f₁ t, g₁ t, h₁ t))
      (fun t₁ t₂ => by simp only [Prod.mk.injEq, hf, hg, hh]),
    shannonEntropy_map_eq_of_iff J (fun t => h₂ (e t)) (fun t => h₁ t)
      (fun t₁ t₂ => (hh t₁ t₂).symm)]

end EntropyHelpers

/-! ### 2. Chong–Motani (2011) Theorem 2 Definitions -/

section ChongMotaniDefinitions

variable {X Xr Y Yr : Type*} [Fintype X] [Fintype Xr] [Fintype Y] [Fintype Yr]

/-- Joint distribution for Chong–Motani (2011) Theorem 2 in El Gamal–Gohari–Nair form (7)
    on tuples `t = (s, u, x, x_r, y, y_r, v)`:
    `p(s) p(u | s) p(x | s, u) p(x_r | s) W(y, y_r | x, x_r) p(v | s, u, x_r, y_r)`. -/
noncomputable def chongMotaniJoint {S U V : Type*}
    [Fintype S] [Fintype U] [Fintype V]
    (W : RelayChannel X Xr Y Yr) (pS : ProbDist S) (pU : DMC S U)
    (pX : DMC (S × U) X) (pXr : DMC S Xr) (pV : DMC (S × U × Xr × Yr) V) :
    ProbDist (S × U × X × Xr × Y × Yr × V) where
  pmf t :=
    pS.pmf t.1 * pU.trans t.1 t.2.1 * pX.trans (t.1, t.2.1) t.2.2.1 *
      pXr.trans t.1 t.2.2.2.1 *
      W.trans (t.2.2.1, t.2.2.2.1) (t.2.2.2.2.1, t.2.2.2.2.2.1) *
      pV.trans (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2.2.1) t.2.2.2.2.2.2
  nonneg t := by
    have := pS.nonneg t.1
    have := pU.nonneg t.1 t.2.1
    have := pX.nonneg (t.1, t.2.1) t.2.2.1
    have := pXr.nonneg t.1 t.2.2.2.1
    have := W.nonneg (t.2.2.1, t.2.2.2.1) (t.2.2.2.2.1, t.2.2.2.2.2.1)
    have := pV.nonneg (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2.2.1) t.2.2.2.2.2.2
    positivity
  sum_one := by
    have hW : ∀ x xr, ∑ y : Y, ∑ yr : Yr, W.trans (x, xr) (y, yr) = 1 := fun x xr => by
      rw [← Fintype.sum_prod_type]; exact W.sum_one (x, xr)
    simp only [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, pV.sum_one, mul_one]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hW, mul_one]
    simp only [← Finset.mul_sum, pXr.sum_one, mul_one, pX.sum_one, pU.sum_one]
    exact pS.sum_one

/-- Chong–Motani (2011) Theorem 2 rate `min(c₁, c₂, c₃)` in EGN form (7) of a joint law
    on `(s, u, x, x_r, y, y_r, v)`:
    * `c₁ = I(X, X_r; Y) - I(Y_r; V | S, U, X, X_r, Y)`,
    * `c₂ = I(X; V, Y | S, U, X_r) + I(U; Y_r | S, X_r)`,
    * `c₃ = I(X; Y | S, U, X_r) + I(U; Y_r | S, X_r) + I(X_r; Y | S, U) - I(Y_r; V | S, U, X, X_r, Y)`. -/
noncomputable def chongMotaniMinRate {S U V : Type*}
    [Fintype S] [Fintype U] [Fintype V]
    (J : ProbDist (S × U × X × Xr × Y × Yr × V)) : ℝ :=
  -- t = (s, u, x, xr, y, yr, v)
  let c₁ := mutualInfo (J.map fun t => ((t.2.2.1, t.2.2.2.1), t.2.2.2.2.1)) -
      condMutualInfo (J.map fun t =>
        (t.2.2.2.2.2.1, t.2.2.2.2.2.2,
          (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1)))
  let c₂ := condMutualInfo (J.map fun t =>
        (t.2.2.1, (t.2.2.2.2.2.2, t.2.2.2.2.1), (t.1, t.2.1, t.2.2.2.1))) +
      condMutualInfo (J.map fun t =>
        (t.2.1, t.2.2.2.2.2.1, (t.1, t.2.2.2.1)))
  let c₃ := condMutualInfo (J.map fun t =>
        (t.2.2.1, t.2.2.2.2.1, (t.1, t.2.1, t.2.2.2.1))) +
      condMutualInfo (J.map fun t =>
        (t.2.1, t.2.2.2.2.2.1, (t.1, t.2.2.2.1))) +
      condMutualInfo (J.map fun t =>
        (t.2.2.2.1, t.2.2.2.2.1, (t.1, t.2.1))) -
      condMutualInfo (J.map fun t =>
        (t.2.2.2.2.2.1, t.2.2.2.2.2.2,
          (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1)))
  min c₁ (min c₂ c₃)

/-- Chong–Motani (2011) Theorem 2 achievable rate (EGN form (7)) of a DM relay channel `W`,
    supremized over all finite auxiliary alphabets `(Fin kS, Fin kU, Fin kV)` and all kernels
    with the prescribed Markov structure. -/
noncomputable def chongMotaniRate (W : RelayChannel X Xr Y Yr) : ℝ :=
  sSup { r : ℝ | ∃ (kS kU kV : ℕ) (pS : ProbDist (Fin kS)) (pU : DMC (Fin kS) (Fin kU))
    (pX : DMC (Fin kS × Fin kU) X) (pXr : DMC (Fin kS) Xr)
    (pV : DMC (Fin kS × Fin kU × Xr × Yr) (Fin kV)),
    r = chongMotaniMinRate (chongMotaniJoint W pS pU pX pXr pV) }

/-- Original Chong–Motani (2011, Theorem 2) rate `min(c₁', c₂', c₃')` on a `thm7Joint` law
    `t = (q, w, u, x, x_r, y, y_r, v)`, differing from Cover–El Gamal Theorem 7 solely by
    conditioning `I(X_r; Y | U, W, Q)` on `U` in `c₃'`. -/
noncomputable def chongMotaniOrigMinRate {Q Wc U V : Type*}
    [Fintype Q] [Fintype Wc] [Fintype U] [Fintype V]
    (J : ProbDist (Q × Wc × U × X × Xr × Y × Yr × V)) : ℝ :=
  -- t = (q, w, u, x, xr, y, yr, v)
  let c₁ := condMutualInfo (J.map fun t =>
        ((t.2.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1, t.1)) -
      condMutualInfo (J.map fun t =>
        (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2,
          (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1)))
  let c₂ := condMutualInfo (J.map fun t =>
        (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) +
      condMutualInfo (J.map fun t =>
        (t.2.2.1, t.2.2.2.2.2.2.1, (t.2.1, t.2.2.2.2.1, t.1)))
  let c₃ := c₂ +
      condMutualInfo (J.map fun t => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.2.1, t.2.1, t.1))) -
      condMutualInfo (J.map fun t =>
        (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1)))
  min c₁ (min c₂ c₃)

/-- Original Chong–Motani (2011, Theorem 2) rate of a DM relay channel `W`. -/
noncomputable def chongMotaniOrigRate (W : RelayChannel X Xr Y Yr) : ℝ :=
  sSup { r : ℝ | ∃ (kQ kW kU kV : ℕ) (pQ : ProbDist (Fin kQ)) (pW : DMC (Fin kQ) (Fin kW))
    (pU : DMC (Fin kW × Fin kQ) (Fin kU)) (pX : DMC (Fin kU × Fin kQ) X)
    (pXr : DMC (Fin kW × Fin kQ) Xr) (pV : DMC (Fin kU × Xr × Yr × Fin kQ) (Fin kV)),
    r = chongMotaniOrigMinRate (thm7Joint W pQ pW pU pX pXr pV) }

/-! ### 3. Boundedness of `chongMotaniRate` and `chongMotaniOrigRate` -/

lemma chongMotaniMinRate_le_log2_card [Nonempty Y] {S U V : Type*}
    [Fintype S] [Fintype U] [Fintype V]
    (J : ProbDist (S × U × X × Xr × Y × Yr × V)) :
    chongMotaniMinRate J ≤ log2 (Fintype.card Y : ℝ) := by
  unfold chongMotaniMinRate
  dsimp only
  refine le_trans (min_le_left _ _) ?_
  have hpen : 0 ≤ condMutualInfo (J.map fun t =>
      (t.2.2.2.2.2.1, t.2.2.2.2.2.2, (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1))) :=
    condMutualInfo_nonneg _
  have hmi : mutualInfo (J.map fun t => ((t.2.2.1, t.2.2.2.1), t.2.2.2.2.1)) ≤
      log2 (Fintype.card Y : ℝ) := by
    rw [mutualInfo_eq_shannonEntropy_sub_cEnt]
    have hce : 0 ≤ cEnt J (fun t => t.2.2.2.2.1) (fun t => (t.2.2.1, t.2.2.2.1)) :=
      cEnt_nonneg _ _ _
    have hent : shannonEntropy (J.map fun t => t.2.2.2.2.1) ≤ log2 (Fintype.card Y : ℝ) :=
      shannonEntropy_le_log2_card _
    linarith
  linarith

lemma chongMotaniRate_bddAbove (W : RelayChannel X Xr Y Yr) :
    BddAbove { r : ℝ | ∃ (kS kU kV : ℕ) (pS : ProbDist (Fin kS)) (pU : DMC (Fin kS) (Fin kU))
      (pX : DMC (Fin kS × Fin kU) X) (pXr : DMC (Fin kS) Xr)
      (pV : DMC (Fin kS × Fin kU × Xr × Yr) (Fin kV)),
      r = chongMotaniMinRate (chongMotaniJoint W pS pU pX pXr pV) } := by
  by_cases hY : Nonempty Y
  · refine ⟨log2 (Fintype.card Y : ℝ), ?_⟩
    rintro r ⟨kS, kU, kV, pS, pU, pX, pXr, pV, rfl⟩
    exact chongMotaniMinRate_le_log2_card _
  · refine ⟨0, ?_⟩
    rintro r ⟨kS, kU, kV, pS, pU, pX, pXr, pV, rfl⟩
    have hJ := (chongMotaniJoint W pS pU pX pXr pV).sum_one
    have hempty : IsEmpty (Fin kS × Fin kU × X × Xr × Y × Yr × Fin kV) :=
      ⟨fun t => hY ⟨t.2.2.2.2.1⟩⟩
    simp at hJ

lemma chongMotaniOrigMinRate_le_log2_card [Nonempty Y] {Q Wc U V : Type*}
    [Fintype Q] [Fintype Wc] [Fintype U] [Fintype V]
    (J : ProbDist (Q × Wc × U × X × Xr × Y × Yr × V)) :
    chongMotaniOrigMinRate J ≤ log2 (Fintype.card Y : ℝ) := by
  unfold chongMotaniOrigMinRate
  dsimp only
  refine le_trans (min_le_left _ _) ?_
  have hpen : 0 ≤ condMutualInfo (J.map fun t =>
      (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2,
        (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) :=
    condMutualInfo_nonneg _
  have hmi : condMutualInfo (J.map fun t => ((t.2.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1, t.1)) ≤
      log2 (Fintype.card Y : ℝ) := by
    change cMI J (fun t => (t.2.2.2.1, t.2.2.2.2.1)) (fun t => t.2.2.2.2.2.1) (fun t => t.1) ≤ _
    rw [cMI_eq_cEnt_sub]
    have h1 := cEnt_le_log2_card J (fun t => t.2.2.2.2.2.1) (fun t => t.1)
    have h2 := cEnt_nonneg J (fun t => t.2.2.2.2.2.1) (fun t => ((t.2.2.2.1, t.2.2.2.2.1), t.1))
    linarith
  linarith

lemma chongMotaniOrigRate_bddAbove (W : RelayChannel X Xr Y Yr) :
    BddAbove { r : ℝ | ∃ (kQ kW kU kV : ℕ) (pQ : ProbDist (Fin kQ)) (pW : DMC (Fin kQ) (Fin kW))
      (pU : DMC (Fin kW × Fin kQ) (Fin kU)) (pX : DMC (Fin kU × Fin kQ) X)
      (pXr : DMC (Fin kW × Fin kQ) Xr) (pV : DMC (Fin kU × Xr × Yr × Fin kQ) (Fin kV)),
      r = chongMotaniOrigMinRate (thm7Joint W pQ pW pU pX pXr pV) } := by
  by_cases hY : Nonempty Y
  · refine ⟨log2 (Fintype.card Y : ℝ), ?_⟩
    rintro r ⟨kQ, kW, kU, kV, pQ, pW, pU, pX, pXr, pV, rfl⟩
    exact chongMotaniOrigMinRate_le_log2_card _
  · refine ⟨0, ?_⟩
    rintro r ⟨kQ, kW, kU, kV, pQ, pW, pU, pX, pXr, pV, rfl⟩
    have hJ := (thm7Joint W pQ pW pU pX pXr pV).sum_one
    have hempty : IsEmpty (Fin kQ × Fin kW × Fin kU × X × Xr × Y × Yr × Fin kV) :=
      ⟨fun t => hY ⟨t.2.2.2.2.2.1⟩⟩
    simp at hJ

/-- Equivalence-invariance of `chongMotaniMinRate` when changing auxiliary alphabets `S, U, V`. -/
lemma chongMotaniMinRate_reindex {S S' U U' V V' : Type*}
    [Fintype S] [Fintype S'] [Fintype U] [Fintype U'] [Fintype V] [Fintype V']
    (eS : S ≃ S') (eU : U ≃ U') (eV : V ≃ V')
    (W : RelayChannel X Xr Y Yr) (pS : ProbDist S) (pU : DMC S U)
    (pX : DMC (S × U) X) (pXr : DMC S Xr) (pV : DMC (S × U × Xr × Yr) V) :
    chongMotaniMinRate (chongMotaniJoint W pS pU pX pXr pV) =
      chongMotaniMinRate (chongMotaniJoint W
        (pS.map eS)
        ⟨fun s' u' => pU.trans (eS.symm s') (eU.symm u'),
         fun _ _ => pU.nonneg _ _,
         fun _ => (Fintype.sum_equiv eU.symm _ _ fun _ => rfl).trans (pU.sum_one _)⟩
        ⟨fun su' x => pX.trans (eS.symm su'.1, eU.symm su'.2) x,
         fun _ _ => pX.nonneg _ _,
         fun _ => pX.sum_one _⟩
        ⟨fun s' xr => pXr.trans (eS.symm s') xr,
         fun _ _ => pXr.nonneg _ _,
         fun _ => pXr.sum_one _⟩
        ⟨fun t v' => pV.trans (eS.symm t.1, eU.symm t.2.1, t.2.2.1, t.2.2.2) (eV.symm v'),
         fun _ _ => pV.nonneg _ _,
         fun _ => (Fintype.sum_equiv eV.symm _ _ fun _ => rfl).trans (pV.sum_one _)⟩) := by
  let e : (S × U × X × Xr × Y × Yr × V) ≃ (S' × U' × X × Xr × Y × Yr × V') :=
    Equiv.prodCongr eS (Equiv.prodCongr eU (Equiv.prodCongr (Equiv.refl X)
      (Equiv.prodCongr (Equiv.refl Xr) (Equiv.prodCongr (Equiv.refl Y)
        (Equiv.prodCongr (Equiv.refl Yr) eV)))))
  let J := chongMotaniJoint W pS pU pX pXr pV
  let J' := chongMotaniJoint W
    (pS.map eS)
    ⟨fun s' u' => pU.trans (eS.symm s') (eU.symm u'),
     fun _ _ => pU.nonneg _ _,
     fun s' => (Fintype.sum_equiv eU.symm _ _ fun _ => rfl).trans (pU.sum_one _)⟩
    ⟨fun su' x => pX.trans (eS.symm su'.1, eU.symm su'.2) x,
     fun _ _ => pX.nonneg _ _,
     fun _ => pX.sum_one _⟩
    ⟨fun s' xr => pXr.trans (eS.symm s') xr,
     fun _ _ => pXr.nonneg _ _,
     fun _ => pXr.sum_one _⟩
    ⟨fun t v' => pV.trans (eS.symm t.1, eU.symm t.2.1, t.2.2.1, t.2.2.2) (eV.symm v'),
     fun _ _ => pV.nonneg _ _,
     fun t => (Fintype.sum_equiv eV.symm _ _ fun _ => rfl).trans (pV.sum_one _)⟩
  have hJ' : J' = J.map e := by
    classical
    refine probDist_ext fun ⟨s', u', x, xr, y, yr, v'⟩ => ?_
    have hpS : (pS.map eS).pmf s' = pS.pmf (eS.symm s') := by
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single (eS.symm s')]
      · simp
      · intro s _ hne
        have : eS s ≠ s' := fun h => hne (eS.symm_apply_eq.mpr h.symm).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmap : (J.map e).pmf (s', u', x, xr, y, yr, v') =
        J.pmf (eS.symm s', eU.symm u', x, xr, y, yr, eV.symm v') := by
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single (eS.symm s', eU.symm u', x, xr, y, yr, eV.symm v')]
      · simp [e]
      · intro t _ hne
        have : e t ≠ (s', u', x, xr, y, yr, v') := fun h =>
          hne (e.eq_symm_apply.mpr h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmap]
    simp only [J', J, chongMotaniJoint, hpS]
  change chongMotaniMinRate J = chongMotaniMinRate J'
  rw [hJ']
  unfold chongMotaniMinRate
  dsimp only
  have hmi : mutualInfo ((J.map e).map fun t => ((t.2.2.1, t.2.2.2.1), t.2.2.2.2.1)) =
      mutualInfo (J.map fun t => ((t.2.2.1, t.2.2.2.1), t.2.2.2.2.1)) := by
    rw [map_comp_probDist]; rfl
  rw [hmi,
    condMutualInfo_map_congr J e
      (fun t => t.2.2.2.2.2.1) (fun t => t.2.2.2.2.2.2)
      (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1))
      (fun t => t.2.2.2.2.2.1) (fun t => t.2.2.2.2.2.2)
      (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1))
      (fun _ _ => Iff.rfl) (fun _ _ => by simp [e]) (fun _ _ => by simp [e]),
    condMutualInfo_map_congr J e
      (fun t => t.2.2.1) (fun t => (t.2.2.2.2.2.2, t.2.2.2.2.1))
      (fun t => (t.1, t.2.1, t.2.2.2.1))
      (fun t => t.2.2.1) (fun t => (t.2.2.2.2.2.2, t.2.2.2.2.1))
      (fun t => (t.1, t.2.1, t.2.2.2.1))
      (fun _ _ => Iff.rfl) (fun _ _ => by simp [e]) (fun _ _ => by simp [e]),
    condMutualInfo_map_congr J e
      (fun t => t.2.1) (fun t => t.2.2.2.2.2.1) (fun t => (t.1, t.2.2.2.1))
      (fun t => t.2.1) (fun t => t.2.2.2.2.2.1) (fun t => (t.1, t.2.2.2.1))
      (fun _ _ => by simp [e]) (fun _ _ => Iff.rfl) (fun _ _ => by simp [e]),
    condMutualInfo_map_congr J e
      (fun t => t.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1, t.2.2.2.1))
      (fun t => t.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1, t.2.2.2.1))
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => by simp [e]),
    condMutualInfo_map_congr J e
      (fun t => t.2.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1))
      (fun t => t.2.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1))
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => by simp [e])]

/-- Any finite-alphabet Chong–Motani joint law achieves at most `chongMotaniRate W`. -/
lemma chongMotaniMinRate_le_chongMotaniRate {S U V : Type*}
    [Fintype S] [Fintype U] [Fintype V]
    (W : RelayChannel X Xr Y Yr) (pS : ProbDist S) (pU : DMC S U)
    (pX : DMC (S × U) X) (pXr : DMC S Xr) (pV : DMC (S × U × Xr × Yr) V) :
    chongMotaniMinRate (chongMotaniJoint W pS pU pX pXr pV) ≤ chongMotaniRate W := by
  let eS := Fintype.equivFin S
  let eU := Fintype.equivFin U
  let eV := Fintype.equivFin V
  rw [chongMotaniMinRate_reindex eS eU eV W pS pU pX pXr pV]
  exact le_csSup (chongMotaniRate_bddAbove W)
    ⟨Fintype.card S, Fintype.card U, Fintype.card V, _, _, _, _, _, rfl⟩

/-! ### 4. Equivalence of Original CM11 Theorem 2 and EGN Form (7) -/

/-- On any `thm7Joint` law, `thm7MinRate J ≤ chongMotaniOrigMinRate J` because
    `X_r ⊥ U | (W, Q)` implies `I(X_r; Y | W, Q) ≤ I(X_r; Y | U, W, Q)`. -/
lemma thm7MinRate_le_chongMotaniOrigMinRate {Q Wc U V : Type*}
    [Fintype Q] [Fintype Wc] [Fintype U] [Fintype V]
    (W : RelayChannel X Xr Y Yr) (pQ : ProbDist Q) (pW : DMC Q Wc) (pU : DMC (Wc × Q) U)
    (pX : DMC (U × Q) X) (pXr : DMC (Wc × Q) Xr) (pV : DMC (U × Xr × Yr × Q) V) :
    thm7MinRate (thm7Joint W pQ pW pU pX pXr pV) ≤
      chongMotaniOrigMinRate (thm7Joint W pQ pW pU pX pXr pV) := by
  set J := thm7Joint W pQ pW pU pX pXr pV
  unfold thm7MinRate chongMotaniOrigMinRate
  dsimp only
  have hXrU_indep : condMutualInfo (J.map fun t => (t.2.2.2.2.1, t.2.2.1, (t.2.1, t.1))) = 0 := by
    refine condMutualInfo_eq_zero_of_factor _
      (fun xr wq => pXr.trans wq xr)
      (fun u wq => pQ.pmf wq.2 * pW.trans wq.2 wq.1 * pU.trans wq u)
      (fun _ _ => pXr.nonneg _ _)
      (fun _ _ => mul_nonneg (mul_nonneg (pQ.nonneg _) (pW.nonneg _ _)) (pU.nonneg _ _)) ?_
    intro xr u ⟨w, q⟩
    classical
    simp only [ProbDist.map, J, thm7Joint, Fintype.sum_prod_type]
    have hW : ∀ x xr', ∑ y : Y, ∑ yr : Yr, W.trans (x, xr') (y, yr) = 1 := fun x xr' => by
      rw [← Fintype.sum_prod_type]; exact W.sum_one (x, xr')
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single w]
      · rw [Finset.sum_eq_single u]
        · trans ∑ x : X, pQ.pmf q * pW.trans q w * pU.trans (w, q) u * pX.trans (u, q) x *
              pXr.trans (w, q) xr
          · refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single xr]
            · simp only [↓reduceIte]
              simp only [← Finset.mul_sum, pV.sum_one, mul_one, hW]
            · intro xr' _ hne
              exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp_rw [show ∀ x, pQ.pmf q * pW.trans q w * pU.trans (w, q) u * pX.trans (u, q) x *
                pXr.trans (w, q) xr =
                (pXr.trans (w, q) xr * (pQ.pmf q * pW.trans q w * pU.trans (w, q) u)) *
                pX.trans (u, q) x by intro x; ring]
            rw [← Finset.mul_sum, pX.sum_one, mul_one]
        · intro u' _ hne
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro w' _ hne
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro q' _ hne
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hH_eq : cEnt J (fun t => t.2.2.2.2.1) (fun t => (t.2.2.1, t.2.1, t.1)) =
      cEnt J (fun t => t.2.2.2.2.1) (fun t => (t.2.1, t.1)) := by
    have h0 : cMI J (fun t => t.2.2.2.2.1) (fun t => t.2.2.1) (fun t => (t.2.1, t.1)) = 0 :=
      hXrU_indep
    rw [cMI_eq_cEnt_sub_left] at h0
    have hreord : cEnt J (fun t => t.2.2.2.2.1) (fun t => (t.2.2.1, (t.2.1, t.1))) =
        cEnt J (fun t => t.2.2.2.2.1) (fun t => (t.2.2.1, t.2.1, t.1)) :=
      cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]
    linarith
  have hH_drop : cEnt J (fun t => t.2.2.2.2.1) (fun t => (t.2.2.2.2.2.1, t.2.2.1, t.2.1, t.1)) ≤
      cEnt J (fun t => t.2.2.2.2.1) (fun t => (t.2.2.2.2.2.1, t.2.1, t.1)) := by
    have h1 := cEnt_le_cEnt_drop J (fun t => t.2.2.2.2.1) (fun t => t.2.2.1)
      (fun t => (t.2.2.2.2.2.1, t.2.1, t.1))
    have h2 : cEnt J (fun t => t.2.2.2.2.1) (fun t => (t.2.2.1, (t.2.2.2.2.2.1, t.2.1, t.1))) =
        cEnt J (fun t => t.2.2.2.2.1) (fun t => (t.2.2.2.2.2.1, t.2.2.1, t.2.1, t.1)) :=
      cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    linarith
  have hI_le : condMutualInfo (J.map fun t => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.1, t.1))) ≤
      condMutualInfo (J.map fun t => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.2.1, t.2.1, t.1))) := by
    change cMI J (fun t => t.2.2.2.2.1) (fun t => t.2.2.2.2.2.1) (fun t => (t.2.1, t.1)) ≤
      cMI J (fun t => t.2.2.2.2.1) (fun t => t.2.2.2.2.2.1) (fun t => (t.2.2.1, t.2.1, t.1))
    rw [cMI_eq_cEnt_sub_left, cMI_eq_cEnt_sub_left]
    have h3 : cEnt J (fun t => t.2.2.2.2.1) (fun t => (t.2.2.2.2.2.1, (t.2.1, t.1))) =
        cEnt J (fun t => t.2.2.2.2.1) (fun t => (t.2.2.2.2.2.1, t.2.1, t.1)) :=
      cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]
    have h4 : cEnt J (fun t => t.2.2.2.2.1) (fun t => (t.2.2.2.2.2.1, (t.2.2.1, t.2.1, t.1))) =
        cEnt J (fun t => t.2.2.2.2.1) (fun t => (t.2.2.2.2.2.1, t.2.2.1, t.2.1, t.1)) :=
      cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]
    linarith
  exact min_le_min le_rfl (min_le_min le_rfl (by linarith))

private lemma cEnt_drop_of_cMI_zero {Ω W Z C α₁ β₁ : Type*}
    [Fintype Ω] [Fintype W] [Fintype Z] [Fintype C] [Fintype α₁] [Fintype β₁]
    (J : ProbDist Ω) (w : Ω → W) (z : Ω → Z) (c : Ω → C)
    (hM : cMI J w z c = 0) (f : Z → α₁) (g : Z → β₁) :
    cEnt J (fun t => f (z t)) (fun t => (w t, g (z t), c t)) =
    cEnt J (fun t => f (z t)) (fun t => (g (z t), c t)) := by
  have h_fg : cMI J w (fun t => (f (z t), g (z t))) c = 0 := by
    have hge := cMI_nonneg J w (fun t => (f (z t), g (z t))) c
    have hle : cMI J w (fun t => (f (z t), g (z t))) c ≤ cMI J w z c := by
      rw [cMI_eq_cEnt_sub_left, cMI_eq_cEnt_sub_left]
      have hdrop : cEnt J w (fun t => (z t, c t)) ≤
          cEnt J w (fun t => ((f (z t), g (z t)), c t)) := by
        have h1 := cEnt_le_cEnt_drop J w z (fun t => ((f (z t), g (z t)), c t))
        have h2 : cEnt J w (fun t => (z t, ((f (z t), g (z t)), c t))) =
            cEnt J w (fun t => (z t, c t)) :=
          cEnt_congr_cond J _ _ _ fun t₁ t₂ => by
            simp only [Prod.mk.injEq]
            exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨congrArg f h.1, congrArg g h.1⟩, h.2⟩⟩
        linarith
      linarith
    linarith
  have h_chain : cMI J w (fun t => (f (z t), g (z t))) c =
      cMI J w (fun t => g (z t)) c +
      cMI J w (fun t => f (z t)) (fun t => (g (z t), c t)) := by
    rw [cMI_eq_cEnt_sub, cMI_eq_cEnt_sub, cMI_eq_cEnt_sub]
    rw [cEnt_congr_left J (fun t => (f (z t), g (z t))) (fun t => (g (z t), f (z t))) c
        (fun _ _ => by simp only [Prod.mk.injEq]; tauto),
      cEnt_chain J (fun t => g (z t)) (fun t => f (z t)) c,
      cEnt_congr_left J (fun t => (f (z t), g (z t))) (fun t => (g (z t), f (z t)))
        (fun t => (w t, c t)) (fun _ _ => by simp only [Prod.mk.injEq]; tauto),
      cEnt_chain J (fun t => g (z t)) (fun t => f (z t)) (fun t => (w t, c t)),
      cEnt_congr_cond J (fun t => f (z t)) (fun t => (g (z t), (w t, c t)))
        (fun t => (w t, (g (z t), c t))) (fun _ _ => by simp only [Prod.mk.injEq]; tauto)]
    ring
  have h0 : cMI J w (fun t => f (z t)) (fun t => (g (z t), c t)) = 0 := by
    have ha := cMI_nonneg J w (fun t => g (z t)) c
    have hb := cMI_nonneg J w (fun t => f (z t)) (fun t => (g (z t), c t))
    linarith
  rw [cMI_eq_cEnt_sub] at h0
  have hre : cEnt J (fun t => f (z t)) (fun t => (w t, (g (z t), c t))) =
      cEnt J (fun t => f (z t)) (fun t => (w t, g (z t), c t)) :=
    cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]
  linarith

/-- Embedding of any original Chong–Motani (2011) Theorem 2 joint law into EGN form (7)
    by setting `S = Q × Wc`: gives `c₁' ≤ c₁`, `c₂' = c₂`, `c₃' = c₃`. -/
lemma chongMotaniOrigMinRate_le_chongMotaniRate {Q Wc U V : Type*}
    [Fintype Q] [Fintype Wc] [Fintype U] [Fintype V]
    (W : RelayChannel X Xr Y Yr) (pQ : ProbDist Q) (pW : DMC Q Wc) (pU : DMC (Wc × Q) U)
    (pX : DMC (U × Q) X) (pXr : DMC (Wc × Q) Xr) (pV : DMC (U × Xr × Yr × Q) V) :
    chongMotaniOrigMinRate (thm7Joint W pQ pW pU pX pXr pV) ≤ chongMotaniRate W := by
  set J := thm7Joint W pQ pW pU pX pXr pV
  let pS : ProbDist (Q × Wc) := pW.joint pQ
  let pU' : DMC (Q × Wc) U :=
    ⟨fun s u => pU.trans (s.2, s.1) u, fun _ _ => pU.nonneg _ _, fun _ => pU.sum_one _⟩
  let pX' : DMC ((Q × Wc) × U) X :=
    ⟨fun su x => pX.trans (su.2, su.1.1) x, fun _ _ => pX.nonneg _ _, fun _ => pX.sum_one _⟩
  let pXr' : DMC (Q × Wc) Xr :=
    ⟨fun s xr => pXr.trans (s.2, s.1) xr, fun _ _ => pXr.nonneg _ _, fun _ => pXr.sum_one _⟩
  let pV' : DMC ((Q × Wc) × U × Xr × Yr) V :=
    ⟨fun t v => pV.trans (t.2.1, t.2.2.1, t.2.2.2, t.1.1) v,
     fun _ _ => pV.nonneg _ _, fun _ => pV.sum_one _⟩
  let J' := chongMotaniJoint W pS pU' pX' pXr' pV'
  let reassoc : (Q × Wc × U × X × Xr × Y × Yr × V) ≃ ((Q × Wc) × U × X × Xr × Y × Yr × V) :=
    { toFun := fun t => ((t.1, t.2.1), t.2.2.1, t.2.2.2.1, t.2.2.2.2.1,
        t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2)
      invFun := fun t => (t.1.1, t.1.2, t.2.1, t.2.2.1, t.2.2.2.1,
        t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hJ'eq : J' = J.map reassoc := by
    classical
    refine probDist_ext fun ⟨⟨q, w⟩, u, x, xr, y, yr, v⟩ => ?_
    simp only [ProbDist.map]
    rw [Finset.sum_eq_single (q, w, u, x, xr, y, yr, v)]
    · simp only [reassoc, Equiv.coe_fn_mk, ↓reduceIte]
      simp only [J', J, chongMotaniJoint, thm7Joint, pS, DMC.joint, pU', pX', pXr', pV']
    · intro t _ hne
      have : reassoc t ≠ ((q, w), u, x, xr, y, yr, v) := fun h =>
        hne (by simpa [reassoc] using congrArg reassoc.symm h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine le_trans ?_ (chongMotaniMinRate_le_chongMotaniRate W pS pU' pX' pXr' pV')
  change chongMotaniOrigMinRate J ≤ chongMotaniMinRate J'
  rw [hJ'eq]
  -- Markov 1: `Q ⊥ Y | (X, Xr)`.
  have hM1 : condMutualInfo (J.map fun t => (t.1, t.2.2.2.2.2.1, (t.2.2.2.1, t.2.2.2.2.1))) = 0 := by
    refine condMutualInfo_eq_zero_of_factor _
      (fun q xxr => ∑ w : Wc, ∑ u : U, pQ.pmf q * pW.trans q w * pU.trans (w, q) u *
        pX.trans (u, q) xxr.1 * pXr.trans (w, q) xxr.2)
      (fun y xxr => ∑ yr : Yr, W.trans xxr (y, yr))
      (fun q xxr => Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun u _ => by
        have := pQ.nonneg q; have := pW.nonneg q w; have := pU.nonneg (w, q) u
        have := pX.nonneg (u, q) xxr.1; have := pXr.nonneg (w, q) xxr.2; positivity)
      (fun y xxr => Finset.sum_nonneg fun yr _ => W.nonneg xxr (y, yr)) ?_
    intro q y ⟨x, xr⟩
    classical
    simp only [ProbDist.map, J, thm7Joint, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single xr]
        · rw [Finset.sum_eq_single y]
          · simp only [↓reduceIte, ← Finset.mul_sum, pV.sum_one, mul_one]
          · intro y' _ hne
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro xr' _ hne
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hne
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro q' _ hne
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Markov 2: `W ⊥ (X, Y, Yr, V) | (U, Xr, Q)`.
  have hM2 : cMI J (fun t => t.2.1)
      (fun t => (t.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2))
      (fun t => (t.2.2.1, t.2.2.2.2.1, t.1)) = 0 := by
    refine condMutualInfo_eq_zero_of_factor _
      (fun w uxq => pQ.pmf uxq.2.2 * pW.trans uxq.2.2 w * pU.trans (w, uxq.2.2) uxq.1 *
        pXr.trans (w, uxq.2.2) uxq.2.1)
      (fun z uxq => pX.trans (uxq.1, uxq.2.2) z.1 *
        W.trans (z.1, uxq.2.1) (z.2.1, z.2.2.1) *
        pV.trans (uxq.1, uxq.2.1, z.2.2.1, uxq.2.2) z.2.2.2)
      (fun w uxq => by
        have := pQ.nonneg uxq.2.2; have := pW.nonneg uxq.2.2 w
        have := pU.nonneg (w, uxq.2.2) uxq.1; have := pXr.nonneg (w, uxq.2.2) uxq.2.1; positivity)
      (fun z uxq => by
        have := pX.nonneg (uxq.1, uxq.2.2) z.1; have := W.nonneg (z.1, uxq.2.1) (z.2.1, z.2.2.1)
        have := pV.nonneg (uxq.1, uxq.2.1, z.2.2.1, uxq.2.2) z.2.2.2; positivity) ?_
    intro w ⟨x, y, yr, v⟩ ⟨u, xr, q⟩
    classical
    simp only [ProbDist.map, J, thm7Joint]
    rw [Finset.sum_eq_single (q, w, u, x, xr, y, yr, v)]
    · simp only [↓reduceIte]; ring
    · intro t _ hne
      have : (t.2.1, (t.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2),
          (t.2.2.1, t.2.2.2.2.1, t.1)) ≠ (w, (x, y, yr, v), (u, xr, q)) := fun h => by
        apply hne
        rcases t with ⟨q', w', u', x', xr', y', yr', v'⟩
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
        rfl
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Markov 3: `V ⊥ (X, Y) | (U, Xr, Yr, Q)`.
  have hM3 : condMutualInfo (J.map fun t =>
      (t.2.2.2.2.2.2.2, (t.2.2.2.1, t.2.2.2.2.2.1),
        (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) = 0 := by
    refine condMutualInfo_eq_zero_of_factor _
      (fun v c => pV.trans c v)
      (fun xy c => ∑ w : Wc, pQ.pmf c.2.2.2 * pW.trans c.2.2.2 w * pU.trans (w, c.2.2.2) c.1 *
        pX.trans (c.1, c.2.2.2) xy.1 * pXr.trans (w, c.2.2.2) c.2.1 *
        W.trans (xy.1, c.2.1) (xy.2, c.2.2.1))
      (fun v c => pV.nonneg c v)
      (fun xy c => Finset.sum_nonneg fun w _ => by
        have := pQ.nonneg c.2.2.2; have := pW.nonneg c.2.2.2 w
        have := pU.nonneg (w, c.2.2.2) c.1; have := pX.nonneg (c.1, c.2.2.2) xy.1
        have := pXr.nonneg (w, c.2.2.2) c.2.1; have := W.nonneg (xy.1, c.2.1) (xy.2, c.2.2.1)
        positivity) ?_
    intro v ⟨x, y⟩ ⟨u, xr, yr, q⟩
    classical
    simp only [ProbDist.map, J, thm7Joint, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single xr]
          · rw [Finset.sum_eq_single y]
            · rw [Finset.sum_eq_single yr]
              · rw [Finset.sum_eq_single v]
                · simp only [↓reduceIte]; ring
                · intro v' _ hne; simp [Prod.mk.injEq, hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro yr' _ hne
                exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro y' _ hne
              exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                simp [Prod.mk.injEq, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro xr' _ hne
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x' _ hne
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u' _ hne
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro q' _ hne
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hc1_mi : condMutualInfo (J.map fun t => ((t.2.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1, t.1)) ≤
      mutualInfo (J.map fun t => ((t.2.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1)) := by
    rw [mutualInfo_eq_shannonEntropy_sub_cEnt]
    change cMI J (fun t => (t.2.2.2.1, t.2.2.2.2.1)) (fun t => t.2.2.2.2.2.1) (fun t => t.1) ≤ _
    rw [cMI_eq_cEnt_sub]
    have h1 : cEnt J (fun t => t.2.2.2.2.2.1) (fun t => (t.1, (t.2.2.2.1, t.2.2.2.2.1))) =
        cEnt J (fun t => t.2.2.2.2.2.1) (fun t => (t.2.2.2.1, t.2.2.2.2.1)) := by
      have h0 : cMI J (fun t => t.1) (fun t => t.2.2.2.2.2.1) (fun t => (t.2.2.2.1, t.2.2.2.2.1)) = 0 := hM1
      rw [cMI_eq_cEnt_sub] at h0; linarith
    have h2 : cEnt J (fun t => t.2.2.2.2.2.1) (fun t => ((t.2.2.2.1, t.2.2.2.2.1), t.1)) =
        cEnt J (fun t => t.2.2.2.2.2.1) (fun t => (t.1, (t.2.2.2.1, t.2.2.2.2.1))) :=
      cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have h3 : cEnt J (fun t => t.2.2.2.2.2.1) (fun t => t.1) ≤
        shannonEntropy (J.map fun t => t.2.2.2.2.2.1) :=
      cEnt_le_shannonEntropy _ _ _
    linarith
  have hpen_eq :
      cMI J (fun t => t.2.2.2.2.2.2.1) (fun t => t.2.2.2.2.2.2.2)
        (fun t => ((t.1, t.2.1), t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1)) =
      cMI J (fun t => t.2.2.2.2.2.2.1) (fun t => t.2.2.2.2.2.2.2)
        (fun t => (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1)) := by
    rw [cMI_eq_cEnt_sub, cMI_eq_cEnt_sub]
    have ha := cEnt_drop_of_cMI_zero J _ _ _ hM2 (fun z => z.2.2.2) (fun z => (z.1, z.2.1))
    have hb := cEnt_drop_of_cMI_zero J _ _ _ hM2 (fun z => z.2.2.2) (fun z => (z.1, z.2.1, z.2.2.1))
    have h1 : cEnt J (fun t => t.2.2.2.2.2.2.2)
        (fun t => ((t.1, t.2.1), t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1)) =
        cEnt J (fun t => t.2.2.2.2.2.2.2)
        (fun t => (t.2.1, (t.2.2.2.1, t.2.2.2.2.2.1), t.2.2.1, t.2.2.2.2.1, t.1)) :=
      cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have h2 : cEnt J (fun t => t.2.2.2.2.2.2.2)
        (fun t => (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1)) =
        cEnt J (fun t => t.2.2.2.2.2.2.2)
        (fun t => ((t.2.2.2.1, t.2.2.2.2.2.1), t.2.2.1, t.2.2.2.2.1, t.1)) :=
      cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have h3 : cEnt J (fun t => t.2.2.2.2.2.2.2)
        (fun t => (t.2.2.2.2.2.2.1, ((t.1, t.2.1), t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1))) =
        cEnt J (fun t => t.2.2.2.2.2.2.2)
        (fun t => (t.2.1, (t.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1), t.2.2.1, t.2.2.2.2.1, t.1)) :=
      cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have h4 : cEnt J (fun t => t.2.2.2.2.2.2.2)
        (fun t => (t.2.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) =
        cEnt J (fun t => t.2.2.2.2.2.2.2)
        (fun t => ((t.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1), t.2.2.1, t.2.2.2.2.1, t.1)) :=
      cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    linarith
  have hc2_eq :
      cMI J (fun t => t.2.2.2.1) (fun t => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))
        (fun t => ((t.1, t.2.1), t.2.2.1, t.2.2.2.2.1)) =
      cMI J (fun t => t.2.2.2.1) (fun t => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))
        (fun t => (t.2.2.1, t.2.2.2.2.1, t.1)) := by
    rw [cMI_eq_cEnt_sub, cMI_eq_cEnt_sub]
    have ha := cEnt_drop_of_cMI_zero J _ _ _ hM2 (fun z => (z.2.2.2, z.2.1)) (fun _ => ())
    have hb := cEnt_drop_of_cMI_zero J _ _ _ hM2 (fun z => (z.2.2.2, z.2.1)) (fun z => z.1)
    have h1 : cEnt J (fun t => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))
        (fun t => ((t.1, t.2.1), t.2.2.1, t.2.2.2.2.1)) =
        cEnt J (fun t => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))
        (fun t => (t.2.1, (), t.2.2.1, t.2.2.2.2.1, t.1)) :=
      cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have h2 : cEnt J (fun t => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))
        (fun t => (t.2.2.1, t.2.2.2.2.1, t.1)) =
        cEnt J (fun t => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))
        (fun t => ((), t.2.2.1, t.2.2.2.2.1, t.1)) :=
      cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have h3 : cEnt J (fun t => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))
        (fun t => (t.2.2.2.1, ((t.1, t.2.1), t.2.2.1, t.2.2.2.2.1))) =
        cEnt J (fun t => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))
        (fun t => (t.2.1, t.2.2.2.1, t.2.2.1, t.2.2.2.2.1, t.1)) :=
      cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have h4 : cEnt J (fun t => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))
        (fun t => (t.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) =
        cEnt J (fun t => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))
        (fun t => (t.2.2.2.1, t.2.2.1, t.2.2.2.2.1, t.1)) :=
      cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]
    linarith
  have hc3_xy_eq :
      cMI J (fun t => t.2.2.2.1) (fun t => t.2.2.2.2.2.1)
        (fun t => ((t.1, t.2.1), t.2.2.1, t.2.2.2.2.1)) =
      cMI J (fun t => t.2.2.2.1) (fun t => t.2.2.2.2.2.1)
        (fun t => (t.2.2.1, t.2.2.2.2.1, t.1)) := by
    rw [cMI_eq_cEnt_sub, cMI_eq_cEnt_sub]
    have ha := cEnt_drop_of_cMI_zero J _ _ _ hM2 (fun z => z.2.1) (fun _ => ())
    have hb := cEnt_drop_of_cMI_zero J _ _ _ hM2 (fun z => z.2.1) (fun z => z.1)
    have h1 : cEnt J (fun t => t.2.2.2.2.2.1) (fun t => ((t.1, t.2.1), t.2.2.1, t.2.2.2.2.1)) =
        cEnt J (fun t => t.2.2.2.2.2.1) (fun t => (t.2.1, (), t.2.2.1, t.2.2.2.2.1, t.1)) :=
      cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have h2 : cEnt J (fun t => t.2.2.2.2.2.1) (fun t => (t.2.2.1, t.2.2.2.2.1, t.1)) =
        cEnt J (fun t => t.2.2.2.2.2.1) (fun t => ((), t.2.2.1, t.2.2.2.2.1, t.1)) :=
      cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have h3 : cEnt J (fun t => t.2.2.2.2.2.1)
        (fun t => (t.2.2.2.1, ((t.1, t.2.1), t.2.2.1, t.2.2.2.2.1))) =
        cEnt J (fun t => t.2.2.2.2.2.1)
        (fun t => (t.2.1, t.2.2.2.1, t.2.2.1, t.2.2.2.2.1, t.1)) :=
      cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have h4 : cEnt J (fun t => t.2.2.2.2.2.1)
        (fun t => (t.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) =
        cEnt J (fun t => t.2.2.2.2.2.1)
        (fun t => (t.2.2.2.1, t.2.2.1, t.2.2.2.2.1, t.1)) :=
      cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]
    linarith
  have hc3_rewrite :
      cMI J (fun t => t.2.2.2.1) (fun t => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))
        (fun t => (t.2.2.1, t.2.2.2.2.1, t.1)) -
      cMI J (fun t => t.2.2.2.2.2.2.1) (fun t => t.2.2.2.2.2.2.2)
        (fun t => (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1)) =
      cMI J (fun t => t.2.2.2.1) (fun t => t.2.2.2.2.2.1)
        (fun t => (t.2.2.1, t.2.2.2.2.1, t.1)) -
      cMI J (fun t => t.2.2.2.2.2.2.1) (fun t => t.2.2.2.2.2.2.2)
        (fun t => (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1)) := by
    rw [cMI_eq_cEnt_sub, cMI_eq_cEnt_sub, cMI_eq_cEnt_sub, cMI_eq_cEnt_sub]
    have hch1 : cEnt J (fun t => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))
        (fun t => (t.2.2.1, t.2.2.2.2.1, t.1)) =
        cEnt J (fun t => t.2.2.2.2.2.1) (fun t => (t.2.2.1, t.2.2.2.2.1, t.1)) +
        cEnt J (fun t => t.2.2.2.2.2.2.2)
          (fun t => (t.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) := by
      have hswap : cEnt J (fun t => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))
          (fun t => (t.2.2.1, t.2.2.2.2.1, t.1)) =
          cEnt J (fun t => (t.2.2.2.2.2.1, t.2.2.2.2.2.2.2))
          (fun t => (t.2.2.1, t.2.2.2.2.1, t.1)) :=
        cEnt_congr_left J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
      rw [hswap, cEnt_chain]
    have hch2 : cEnt J (fun t => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))
        (fun t => (t.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) =
        cEnt J (fun t => t.2.2.2.2.2.1) (fun t => (t.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) +
        cEnt J (fun t => t.2.2.2.2.2.2.2)
          (fun t => (t.2.2.2.2.2.1, (t.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1)))) := by
      have hswap : cEnt J (fun t => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))
          (fun t => (t.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) =
          cEnt J (fun t => (t.2.2.2.2.2.1, t.2.2.2.2.2.2.2))
          (fun t => (t.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) :=
        cEnt_congr_left J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
      rw [hswap, cEnt_chain]
    have hV_eq : cEnt J (fun t => t.2.2.2.2.2.2.2)
        (fun t => (t.2.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) =
        cEnt J (fun t => t.2.2.2.2.2.2.2)
        (fun t => (t.2.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) := by
      have h0 : cMI J (fun t => t.2.2.2.2.2.2.2) (fun t => (t.2.2.2.1, t.2.2.2.2.2.1))
          (fun t => (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1)) = 0 := hM3
      rw [cMI_eq_cEnt_sub_left] at h0
      have hle1 : cEnt J (fun t => t.2.2.2.2.2.2.2)
          (fun t => ((t.2.2.2.1, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) ≤
          cEnt J (fun t => t.2.2.2.2.2.2.2)
          (fun t => (t.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) := by
        have hd := cEnt_le_cEnt_drop J (fun t => t.2.2.2.2.2.2.2) (fun t => t.2.2.2.1)
          (fun t => (t.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1)))
        have hr : cEnt J (fun t => t.2.2.2.2.2.2.2)
            (fun t => (t.2.2.2.1, (t.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1)))) =
            cEnt J (fun t => t.2.2.2.2.2.2.2)
            (fun t => ((t.2.2.2.1, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) :=
          cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
        linarith
      have hle2 := cEnt_le_cEnt_drop J (fun t => t.2.2.2.2.2.2.2) (fun t => t.2.2.2.2.2.1)
        (fun t => (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))
      have hr1 : cEnt J (fun t => t.2.2.2.2.2.2.2)
          (fun t => (t.2.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) =
          cEnt J (fun t => t.2.2.2.2.2.2.2)
          (fun t => (t.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) :=
        cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
      have hr2 : cEnt J (fun t => t.2.2.2.2.2.2.2)
          (fun t => (t.2.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) =
          cEnt J (fun t => t.2.2.2.2.2.2.2)
          (fun t => ((t.2.2.2.1, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) :=
        cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
      linarith
    have hr3 : cEnt J (fun t => t.2.2.2.2.2.2.2)
        (fun t => (t.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) =
        cEnt J (fun t => t.2.2.2.2.2.2.2)
        (fun t => (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1)) :=
      cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have hr4 : cEnt J (fun t => t.2.2.2.2.2.2.2)
        (fun t => (t.2.2.2.2.2.1, (t.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1)))) =
        cEnt J (fun t => t.2.2.2.2.2.2.2)
        (fun t => (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1)) :=
      cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    linarith
  unfold chongMotaniOrigMinRate chongMotaniMinRate
  dsimp only
  simp only [map_comp_probDist, Function.comp_def, reassoc, Equiv.coe_fn_mk]
  have hU_yr : condMutualInfo (J.map fun t => (t.2.2.1, t.2.2.2.2.2.2.1, ((t.1, t.2.1), t.2.2.2.2.1))) =
      condMutualInfo (J.map fun t => (t.2.2.1, t.2.2.2.2.2.2.1, (t.2.1, t.2.2.2.2.1, t.1))) := by
    change cMI J _ _ _ = cMI J _ _ _
    rw [cMI_eq_cEnt_sub, cMI_eq_cEnt_sub]
    rw [cEnt_congr_cond J _ (fun t => ((t.1, t.2.1), t.2.2.2.2.1))
        (fun t => (t.2.1, t.2.2.2.2.1, t.1)) (fun _ _ => by simp only [Prod.mk.injEq]; tauto),
      cEnt_congr_cond J _ (fun t => (t.2.2.1, ((t.1, t.2.1), t.2.2.2.2.1)))
        (fun t => (t.2.2.1, (t.2.1, t.2.2.2.2.1, t.1)))
        (fun _ _ => by simp only [Prod.mk.injEq]; tauto)]
  have hXr_y : condMutualInfo (J.map fun t => (t.2.2.2.2.1, t.2.2.2.2.2.1, ((t.1, t.2.1), t.2.2.1))) =
      condMutualInfo (J.map fun t => (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.2.1, t.2.1, t.1))) := by
    change cMI J _ _ _ = cMI J _ _ _
    rw [cMI_eq_cEnt_sub, cMI_eq_cEnt_sub]
    rw [cEnt_congr_cond J _ (fun t => ((t.1, t.2.1), t.2.2.1))
        (fun t => (t.2.2.1, t.2.1, t.1)) (fun _ _ => by simp only [Prod.mk.injEq]; tauto),
      cEnt_congr_cond J _ (fun t => (t.2.2.2.2.1, ((t.1, t.2.1), t.2.2.1)))
        (fun t => (t.2.2.2.2.1, (t.2.2.1, t.2.1, t.1)))
        (fun _ _ => by simp only [Prod.mk.injEq]; tauto)]
  change min _ (min _ _) ≤ min _ (min _ _)
  refine min_le_min ?_ (min_le_min ?_ ?_)
  · change _ - cMI J _ _ _ ≤ _ - cMI J _ _ _
    linarith [hc1_mi, hpen_eq]
  · change cMI J _ _ _ + _ ≤ cMI J _ _ _ + _
    linarith [hc2_eq, hU_yr]
  · change cMI J _ _ _ + _ + _ - cMI J _ _ _ ≤ cMI J _ _ _ + _ + _ - cMI J _ _ _
    linarith [hc3_rewrite, hc3_xy_eq, hU_yr, hXr_y, hpen_eq]

/-- Reverse embedding: every EGN form (7) joint law embeds into original Chong–Motani (2011)
    Theorem 2 with identical `(c₁, c₂, c₃)` by setting `Q = Fin 1`, `W = S`, `U' = S × U`. -/
lemma chongMotaniMinRate_le_chongMotaniOrigRate {S U V : Type*}
    [Fintype S] [Fintype U] [Fintype V]
    (W : RelayChannel X Xr Y Yr) (pS : ProbDist S) (pU : DMC S U)
    (pX : DMC (S × U) X) (pXr : DMC S Xr) (pV : DMC (S × U × Xr × Yr) V) :
    chongMotaniMinRate (chongMotaniJoint W pS pU pX pXr pV) ≤ chongMotaniOrigRate W := by
  classical
  rw [chongMotaniMinRate_reindex (Fintype.equivFin S) (Fintype.equivFin U) (Fintype.equivFin V)]
  set kS := Fintype.card S
  set kU := Fintype.card U
  set kV := Fintype.card V
  set pS' : ProbDist (Fin kS) := pS.map (Fintype.equivFin S)
  set pU' : DMC (Fin kS) (Fin kU) :=
    ⟨fun s' u' => pU.trans ((Fintype.equivFin S).symm s') ((Fintype.equivFin U).symm u'),
     fun _ _ => pU.nonneg _ _,
     fun s' => (Fintype.sum_equiv (Fintype.equivFin U).symm _ _ fun _ => rfl).trans (pU.sum_one _)⟩
  set pX' : DMC (Fin kS × Fin kU) X :=
    ⟨fun su' x => pX.trans ((Fintype.equivFin S).symm su'.1, (Fintype.equivFin U).symm su'.2) x,
     fun _ _ => pX.nonneg _ _, fun _ => pX.sum_one _⟩
  set pXr' : DMC (Fin kS) Xr :=
    ⟨fun s' xr => pXr.trans ((Fintype.equivFin S).symm s') xr,
     fun _ _ => pXr.nonneg _ _, fun _ => pXr.sum_one _⟩
  set pV' : DMC (Fin kS × Fin kU × Xr × Yr) (Fin kV) :=
    ⟨fun t v' => pV.trans ((Fintype.equivFin S).symm t.1, (Fintype.equivFin U).symm t.2.1,
        t.2.2.1, t.2.2.2) ((Fintype.equivFin V).symm v'),
     fun _ _ => pV.nonneg _ _,
     fun t => (Fintype.sum_equiv (Fintype.equivFin V).symm _ _ fun _ => rfl).trans (pV.sum_one _)⟩
  let eSU : (Fin kS × Fin kU) ≃ Fin (kS * kU) := finProdFinEquiv
  let pQ : ProbDist (Fin 1) := ProbDist.uniform
  let pW : DMC (Fin 1) (Fin kS) :=
    ⟨fun _ s => pS'.pmf s, fun _ s => pS'.nonneg s, fun _ => pS'.sum_one⟩
  let pU₀ : DMC (Fin kS × Fin 1) (Fin (kS * kU)) :=
    ⟨fun sq su => if (eSU.symm su).1 = sq.1 then pU'.trans sq.1 (eSU.symm su).2 else 0,
     fun sq su => by split_ifs; exact pU'.nonneg _ _; exact le_rfl,
     fun sq => by
       refine (Fintype.sum_equiv eSU.symm _
         (fun p : Fin kS × Fin kU => if p.1 = sq.1 then pU'.trans sq.1 p.2 else 0)
         fun _ => rfl).trans ?_
       rw [Fintype.sum_prod_type, Finset.sum_eq_single sq.1]
       · simp [pU'.sum_one]
       · intro s _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
       · intro h; exact absurd (Finset.mem_univ _) h⟩
  let pX₀ : DMC (Fin (kS * kU) × Fin 1) X :=
    ⟨fun suq x => pX'.trans (eSU.symm suq.1) x, fun _ _ => pX'.nonneg _ _, fun _ => pX'.sum_one _⟩
  let pXr₀ : DMC (Fin kS × Fin 1) Xr :=
    ⟨fun sq xr => pXr'.trans sq.1 xr, fun _ _ => pXr'.nonneg _ _, fun _ => pXr'.sum_one _⟩
  let pV₀ : DMC (Fin (kS * kU) × Xr × Yr × Fin 1) (Fin kV) :=
    ⟨fun t v => pV'.trans ((eSU.symm t.1).1, (eSU.symm t.1).2, t.2.1, t.2.2.1) v,
     fun _ _ => pV'.nonneg _ _, fun _ => pV'.sum_one _⟩
  set J := chongMotaniJoint W pS' pU' pX' pXr' pV'
  set J₀ := thm7Joint W pQ pW pU₀ pX₀ pXr₀ pV₀
  let embed : (Fin kS × Fin kU × X × Xr × Y × Yr × Fin kV) →
      (Fin 1 × Fin kS × Fin (kS * kU) × X × Xr × Y × Yr × Fin kV) :=
    fun t => (0, t.1, eSU (t.1, t.2.1), t.2.2.1, t.2.2.2.1,
      t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2)
  have hJ₀ : J₀ = J.map embed := by
    refine probDist_ext fun ⟨q, s, su, x, xr, y, yr, v⟩ => ?_
    have hq0 : q = 0 := Subsingleton.elim q 0
    subst hq0
    simp only [ProbDist.map]
    by_cases hs : (eSU.symm su).1 = s
    · rw [Finset.sum_eq_single (s, (eSU.symm su).2, x, xr, y, yr, v)]
      · have hsu : eSU (s, (eSU.symm su).2) = su := by
          conv_rhs => rw [← eSU.apply_symm_apply su]
          congr 1; exact Prod.ext hs.symm rfl
        simp only [embed, hsu, ↓reduceIte]
        simp only [J₀, J, thm7Joint, chongMotaniJoint, pQ, ProbDist.uniform, pW, pU₀, pX₀, pXr₀, pV₀,
          hs, ↓reduceIte, Fintype.card_fin, Nat.cast_one, div_one, one_mul]
        have hpair : eSU.symm su = (s, (eSU.symm su).2) := Prod.ext hs rfl
        rw [hpair]
      · intro t _ hne
        have : embed t ≠ (0, s, su, x, xr, y, yr, v) := fun h => by
          apply hne
          rcases t with ⟨s', u', x', xr', y', yr', v'⟩
          simp only [embed, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, hsu', rfl, rfl, rfl, rfl, rfl⟩
          have hu' : (s', u') = eSU.symm su := eSU.eq_symm_apply.mpr hsu'
          have hu2 : u' = (eSU.symm su).2 := congrArg Prod.snd hu'
          subst hu2; rfl
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp [J₀, thm7Joint, pU₀, hs]
      · intro t _
        have : embed t ≠ (0, s, su, x, xr, y, yr, v) := fun h => by
          rcases t with ⟨s', u', x', xr', y', yr', v'⟩
          simp only [embed, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, hsu', _, _, _, _, _⟩
          have := congrArg (fun z => (eSU.symm z).1) hsu'
          simp at this
          exact hs this.symm
        simp [this]
  have hrate_eq : chongMotaniMinRate J = chongMotaniOrigMinRate J₀ := by
    rw [hJ₀]
    have hV_markov : condMutualInfo (J.map fun t =>
        (t.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1),
          (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2.2.1))) = 0 := by
      refine condMutualInfo_eq_zero_of_factor _
        (fun v c => pV'.trans c v)
        (fun xy c => pS'.pmf c.1 * pU'.trans c.1 c.2.1 * pX'.trans (c.1, c.2.1) xy.1 *
          pXr'.trans c.1 c.2.2.1 * W.trans (xy.1, c.2.2.1) (xy.2, c.2.2.2))
        (fun v c => pV'.nonneg c v)
        (fun xy c => by
          have := pS'.nonneg c.1; have := pU'.nonneg c.1 c.2.1
          have := pX'.nonneg (c.1, c.2.1) xy.1; have := pXr'.nonneg c.1 c.2.2.1
          have := W.nonneg (xy.1, c.2.2.1) (xy.2, c.2.2.2); positivity) ?_
      intro v ⟨x, y⟩ ⟨s, u, xr, yr⟩
      simp only [ProbDist.map, J, chongMotaniJoint]
      rw [Finset.sum_eq_single (s, u, x, xr, y, yr, v)]
      · simp only [↓reduceIte]; ring
      · intro t _ hne
        have : (t.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1),
            (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2.2.1)) ≠ (v, (x, y), (s, u, xr, yr)) := fun h => by
          apply hne
          rcases t with ⟨s', u', x', xr', y', yr', v'⟩
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
          rfl
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hc3_id :
        cMI J (fun t => t.2.2.1) (fun t => (t.2.2.2.2.2.2, t.2.2.2.2.1))
          (fun t => (t.1, t.2.1, t.2.2.2.1)) -
        cMI J (fun t => t.2.2.2.2.2.1) (fun t => t.2.2.2.2.2.2)
          (fun t => (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2.1)) =
        cMI J (fun t => t.2.2.1) (fun t => t.2.2.2.2.1)
          (fun t => (t.1, t.2.1, t.2.2.2.1)) -
        cMI J (fun t => t.2.2.2.2.2.1) (fun t => t.2.2.2.2.2.2)
          (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1)) := by
      rw [cMI_eq_cEnt_sub, cMI_eq_cEnt_sub, cMI_eq_cEnt_sub, cMI_eq_cEnt_sub]
      have hch1 : cEnt J (fun t => (t.2.2.2.2.2.2, t.2.2.2.2.1))
          (fun t => (t.1, t.2.1, t.2.2.2.1)) =
          cEnt J (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1, t.2.2.2.1)) +
          cEnt J (fun t => t.2.2.2.2.2.2) (fun t => (t.2.2.2.2.1, (t.1, t.2.1, t.2.2.2.1))) := by
        rw [cEnt_congr_left J _ (fun t => (t.2.2.2.2.1, t.2.2.2.2.2.2)) _
          (fun _ _ => by simp only [Prod.mk.injEq]; tauto), cEnt_chain]
      have hch2 : cEnt J (fun t => (t.2.2.2.2.2.2, t.2.2.2.2.1))
          (fun t => (t.2.2.1, (t.1, t.2.1, t.2.2.2.1))) =
          cEnt J (fun t => t.2.2.2.2.1) (fun t => (t.2.2.1, (t.1, t.2.1, t.2.2.2.1))) +
          cEnt J (fun t => t.2.2.2.2.2.2)
            (fun t => (t.2.2.2.2.1, (t.2.2.1, (t.1, t.2.1, t.2.2.2.1)))) := by
        rw [cEnt_congr_left J _ (fun t => (t.2.2.2.2.1, t.2.2.2.2.2.2)) _
          (fun _ _ => by simp only [Prod.mk.injEq]; tauto), cEnt_chain]
      have hV_eq : cEnt J (fun t => t.2.2.2.2.2.2)
          (fun t => (t.2.2.2.2.2.1, (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2.1))) =
          cEnt J (fun t => t.2.2.2.2.2.2)
          (fun t => (t.2.2.2.2.2.1, (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1))) := by
        have h0 : cMI J (fun t => t.2.2.2.2.2.2) (fun t => (t.2.2.1, t.2.2.2.2.1))
            (fun t => (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2.2.1)) = 0 := hV_markov
        rw [cMI_eq_cEnt_sub_left] at h0
        have hle1 : cEnt J (fun t => t.2.2.2.2.2.2)
            (fun t => ((t.2.2.1, t.2.2.2.2.1), (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2.2.1))) ≤
            cEnt J (fun t => t.2.2.2.2.2.2)
            (fun t => (t.2.2.2.2.1, (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2.2.1))) := by
          have hd := cEnt_le_cEnt_drop J (fun t => t.2.2.2.2.2.2) (fun t => t.2.2.1)
            (fun t => (t.2.2.2.2.1, (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2.2.1)))
          have hr : cEnt J (fun t => t.2.2.2.2.2.2)
              (fun t => (t.2.2.1, (t.2.2.2.2.1, (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2.2.1)))) =
              cEnt J (fun t => t.2.2.2.2.2.2)
              (fun t => ((t.2.2.1, t.2.2.2.2.1), (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2.2.1))) :=
            cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
          linarith
        have hle2 := cEnt_le_cEnt_drop J (fun t => t.2.2.2.2.2.2) (fun t => t.2.2.2.2.1)
          (fun t => (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2.2.1))
        have hr1 : cEnt J (fun t => t.2.2.2.2.2.2)
            (fun t => (t.2.2.2.2.2.1, (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2.1))) =
            cEnt J (fun t => t.2.2.2.2.2.2)
            (fun t => (t.2.2.2.2.1, (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2.2.1))) :=
          cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
        have hr2 : cEnt J (fun t => t.2.2.2.2.2.2)
            (fun t => (t.2.2.2.2.2.1, (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1))) =
            cEnt J (fun t => t.2.2.2.2.2.2)
            (fun t => ((t.2.2.1, t.2.2.2.2.1), (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2.2.1))) :=
          cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
        linarith
      have hr3 : cEnt J (fun t => t.2.2.2.2.2.2)
          (fun t => (t.2.2.2.2.1, (t.1, t.2.1, t.2.2.2.1))) =
          cEnt J (fun t => t.2.2.2.2.2.2) (fun t => (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2.1)) :=
        cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
      have hr4 : cEnt J (fun t => t.2.2.2.2.2.2)
          (fun t => (t.2.2.2.2.1, (t.2.2.1, (t.1, t.2.1, t.2.2.2.1)))) =
          cEnt J (fun t => t.2.2.2.2.2.2) (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1)) :=
        cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
      linarith
    unfold chongMotaniMinRate chongMotaniOrigMinRate
    dsimp only
    have hmi_c0 : condMutualInfo ((J.map embed).map fun t => ((t.2.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2.1, t.1)) =
        mutualInfo (J.map fun t => ((t.2.2.1, t.2.2.2.1), t.2.2.2.2.1)) := by
      rw [map_comp_probDist]
      unfold condMutualInfo mutualInfo
      simp only [map_comp_probDist, Function.comp_def, embed]
      have h0 : shannonEntropy (J.map fun _ => (0 : Fin 1)) = 0 := by
        have hle := shannonEntropy_le_log2_card (J.map fun _ => (0 : Fin 1))
        have hge := shannonEntropy_nonneg (J.map fun _ => (0 : Fin 1))
        simp [log2] at hle
        linarith
      have h1 : shannonEntropy (J.map fun t => ((t.2.2.1, t.2.2.2.1), (0 : Fin 1))) =
          shannonEntropy ((J.map fun t => ((t.2.2.1, t.2.2.2.1), t.2.2.2.2.1)).fst) := by
        have hfst : (J.map fun t => ((t.2.2.1, t.2.2.2.1), t.2.2.2.2.1)).fst =
            J.map (fun t => (t.2.2.1, t.2.2.2.1)) := by
          refine probDist_ext fun a => ?_
          simp only [ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_eq_single t.2.2.2.2.1]
          · simp
          · intro b _ hne; simp [Prod.mk.injEq, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hfst]
        exact shannonEntropy_map_eq_of_iff J _ _ fun _ _ => by simp
      have h2 : shannonEntropy (J.map fun t => (t.2.2.2.2.1, (0 : Fin 1))) =
          shannonEntropy ((J.map fun t => ((t.2.2.1, t.2.2.2.1), t.2.2.2.2.1)).snd) := by
        have hsnd : (J.map fun t => ((t.2.2.1, t.2.2.2.1), t.2.2.2.2.1)).snd =
            J.map (fun t => t.2.2.2.2.1) := by
          refine probDist_ext fun b => ?_
          simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_eq_single (t.2.2.1, t.2.2.2.1)]
          · simp
          · intro a _ hne; simp [Prod.mk.injEq, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsnd]
        exact shannonEntropy_map_eq_of_iff J _ _ fun _ _ => by simp
      have h3 : shannonEntropy (J.map fun t => ((t.2.2.1, t.2.2.2.1), t.2.2.2.2.1, (0 : Fin 1))) =
          shannonEntropy (J.map fun t => ((t.2.2.1, t.2.2.2.1), t.2.2.2.2.1)) :=
        shannonEntropy_map_eq_of_iff J _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
      linarith
    have hpen : condMutualInfo ((J.map embed).map fun t =>
        (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) =
        condMutualInfo (J.map fun t =>
        (t.2.2.2.2.2.1, t.2.2.2.2.2.2, (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1))) :=
      condMutualInfo_map_congr J embed _ _ _ _ _ _
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
        (fun _ _ => by simp only [embed, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq]; tauto)
    have hxvy : condMutualInfo ((J.map embed).map fun t =>
        (t.2.2.2.1, (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.1))) =
        condMutualInfo (J.map fun t =>
        (t.2.2.1, (t.2.2.2.2.2.2, t.2.2.2.2.1), (t.1, t.2.1, t.2.2.2.1))) :=
      condMutualInfo_map_congr J embed _ _ _ _ _ _
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
        (fun _ _ => by simp only [embed, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq]; tauto)
    have huyr : condMutualInfo ((J.map embed).map fun t =>
        (t.2.2.1, t.2.2.2.2.2.2.1, (t.2.1, t.2.2.2.2.1, t.1))) =
        condMutualInfo (J.map fun t =>
        (t.2.1, t.2.2.2.2.2.1, (t.1, t.2.2.2.1))) := by
      rw [map_comp_probDist]
      change cMI J (fun t => eSU (t.1, t.2.1)) (fun t => t.2.2.2.2.2.1)
          (fun t => (t.1, t.2.2.2.1, (0 : Fin 1))) =
        cMI J (fun t => t.2.1) (fun t => t.2.2.2.2.2.1) (fun t => (t.1, t.2.2.2.1))
      rw [cMI_eq_cEnt_sub, cMI_eq_cEnt_sub]
      rw [cEnt_congr_cond J _ (fun t => (t.1, t.2.2.2.1, (0 : Fin 1)))
          (fun t => (t.1, t.2.2.2.1)) (fun _ _ => by simp only [Prod.mk.injEq]; tauto),
        cEnt_congr_cond J _ (fun t => (eSU (t.1, t.2.1), (t.1, t.2.2.2.1, (0 : Fin 1))))
          (fun t => (t.2.1, (t.1, t.2.2.2.1)))
          (fun _ _ => by simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq]; tauto)]
    have hxry : condMutualInfo ((J.map embed).map fun t =>
        (t.2.2.2.2.1, t.2.2.2.2.2.1, (t.2.2.1, t.2.1, t.1))) =
        condMutualInfo (J.map fun t => (t.2.2.2.1, t.2.2.2.2.1, (t.1, t.2.1))) :=
      condMutualInfo_map_congr J embed _ _ _ _ _ _
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
        (fun _ _ => by simp only [embed, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq]; tauto)
    have hyrv_small : condMutualInfo ((J.map embed).map fun t =>
        (t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) =
        condMutualInfo (J.map fun t =>
        (t.2.2.2.2.2.1, t.2.2.2.2.2.2, (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2.1))) :=
      condMutualInfo_map_congr J embed _ _ _ _ _ _
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
        (fun _ _ => by simp only [embed, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq]; tauto)
    rw [hmi_c0, hpen, hxvy, huyr, hxry, hyrv_small]
    congr 1; congr 1
    change cMI J _ _ _ + _ + _ - cMI J _ _ _ = cMI J _ _ _ + _ + _ - cMI J _ _ _
    linarith [hc3_id]
  rw [hrate_eq]
  exact le_csSup (chongMotaniOrigRate_bddAbove W) ⟨1, kS, kS * kU, kV, pQ, pW, pU₀, pX₀, pXr₀, pV₀, rfl⟩

/-- **Exact equivalence of Chong–Motani (2011) Theorem 2 and EGN form (7)** on every DM relay
    channel `W`. -/
theorem chongMotaniOrigRate_eq_chongMotaniRate (W : RelayChannel X Xr Y Yr) :
    chongMotaniOrigRate W = chongMotaniRate W := by
  by_cases hne : ∃ (kS kU kV : ℕ) (pS : ProbDist (Fin kS)) (pU : DMC (Fin kS) (Fin kU))
      (pX : DMC (Fin kS × Fin kU) X) (pXr : DMC (Fin kS) Xr)
      (pV : DMC (Fin kS × Fin kU × Xr × Yr) (Fin kV)), True
  · have hne1 : { r : ℝ | ∃ (kS kU kV : ℕ) (pS : ProbDist (Fin kS)) (pU : DMC (Fin kS) (Fin kU))
        (pX : DMC (Fin kS × Fin kU) X) (pXr : DMC (Fin kS) Xr)
        (pV : DMC (Fin kS × Fin kU × Xr × Yr) (Fin kV)),
        r = chongMotaniMinRate (chongMotaniJoint W pS pU pX pXr pV) }.Nonempty := by
      rcases hne with ⟨kS, kU, kV, pS, pU, pX, pXr, pV, _⟩
      exact ⟨_, kS, kU, kV, pS, pU, pX, pXr, pV, rfl⟩
    have hne2 : { r : ℝ | ∃ (kQ kW kU kV : ℕ) (pQ : ProbDist (Fin kQ)) (pW : DMC (Fin kQ) (Fin kW))
        (pU : DMC (Fin kW × Fin kQ) (Fin kU)) (pX : DMC (Fin kU × Fin kQ) X)
        (pXr : DMC (Fin kW × Fin kQ) Xr) (pV : DMC (Fin kU × Xr × Yr × Fin kQ) (Fin kV)),
        r = chongMotaniOrigMinRate (thm7Joint W pQ pW pU pX pXr pV) }.Nonempty := by
      rcases hne with ⟨kS, kU, kV, pS, pU, pX, pXr, pV, _⟩
      have hkS : 0 < kS := by
        by_contra h0
        have : IsEmpty (Fin kS) := ⟨fun i => h0 (Nat.pos_of_ne_zero (by have := i.isLt; omega))⟩
        have hs := pS.sum_one; simp at hs
      have hkU : 0 < kU := by
        by_contra h0
        have : IsEmpty (Fin kU) := ⟨fun i => h0 (Nat.pos_of_ne_zero (by have := i.isLt; omega))⟩
        have hu := pU.sum_one ⟨0, hkS⟩; simp at hu
      have hX : Nonempty X := by
        by_contra hemp; rw [not_nonempty_iff] at hemp
        have := pX.sum_one (⟨0, hkS⟩, ⟨0, hkU⟩)
        simp at this
      have hXr : Nonempty Xr := by
        by_contra hemp; rw [not_nonempty_iff] at hemp
        have := pXr.sum_one ⟨0, hkS⟩
        simp at this
      classical
      exact ⟨_, 1, 1, 1, 1, ProbDist.uniform,
        ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩,
        ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩,
        ⟨fun _ x => if x = Classical.arbitrary X then 1 else 0,
         fun _ _ => by split_ifs <;> norm_num, fun _ => by simp⟩,
        ⟨fun _ xr => if xr = Classical.arbitrary Xr then 1 else 0,
         fun _ _ => by split_ifs <;> norm_num, fun _ => by simp⟩,
        ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩, rfl⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le hne2 ?_
      rintro r ⟨kQ, kW, kU, kV, pQ, pW, pU, pX, pXr, pV, rfl⟩
      exact chongMotaniOrigMinRate_le_chongMotaniRate W pQ pW pU pX pXr pV
    · refine csSup_le hne1 ?_
      rintro r ⟨kS, kU, kV, pS, pU, pX, pXr, pV, rfl⟩
      exact chongMotaniMinRate_le_chongMotaniOrigRate W pS pU pX pXr pV
  · have hemp1 : { r : ℝ | ∃ (kS kU kV : ℕ) (pS : ProbDist (Fin kS)) (pU : DMC (Fin kS) (Fin kU))
        (pX : DMC (Fin kS × Fin kU) X) (pXr : DMC (Fin kS) Xr)
        (pV : DMC (Fin kS × Fin kU × Xr × Yr) (Fin kV)),
        r = chongMotaniMinRate (chongMotaniJoint W pS pU pX pXr pV) } = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨kS, kU, kV, pS, pU, pX, pXr, pV, _⟩
      exact hne ⟨kS, kU, kV, pS, pU, pX, pXr, pV, trivial⟩
    have hemp2 : { r : ℝ | ∃ (kQ kW kU kV : ℕ) (pQ : ProbDist (Fin kQ)) (pW : DMC (Fin kQ) (Fin kW))
        (pU : DMC (Fin kW × Fin kQ) (Fin kU)) (pX : DMC (Fin kU × Fin kQ) X)
        (pXr : DMC (Fin kW × Fin kQ) Xr) (pV : DMC (Fin kU × Xr × Yr × Fin kQ) (Fin kV)),
        r = chongMotaniOrigMinRate (thm7Joint W pQ pW pU pX pXr pV) } = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨kQ, kW, kU, kV, pQ, pW, pU, pX, pXr, pV, _⟩
      let eQW : (Fin kQ × Fin kW) ≃ Fin (kQ * kW) := finProdFinEquiv
      exact hne ⟨kQ * kW, kU, kV, (pW.joint pQ).map eQW,
        ⟨fun s u => pU.trans ((eQW.symm s).2, (eQW.symm s).1) u,
         fun _ _ => pU.nonneg _ _, fun _ => pU.sum_one _⟩,
        ⟨fun su x => pX.trans (su.2, (eQW.symm su.1).1) x,
         fun _ _ => pX.nonneg _ _, fun _ => pX.sum_one _⟩,
        ⟨fun s xr => pXr.trans ((eQW.symm s).2, (eQW.symm s).1) xr,
         fun _ _ => pXr.nonneg _ _, fun _ => pXr.sum_one _⟩,
        ⟨fun t v => pV.trans (t.2.1, t.2.2.1, t.2.2.2, (eQW.symm t.1).1) v,
         fun _ _ => pV.nonneg _ _, fun _ => pV.sum_one _⟩, trivial⟩
    unfold chongMotaniOrigRate chongMotaniRate
    rw [hemp1, hemp2]

/-- Cover–El Gamal Theorem 7 is always bounded above by Chong–Motani (2011) Theorem 2. -/
theorem coverElGamalTheorem7Rate_le_chongMotaniRate (W : RelayChannel X Xr Y Yr) :
    coverElGamalTheorem7Rate W ≤ chongMotaniRate W := by
  rw [← chongMotaniOrigRate_eq_chongMotaniRate]
  unfold coverElGamalTheorem7Rate chongMotaniOrigRate
  by_cases hne : { r : ℝ | ∃ (kQ kW kU kV : ℕ) (pQ : ProbDist (Fin kQ)) (pW : DMC (Fin kQ) (Fin kW))
      (pU : DMC (Fin kW × Fin kQ) (Fin kU)) (pX : DMC (Fin kU × Fin kQ) X)
      (pXr : DMC (Fin kW × Fin kQ) Xr) (pV : DMC (Fin kU × Xr × Yr × Fin kQ) (Fin kV)),
      r = thm7MinRate (thm7Joint W pQ pW pU pX pXr pV) }.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨kQ, kW, kU, kV, pQ, pW, pU, pX, pXr, pV, rfl⟩
    exact le_trans (thm7MinRate_le_chongMotaniOrigMinRate W pQ pW pU pX pXr pV)
      (le_csSup (chongMotaniOrigRate_bddAbove W) ⟨kQ, kW, kU, kV, pQ, pW, pU, pX, pXr, pV, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    have hemp : { r : ℝ | ∃ (kQ kW kU kV : ℕ) (pQ : ProbDist (Fin kQ)) (pW : DMC (Fin kQ) (Fin kW))
        (pU : DMC (Fin kW × Fin kQ) (Fin kU)) (pX : DMC (Fin kU × Fin kQ) X)
        (pXr : DMC (Fin kW × Fin kQ) Xr) (pV : DMC (Fin kU × Xr × Yr × Fin kQ) (Fin kV)),
        r = chongMotaniOrigMinRate (thm7Joint W pQ pW pU pX pXr pV) } = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨kQ, kW, kU, kV, pQ, pW, pU, pX, pXr, pV, _⟩
      exact hne ⟨_, kQ, kW, kU, kV, pQ, pW, pU, pX, pXr, pV, rfl⟩
    rw [hemp]

/-! ### 5. Alphabet-Equivalence Transport for `RelayChannel` -/

/-- Transport a relay channel along equivalences on its four finite alphabets. -/
def relayChannelEquiv {X' Xr' Y' Yr' : Type*}
    [Fintype X'] [Fintype Xr'] [Fintype Y'] [Fintype Yr']
    (W : RelayChannel X Xr Y Yr)
    (eX : X ≃ X') (eXr : Xr ≃ Xr') (eY : Y ≃ Y') (eYr : Yr ≃ Yr') :
    RelayChannel X' Xr' Y' Yr' where
  trans x' y' := W.trans (eX.symm x'.1, eXr.symm x'.2) (eY.symm y'.1, eYr.symm y'.2)
  nonneg _ _ := W.nonneg _ _
  sum_one x' := by
    refine (Fintype.sum_equiv (Equiv.prodCongr eY.symm eYr.symm) _ _ fun _ => rfl).trans ?_
    exact W.sum_one _

private lemma chongMotaniRate_le_relayChannelEquiv {X' Xr' Y' Yr' : Type*}
    [Fintype X'] [Fintype Xr'] [Fintype Y'] [Fintype Yr']
    (W : RelayChannel X Xr Y Yr)
    (eX : X ≃ X') (eXr : Xr ≃ Xr') (eY : Y ≃ Y') (eYr : Yr ≃ Yr') :
    chongMotaniRate W ≤ chongMotaniRate (relayChannelEquiv W eX eXr eY eYr) := by
  let W' := relayChannelEquiv W eX eXr eY eYr
  by_cases hne : { r : ℝ | ∃ (kS kU kV : ℕ) (pS : ProbDist (Fin kS)) (pU : DMC (Fin kS) (Fin kU))
      (pX : DMC (Fin kS × Fin kU) X) (pXr : DMC (Fin kS) Xr)
      (pV : DMC (Fin kS × Fin kU × Xr × Yr) (Fin kV)),
      r = chongMotaniMinRate (chongMotaniJoint W pS pU pX pXr pV) }.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨kS, kU, kV, pS, pU, pX, pXr, pV, rfl⟩
    let pX' : DMC (Fin kS × Fin kU) X' :=
      ⟨fun su a' => pX.trans su (eX.symm a'), fun _ _ => pX.nonneg _ _,
       fun su => (Fintype.sum_equiv eX.symm _ _ fun _ => rfl).trans (pX.sum_one su)⟩
    let pXr' : DMC (Fin kS) Xr' :=
      ⟨fun s b' => pXr.trans s (eXr.symm b'), fun _ _ => pXr.nonneg _ _,
       fun s => (Fintype.sum_equiv eXr.symm _ _ fun _ => rfl).trans (pXr.sum_one s)⟩
    let pV' : DMC (Fin kS × Fin kU × Xr' × Yr') (Fin kV) :=
      ⟨fun t v => pV.trans (t.1, t.2.1, eXr.symm t.2.2.1, eYr.symm t.2.2.2) v,
       fun _ _ => pV.nonneg _ _, fun _ => pV.sum_one _⟩
    let e : (Fin kS × Fin kU × X × Xr × Y × Yr × Fin kV) ≃
        (Fin kS × Fin kU × X' × Xr' × Y' × Yr' × Fin kV) :=
      Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
        (Equiv.prodCongr eX (Equiv.prodCongr eXr (Equiv.prodCongr eY
          (Equiv.prodCongr eYr (Equiv.refl _))))))
    have hmap : chongMotaniJoint W' pS pU pX' pXr' pV' =
        (chongMotaniJoint W pS pU pX pXr pV).map e := by
      classical
      refine probDist_ext fun ⟨s, u, a', b', c', d', v⟩ => ?_
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single (s, u, eX.symm a', eXr.symm b', eY.symm c', eYr.symm d', v)]
      · simp [e, chongMotaniJoint, W', relayChannelEquiv, pX', pXr', pV']
      · intro t _ hne'
        have : e t ≠ (s, u, a', b', c', d', v) := fun h =>
          hne' (e.eq_symm_apply.mpr h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have heq : chongMotaniMinRate (chongMotaniJoint W pS pU pX pXr pV) =
        chongMotaniMinRate (chongMotaniJoint W' pS pU pX' pXr' pV') := by
      rw [hmap]
      set J := chongMotaniJoint W pS pU pX pXr pV
      unfold chongMotaniMinRate
      dsimp only
      have hmi : mutualInfo ((J.map e).map fun t => ((t.2.2.1, t.2.2.2.1), t.2.2.2.2.1)) =
          mutualInfo (J.map fun t => ((t.2.2.1, t.2.2.2.1), t.2.2.2.2.1)) := by
        rw [map_comp_probDist]
        change mutualInfo (J.map fun t => ((eX t.2.2.1, eXr t.2.2.2.1), eY t.2.2.2.2.1)) = _
        rw [mutualInfo_eq_shannonEntropy_sub_cEnt, mutualInfo_eq_shannonEntropy_sub_cEnt]
        rw [shannonEntropy_map_eq_of_iff J (fun t => eY t.2.2.2.2.1) (fun t => t.2.2.2.2.1)
            (fun _ _ => by simp),
          cEnt_congr_left J (fun t => eY t.2.2.2.2.1) (fun t => t.2.2.2.2.1) _
            (fun _ _ => by simp),
          cEnt_congr_cond J (fun t => t.2.2.2.2.1) (fun t => (eX t.2.2.1, eXr t.2.2.2.1))
            (fun t => (t.2.2.1, t.2.2.2.1)) (fun _ _ => by simp)]
      rw [hmi,
        condMutualInfo_map_congr J e
          (fun t => t.2.2.2.2.2.1) (fun t => t.2.2.2.2.2.2)
          (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1))
          (fun t => t.2.2.2.2.2.1) (fun t => t.2.2.2.2.2.2)
          (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1))
          (fun _ _ => by simp [e]) (fun _ _ => Iff.rfl) (fun _ _ => by simp [e]),
        condMutualInfo_map_congr J e
          (fun t => t.2.2.1) (fun t => (t.2.2.2.2.2.2, t.2.2.2.2.1))
          (fun t => (t.1, t.2.1, t.2.2.2.1))
          (fun t => t.2.2.1) (fun t => (t.2.2.2.2.2.2, t.2.2.2.2.1))
          (fun t => (t.1, t.2.1, t.2.2.2.1))
          (fun _ _ => by simp [e]) (fun _ _ => by simp [e]) (fun _ _ => by simp [e]),
        condMutualInfo_map_congr J e
          (fun t => t.2.1) (fun t => t.2.2.2.2.2.1) (fun t => (t.1, t.2.2.2.1))
          (fun t => t.2.1) (fun t => t.2.2.2.2.2.1) (fun t => (t.1, t.2.2.2.1))
          (fun _ _ => Iff.rfl) (fun _ _ => by simp [e]) (fun _ _ => by simp [e]),
        condMutualInfo_map_congr J e
          (fun t => t.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1, t.2.2.2.1))
          (fun t => t.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1, t.2.2.2.1))
          (fun _ _ => by simp [e]) (fun _ _ => by simp [e]) (fun _ _ => by simp [e]),
        condMutualInfo_map_congr J e
          (fun t => t.2.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1))
          (fun t => t.2.2.2.1) (fun t => t.2.2.2.2.1) (fun t => (t.1, t.2.1))
          (fun _ _ => by simp [e]) (fun _ _ => by simp [e]) (fun _ _ => Iff.rfl)]
    rw [heq]
    exact le_csSup (chongMotaniRate_bddAbove W') ⟨kS, kU, kV, pS, pU, pX', pXr', pV', rfl⟩
  · have hemp1 := Set.not_nonempty_iff_eq_empty.mp hne
    have hemp2 : { r : ℝ | ∃ (kS kU kV : ℕ) (pS : ProbDist (Fin kS)) (pU : DMC (Fin kS) (Fin kU))
        (pX : DMC (Fin kS × Fin kU) X') (pXr : DMC (Fin kS) Xr')
        (pV : DMC (Fin kS × Fin kU × Xr' × Yr') (Fin kV)),
        r = chongMotaniMinRate (chongMotaniJoint W' pS pU pX pXr pV) } = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨kS, kU, kV, pS, pU, pX', pXr', pV', _⟩
      exact hne ⟨_, kS, kU, kV, pS, pU,
        ⟨fun su a => pX'.trans su (eX a), fun _ _ => pX'.nonneg _ _,
         fun su => (Fintype.sum_equiv eX _ _ fun _ => rfl).trans (pX'.sum_one su)⟩,
        ⟨fun s b => pXr'.trans s (eXr b), fun _ _ => pXr'.nonneg _ _,
         fun s => (Fintype.sum_equiv eXr _ _ fun _ => rfl).trans (pXr'.sum_one s)⟩,
        ⟨fun t v => pV'.trans (t.1, t.2.1, eXr t.2.2.1, eYr t.2.2.2) v,
         fun _ _ => pV'.nonneg _ _, fun _ => pV'.sum_one _⟩, rfl⟩
    unfold chongMotaniRate
    rw [hemp1, hemp2]

lemma chongMotaniRate_relayChannelEquiv {X' Xr' Y' Yr' : Type*}
    [Fintype X'] [Fintype Xr'] [Fintype Y'] [Fintype Yr']
    (W : RelayChannel X Xr Y Yr)
    (eX : X ≃ X') (eXr : Xr ≃ Xr') (eY : Y ≃ Y') (eYr : Yr ≃ Yr') :
    chongMotaniRate (relayChannelEquiv W eX eXr eY eYr) = chongMotaniRate W := by
  refine le_antisymm ?_ (chongMotaniRate_le_relayChannelEquiv W eX eXr eY eYr)
  have hback : relayChannelEquiv (relayChannelEquiv W eX eXr eY eYr)
      eX.symm eXr.symm eY.symm eYr.symm = W := by
    cases W; unfold relayChannelEquiv; congr; funext ⟨x, xr⟩ ⟨y, yr⟩
    simp
  simpa [hback] using chongMotaniRate_le_relayChannelEquiv
    (relayChannelEquiv W eX eXr eY eYr) eX.symm eXr.symm eY.symm eYr.symm

private lemma isRelayAchievable_imp_relayChannelEquiv {X' Xr' Y' Yr' : Type*}
    [Fintype X'] [Fintype Xr'] [Fintype Y'] [Fintype Yr']
    (W : RelayChannel X Xr Y Yr)
    (eX : X ≃ X') (eXr : Xr ≃ Xr') (eY : Y ≃ Y') (eYr : Yr ≃ Yr') (R : ℝ)
    (h : IsRelayAchievable W R) :
    IsRelayAchievable (relayChannelEquiv W eX eXr eY eYr) R := by
  rcases h with ⟨hR0, hach⟩
  refine ⟨hR0, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hach ε hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨enc, relay, dec, herr⟩ := hN n hn
  refine ⟨fun m i => eX (enc m i),
    fun i yr' => eXr (relay i (fun j => eYr.symm (yr' j))),
    fun y' => dec (fun i => eY.symm (y' i)), ?_⟩
  refine le_trans (le_of_eq ?_) herr
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) eYr.symm) _ _ fun yr' => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) eY.symm) _ _ fun y' => ?_
  simp [relayChannelEquiv, Equiv.arrowCongr, Function.comp_def]

lemma isRelayAchievable_relayChannelEquiv {X' Xr' Y' Yr' : Type*}
    [Fintype X'] [Fintype Xr'] [Fintype Y'] [Fintype Yr']
    (W : RelayChannel X Xr Y Yr)
    (eX : X ≃ X') (eXr : Xr ≃ Xr') (eY : Y ≃ Y') (eYr : Yr ≃ Yr') (R : ℝ) :
    IsRelayAchievable (relayChannelEquiv W eX eXr eY eYr) R ↔ IsRelayAchievable W R := by
  refine ⟨fun h => ?_, isRelayAchievable_imp_relayChannelEquiv W eX eXr eY eYr R⟩
  have hback : relayChannelEquiv (relayChannelEquiv W eX eXr eY eYr)
      eX.symm eXr.symm eY.symm eYr.symm = W := by
    cases W; unfold relayChannelEquiv; congr; funext ⟨x, xr⟩ ⟨y, yr⟩; simp
  simpa [hback] using isRelayAchievable_imp_relayChannelEquiv
    (relayChannelEquiv W eX eXr eY eYr) eX.symm eXr.symm eY.symm eYr.symm R h

lemma relayCapacity_relayChannelEquiv {X' Xr' Y' Yr' : Type*}
    [Fintype X'] [Fintype Xr'] [Fintype Y'] [Fintype Yr']
    (W : RelayChannel X Xr Y Yr)
    (eX : X ≃ X') (eXr : Xr ≃ Xr') (eY : Y ≃ Y') (eYr : Yr ≃ Yr') :
    relayCapacity (relayChannelEquiv W eX eXr eY eYr) = relayCapacity W := by
  unfold relayCapacity
  congr 1
  ext R
  exact isRelayAchievable_relayChannelEquiv W eX eXr eY eYr R

/-! ### 6. Fano-Inequality Wrapper for Multi-Letter Relay Converses -/

private lemma relayCodeJoint_fst_eq (W : RelayChannel X Xr Y Yr) (n M : ℕ) (hM : 0 < M)
    (enc : Fin M → Fin n → X) (relay : ∀ i : Fin n, (Fin i.1 → Yr) → Xr) :
    letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    (relayCodeJoint W n M hM enc relay).fst = ProbDist.uniform := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  refine probDist_ext fun m => ?_
  unfold ProbDist.fst relayCodeJoint ProbDist.uniform
  simp only [Fintype.card_fin, ← Finset.mul_sum]
  rw [relayTransSeq_sum_one_prod W n M enc relay m, mul_one]

private lemma relayCodeJoint_estErrorProb_eq (W : RelayChannel X Xr Y Yr) (n M : ℕ) (hM : 0 < M)
    (enc : Fin M → Fin n → X) (relay : ∀ i : Fin n, (Fin i.1 → Yr) → Xr)
    (dec : (Fin n → Y) → Fin M) :
    estErrorProb ((relayCodeJoint W n M hM enc relay).map fun mw => (mw.1, fun i => (mw.2 i).1)) dec =
      ((1 : ℝ) / (M : ℝ)) *
        ∑ m : Fin M, ∑ yr : Fin n → Yr, ∑ y : Fin n → Y,
          if dec y ≠ m then relayTransSeq W n M enc relay m yr y else 0 := by
  classical
  unfold estErrorProb
  simp only [ProbDist.map, Fintype.sum_prod_type]
  have hswap : ∀ m : Fin M,
      ∑ y : Fin n → Y, (if dec y ≠ m then
        ∑ a : Fin M, ∑ w : Fin n → Y × Yr,
          if (a, fun i => (w i).1) = (m, y) then
            ((1 : ℝ) / (M : ℝ)) * relayTransSeq W n M enc relay a (fun i => (w i).2) (fun i => (w i).1)
          else 0
      else 0) =
      ((1 : ℝ) / (M : ℝ)) * ∑ yr : Fin n → Yr, ∑ y : Fin n → Y,
        if dec y ≠ m then relayTransSeq W n M enc relay m yr y else 0 := by
    intro m
    trans ∑ y : Fin n → Y, ∑ w : Fin n → Y × Yr,
        if dec y ≠ m ∧ (fun i => (w i).1) = y then
          ((1 : ℝ) / (M : ℝ)) * relayTransSeq W n M enc relay m (fun i => (w i).2) (fun i => (w i).1)
        else 0
    · refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hne : dec y ≠ m
      · rw [ite_eq_left hne]
        rw [Finset.sum_eq_single m]
        · refine Finset.sum_congr rfl fun w _ => by simp [Prod.mk.injEq, hne]
        · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hne]
    · rw [Finset.sum_comm]
      trans ∑ w : Fin n → Y × Yr,
          if dec (fun i => (w i).1) ≠ m then
            ((1 : ℝ) / (M : ℝ)) * relayTransSeq W n M enc relay m (fun i => (w i).2) (fun i => (w i).1)
          else 0
      · refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_eq_single (fun i => (w i).1)]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · let zipE : (Fin n → Y × Yr) ≃ (Fin n → Y) × (Fin n → Yr) :=
          { toFun := fun w => (fun i => (w i).1, fun i => (w i).2)
            invFun := fun p i => (p.1 i, p.2 i)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        refine (Fintype.sum_equiv zipE _
          (fun p : (Fin n → Y) × (Fin n → Yr) =>
            if dec p.1 ≠ m then ((1 : ℝ) / (M : ℝ)) * relayTransSeq W n M enc relay m p.2 p.1 else 0)
          (fun _ => rfl)).trans ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  refine (Finset.sum_congr rfl fun y _ => ?_).trans (hswap m)
  split_ifs
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => by
      dsimp only [relayCodeJoint]; split_ifs <;> rfl
  · rfl

/-- If every blocklength-`n` relay code `(enc, relay)` on `W` satisfies
    `I(M; Y^n) ≤ n * C` (with `0 ≤ C`), then `relayCapacity W ≤ C`. -/
theorem relayCapacity_le_of_mi_le (W : RelayChannel X Xr Y Yr) (C : ℝ) (hC0 : 0 ≤ C)
    (hmi : ∀ (n M : ℕ) (hM : 0 < M) (enc : Fin M → Fin n → X)
      (relay : ∀ i : Fin n, (Fin i.1 → Yr) → Xr),
      mutualInfo ((relayCodeJoint W n M hM enc relay).map fun mw => (mw.1, fun i => (mw.2 i).1)) ≤
        (n : ℝ) * C) :
    relayCapacity W ≤ C := by
  unfold relayCapacity
  refine Real.sSup_le ?_ hC0
  intro R hR
  rcases hR with ⟨hR0, hach⟩
  by_cases hRzero : R = 0
  · subst hRzero; exact hC0
  · have hRpos : 0 < R := lt_of_le_of_ne hR0 (Ne.symm hRzero)
    by_contra hlt
    have hlt : C < R := lt_of_not_ge hlt
    set ε : ℝ := min (1 / 2 : ℝ) ((R - C) / (4 * R))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hε_mul : ε * R ≤ (R - C) / 4 := by
      have h1 : ε ≤ (R - C) / (4 * R) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hRpos)
      have h3 : (R - C) / (4 * R) * R = (R - C) / 4 := by field_simp [ne_of_gt hRpos]
      linarith
    have hgap_pos : 0 < (1 - ε) * R - C := by linarith
    obtain ⟨N₁, hN₁⟩ := hach ε hε_pos
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / R)
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt (2 / ((1 - ε) * R - C))
    let n : ℕ := max (max N₁ 1) (max N₂ N₃)
    have hn1 : n ≥ N₁ := le_trans (le_max_left N₁ 1) (le_max_left _ _)
    have hn2 : (N₂ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_left N₂ N₃) (le_max_right _ _)
    have hn3 : (N₃ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_right N₂ N₃) (le_max_right _ _)
    have hnR_ge2 : (2 : ℝ) ≤ (n : ℝ) * R :=
      le_of_lt ((div_lt_iff₀ hRpos).mp (lt_of_lt_of_le hN₂ hn2))
    have hngap_gt2 : (2 : ℝ) < (n : ℝ) * ((1 - ε) * R - C) :=
      (div_lt_iff₀ hgap_pos).mp (lt_of_lt_of_le hN₃ hn3)
    set M : ℕ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
    obtain ⟨enc, relay, dec, herr⟩ := hN₁ n hn1
    dsimp only at herr
    have hpow_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hnR_ge2
    have hhalf_le_floor : (2 : ℝ) ^ ((n : ℝ) * R) / 2 ≤
        (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) := by
      have hfl := Nat.sub_one_lt_floor ((2 : ℝ) ^ ((n : ℝ) * R))
      linarith
    have hfloor_ge2 : 2 ≤ Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) := by
      have h2_le : (2 : ℝ) ≤ (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) := by linarith
      exact_mod_cast h2_le
    have hM_ge2 : 2 ≤ M := le_trans hfloor_ge2 (Nat.le_max_right 1 _)
    have hM_pos : 0 < M := by omega
    have hM_ge_pow : (2 : ℝ) ^ ((n : ℝ) * R - 1) ≤ (M : ℝ) := by
      have hsub : (2 : ℝ) ^ ((n : ℝ) * R - 1) = (2 : ℝ) ^ ((n : ℝ) * R) / 2 := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      have hfl_le_M : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast Nat.le_max_right 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
      linarith
    have hlogM_ge : (n : ℝ) * R - 1 ≤ log2 (M : ℝ) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R - 1) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have hlog_pow : log2 ((2 : ℝ) ^ ((n : ℝ) * R - 1)) = (n : ℝ) * R - 1 := by
        unfold log2
        rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), mul_div_cancel_right₀ _ (ne_of_gt hlog2_pos)]
      rw [← hlog_pow]
      unfold log2
      exact div_le_div_of_nonneg_right (Real.log_le_log hpow_pos hM_ge_pow) (le_of_lt hlog2_pos)
    let P_MY := (relayCodeJoint W n M hM_pos enc relay).map (fun mw => (mw.1, fun i => (mw.2 i).1))
    have hpe_le : estErrorProb P_MY dec ≤ ε := by
      rw [relayCodeJoint_estErrorProb_eq W n M hM_pos enc relay dec]; exact herr
    have hpe0 : 0 ≤ estErrorProb P_MY dec := estErrorProb_nonneg P_MY dec
    have hpe1 : estErrorProb P_MY dec ≤ 1 := estErrorProb_le_one P_MY dec
    have hfano := fano_inequality P_MY dec (by simpa using hM_ge2)
    rw [Fintype.card_fin] at hfano
    have hcut := hmi n M hM_pos enc relay
    have hHM : shannonEntropy P_MY.fst = log2 (M : ℝ) := by
      have : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩
      have hfst : P_MY.fst = (relayCodeJoint W n M hM_pos enc relay).fst := by
        classical
        refine probDist_ext fun m => ?_
        simp only [P_MY, ProbDist.fst, ProbDist.map]
        rw [Finset.sum_comm]
        trans ∑ mw : Fin M × (Fin n → Y × Yr),
            if mw.1 = m then (relayCodeJoint W n M hM_pos enc relay).pmf mw else 0
        · refine Finset.sum_congr rfl fun mw _ => ?_
          rw [Finset.sum_eq_single (fun i => (mw.2 i).1)]
          · simp
          · intro y _ hne; simp [Prod.mk.injEq, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
          · simp
          · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [ha]
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [hfst, relayCodeJoint_fst_eq W n M hM_pos enc relay,
        (shannonEntropy_eq_log2_card_iff (ProbDist.uniform (α := Fin M))).mpr rfl, Fintype.card_fin]
    have hid : log2 (M : ℝ) = condEntropy P_MY + mutualInfo P_MY := by
      unfold condEntropy mutualInfo; linarith [hHM]
    have hbin : binaryEntropy (estErrorProb P_MY dec) ≤ 1 :=
      InfoTheory.Known.binaryEntropy_le_one hpe0 hpe1
    have hlog_sub : log2 ((M : ℝ) - 1) ≤ log2 (M : ℝ) := by
      unfold log2
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
        linarith
      exact div_le_div_of_nonneg_right (Real.log_le_log hM1 (by linarith)) (le_of_lt hlog2_pos)
    have hmul_pe : estErrorProb P_MY dec * log2 ((M : ℝ) - 1) ≤
        estErrorProb P_MY dec * log2 (M : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_sub hpe0
    have hlogM_nonneg : 0 ≤ log2 (M : ℝ) := by linarith
    have h1 : (1 - estErrorProb P_MY dec) * log2 (M : ℝ) ≤ (n : ℝ) * C + 1 := by linarith
    have h2 : (1 - ε) * log2 (M : ℝ) ≤ (1 - estErrorProb P_MY dec) * log2 (M : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hlogM_nonneg
    have h3 : (1 - ε) * ((n : ℝ) * R - 1) ≤ (1 - ε) * log2 (M : ℝ) :=
      mul_le_mul_of_nonneg_left hlogM_ge (by have : ε ≤ 1 / 2 := min_le_left _ _; linarith)
    linarith

end ChongMotaniDefinitions

end InfoTheory.Solutions.RelayChannelSupport.ChongMotani
