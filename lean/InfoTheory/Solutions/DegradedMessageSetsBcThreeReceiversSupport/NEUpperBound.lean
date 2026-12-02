import InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport.SimplexCert

/-!
# Arbitrary-Cardinality Upper Bound on `nairElGamalInnerBound W_eb`

Proves Claim 3 + Claim 4: for EVERY `(R₀, R₁) ∈ nairElGamalInnerBound W_eb` (across all finite
auxiliary cardinalities `(k₁, k₂, k₃) ∈ ℕ³`, all joint laws `P`, and topological closure),
```
(4 / 3 : ℝ) * R₀ + R₁ ≤ 155325 / 100000.
```

## Proof structure
1. **BEC entropy identity**: for any `P : ProbDist (α × Fin 3)`, the `BEC_{1/16}` output `Y₁`
   satisfies `H(A, Y₁) = h(1/16) + (1/16) H(A) + (15/16) H(A, X)`. Hence for every `A`,
   `I(X; Y₁ | A) = (15/16) (H(X, A) - H(A))`.
2. **Pure-`P` reduction**: combining NE inequalities 9 & 10 with weights `(1/3, 1/3)` and applying
   `condMutualInfo_nonneg` three times (`I(U₂; U₃ | U₁, X) ≥ 0`, `I(X; U₂ | U₁, Y₂) ≥ 0`,
   `I(X; U₃ | U₁, Y₃) ≥ 0`) yields an exact `U₁`-decomposable bound.
3. **Per-`u₁` slice bound**: conditioning on `U₁ = u₁` with `P(u₁) > 0`, the 3-case pointwise
   Blackwell inequality + `four_mul_mul_one_sub_le_binaryEntropy` + one-line 2-bit data processing
   (`klDivergence_channel_le`) reduces each slice to `simplexObj p₀ p₁ p₂ μ ≤ 7215 / 10000`.
4. **Dual slope separation + closure**: combining with `T2_bound` (`≤ 83175 / 100000`) gives
   `(4/3) R₀ + R₁ ≤ 155325 / 100000`, which persists under `closure`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.DegradedMessageSetsBcThreeReceivers

namespace InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport

noncomputable section

/-! ### 1. Basic `ProbDist` & Entropy Algebra Helpers -/

private lemma probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; exact funext h

private lemma probDist_map_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist α) (f : α → β) (g : β → γ) :
    (P.map f).map g = P.map (g ∘ f) := by
  classical
  apply probDist_ext; intro c
  unfold ProbDist.map; dsimp only [Function.comp]
  have hinner : ∀ b : β,
      (if g b = c then ∑ a : α, if f a = b then P.pmf a else 0 else 0) =
        ∑ a : α, if g b = c then (if f a = b then P.pmf a else 0) else 0 := by
    intro b; split_ifs <;> simp
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : g (f a) = c
  · rw [Finset.sum_eq_single (f a)]
    · simp [h]
    · intro b _ hne; simp [hne.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro b _
      split_ifs with h1 h2
      · exfalso; exact h (h2 ▸ h1)
      · rfl
      · rfl

private lemma probDist_map_fst {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) : P.map Prod.fst = P.fst := by
  classical
  apply probDist_ext; intro a
  unfold ProbDist.map ProbDist.fst; dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma probDist_map_snd {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) : P.map Prod.snd = P.snd := by
  classical
  apply probDist_ext; intro b
  unfold ProbDist.map ProbDist.snd; dsimp only
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single b]
  · simp
  · intro b' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma negPLogP_mul_pos {c p : ℝ} (hc : 0 < c) (hp : 0 ≤ p) :
    negPLogP (c * p) = -c * p * log2 c + c * negPLogP p := by
  by_cases h0 : p ≤ 0
  · have hp0 : p = 0 := le_antisymm h0 hp
    simp [hp0, negPLogP]
  · have hp_pos : 0 < p := lt_of_not_ge h0
    have hcp_pos : 0 < c * p := mul_pos hc hp_pos
    unfold negPLogP
    rw [ite_eq_right (not_le.mpr hcp_pos), ite_eq_right (not_le.mpr hp_pos)]
    unfold log2
    rw [Real.log_mul hc.ne' hp_pos.ne']
    ring

/-- Adding a deterministic function `f(a)` to a random variable `A` does not change entropy:
    `H(A, f(A)) = H(A)`. -/
private lemma shannonEntropy_map_pair_det {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (f : α → β) :
    shannonEntropy (P.map (fun a => (a, f a))) = shannonEntropy P := by
  classical
  unfold shannonEntropy ProbDist.map
  dsimp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hne
    rw [Finset.sum_eq_zero fun a' _ => by
      split_ifs with h
      · exact absurd ((Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2) hne.symm
      · rfl, negPLogP_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Entropy is invariant under injective pushforwards. -/
private lemma shannonEntropy_map_inj {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) {f : α → β} (hf : Function.Injective f) :
    shannonEntropy (P.map f) = shannonEntropy P := by
  classical
  unfold shannonEntropy ProbDist.map
  dsimp only
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun a _ b _ h => hf h)]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ hne
      have : f a' ≠ f a := fun h => hne (hf h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    rw [Finset.sum_eq_zero]
    · exact negPLogP_zero
    · intro a _
      have hne : f a ≠ b := fun h => hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, h⟩)
      simp [hne]

/-! ### 2. `W_eb` Channel Marginal Reductions & BEC Entropy Identity -/

/-- The joint distribution `J` of `((U₁, U₂, U₃, X), (Y₁, Y₂, Y₃))` on `W_eb`. -/
def ebJoint {k₁ k₂ k₃ : ℕ} (P : ProbDist (Fin k₁ × Fin k₂ × Fin k₃ × Fin 3)) :
    ProbDist ((Fin k₁ × Fin k₂ × Fin k₃ × Fin 3) × (Fin 4 × Fin 2 × Fin 2)) where
  pmf := fun z => P.pmf z.1 * W_eb.trans z.1.2.2.2 z.2
  nonneg := fun z => mul_nonneg (P.nonneg z.1) (W_eb.nonneg z.1.2.2.2 z.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, W_eb.sum_one, mul_one, P.sum_one]

/-- Marginal of `(g(t), Y₂)` under `ebJoint P` equals `(g(t), f2(x))` under `P`. -/
private lemma ebJoint_map_Y2 {k₁ k₂ k₃ : ℕ} {α : Type*} [Fintype α]
    (P : ProbDist (Fin k₁ × Fin k₂ × Fin k₃ × Fin 3))
    (g : (Fin k₁ × Fin k₂ × Fin k₃ × Fin 3) → α) :
    (ebJoint P).map (fun z => (g z.1, z.2.2.1)) = P.map (fun t => (g t, f2 t.2.2.2)) := by
  classical
  apply probDist_ext; rintro ⟨a, y2⟩
  unfold ProbDist.map ebJoint; dsimp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases hg : g t = a
  · subst hg
    by_cases hy2 : f2 t.2.2.2 = y2
    · subst hy2
      simp only [Prod.mk.injEq, true_and, ↓reduceIte]
      have hinner : ∀ y1 : Fin 4,
          ∑ y23 : Fin 2 × Fin 2,
            (if y23.1 = f2 t.2.2.2 then
              P.pmf t * (becTrans t.2.2.2 y1 * (if y23.1 = f2 t.2.2.2 then 1 else 0) *
                (if y23.2 = f3 t.2.2.2 then 1 else 0)) else 0) =
          P.pmf t * becTrans t.2.2.2 y1 := by
        intro y1
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (f2 t.2.2.2)]
        · simp [Finset.sum_ite_eq']
        · intro b _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      dsimp only [W_eb]
      simp_rw [hinner, ← Finset.mul_sum, becTrans_sum_one, mul_one]
    · simp only [Prod.mk.injEq, true_and, hy2, ↓reduceIte]
      refine Finset.sum_eq_zero fun y1 _ => Finset.sum_eq_zero fun y23 _ => ?_
      dsimp only [W_eb]
      by_cases h1 : y23.1 = y2
      · simp [h1, Ne.symm hy2]
      · simp [h1]
  · simp only [Prod.mk.injEq, hg, false_and, ↓reduceIte]
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl

/-- Marginal of `(g(t), Y₃)` under `ebJoint P` equals `(g(t), f3(x))` under `P`. -/
private lemma ebJoint_map_Y3 {k₁ k₂ k₃ : ℕ} {α : Type*} [Fintype α]
    (P : ProbDist (Fin k₁ × Fin k₂ × Fin k₃ × Fin 3))
    (g : (Fin k₁ × Fin k₂ × Fin k₃ × Fin 3) → α) :
    (ebJoint P).map (fun z => (g z.1, z.2.2.2)) = P.map (fun t => (g t, f3 t.2.2.2)) := by
  classical
  apply probDist_ext; rintro ⟨a, y3⟩
  unfold ProbDist.map ebJoint; dsimp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases hg : g t = a
  · subst hg
    by_cases hy3 : f3 t.2.2.2 = y3
    · subst hy3
      simp only [Prod.mk.injEq, true_and, ↓reduceIte]
      have hinner : ∀ y1 : Fin 4,
          ∑ y23 : Fin 2 × Fin 2,
            (if y23.2 = f3 t.2.2.2 then
              P.pmf t * (becTrans t.2.2.2 y1 * (if y23.1 = f2 t.2.2.2 then 1 else 0) *
                (if y23.2 = f3 t.2.2.2 then 1 else 0)) else 0) =
          P.pmf t * becTrans t.2.2.2 y1 := by
        intro y1
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (f2 t.2.2.2)]
        · rw [Finset.sum_eq_single (f3 t.2.2.2)]
          · simp
          · intro c _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      dsimp only [W_eb]
      simp_rw [hinner, ← Finset.mul_sum, becTrans_sum_one, mul_one]
    · simp only [Prod.mk.injEq, true_and, hy3, ↓reduceIte]
      refine Finset.sum_eq_zero fun y1 _ => Finset.sum_eq_zero fun y23 _ => ?_
      dsimp [W_eb]
      split_ifs with h1 _ h3
      · exfalso; exact hy3 (h1 ▸ h3.symm)
      · ring
      · ring
      · ring
      · rfl
  · simp only [Prod.mk.injEq, hg, false_and, ↓reduceIte]
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl

/-- Marginal of `g(t)` under `ebJoint P` equals `g(t)` under `P`. -/
private lemma ebJoint_map_left {k₁ k₂ k₃ : ℕ} {α : Type*} [Fintype α]
    (P : ProbDist (Fin k₁ × Fin k₂ × Fin k₃ × Fin 3))
    (g : (Fin k₁ × Fin k₂ × Fin k₃ × Fin 3) → α) :
    (ebJoint P).map (fun z => g z.1) = P.map g := by
  classical
  apply probDist_ext; intro a
  unfold ProbDist.map ebJoint; dsimp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hg : g t = a
  · simp only [hg, ↓reduceIte, ← Finset.mul_sum, W_eb.sum_one, mul_one]
  · simp [hg]

/-- Exact BEC entropy identity: for any `g(t)`,
    `H(Y₁, g(t)) = h(1/16) + (1/16) H(g(t)) + (15/16) H(g(t), X)`. -/
private lemma ebJoint_entropy_Y1_pair {k₁ k₂ k₃ : ℕ} {α : Type*} [Fintype α]
    (P : ProbDist (Fin k₁ × Fin k₂ × Fin k₃ × Fin 3))
    (g : (Fin k₁ × Fin k₂ × Fin k₃ × Fin 3) → α) :
    shannonEntropy ((ebJoint P).map (fun z => (z.2.1, g z.1))) =
      binaryEntropy (1 / 16) + (1 / 16 : ℝ) * shannonEntropy (P.map g) +
        (15 / 16 : ℝ) * shannonEntropy (P.map (fun t => (g t, t.2.2.2))) := by
  classical
  -- Compute exact PMF of `Q := (ebJoint P).map (fun z => (z.2.1, g z.1))`
  set Q := (ebJoint P).map (fun z => (z.2.1, g z.1))
  have hQ_pmf : ∀ (y1 : Fin 4) (a : α),
      Q.pmf (y1, a) = ∑ t : Fin k₁ × Fin k₂ × Fin k₃ × Fin 3,
        if g t = a then P.pmf t * becTrans t.2.2.2 y1 else 0 := by
    intro y1 a
    unfold Q ProbDist.map ebJoint; dsimp only
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_prod_type]
    by_cases hg : g t = a
    · rw [Finset.sum_eq_single y1]
      · simp only [hg, Prod.mk.injEq, and_self, ↓reduceIte]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (f2 t.2.2.2)]
        · rw [Finset.sum_eq_single (f3 t.2.2.2)]
          · simp [W_eb]
          · intro c _ hne; simp [W_eb, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [W_eb, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y1' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hg, ↓reduceIte]
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hg]
  have hQ_erase : ∀ a : α, Q.pmf (3, a) = (1 / 16 : ℝ) * (P.map g).pmf a := by
    intro a
    rw [hQ_pmf 3 a]
    unfold ProbDist.map; dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp [becTrans]; ring
  have hQ_val : ∀ (x : Fin 3) (a : α),
      Q.pmf (x.castSucc, a) = (15 / 16 : ℝ) * (P.map (fun t => (g t, t.2.2.2))).pmf (a, x) := by
    intro x a
    rw [hQ_pmf x.castSucc a]
    unfold ProbDist.map; dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hne3 : x.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last x).ne
    by_cases hg : g t = a
    · by_cases hx : t.2.2.2 = x
      · simp [hg, hx, becTrans, hne3]; ring
      · have hne : x.castSucc ≠ t.2.2.2.castSucc := fun h => hx (Fin.castSucc_injective _ h).symm
        simp [hg, hx, becTrans, hne3, hne]
    · simp [hg]
  -- Split `shannonEntropy Q` over `y1 : Fin 4` into `0, 1, 2` (`x.castSucc`) and `3` (erasure)
  unfold shannonEntropy
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  have hsum3 : ∑ a : α, negPLogP (Q.pmf (3, a)) =
      negPLogP (1 / 16) + (1 / 16 : ℝ) * ∑ a : α, negPLogP ((P.map g).pmf a) := by
    simp_rw [hQ_erase, negPLogP_mul_pos (by norm_num : (0 : ℝ) < 1 / 16) ((P.map g).nonneg _)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hfirst : ∑ a : α, -(1 / 16 : ℝ) * (P.map g).pmf a * log2 (1 / 16) = negPLogP (1 / 16) := by
      have : ∀ a : α, -(1 / 16 : ℝ) * (P.map g).pmf a * log2 (1 / 16) =
          (P.map g).pmf a * (-(1 / 16 : ℝ) * log2 (1 / 16)) := fun _ => by ring
      simp_rw [this, ← Finset.sum_mul, (P.map g).sum_one, one_mul]
      unfold negPLogP; norm_num
    rw [hfirst]
  have hsum012 : (∑ a : α, negPLogP (Q.pmf (0, a))) + (∑ a : α, negPLogP (Q.pmf (1, a))) +
      (∑ a : α, negPLogP (Q.pmf (2, a))) =
      negPLogP (15 / 16) + (15 / 16 : ℝ) *
        ∑ ax : α × Fin 3, negPLogP ((P.map (fun t => (g t, t.2.2.2))).pmf ax) := by
    have hcast : (∑ a : α, negPLogP (Q.pmf (0, a))) + (∑ a : α, negPLogP (Q.pmf (1, a))) +
        (∑ a : α, negPLogP (Q.pmf (2, a))) =
        ∑ x : Fin 3, ∑ a : α, negPLogP (Q.pmf (x.castSucc, a)) := by
      rw [Fin.sum_univ_three]; rfl
    rw [hcast]
    simp_rw [hQ_val, negPLogP_mul_pos (by norm_num : (0 : ℝ) < 15 / 16)
      ((P.map (fun t => (g t, t.2.2.2))).nonneg _)]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · have h1 : ∀ x : Fin 3, ∑ a : α, -(15 / 16 : ℝ) *
          (P.map (fun t => (g t, t.2.2.2))).pmf (a, x) * log2 (15 / 16) =
          (∑ a : α, (P.map (fun t => (g t, t.2.2.2))).pmf (a, x)) *
            (-(15 / 16 : ℝ) * log2 (15 / 16)) := fun x => by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [h1, ← Finset.sum_mul]
      have htot : ∑ x : Fin 3, ∑ a : α, (P.map (fun t => (g t, t.2.2.2))).pmf (a, x) = 1 := by
        rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (P.map (fun t => (g t, t.2.2.2))).sum_one
      rw [htot, one_mul]
      unfold negPLogP; norm_num
    · simp_rw [← Finset.mul_sum]
      congr 1
      rw [Fintype.sum_prod_type]
      exact Finset.sum_comm
  have hb : binaryEntropy (1 / 16) = negPLogP (1 / 16) + negPLogP (15 / 16) := by
    unfold binaryEntropy; norm_num
  rw [hb]
  linarith

/-- For ANY auxiliary `g(t)`, `I(X; Y₁ | g(t)) = (15 / 16) * (H(g(t), X) - H(g(t)))` on `W_eb`. -/
private lemma ebJoint_condMutualInfo_X_Y1 {k₁ k₂ k₃ : ℕ} {α : Type*} [Fintype α]
    (P : ProbDist (Fin k₁ × Fin k₂ × Fin k₃ × Fin 3))
    (g : (Fin k₁ × Fin k₂ × Fin k₃ × Fin 3) → α) :
    condMutualInfo ((ebJoint P).map (fun z => (z.1.2.2.2, z.2.1, g z.1))) =
      (15 / 16 : ℝ) * (shannonEntropy (P.map (fun t => (g t, t.2.2.2))) -
        shannonEntropy (P.map g)) := by
  unfold condMutualInfo; dsimp only
  -- Identify all four entropy terms
  have h1 : shannonEntropy (((ebJoint P).map (fun z => (z.1.2.2.2, z.2.1, g z.1))).map
      (fun t => (t.1, t.2.2))) = shannonEntropy (P.map (fun t => (g t, t.2.2.2))) := by
    rw [probDist_map_comp]
    have hEq : (ebJoint P).map ((fun t : Fin 3 × Fin 4 × α => (t.1, t.2.2)) ∘
        (fun z => (z.1.2.2.2, z.2.1, g z.1))) = P.map (fun t => (t.2.2.2, g t)) :=
      ebJoint_map_left P (fun t => (t.2.2.2, g t))
    rw [hEq, ← shannonEntropy_swap, probDist_map_comp]; rfl
  have h2 : shannonEntropy (((ebJoint P).map (fun z => (z.1.2.2.2, z.2.1, g z.1))).map
      (fun t => (t.2.1, t.2.2))) =
      binaryEntropy (1 / 16) + (1 / 16 : ℝ) * shannonEntropy (P.map g) +
        (15 / 16 : ℝ) * shannonEntropy (P.map (fun t => (g t, t.2.2.2))) := by
    rw [probDist_map_comp]
    exact ebJoint_entropy_Y1_pair P g
  have h3 : shannonEntropy (((ebJoint P).map (fun z => (z.1.2.2.2, z.2.1, g z.1))).map
      (fun t => t.2.2)) = shannonEntropy (P.map g) := by
    rw [probDist_map_comp]
    exact congrArg shannonEntropy (ebJoint_map_left P g)
  have h4 : shannonEntropy ((ebJoint P).map (fun z => (z.1.2.2.2, z.2.1, g z.1))) =
      binaryEntropy (1 / 16) + shannonEntropy (P.map (fun t => (g t, t.2.2.2))) := by
    let e : (Fin 3 × Fin 4 × α) ≃ (Fin 4 × (α × Fin 3)) :=
      { toFun := fun t => (t.2.1, (t.2.2, t.1))
        invFun := fun s => (s.2.2, s.1, s.2.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]
    have hbec := ebJoint_entropy_Y1_pair P (fun t => (g t, t.2.2.2))
    have hdet : shannonEntropy (P.map (fun t => ((g t, t.2.2.2), t.2.2.2))) =
        shannonEntropy (P.map (fun t => (g t, t.2.2.2))) := by
      have hcomp : P.map (fun t => ((g t, t.2.2.2), t.2.2.2)) =
          (P.map (fun t => (g t, t.2.2.2))).map (fun ax => (ax, ax.2)) := by
        rw [probDist_map_comp]; rfl
      rw [hcomp, shannonEntropy_map_pair_det]
    have hmap_eq : (ebJoint P).map (e ∘ fun z => (z.1.2.2.2, z.2.1, g z.1)) =
        (ebJoint P).map (fun z => (z.2.1, (g z.1, z.1.2.2.2))) := rfl
    rw [hmap_eq, hbec, hdet]
    ring
  rw [h1, h2, h3, h4]
  ring

/-! ### 3. Conditioning Decomposition `H(B | A) = ∑ P(a) H(B | A = a)` -/

/-- Conditional distribution `P_{B | A = a}` given `P.fst.pmf a > 0`. -/
def condDist {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) (a : α) (ha : 0 < P.fst.pmf a) : ProbDist β where
  pmf := fun b => P.pmf (a, b) / P.fst.pmf a
  nonneg := fun b => div_nonneg (P.nonneg (a, b)) ha.le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self ha.ne'

private lemma condEntropy_eq_sum_cond {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) :
    shannonEntropy P - shannonEntropy P.fst =
      ∑ a : α, if h : 0 < P.fst.pmf a then P.fst.pmf a * shannonEntropy (condDist P a h) else 0 := by
  unfold shannonEntropy
  rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : 0 < P.fst.pmf a
  · simp only [ha, ↓reduceDIte]
    have hterm : ∀ b : β,
        negPLogP (P.pmf (a, b)) =
          -P.pmf (a, b) * log2 (P.fst.pmf a) +
            P.fst.pmf a * negPLogP ((condDist P a ha).pmf b) := by
      intro b
      have heq : P.pmf (a, b) = P.fst.pmf a * (condDist P a ha).pmf b := by
        dsimp [condDist]; field_simp [ha.ne']
      conv_lhs => rw [heq]
      rw [negPLogP_mul_pos ha ((condDist P a ha).nonneg b)]
      have hmul : -P.fst.pmf a * (condDist P a ha).pmf b = -P.pmf (a, b) := by linarith
      rw [hmul]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hfirst : ∑ b : β, -P.pmf (a, b) * log2 (P.fst.pmf a) = negPLogP (P.fst.pmf a) := by
      simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
      change -(P.fst.pmf a * log2 (P.fst.pmf a)) = negPLogP (P.fst.pmf a)
      unfold negPLogP
      rw [ite_eq_right (not_le.mpr ha)]
      ring
    rw [hfirst]
    ring
  · simp only [ha, ↓reduceDIte]
    have ha0 : P.fst.pmf a = 0 := le_antisymm (not_lt.mp ha) (P.fst.nonneg a)
    have hall : ∀ b : β, P.pmf (a, b) = 0 := fun b => by
      have hle : P.pmf (a, b) ≤ P.fst.pmf a :=
        Finset.single_le_sum (fun b' _ => P.nonneg (a, b')) (Finset.mem_univ b)
      linarith [P.nonneg (a, b)]
    simp [ha0, hall, negPLogP]

private lemma condDist_map {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β)) (f : β → γ) (Q : ProbDist (α × γ))
    (hQ : Q = P.map (fun ab => (ab.1, f ab.2)))
    (a : α) (ha : 0 < P.fst.pmf a) (ha' : 0 < Q.fst.pmf a) :
    condDist Q a ha' = (condDist P a ha).map f := by
  classical
  subst hQ
  apply probDist_ext; intro c
  have hfst : (P.map (fun ab => (ab.1, f ab.2))).fst.pmf a = P.fst.pmf a := by
    have : (P.map (fun ab => (ab.1, f ab.2))).fst = P.fst := by
      rw [← probDist_map_fst, probDist_map_comp]; exact probDist_map_fst P
    rw [this]
  unfold condDist; dsimp only
  rw [hfst]
  unfold ProbDist.map; dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : f b = c <;> simp [hb]
  · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 4. Per-`u₁` Slice Bound (Blackwell 3-Case + `4q(1-q) ≤ h(q)` + 2-Bit DPI + `simplexObj_le`) -/

private lemma shannonEntropy_fin3 (Q : ProbDist (Fin 3)) :
    shannonEntropy Q = negPLogP (Q.pmf 0) + negPLogP (Q.pmf 1) + negPLogP (Q.pmf 2) := by
  unfold shannonEntropy; rw [Fin.sum_univ_three]

private lemma shannonEntropy_fin2_eq_binaryEntropy (Q : ProbDist (Fin 2)) :
    shannonEntropy Q = binaryEntropy (Q.pmf 1) := by
  have hsum : Q.pmf 0 + Q.pmf 1 = 1 := by
    have := Q.sum_one; rw [Fin.sum_univ_two] at this; exact this
  unfold shannonEntropy binaryEntropy
  rw [Fin.sum_univ_two, show Q.pmf 0 = 1 - Q.pmf 1 by linarith, add_comm]

private lemma slice_bound {k₂ k₃ : ℕ} (Q : ProbDist (Fin k₂ × Fin k₃ × Fin 3)) :
    let Q_X := Q.map (fun t => t.2.2)
    let Q_Y2 := Q.map (fun t => f2 t.2.2)
    let Q_Y3 := Q.map (fun t => f3 t.2.2)
    let Q_U2Y2 := Q.map (fun t => (t.1, f2 t.2.2))
    let Q_U3Y3 := Q.map (fun t => (t.2.1, f3 t.2.2))
    let Q_U2U3 := Q.map (fun t => (t.1, t.2.1))
    (15 / 16 : ℝ) * (shannonEntropy Q_X - (2 / 3 : ℝ) * shannonEntropy Q_Y2 -
        (2 / 3 : ℝ) * shannonEntropy Q_Y3)
      - (1 / 24 : ℝ) * ((shannonEntropy Q_U2Y2 - shannonEntropy Q_U2Y2.fst) +
        (shannonEntropy Q_U3Y3 - shannonEntropy Q_U3Y3.fst))
      - (17 / 48 : ℝ) * mutualInfo Q_U2U3
      + (591 / 1000 : ℝ) * (Q_X.pmf 1 + Q_X.pmf 2) ≤ 7215 / 10000 := by
  classical
  dsimp only
  set Q_X := Q.map (fun t => t.2.2)
  set Q_Y2 := Q.map (fun t => f2 t.2.2)
  set Q_Y3 := Q.map (fun t => f3 t.2.2)
  set Q_U2Y2 := Q.map (fun t => (t.1, f2 t.2.2))
  set Q_U3Y3 := Q.map (fun t => (t.2.1, f3 t.2.2))
  set Q_U2U3 := Q.map (fun t => (t.1, t.2.1))
  set p0 := Q_X.pmf 0
  set p1 := Q_X.pmf 1
  set p2 := Q_X.pmf 2
  have hp0 : 0 ≤ p0 := Q_X.nonneg 0
  have hp1 : 0 ≤ p1 := Q_X.nonneg 1
  have hp2 : 0 ≤ p2 := Q_X.nonneg 2
  have hpsum : p0 + p1 + p2 = 1 := by
    have := Q_X.sum_one; rw [Fin.sum_univ_three] at this; exact this
  -- Identify `Q_Y2.pmf 1 = p2` and `Q_Y3.pmf 1 = p1`
  have hY2_1 : Q_Y2.pmf 1 = p2 := by
    unfold Q_Y2 p2 Q_X ProbDist.map; dsimp only
    refine Finset.sum_congr rfl fun t _ => ?_
    have : f2 t.2.2 = 1 ↔ t.2.2 = 2 := by
      unfold f2; split_ifs with h <;> simp [h]
    simp [this]
  have hY3_1 : Q_Y3.pmf 1 = p1 := by
    unfold Q_Y3 p1 Q_X ProbDist.map; dsimp only
    refine Finset.sum_congr rfl fun t _ => ?_
    have : f3 t.2.2 = 1 ↔ t.2.2 = 1 := by
      unfold f3; split_ifs with h <;> simp [h]
    simp [this]
  -- Posterior expectations `ŷ₂(u₂) = P(Y₂ = 1 | U₂ = u₂)` and `ŷ₃(u₃) = P(Y₃ = 1 | U₃ = u₃)`
  let y2hat : Fin k₂ → ℝ := fun u2 =>
    if h : 0 < Q_U2Y2.fst.pmf u2 then Q_U2Y2.pmf (u2, 1) / Q_U2Y2.fst.pmf u2 else 0
  let y3hat : Fin k₃ → ℝ := fun u3 =>
    if h : 0 < Q_U3Y3.fst.pmf u3 then Q_U3Y3.pmf (u3, 1) / Q_U3Y3.fst.pmf u3 else 0
  have hy2_bounds : ∀ u2, 0 ≤ y2hat u2 ∧ y2hat u2 ≤ 1 := fun u2 => by
    dsimp only [y2hat]
    split_ifs with h
    · refine ⟨div_nonneg (Q_U2Y2.nonneg _) h.le, (div_le_one h).mpr ?_⟩
      exact Finset.single_le_sum (fun b _ => Q_U2Y2.nonneg (u2, b)) (Finset.mem_univ 1)
    · norm_num
  have hy3_bounds : ∀ u3, 0 ≤ y3hat u3 ∧ y3hat u3 ≤ 1 := fun u3 => by
    dsimp only [y3hat]
    split_ifs with h
    · refine ⟨div_nonneg (Q_U3Y3.nonneg _) h.le, (div_le_one h).mpr ?_⟩
      exact Finset.single_le_sum (fun b _ => Q_U3Y3.nonneg (u3, b)) (Finset.mem_univ 1)
    · norm_num
  -- Marginals match `Q_U2U3.fst` and `Q_U2U3.snd`
  have hfst_U2 : Q_U2Y2.fst = Q_U2U3.fst := by
    rw [← probDist_map_fst, ← probDist_map_fst, probDist_map_comp, probDist_map_comp]; rfl
  have hfst_U3 : Q_U3Y3.fst = Q_U2U3.snd := by
    rw [← probDist_map_fst, ← probDist_map_snd, probDist_map_comp, probDist_map_comp]; rfl
  have hU2U3_pmf : ∀ u2 u3, Q_U2U3.pmf (u2, u3) = ∑ x : Fin 3, Q.pmf (u2, u3, x) := by
    intro u2 u3
    unfold Q_U2U3 ProbDist.map; dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u2]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single u3]
      · simp
      · intro u3' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u2' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hU2Y2_1 : ∀ u2, Q_U2Y2.pmf (u2, 1) = ∑ u3 : Fin k₃, Q.pmf (u2, u3, 2) := by
    intro u2
    unfold Q_U2Y2 ProbDist.map; dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u2]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u3 _ => ?_
      rw [Fin.sum_univ_three]; simp [f2]
    · intro u2' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hU3Y3_1 : ∀ u3, Q_U3Y3.pmf (u3, 1) = ∑ u2 : Fin k₂, Q.pmf (u2, u3, 1) := by
    intro u3
    unfold Q_U3Y3 ProbDist.map; dsimp only
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u2 _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u3]
    · rw [Fin.sum_univ_three]; simp [f3]
    · intro u3' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hU2Y2_mul : ∀ u2, Q_U2Y2.fst.pmf u2 * y2hat u2 = Q_U2Y2.pmf (u2, 1) := fun u2 => by
    dsimp only [y2hat]
    split_ifs with h
    · exact mul_div_cancel₀ _ h.ne'
    · have h0 : Q_U2Y2.fst.pmf u2 = 0 := le_antisymm (not_lt.mp h) (Q_U2Y2.fst.nonneg u2)
      have hle : Q_U2Y2.pmf (u2, 1) ≤ Q_U2Y2.fst.pmf u2 :=
        Finset.single_le_sum (fun b _ => Q_U2Y2.nonneg (u2, b)) (Finset.mem_univ 1)
      have h1 : Q_U2Y2.pmf (u2, 1) = 0 := le_antisymm (by linarith) (Q_U2Y2.nonneg _)
      rw [h0, zero_mul, h1]
  have hU3Y3_mul : ∀ u3, Q_U3Y3.fst.pmf u3 * y3hat u3 = Q_U3Y3.pmf (u3, 1) := fun u3 => by
    dsimp only [y3hat]
    split_ifs with h
    · exact mul_div_cancel₀ _ h.ne'
    · have h0 : Q_U3Y3.fst.pmf u3 = 0 := le_antisymm (not_lt.mp h) (Q_U3Y3.fst.nonneg u3)
      have hle : Q_U3Y3.pmf (u3, 1) ≤ Q_U3Y3.fst.pmf u3 :=
        Finset.single_le_sum (fun b _ => Q_U3Y3.nonneg (u3, b)) (Finset.mem_univ 1)
      have h1 : Q_U3Y3.pmf (u3, 1) = 0 := le_antisymm (by linarith) (Q_U3Y3.nonneg _)
      rw [h0, zero_mul, h1]
  -- Define `mu = E[ŷ₂ ŷ₃]`
  set mu : ℝ := ∑ u2 : Fin k₂, ∑ u3 : Fin k₃, Q_U2U3.pmf (u2, u3) * y2hat u2 * y3hat u3
  have hmu0 : 0 ≤ mu := Finset.sum_nonneg fun u2 _ => Finset.sum_nonneg fun u3 _ =>
    mul_nonneg (mul_nonneg (Q_U2U3.nonneg _) (hy2_bounds u2).1) (hy3_bounds u3).1
  have hmu_le_p2 : mu ≤ p2 := by
    calc mu
      _ ≤ ∑ u2 : Fin k₂, ∑ u3 : Fin k₃, Q_U2U3.pmf (u2, u3) * y2hat u2 := by
          refine Finset.sum_le_sum fun u2 _ => Finset.sum_le_sum fun u3 _ => ?_
          exact mul_le_of_le_one_right
            (mul_nonneg (Q_U2U3.nonneg _) (hy2_bounds u2).1) (hy3_bounds u3).2
      _ = ∑ u2 : Fin k₂, Q_U2U3.fst.pmf u2 * y2hat u2 := by
          refine Finset.sum_congr rfl fun u2 _ => ?_
          rw [← Finset.sum_mul]; rfl
      _ = ∑ u2 : Fin k₂, Q_U2Y2.pmf (u2, 1) := by
          refine Finset.sum_congr rfl fun u2 _ => ?_
          rw [← hfst_U2, hU2Y2_mul]
      _ = p2 := by
          simp_rw [hU2Y2_1]
          unfold p2 Q_X ProbDist.map; dsimp only
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u2 _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u3 _ => ?_
          rw [Fin.sum_univ_three]; simp
  have hmu_le_p1 : mu ≤ p1 := by
    calc mu
      _ ≤ ∑ u2 : Fin k₂, ∑ u3 : Fin k₃, Q_U2U3.pmf (u2, u3) * y3hat u3 := by
          refine Finset.sum_le_sum fun u2 _ => Finset.sum_le_sum fun u3 _ => ?_
          have hnn : 0 ≤ Q_U2U3.pmf (u2, u3) * y3hat u3 :=
            mul_nonneg (Q_U2U3.nonneg _) (hy3_bounds u3).1
          calc Q_U2U3.pmf (u2, u3) * y2hat u2 * y3hat u3
            _ = (Q_U2U3.pmf (u2, u3) * y3hat u3) * y2hat u2 := by ring
            _ ≤ Q_U2U3.pmf (u2, u3) * y3hat u3 := mul_le_of_le_one_right hnn (hy2_bounds u2).2
      _ = ∑ u3 : Fin k₃, Q_U2U3.snd.pmf u3 * y3hat u3 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u3 _ => ?_
          rw [← Finset.sum_mul]; rfl
      _ = ∑ u3 : Fin k₃, Q_U3Y3.pmf (u3, 1) := by
          refine Finset.sum_congr rfl fun u3 _ => ?_
          rw [← hfst_U3, hU3Y3_mul]
      _ = p1 := by
          simp_rw [hU3Y3_1]
          rw [Finset.sum_comm]
          unfold p1 Q_X ProbDist.map; dsimp only
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u2 _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u3 _ => ?_
          rw [Fin.sum_univ_three]; simp
  -- Step A: Pointwise 3-case Blackwell inequality + `4 q (1 - q) ≤ h(q)`:
  -- `4 * mu ≤ H(Y₂ | U₂) + H(Y₃ | U₃)`.
  have hblackwell : 4 * mu ≤
      (shannonEntropy Q_U2Y2 - shannonEntropy Q_U2Y2.fst) +
      (shannonEntropy Q_U3Y3 - shannonEntropy Q_U3Y3.fst) := by
    have hmu_split : mu ≤
        (∑ u2 : Fin k₂, Q_U2Y2.fst.pmf u2 * y2hat u2 * (1 - y2hat u2)) +
        (∑ u3 : Fin k₃, Q_U3Y3.fst.pmf u3 * y3hat u3 * (1 - y3hat u3)) := by
      have hpt : ∀ (u2 : Fin k₂) (u3 : Fin k₃) (x : Fin 3),
          Q.pmf (u2, u3, x) * y2hat u2 * y3hat u3 ≤
            Q.pmf (u2, u3, x) * y2hat u2 * (if x = 2 then 0 else 1) +
            Q.pmf (u2, u3, x) * y3hat u3 * (if x = 1 then 0 else 1) := by
        intro u2 u3 x
        have ⟨h20, h21⟩ := hy2_bounds u2
        have ⟨h30, h31⟩ := hy3_bounds u3
        fin_cases x
        · have hq := Q.nonneg (u2, u3, 0); simp; nlinarith [mul_nonneg hq h20, mul_nonneg hq h30]
        · have hq := Q.nonneg (u2, u3, 1); simp; nlinarith [mul_nonneg hq h20]
        · have hq := Q.nonneg (u2, u3, 2); simp; nlinarith [mul_nonneg hq h30]
      have hsum_le :
          ∑ u2 : Fin k₂, ∑ u3 : Fin k₃, ∑ x : Fin 3, Q.pmf (u2, u3, x) * y2hat u2 * y3hat u3 ≤
          (∑ u2 : Fin k₂, ∑ u3 : Fin k₃, ∑ x : Fin 3,
              Q.pmf (u2, u3, x) * y2hat u2 * (if x = 2 then 0 else 1)) +
          (∑ u2 : Fin k₂, ∑ u3 : Fin k₃, ∑ x : Fin 3,
              Q.pmf (u2, u3, x) * y3hat u3 * (if x = 1 then 0 else 1)) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun u2 _ => Finset.sum_le_sum fun u3 _ =>
          Finset.sum_le_sum fun x _ => hpt u2 u3 x
      have hlhs : ∑ u2 : Fin k₂, ∑ u3 : Fin k₃, ∑ x : Fin 3,
          Q.pmf (u2, u3, x) * y2hat u2 * y3hat u3 = mu := by
        refine Finset.sum_congr rfl fun u2 _ => Finset.sum_congr rfl fun u3 _ => ?_
        simp_rw [← Finset.sum_mul, hU2U3_pmf]
      have hrhs1 : ∑ u2 : Fin k₂, ∑ u3 : Fin k₃, ∑ x : Fin 3,
          Q.pmf (u2, u3, x) * y2hat u2 * (if x = 2 then 0 else 1) =
          ∑ u2 : Fin k₂, Q_U2Y2.fst.pmf u2 * y2hat u2 * (1 - y2hat u2) := by
        refine Finset.sum_congr rfl fun u2 _ => ?_
        have hinner : ∑ u3 : Fin k₃, ∑ x : Fin 3,
            Q.pmf (u2, u3, x) * y2hat u2 * (if x = 2 then 0 else 1) =
            (Q_U2U3.fst.pmf u2 - Q_U2Y2.pmf (u2, 1)) * y2hat u2 := by
          have hsub : ∀ u3 : Fin k₃, ∑ x : Fin 3,
              Q.pmf (u2, u3, x) * y2hat u2 * (if x = 2 then 0 else 1) =
              (Q_U2U3.pmf (u2, u3) - Q.pmf (u2, u3, 2)) * y2hat u2 := fun u3 => by
            rw [hU2U3_pmf, Fin.sum_univ_three, Fin.sum_univ_three]; simp; ring
          simp_rw [hsub, ← Finset.sum_mul, Finset.sum_sub_distrib, hU2Y2_1]; rfl
        rw [hinner, ← hfst_U2]
        have hm := hU2Y2_mul u2
        rw [← hm]; ring
      have hrhs2 : ∑ u2 : Fin k₂, ∑ u3 : Fin k₃, ∑ x : Fin 3,
          Q.pmf (u2, u3, x) * y3hat u3 * (if x = 1 then 0 else 1) =
          ∑ u3 : Fin k₃, Q_U3Y3.fst.pmf u3 * y3hat u3 * (1 - y3hat u3) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u3 _ => ?_
        have hinner : ∑ u2 : Fin k₂, ∑ x : Fin 3,
            Q.pmf (u2, u3, x) * y3hat u3 * (if x = 1 then 0 else 1) =
            (Q_U2U3.snd.pmf u3 - Q_U3Y3.pmf (u3, 1)) * y3hat u3 := by
          have hsub : ∀ u2 : Fin k₂, ∑ x : Fin 3,
              Q.pmf (u2, u3, x) * y3hat u3 * (if x = 1 then 0 else 1) =
              (Q_U2U3.pmf (u2, u3) - Q.pmf (u2, u3, 1)) * y3hat u3 := fun u2 => by
            rw [hU2U3_pmf, Fin.sum_univ_three, Fin.sum_univ_three]; simp; ring
          simp_rw [hsub, ← Finset.sum_mul, Finset.sum_sub_distrib, hU3Y3_1]; rfl
        rw [hinner, ← hfst_U3]
        have hm := hU3Y3_mul u3
        rw [← hm]; ring
      linarith
    have hH2 : 4 * (∑ u2 : Fin k₂, Q_U2Y2.fst.pmf u2 * y2hat u2 * (1 - y2hat u2)) ≤
        shannonEntropy Q_U2Y2 - shannonEntropy Q_U2Y2.fst := by
      rw [condEntropy_eq_sum_cond, Finset.mul_sum]
      refine Finset.sum_le_sum fun u2 _ => ?_
      split_ifs with h
      · rw [shannonEntropy_fin2_eq_binaryEntropy]
        have hval : (condDist Q_U2Y2 u2 h).pmf 1 = y2hat u2 := by
          simp [condDist, y2hat, h]
        rw [hval]
        have hb := four_mul_mul_one_sub_le_binaryEntropy (hy2_bounds u2).1 (hy2_bounds u2).2
        have hmul := mul_le_mul_of_nonneg_left hb h.le
        linarith
      · have h0 : Q_U2Y2.fst.pmf u2 = 0 := le_antisymm (not_lt.mp h) (Q_U2Y2.fst.nonneg u2)
        simp [h0]
    have hH3 : 4 * (∑ u3 : Fin k₃, Q_U3Y3.fst.pmf u3 * y3hat u3 * (1 - y3hat u3)) ≤
        shannonEntropy Q_U3Y3 - shannonEntropy Q_U3Y3.fst := by
      rw [condEntropy_eq_sum_cond, Finset.mul_sum]
      refine Finset.sum_le_sum fun u3 _ => ?_
      split_ifs with h
      · rw [shannonEntropy_fin2_eq_binaryEntropy]
        have hval : (condDist Q_U3Y3 u3 h).pmf 1 = y3hat u3 := by
          simp [condDist, y3hat, h]
        rw [hval]
        have hb := four_mul_mul_one_sub_le_binaryEntropy (hy3_bounds u3).1 (hy3_bounds u3).2
        have hmul := mul_le_mul_of_nonneg_left hb h.le
        linarith
      · have h0 : Q_U3Y3.fst.pmf u3 = 0 := le_antisymm (not_lt.mp h) (Q_U3Y3.fst.nonneg u3)
        simp [h0]
    linarith
  -- Step B: One-line 2-bit data processing `I(Z₂; Z₃) ≤ I(U₂; U₃)` via `klDivergence_channel_le`!
  let WZ : DMC (Fin k₂ × Fin k₃) (Bool × Bool) :=
    { trans := fun u z =>
        (if z.1 then y2hat u.1 else 1 - y2hat u.1) *
        (if z.2 then y3hat u.2 else 1 - y3hat u.2)
      nonneg := fun u z => by
        have ⟨h20, h21⟩ := hy2_bounds u.1
        have ⟨h30, h31⟩ := hy3_bounds u.2
        cases z.1 <;> cases z.2 <;> simp <;> nlinarith
      sum_one := fun u => by
        rw [Fintype.sum_prod_type]
        simp [Fintype.sum_bool]; ring }
  have hac_prod : AbsCont Q_U2U3 (Q_U2U3.fst.prod Q_U2U3.snd) := by
    intro u h0
    dsimp [ProbDist.prod] at h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · have hle : Q_U2U3.pmf u ≤ Q_U2U3.fst.pmf u.1 :=
        Finset.single_le_sum (fun b _ => Q_U2U3.nonneg (u.1, b)) (Finset.mem_univ u.2)
      linarith [Q_U2U3.nonneg u]
    · have hle : Q_U2U3.pmf u ≤ Q_U2U3.snd.pmf u.2 :=
        Finset.single_le_sum (fun a _ => Q_U2U3.nonneg (a, u.2)) (Finset.mem_univ u.1)
      linarith [Q_U2U3.nonneg u]
  have hdpi := klDivergence_channel_le WZ Q_U2U3 (Q_U2U3.fst.prod Q_U2U3.snd) hac_prod
  rw [← mutualInfo_eq_klDivergence Q_U2U3] at hdpi
  set PZ := (WZ.joint Q_U2U3).snd
  -- Identify `PZ` marginals and joint entries in terms of `(p0, p1, p2, mu)`!
  have hPZ_tt : PZ.pmf (true, true) = mu := by
    unfold PZ ProbDist.snd DMC.joint WZ; dsimp only
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u2 _ => Finset.sum_congr rfl fun u3 _ => by simp; ring
  have hPZ_fst_t : PZ.fst.pmf true = p2 := by
    unfold ProbDist.fst PZ ProbDist.snd DMC.joint WZ; dsimp only
    rw [Fintype.sum_bool, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    have h1 : ∀ u2 : Fin k₂, ∑ u3 : Fin k₃,
        (Q_U2U3.pmf (u2, u3) * (y2hat u2 * y3hat u3) +
          Q_U2U3.pmf (u2, u3) * (y2hat u2 * (1 - y3hat u3))) = Q_U2Y2.pmf (u2, 1) := by
      intro u2
      have : ∀ u3, Q_U2U3.pmf (u2, u3) * (y2hat u2 * y3hat u3) +
          Q_U2U3.pmf (u2, u3) * (y2hat u2 * (1 - y3hat u3)) = Q_U2U3.pmf (u2, u3) * y2hat u2 :=
        fun _ => by ring
      simp_rw [this, ← Finset.sum_mul]
      change Q_U2U3.fst.pmf u2 * y2hat u2 = _
      rw [← hfst_U2, hU2Y2_mul]
    simp only [↓reduceIte, Bool.false_eq_true]
    simp_rw [h1, hU2Y2_1]
    unfold p2 Q_X ProbDist.map; dsimp only
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u2 _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u3 _ => ?_
    rw [Fin.sum_univ_three]; simp
  have hPZ_snd_t : PZ.snd.pmf true = p1 := by
    have hsum_b : PZ.snd.pmf true = PZ.pmf (true, true) + PZ.pmf (false, true) := by
      unfold ProbDist.snd; dsimp only; rw [Fintype.sum_bool]
    rw [hsum_b]
    unfold PZ ProbDist.snd DMC.joint WZ; dsimp only
    rw [← Finset.sum_add_distrib, Fintype.sum_prod_type_right]
    have h1 : ∀ u3 : Fin k₃, ∑ u2 : Fin k₂,
        (Q_U2U3.pmf (u2, u3) * (y2hat u2 * y3hat u3) +
          Q_U2U3.pmf (u2, u3) * ((1 - y2hat u2) * y3hat u3)) = Q_U3Y3.pmf (u3, 1) := by
      intro u3
      have : ∀ u2, Q_U2U3.pmf (u2, u3) * (y2hat u2 * y3hat u3) +
          Q_U2U3.pmf (u2, u3) * ((1 - y2hat u2) * y3hat u3) = Q_U2U3.pmf (u2, u3) * y3hat u3 :=
        fun _ => by ring
      simp_rw [this, ← Finset.sum_mul]
      change Q_U2U3.snd.pmf u3 * y3hat u3 = _
      rw [← hfst_U3, hU3Y3_mul]
    simp only [↓reduceIte, Bool.false_eq_true]
    simp_rw [h1, hU3Y3_1]
    rw [Finset.sum_comm]
    unfold p1 Q_X ProbDist.map; dsimp only
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u2 _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u3 _ => ?_
    rw [Fin.sum_univ_three]; simp
  have hPZ_prod : (WZ.joint (Q_U2U3.fst.prod Q_U2U3.snd)).snd = PZ.fst.prod PZ.snd := by
    apply probDist_ext; rintro ⟨z2, z3⟩
    unfold ProbDist.snd ProbDist.prod DMC.joint WZ; dsimp only
    rw [Fintype.sum_prod_type]
    have hfac : (∑ u2 : Fin k₂, ∑ u3 : Fin k₃,
        Q_U2U3.fst.pmf u2 * Q_U2U3.snd.pmf u3 *
          ((if z2 = true then y2hat u2 else 1 - y2hat u2) *
           (if z3 = true then y3hat u3 else 1 - y3hat u3))) =
        (∑ u2 : Fin k₂, Q_U2U3.fst.pmf u2 * (if z2 = true then y2hat u2 else 1 - y2hat u2)) *
        (∑ u3 : Fin k₃, Q_U2U3.snd.pmf u3 * (if z3 = true then y3hat u3 else 1 - y3hat u3)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u2 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u3 _ => by ring
    change (∑ u2 : Fin k₂, ∑ u3 : Fin k₃,
        Q_U2U3.fst.pmf u2 * Q_U2U3.snd.pmf u3 *
          ((if z2 = true then y2hat u2 else 1 - y2hat u2) *
           (if z3 = true then y3hat u3 else 1 - y3hat u3))) = _
    rw [hfac]
    have hm1 : ∑ u2 : Fin k₂, Q_U2U3.fst.pmf u2 * (if z2 = true then y2hat u2 else 1 - y2hat u2) =
        PZ.fst.pmf z2 := by
      have hsum_f : PZ.fst.pmf true + PZ.fst.pmf false = 1 := by
        have := PZ.fst.sum_one; rw [Fintype.sum_bool] at this; exact this
      cases z2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : ∑ u2 : Fin k₂, Q_U2U3.fst.pmf u2 * (1 - y2hat u2) =
            1 - ∑ u2 : Fin k₂, Q_U2U3.fst.pmf u2 * y2hat u2 := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Q_U2U3.fst.sum_one]
        rw [this]
        have ht : ∑ u2 : Fin k₂, Q_U2U3.fst.pmf u2 * y2hat u2 = PZ.fst.pmf true := by
          rw [hPZ_fst_t]
          simp_rw [← hfst_U2, hU2Y2_mul, hU2Y2_1]
          unfold p2 Q_X ProbDist.map; dsimp only
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u2 _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u3 _ => ?_
          rw [Fin.sum_univ_three]; simp
        linarith
      · simp only [↓reduceIte]
        rw [hPZ_fst_t]
        simp_rw [← hfst_U2, hU2Y2_mul, hU2Y2_1]
        unfold p2 Q_X ProbDist.map; dsimp only
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u2 _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u3 _ => ?_
        rw [Fin.sum_univ_three]; simp
    have hm2 : ∑ u3 : Fin k₃, Q_U2U3.snd.pmf u3 * (if z3 = true then y3hat u3 else 1 - y3hat u3) =
        PZ.snd.pmf z3 := by
      have hsum_s : PZ.snd.pmf true + PZ.snd.pmf false = 1 := by
        have := PZ.snd.sum_one; rw [Fintype.sum_bool] at this; exact this
      cases z3
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : ∑ u3 : Fin k₃, Q_U2U3.snd.pmf u3 * (1 - y3hat u3) =
            1 - ∑ u3 : Fin k₃, Q_U2U3.snd.pmf u3 * y3hat u3 := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Q_U2U3.snd.sum_one]
        rw [this]
        have ht : ∑ u3 : Fin k₃, Q_U2U3.snd.pmf u3 * y3hat u3 = PZ.snd.pmf true := by
          rw [hPZ_snd_t]
          simp_rw [← hfst_U3, hU3Y3_mul, hU3Y3_1]
          rw [Finset.sum_comm]
          unfold p1 Q_X ProbDist.map; dsimp only
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u2 _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u3 _ => ?_
          rw [Fin.sum_univ_three]; simp
        linarith
      · simp only [↓reduceIte]
        rw [hPZ_snd_t]
        simp_rw [← hfst_U3, hU3Y3_mul, hU3Y3_1]
        rw [Finset.sum_comm]
        unfold p1 Q_X ProbDist.map; dsimp only
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u2 _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u3 _ => ?_
        rw [Fin.sum_univ_three]; simp
    rw [hm1, hm2]; rfl
  rw [hPZ_prod, ← mutualInfo_eq_klDivergence PZ] at hdpi
  -- Express `mutualInfo PZ` in terms of `p0, p1, p2, mu`
  have hPZ_tf : PZ.pmf (true, false) = p2 - mu := by
    have := hPZ_fst_t; unfold ProbDist.fst at this; dsimp only at this; rw [Fintype.sum_bool] at this
    linarith [hPZ_tt]
  have hPZ_ft : PZ.pmf (false, true) = p1 - mu := by
    have := hPZ_snd_t; unfold ProbDist.snd at this; dsimp only at this; rw [Fintype.sum_bool] at this
    linarith [hPZ_tt]
  have hPZ_ff : PZ.pmf (false, false) = p0 + mu := by
    have hsumZ := PZ.sum_one
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at hsumZ
    linarith [hPZ_tt, hPZ_tf, hPZ_ft, hpsum]
  have hMI_PZ : mutualInfo PZ =
      binaryEntropy p2 + binaryEntropy p1 -
        (negPLogP (p0 + mu) + negPLogP (p1 - mu) + negPLogP (p2 - mu) + negPLogP mu) := by
    unfold mutualInfo
    have hf : shannonEntropy PZ.fst = binaryEntropy p2 := by
      have hs : PZ.fst.pmf true + PZ.fst.pmf false = 1 := by
        have := PZ.fst.sum_one; rw [Fintype.sum_bool] at this; exact this
      unfold shannonEntropy binaryEntropy
      rw [Fintype.sum_bool, hPZ_fst_t, show PZ.fst.pmf false = 1 - p2 by linarith]
    have hs : shannonEntropy PZ.snd = binaryEntropy p1 := by
      have hs' : PZ.snd.pmf true + PZ.snd.pmf false = 1 := by
        have := PZ.snd.sum_one; rw [Fintype.sum_bool] at this; exact this
      unfold shannonEntropy binaryEntropy
      rw [Fintype.sum_bool, hPZ_snd_t, show PZ.snd.pmf false = 1 - p1 by linarith]
    have hj : shannonEntropy PZ =
        negPLogP (p0 + mu) + negPLogP (p1 - mu) + negPLogP (p2 - mu) + negPLogP mu := by
      unfold shannonEntropy
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
        hPZ_tt, hPZ_tf, hPZ_ft, hPZ_ff]
      ring
    rw [hf, hs, hj]
  -- Combine Steps A, B, and `simplexObj_le`!
  have hHX : shannonEntropy Q_X = negPLogP p0 + negPLogP p1 + negPLogP p2 := shannonEntropy_fin3 Q_X
  have hHY2 : shannonEntropy Q_Y2 = binaryEntropy p2 := by
    rw [shannonEntropy_fin2_eq_binaryEntropy, hY2_1]
  have hHY3 : shannonEntropy Q_Y3 = binaryEntropy p1 := by
    rw [shannonEntropy_fin2_eq_binaryEntropy, hY3_1]
  have hcert := simplexObj_le hp0 hp1 hp2 hpsum hmu0 hmu_le_p1 hmu_le_p2
  unfold simplexObj at hcert
  rw [hHX, hHY2, hHY3]
  rw [hMI_PZ] at hdpi
  linarith

/-! ### 5. Main Arbitrary-Cardinality Upper Bound Theorem -/

/-- Every `(R₀, R₁)` in the unclosed Nair–El Gamal inner bound on `W_eb` obeys
    `(4/3) R₀ + R₁ ≤ 155325 / 100000`. -/
private lemma unclosed_nairElGamal_linear_ub {r : ℝ × ℝ}
    (h0 : 0 ≤ r.1) (h1 : 0 ≤ r.2)
    {k₁ k₂ k₃ : ℕ} (P : ProbDist (Fin k₁ × Fin k₂ × Fin k₃ × Fin 3))
    (hineq9 :
      2 * r.1 + r.2 ≤
        mutualInfo ((ebJoint P).map (fun z => ((z.1.1, z.1.2.1), z.2.2.1))) +
        mutualInfo ((ebJoint P).map (fun z => ((z.1.1, z.1.2.2.1), z.2.2.2))) +
        condMutualInfo ((ebJoint P).map (fun z => (z.1.2.2.2, z.2.1, (z.1.1, z.1.2.1, z.1.2.2.1)))) -
        condMutualInfo (P.map (fun t => ((t.1, t.2.1), (t.1, t.2.2.1), t.1))))
    (hineq10 :
      2 * r.1 + 2 * r.2 ≤
        mutualInfo ((ebJoint P).map (fun z => ((z.1.1, z.1.2.1), z.2.2.1))) +
        condMutualInfo ((ebJoint P).map (fun z => (z.1.2.2.2, z.2.1, (z.1.1, z.1.2.1)))) +
        mutualInfo ((ebJoint P).map (fun z => ((z.1.1, z.1.2.2.1), z.2.2.2))) +
        condMutualInfo ((ebJoint P).map (fun z => (z.1.2.2.2, z.2.1, (z.1.1, z.1.2.2.1)))) -
        condMutualInfo (P.map (fun t => ((t.1, t.2.1), (t.1, t.2.2.1), t.1)))) :
    (4 / 3 : ℝ) * r.1 + r.2 ≤ 155325 / 100000 := by
  classical
  -- Rewrite all `ebJoint` terms into pure `P` entropies!
  rw [ebJoint_map_Y2 P (fun t => (t.1, t.2.1)),
      ebJoint_map_Y3 P (fun t => (t.1, t.2.2.1)),
      ebJoint_condMutualInfo_X_Y1 P (fun t => (t.1, t.2.1, t.2.2.1))] at hineq9
  rw [ebJoint_map_Y2 P (fun t => (t.1, t.2.1)),
      ebJoint_map_Y3 P (fun t => (t.1, t.2.2.1)),
      ebJoint_condMutualInfo_X_Y1 P (fun t => (t.1, t.2.1)),
      ebJoint_condMutualInfo_X_Y1 P (fun t => (t.1, t.2.2.1))] at hineq10
  -- Name the pure-`P` entropy quantities
  set HU1 := shannonEntropy (P.map (fun t => t.1))
  set HV2 := shannonEntropy (P.map (fun t => (t.1, t.2.1)))
  set HV3 := shannonEntropy (P.map (fun t => (t.1, t.2.2.1)))
  set HV23 := shannonEntropy (P.map (fun t => (t.1, t.2.1, t.2.2.1)))
  set HY2 := shannonEntropy (P.map (fun t => f2 t.2.2.2))
  set HY3 := shannonEntropy (P.map (fun t => f3 t.2.2.2))
  set HU1X := shannonEntropy (P.map (fun t => (t.1, t.2.2.2)))
  set HU1Y2 := shannonEntropy (P.map (fun t => (t.1, f2 t.2.2.2)))
  set HU1Y3 := shannonEntropy (P.map (fun t => (t.1, f3 t.2.2.2)))
  set HV2X := shannonEntropy (P.map (fun t => ((t.1, t.2.1), t.2.2.2)))
  set HV3X := shannonEntropy (P.map (fun t => ((t.1, t.2.2.1), t.2.2.2)))
  set HV23X := shannonEntropy (P.map (fun t => ((t.1, t.2.1, t.2.2.1), t.2.2.2)))
  set HV2Y2 := shannonEntropy (P.map (fun t => ((t.1, t.2.1), f2 t.2.2.2)))
  set HV3Y3 := shannonEntropy (P.map (fun t => ((t.1, t.2.2.1), f3 t.2.2.2)))
  -- Helper: expand `IV2Y2`, `IV3Y3`, `IV2V3gU1` in terms of these entropies
  have hI2 : mutualInfo (P.map (fun t => ((t.1, t.2.1), f2 t.2.2.2))) = HV2 + HY2 - HV2Y2 := by
    unfold mutualInfo
    rw [← probDist_map_fst, ← probDist_map_snd, probDist_map_comp, probDist_map_comp]; rfl
  have hI3 : mutualInfo (P.map (fun t => ((t.1, t.2.2.1), f3 t.2.2.2))) = HV3 + HY3 - HV3Y3 := by
    unfold mutualInfo
    rw [← probDist_map_fst, ← probDist_map_snd, probDist_map_comp, probDist_map_comp]; rfl
  have hI23 : condMutualInfo (P.map (fun t => ((t.1, t.2.1), (t.1, t.2.2.1), t.1))) =
      HV2 + HV3 - HV23 - HU1 := by
    unfold condMutualInfo; dsimp only
    rw [probDist_map_comp, probDist_map_comp, probDist_map_comp]
    have ha : shannonEntropy (P.map (fun t => ((t.1, t.2.1), t.1))) = HV2 := by
      have : P.map (fun t => ((t.1, t.2.1), t.1)) =
          (P.map (fun t => (t.1, t.2.1))).map (fun p => (p, p.1)) := by
        rw [probDist_map_comp]; rfl
      rw [this, shannonEntropy_map_pair_det]
    have hb : shannonEntropy (P.map (fun t => ((t.1, t.2.2.1), t.1))) = HV3 := by
      have : P.map (fun t => ((t.1, t.2.2.1), t.1)) =
          (P.map (fun t => (t.1, t.2.2.1))).map (fun p => (p, p.1)) := by
        rw [probDist_map_comp]; rfl
      rw [this, shannonEntropy_map_pair_det]
    have hc : shannonEntropy (P.map (fun t => ((t.1, t.2.1), (t.1, t.2.2.1), t.1))) = HV23 := by
      have hcomp : P.map (fun t => ((t.1, t.2.1), (t.1, t.2.2.1), t.1)) =
          (P.map (fun t => (t.1, t.2.1, t.2.2.1))).map (fun q => ((q.1, q.2.1), (q.1, q.2.2), q.1)) := by
        rw [probDist_map_comp]; rfl
      rw [hcomp, shannonEntropy_map_inj _ (fun ⟨a1,b1,c1⟩ ⟨a2,b2,c2⟩ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2.1.2))]
    change shannonEntropy (P.map (fun t => ((t.1, t.2.1), t.1))) +
        shannonEntropy (P.map (fun t => ((t.1, t.2.2.1), t.1))) -
        shannonEntropy (P.map (fun t => ((t.1, t.2.1), (t.1, t.2.2.1), t.1))) - HU1 = _
    rw [ha, hb, hc]
  -- Three strong subadditivity (`condMutualInfo_nonneg`) bounds:
  -- (1) `I(U₂; U₃ | U₁, X) ≥ 0`: `HV23X ≤ HV2X + HV3X - HU1X`
  have hssa1 : HV23X ≤ HV2X + HV3X - HU1X := by
    have hnn := condMutualInfo_nonneg (P.map (fun t => (t.2.1, t.2.2.1, (t.1, t.2.2.2))))
    unfold condMutualInfo at hnn; dsimp only at hnn
    rw [probDist_map_comp, probDist_map_comp, probDist_map_comp] at hnn
    have e1 : shannonEntropy (P.map (fun t => (t.2.1, (t.1, t.2.2.2)))) = HV2X := by
      let eq1 : (Fin k₂ × Fin k₁ × Fin 3) ≃ ((Fin k₁ × Fin k₂) × Fin 3) :=
        { toFun := fun s => ((s.2.1, s.1), s.2.2), invFun := fun s => (s.1.2, s.1.1, s.2)
          left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      rw [← shannonEntropy_map_equiv eq1, probDist_map_comp]; rfl
    have e2 : shannonEntropy (P.map (fun t => (t.2.2.1, (t.1, t.2.2.2)))) = HV3X := by
      let eq2 : (Fin k₃ × Fin k₁ × Fin 3) ≃ ((Fin k₁ × Fin k₃) × Fin 3) :=
        { toFun := fun s => ((s.2.1, s.1), s.2.2), invFun := fun s => (s.1.2, s.1.1, s.2)
          left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      rw [← shannonEntropy_map_equiv eq2, probDist_map_comp]; rfl
    have e3 : shannonEntropy (P.map (fun t => (t.2.1, t.2.2.1, (t.1, t.2.2.2)))) = HV23X := by
      let eq3 : (Fin k₂ × Fin k₃ × Fin k₁ × Fin 3) ≃ ((Fin k₁ × Fin k₂ × Fin k₃) × Fin 3) :=
        { toFun := fun s => ((s.2.2.1, s.1, s.2.1), s.2.2.2)
          invFun := fun s => (s.1.2.1, s.1.2.2, s.1.1, s.2)
          left_inv := fun ⟨_, _, _, _⟩ => rfl, right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
      rw [← shannonEntropy_map_equiv eq3, probDist_map_comp]; rfl
    change 0 ≤ shannonEntropy (P.map (fun t => (t.2.1, (t.1, t.2.2.2)))) +
        shannonEntropy (P.map (fun t => (t.2.2.1, (t.1, t.2.2.2)))) -
        shannonEntropy (P.map (fun t => (t.2.1, t.2.2.1, (t.1, t.2.2.2)))) - HU1X at hnn
    rw [e1, e2, e3] at hnn; linarith
  -- (2) `I(X; U₂ | U₁, Y₂) ≥ 0`: `HV2X - HV2Y2 ≤ HU1X - HU1Y2`
  have hssa2 : HV2X - HV2Y2 ≤ HU1X - HU1Y2 := by
    have hnn := condMutualInfo_nonneg (P.map (fun t => (t.2.2.2, t.2.1, (t.1, f2 t.2.2.2))))
    unfold condMutualInfo at hnn; dsimp only at hnn
    rw [probDist_map_comp, probDist_map_comp, probDist_map_comp] at hnn
    have e1 : shannonEntropy (P.map (fun t => (t.2.2.2, (t.1, f2 t.2.2.2)))) = HU1X := by
      have hcomp : P.map (fun t => (t.2.2.2, (t.1, f2 t.2.2.2))) =
          (P.map (fun t => (t.1, t.2.2.2))).map (fun p => (p.2, (p.1, f2 p.2))) := by
        rw [probDist_map_comp]; rfl
      rw [hcomp, shannonEntropy_map_inj _ (fun ⟨a1, x1⟩ ⟨a2, x2⟩ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.1)]
    have e2 : shannonEntropy (P.map (fun t => (t.2.1, (t.1, f2 t.2.2.2)))) = HV2Y2 := by
      let eq2 : (Fin k₂ × Fin k₁ × Fin 2) ≃ ((Fin k₁ × Fin k₂) × Fin 2) :=
        { toFun := fun s => ((s.2.1, s.1), s.2.2), invFun := fun s => (s.1.2, s.1.1, s.2)
          left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      rw [← shannonEntropy_map_equiv eq2, probDist_map_comp]; rfl
    have e3 : shannonEntropy (P.map (fun t => (t.2.2.2, t.2.1, (t.1, f2 t.2.2.2)))) = HV2X := by
      have hcomp : P.map (fun t => (t.2.2.2, t.2.1, (t.1, f2 t.2.2.2))) =
          (P.map (fun t => ((t.1, t.2.1), t.2.2.2))).map (fun p => (p.2, p.1.2, (p.1.1, f2 p.2))) := by
        rw [probDist_map_comp]; rfl
      rw [hcomp, shannonEntropy_map_inj _ (fun ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.2.2.1 h.2.1) h.1)]
    change 0 ≤ shannonEntropy (P.map (fun t => (t.2.2.2, (t.1, f2 t.2.2.2)))) +
        shannonEntropy (P.map (fun t => (t.2.1, (t.1, f2 t.2.2.2)))) -
        shannonEntropy (P.map (fun t => (t.2.2.2, t.2.1, (t.1, f2 t.2.2.2)))) - HU1Y2 at hnn
    rw [e1, e2, e3] at hnn; linarith
  -- (3) `I(X; U₃ | U₁, Y₃) ≥ 0`: `HV3X - HV3Y3 ≤ HU1X - HU1Y3`
  have hssa3 : HV3X - HV3Y3 ≤ HU1X - HU1Y3 := by
    have hnn := condMutualInfo_nonneg (P.map (fun t => (t.2.2.2, t.2.2.1, (t.1, f3 t.2.2.2))))
    unfold condMutualInfo at hnn; dsimp only at hnn
    rw [probDist_map_comp, probDist_map_comp, probDist_map_comp] at hnn
    have e1 : shannonEntropy (P.map (fun t => (t.2.2.2, (t.1, f3 t.2.2.2)))) = HU1X := by
      have hcomp : P.map (fun t => (t.2.2.2, (t.1, f3 t.2.2.2))) =
          (P.map (fun t => (t.1, t.2.2.2))).map (fun p => (p.2, (p.1, f3 p.2))) := by
        rw [probDist_map_comp]; rfl
      rw [hcomp, shannonEntropy_map_inj _ (fun ⟨a1, x1⟩ ⟨a2, x2⟩ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.1)]
    have e2 : shannonEntropy (P.map (fun t => (t.2.2.1, (t.1, f3 t.2.2.2)))) = HV3Y3 := by
      let eq2 : (Fin k₃ × Fin k₁ × Fin 2) ≃ ((Fin k₁ × Fin k₃) × Fin 2) :=
        { toFun := fun s => ((s.2.1, s.1), s.2.2), invFun := fun s => (s.1.2, s.1.1, s.2)
          left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      rw [← shannonEntropy_map_equiv eq2, probDist_map_comp]; rfl
    have e3 : shannonEntropy (P.map (fun t => (t.2.2.2, t.2.2.1, (t.1, f3 t.2.2.2)))) = HV3X := by
      have hcomp : P.map (fun t => (t.2.2.2, t.2.2.1, (t.1, f3 t.2.2.2))) =
          (P.map (fun t => ((t.1, t.2.2.1), t.2.2.2))).map (fun p => (p.2, p.1.2, (p.1.1, f3 p.2))) := by
        rw [probDist_map_comp]; rfl
      rw [hcomp, shannonEntropy_map_inj _ (fun ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.2.2.1 h.2.1) h.1)]
    change 0 ≤ shannonEntropy (P.map (fun t => (t.2.2.2, (t.1, f3 t.2.2.2)))) +
        shannonEntropy (P.map (fun t => (t.2.2.1, (t.1, f3 t.2.2.2)))) -
        shannonEntropy (P.map (fun t => (t.2.2.2, t.2.2.1, (t.1, f3 t.2.2.2)))) - HU1Y3 at hnn
    rw [e1, e2, e3] at hnn; linarith
  -- Pure-`P` algebraic combination!
  rw [hI2, hI3, hI23] at hineq9 hineq10
  have hcomb : (4 / 3 : ℝ) * r.1 + r.2 ≤
      (2 / 3 : ℝ) * (HY2 + HY3)
      + (15 / 16 : ℝ) * ((HU1X - HU1) - (2 / 3 : ℝ) * (HU1Y2 - HU1) - (2 / 3 : ℝ) * (HU1Y3 - HU1))
      - (1 / 24 : ℝ) * ((HV2Y2 - HV2) + (HV3Y3 - HV3))
      - (17 / 48 : ℝ) * (HV2 + HV3 - HV23 - HU1) := by
    linarith [hineq9, hineq10, hssa1, hssa2, hssa3]
  -- Decompose every conditioned term over `u1 : Fin k₁` with `P.fst.pmf u1 > 0`!
  have hPU1 : P.map (fun t => t.1) = P.fst := probDist_map_fst P
  have hdecomp :
      (15 / 16 : ℝ) * ((HU1X - HU1) - (2 / 3 : ℝ) * (HU1Y2 - HU1) - (2 / 3 : ℝ) * (HU1Y3 - HU1))
      - (1 / 24 : ℝ) * ((HV2Y2 - HV2) + (HV3Y3 - HV3))
      - (17 / 48 : ℝ) * (HV2 + HV3 - HV23 - HU1) =
      ∑ u1 : Fin k₁, if h : 0 < P.fst.pmf u1 then
        let Q := condDist P u1 h
        P.fst.pmf u1 * (
          (15 / 16 : ℝ) * (shannonEntropy (Q.map (fun t => t.2.2)) -
              (2 / 3 : ℝ) * shannonEntropy (Q.map (fun t => f2 t.2.2)) -
              (2 / 3 : ℝ) * shannonEntropy (Q.map (fun t => f3 t.2.2)))
          - (1 / 24 : ℝ) * (
              (shannonEntropy (Q.map (fun t => (t.1, f2 t.2.2))) -
                shannonEntropy (Q.map (fun t => (t.1, f2 t.2.2))).fst) +
              (shannonEntropy (Q.map (fun t => (t.2.1, f3 t.2.2))) -
                shannonEntropy (Q.map (fun t => (t.2.1, f3 t.2.2))).fst))
          - (17 / 48 : ℝ) * mutualInfo (Q.map (fun t => (t.1, t.2.1))))
      else 0 := by
    -- Helper: for any `g : (Fin k₂ × Fin k₃ × Fin 3) → α`,
    -- `H(U₁, g) - H(U₁) = ∑ u1, P.fst u1 * H((condDist P u1).map g)`!
    have hsplit : ∀ {α : Type} [Fintype α] (g : (Fin k₂ × Fin k₃ × Fin 3) → α),
        shannonEntropy (P.map (fun t => (t.1, g t.2))) - HU1 =
          ∑ u1 : Fin k₁, if h : 0 < P.fst.pmf u1 then
            P.fst.pmf u1 * shannonEntropy ((condDist P u1 h).map g) else 0 := by
      intro α _ g
      set Qg := P.map (fun t => (t.1, g t.2)) with hQg_def
      have hfst : Qg.fst = P.fst := by
        rw [hQg_def, ← probDist_map_fst, probDist_map_comp]; exact probDist_map_fst P
      have hce := condEntropy_eq_sum_cond Qg
      have hHU1 : HU1 = shannonEntropy Qg.fst := by
        rw [hfst, ← hPU1]
      rw [hHU1, hce]
      refine Finset.sum_congr rfl fun u1 _ => ?_
      by_cases h : 0 < P.fst.pmf u1
      · have h' : 0 < Qg.fst.pmf u1 := by rwa [hfst]
        simp only [h, h', ↓reduceDIte]
        rw [condDist_map P g Qg hQg_def u1 h h', hfst]
      · have h' : ¬ 0 < Qg.fst.pmf u1 := by rwa [hfst]
        simp [h, h']
    have sX := hsplit (fun t => t.2.2)
    have sY2 := hsplit (fun t => f2 t.2.2)
    have sY3 := hsplit (fun t => f3 t.2.2)
    have sU2 := hsplit (fun t => t.1)
    have sU3 := hsplit (fun t => t.2.1)
    have sU23 := hsplit (fun t => (t.1, t.2.1))
    have sU2Y2 := hsplit (fun t => (t.1, f2 t.2.2))
    have sU3Y3 := hsplit (fun t => (t.2.1, f3 t.2.2))
    -- Identify `HV23`, `HV2Y2`, `HV3Y3` up to `Prod.assoc` bijections
    have hV23_eq : HV23 = shannonEntropy (P.map (fun t => (t.1, (t.2.1, t.2.2.1)))) := rfl
    have hV2Y2_eq : HV2Y2 = shannonEntropy (P.map (fun t => (t.1, (t.2.1, f2 t.2.2.2)))) := by
      unfold HV2Y2
      let e : ((Fin k₁ × Fin k₂) × Fin 2) ≃ (Fin k₁ × Fin k₂ × Fin 2) := Equiv.prodAssoc _ _ _
      rw [← shannonEntropy_map_equiv e, probDist_map_comp]; rfl
    have hV3Y3_eq : HV3Y3 = shannonEntropy (P.map (fun t => (t.1, (t.2.2.1, f3 t.2.2.2)))) := by
      unfold HV3Y3
      let e : ((Fin k₁ × Fin k₃) × Fin 2) ≃ (Fin k₁ × Fin k₃ × Fin 2) := Equiv.prodAssoc _ _ _
      rw [← shannonEntropy_map_equiv e, probDist_map_comp]; rfl
    have h1 : HV2Y2 - HV2 = (shannonEntropy (P.map (fun t => (t.1, (t.2.1, f2 t.2.2.2)))) - HU1) -
        (shannonEntropy (P.map (fun t => (t.1, t.2.1))) - HU1) := by rw [hV2Y2_eq]; ring
    have h2 : HV3Y3 - HV3 = (shannonEntropy (P.map (fun t => (t.1, (t.2.2.1, f3 t.2.2.2)))) - HU1) -
        (shannonEntropy (P.map (fun t => (t.1, t.2.2.1))) - HU1) := by rw [hV3Y3_eq]; ring
    have h3 : HV2 + HV3 - HV23 - HU1 =
        (shannonEntropy (P.map (fun t => (t.1, t.2.1))) - HU1) +
        (shannonEntropy (P.map (fun t => (t.1, t.2.2.1))) - HU1) -
        (shannonEntropy (P.map (fun t => (t.1, (t.2.1, t.2.2.1)))) - HU1) := by rw [hV23_eq]; ring
    rw [h1, h2, h3]
    dsimp only [HU1X, HU1Y2, HU1Y3]
    rw [sX, sY2, sY3, sU2, sU3, sU23, sU2Y2, sU3Y3]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u1 _ => ?_
    split_ifs with h
    · set Q := condDist P u1 h
      have hf2 : (Q.map (fun t => (t.1, f2 t.2.2))).fst = Q.map (fun t => t.1) := by
        rw [← probDist_map_fst, probDist_map_comp]; rfl
      have hf3 : (Q.map (fun t => (t.2.1, f3 t.2.2))).fst = Q.map (fun t => t.2.1) := by
        rw [← probDist_map_fst, probDist_map_comp]; rfl
      have hmi : mutualInfo (Q.map (fun t => (t.1, t.2.1))) =
          shannonEntropy (Q.map (fun t => t.1)) + shannonEntropy (Q.map (fun t => t.2.1)) -
            shannonEntropy (Q.map (fun t => (t.1, t.2.1))) := by
        unfold mutualInfo
        rw [← probDist_map_fst, ← probDist_map_snd, probDist_map_comp, probDist_map_comp]; rfl
      rw [hf2, hf3, hmi]; ring
    · ring
  -- Dual slope `s = -591/1000`: split `p̄₁ + p̄₂ = ∑ u1, P(u1) * (p_{u1,1} + p_{u1,2})`!
  set P_X := P.map (fun t => t.2.2.2)
  have hY2_h : HY2 = binaryEntropy (P_X.pmf 2) := by
    unfold HY2
    rw [shannonEntropy_fin2_eq_binaryEntropy]
    congr 1
    unfold P_X ProbDist.map; dsimp only
    refine Finset.sum_congr rfl fun t _ => ?_
    have : f2 t.2.2.2 = 1 ↔ t.2.2.2 = 2 := by unfold f2; split_ifs with h <;> simp [h]
    simp [this]
  have hY3_h : HY3 = binaryEntropy (P_X.pmf 1) := by
    unfold HY3
    rw [shannonEntropy_fin2_eq_binaryEntropy]
    congr 1
    unfold P_X ProbDist.map; dsimp only
    refine Finset.sum_congr rfl fun t _ => ?_
    have : f3 t.2.2.2 = 1 ↔ t.2.2.2 = 1 := by unfold f3; split_ifs with h <;> simp [h]
    simp [this]
  have hpbar_sum : P_X.pmf 1 + P_X.pmf 2 ≤ 1 := by
    have hs := P_X.sum_one; rw [Fin.sum_univ_three] at hs
    linarith [P_X.nonneg 0]
  have hT2 := T2_bound (P_X.nonneg 1) (P_X.nonneg 2) hpbar_sum
  have hPX_cond : ∀ x : Fin 3,
      P_X.pmf x = ∑ u1 : Fin k₁, if h : 0 < P.fst.pmf u1 then
        P.fst.pmf u1 * ((condDist P u1 h).map (fun t => t.2.2)).pmf x else 0 := by
    intro x
    unfold P_X ProbDist.map; dsimp only
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u1 _ => ?_
    split_ifs with h
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [condDist]
      split_ifs
      · exact (mul_div_cancel₀ _ h.ne').symm
      · simp
    · have h0 : P.fst.pmf u1 = 0 := le_antisymm (not_lt.mp h) (P.fst.nonneg u1)
      refine Finset.sum_eq_zero fun t _ => ?_
      have hle : P.pmf (u1, t) ≤ P.fst.pmf u1 :=
        Finset.single_le_sum (fun b _ => P.nonneg (u1, b)) (Finset.mem_univ t)
      have hz : P.pmf (u1, t) = 0 := le_antisymm (by linarith) (P.nonneg _)
      simp [hz]
  have hT1 :
      (∑ u1 : Fin k₁, if h : 0 < P.fst.pmf u1 then
        let Q := condDist P u1 h
        P.fst.pmf u1 * (
          (15 / 16 : ℝ) * (shannonEntropy (Q.map (fun t => t.2.2)) -
              (2 / 3 : ℝ) * shannonEntropy (Q.map (fun t => f2 t.2.2)) -
              (2 / 3 : ℝ) * shannonEntropy (Q.map (fun t => f3 t.2.2)))
          - (1 / 24 : ℝ) * (
              (shannonEntropy (Q.map (fun t => (t.1, f2 t.2.2))) -
                shannonEntropy (Q.map (fun t => (t.1, f2 t.2.2))).fst) +
              (shannonEntropy (Q.map (fun t => (t.2.1, f3 t.2.2))) -
                shannonEntropy (Q.map (fun t => (t.2.1, f3 t.2.2))).fst))
          - (17 / 48 : ℝ) * mutualInfo (Q.map (fun t => (t.1, t.2.1))))
      else 0) + (591 / 1000 : ℝ) * (P_X.pmf 1 + P_X.pmf 2) ≤ 7215 / 10000 := by
    rw [hPX_cond 1, hPX_cond 2, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    calc _
      _ ≤ ∑ u1 : Fin k₁, P.fst.pmf u1 * (7215 / 10000 : ℝ) := by
          refine Finset.sum_le_sum fun u1 _ => ?_
          split_ifs with h
          · dsimp only
            have hsb := slice_bound (condDist P u1 h)
            have hmul := mul_le_mul_of_nonneg_left hsb h.le
            linarith
          · have h0 : P.fst.pmf u1 = 0 := le_antisymm (not_lt.mp h) (P.fst.nonneg u1)
            simp [h0]
      _ = 7215 / 10000 := by rw [← Finset.sum_mul, P.fst.sum_one, one_mul]
  linarith [hcomb, hdecomp, hY2_h, hY3_h, hT1, hT2]

/-- **Arbitrary-cardinality upper bound on `nairElGamalInnerBound W_eb`**:
    every `(R₀, R₁)` in the closed Nair–El Gamal inner bound satisfies
    `(4 / 3) * R₀ + R₁ ≤ 155325 / 100000`. -/
theorem nairElGamalInnerBound_linear_ub :
    ∀ r ∈ nairElGamalInnerBound W_eb, (4 / 3 : ℝ) * r.1 + r.2 ≤ 155325 / 100000 := by
  have hclosed : IsClosed { r : ℝ × ℝ | (4 / 3 : ℝ) * r.1 + r.2 ≤ 155325 / 100000 } :=
    isClosed_le ((continuous_const.mul continuous_fst).add continuous_snd) continuous_const
  refine closure_minimal ?_ hclosed
  rintro r ⟨h0, h1, k₁, k₂, k₃, P, _, _, _, _, _, _, _, _, hineq9, hineq10⟩
  exact unclosed_nairElGamal_linear_ub h0 h1 P hineq9 hineq10

end

end InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport
