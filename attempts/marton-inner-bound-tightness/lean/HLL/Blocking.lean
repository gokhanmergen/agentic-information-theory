import InfoTheory.Core
import InfoTheory.Problems.MartonInnerBoundTightness

/-!
# Operational glue for the HLL disproof: blocking, sub-codes, padding, relabelling

Everything here is about the *operational* objects of `InfoTheory.Core`
(`IsBCAchievable`, `bcCapacityRegion`) and of the frozen
`InfoTheory.Problems.MartonInnerBoundTightness` statement (`IsBCCommonAchievable`,
`bcCommonCapacityRegion`). Nothing here is specific to the Huang–Liu–Liu channel.

Main results (all fully proved, standard axioms only):
* `HasBCCode.subcode` — a code with message sets `M₁ × M₂` yields one with any smaller message
  sets `K₁ × K₂` (`K_j ≥ 1`) and no larger average joint error (cyclic-window averaging).
* `HasBCCode.succ` — padding one dummy input symbol keeps the error.
* `HasBCCode.of_bcPow` — a length-`m` code for the `k`-letter super-channel `bcPow W k` is a
  length-`m * k` code for `W` with the same error.
* `isBCAchievable_of_bcPow` / `mem_bcCapacityRegion_of_bcPow` — if `(R₁', R₂')` is achievable
  (resp. in the capacity region) of `bcPow W k`, then `(R₁'/k, R₂'/k)` is in the capacity
  region of `W`.
* `bcCapacityRegion_subset_relabel` — the capacity region is invariant (`⊆` suffices here) under
  relabelling the input and output alphabets by bijections.
* `mem_bcCommonCapacityRegion_of_mem` — `(R₁, R₂) ∈ bcCapacityRegion W` gives
  `(0, R₁, R₂) ∈ bcCommonCapacityRegion W`.
-/

open scoped BigOperators Topology

namespace InfoTheory.HLL

open InfoTheory

section Codes

variable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]

/-- Number of messages at blocklength `n` and rate `R`, exactly as in `IsBCAchievable`. -/
noncomputable def msgCount (n : ℕ) (R : ℝ) : ℕ :=
  Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))

/-- Per-message-pair error mass of a two-receiver broadcast code (as inside `IsBCAchievable`). -/
noncomputable def pairErr (W : BroadcastChannel X Y₁ Y₂) {n M₁ M₂ : ℕ}
    (enc : Fin M₁ → Fin M₂ → Fin n → X) (dec₁ : (Fin n → Y₁) → Fin M₁)
    (dec₂ : (Fin n → Y₂) → Fin M₂) (m₁ : Fin M₁) (m₂ : Fin M₂) : ℝ :=
  ∑ y : Fin n → Y₁ × Y₂,
    if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ m₂
    then (W.power n).trans (enc m₁ m₂) y else 0

/-- Average joint error of a two-receiver broadcast code, exactly as in `IsBCAchievable`. -/
noncomputable def bcCodeErr (W : BroadcastChannel X Y₁ Y₂) {n M₁ M₂ : ℕ}
    (enc : Fin M₁ → Fin M₂ → Fin n → X) (dec₁ : (Fin n → Y₁) → Fin M₁)
    (dec₂ : (Fin n → Y₂) → Fin M₂) : ℝ :=
  ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
    ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y₁ × Y₂,
      if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ m₂
      then (W.power n).trans (enc m₁ m₂) y else 0

/-- There is a length-`n` code with message sets `Fin M₁ × Fin M₂` and average joint
    error at most `ε`. -/
def HasBCCode (W : BroadcastChannel X Y₁ Y₂) (n M₁ M₂ : ℕ) (ε : ℝ) : Prop :=
  ∃ (enc : Fin M₁ → Fin M₂ → Fin n → X) (dec₁ : (Fin n → Y₁) → Fin M₁)
    (dec₂ : (Fin n → Y₂) → Fin M₂), bcCodeErr W enc dec₁ dec₂ ≤ ε

/-- `IsBCAchievable`, unfolded through `HasBCCode` (definitional). -/
theorem isBCAchievable_iff (W : BroadcastChannel X Y₁ Y₂) (R₁ R₂ : ℝ) :
    IsBCAchievable W R₁ R₂ ↔ 0 ≤ R₁ ∧ 0 ≤ R₂ ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, HasBCCode W n (msgCount n R₁) (msgCount n R₂) ε :=
  Iff.rfl

theorem one_le_msgCount (n : ℕ) (R : ℝ) : 1 ≤ msgCount n R := by
  unfold msgCount
  show 1 ≤ max 1 _
  exact le_max_left _ _

theorem msgCount_zero_rate (n : ℕ) : msgCount n 0 = 1 := by
  unfold msgCount
  simp

theorem msgCount_mono {n n' : ℕ} {R R' : ℝ} (h : (n : ℝ) * R ≤ (n' : ℝ) * R') :
    msgCount n R ≤ msgCount n' R' := by
  unfold msgCount
  have h2 : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (2 : ℝ) ^ ((n' : ℝ) * R') :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  have hf : Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) ≤ Nat.floor ((2 : ℝ) ^ ((n' : ℝ) * R')) :=
    Nat.floor_le_floor h2
  show max 1 _ ≤ max 1 _
  exact max_le_max le_rfl hf

theorem pairErr_nonneg (W : BroadcastChannel X Y₁ Y₂) {n M₁ M₂ : ℕ}
    (enc : Fin M₁ → Fin M₂ → Fin n → X) (dec₁ : (Fin n → Y₁) → Fin M₁)
    (dec₂ : (Fin n → Y₂) → Fin M₂) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    0 ≤ pairErr W enc dec₁ dec₂ m₁ m₂ := by
  unfold pairErr
  refine Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact (W.power n).nonneg _ _
  · exact le_refl 0

theorem bcCodeErr_eq (W : BroadcastChannel X Y₁ Y₂) {n M₁ M₂ : ℕ}
    (enc : Fin M₁ → Fin M₂ → Fin n → X) (dec₁ : (Fin n → Y₁) → Fin M₁)
    (dec₂ : (Fin n → Y₂) → Fin M₂) :
    bcCodeErr W enc dec₁ dec₂ =
      ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ m₁, ∑ m₂, pairErr W enc dec₁ dec₂ m₁ m₂ := rfl

end Codes

/-! ### Cyclic-window averaging -/

/-- Among the `M` cyclic windows of length `K ≤ M` in `Fin M`, one has average at most the
    global average: `M · ∑_{i<K} f(g i) ≤ K · ∑_j f j` for an injective `g`. -/
theorem exists_window_sum_le {M K : ℕ} (hK : K ≤ M) (f : Fin M → ℝ) :
    ∃ g : Fin K → Fin M, Function.Injective g ∧
      (M : ℝ) * ∑ i, f (g i) ≤ (K : ℝ) * ∑ j, f j := by
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · subst hK0
    exact ⟨Fin.elim0, fun a => Fin.elim0 a, by simp⟩
  have hMpos : 0 < M := lt_of_lt_of_le hKpos hK
  have : NeZero M := ⟨Nat.pos_iff_ne_zero.mp hMpos⟩
  let g : Fin M → Fin K → Fin M := fun s i => s + Fin.castLE hK i
  have hginj : ∀ s, Function.Injective (g s) := by
    intro s a b hab
    exact Fin.castLE_injective hK (add_left_cancel hab)
  have htotal : ∑ s : Fin M, (M : ℝ) * ∑ i, f (g s i) =
      ∑ s : Fin M, (K : ℝ) * ∑ j, f j := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hshift : ∀ i : Fin K, ∑ s : Fin M, f (g s i) = ∑ j, f j := fun i =>
      Equiv.sum_comp (Equiv.addRight (Fin.castLE hK i)) f
    simp only [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨s, _, hs⟩ := Finset.exists_le_of_sum_le
    (Finset.univ_nonempty (α := Fin M)) (le_of_eq htotal)
  exact ⟨g s, hginj s, hs⟩

section Subcode

variable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]

/-- **Sub-codes.** From a code with message sets `M₁ × M₂` one extracts a product sub-code with
    message sets `K₁ × K₂` (`1 ≤ K_j ≤ M_j`) whose average joint error is no larger. -/
theorem HasBCCode.subcode {W : BroadcastChannel X Y₁ Y₂} {n M₁ M₂ K₁ K₂ : ℕ} {ε : ℝ}
    (h : HasBCCode W n M₁ M₂ ε) (hK₁ : 1 ≤ K₁) (hK₁M : K₁ ≤ M₁) (hK₂ : 1 ≤ K₂)
    (hK₂M : K₂ ≤ M₂) : HasBCCode W n K₁ K₂ ε := by
  classical
  obtain ⟨enc, dec₁, dec₂, herr⟩ := h
  set e := pairErr W enc dec₁ dec₂ with he_def
  have he0 : ∀ m₁ m₂, 0 ≤ e m₁ m₂ := pairErr_nonneg W enc dec₁ dec₂
  obtain ⟨g₁, hg₁, hw₁⟩ := exists_window_sum_le hK₁M (fun m₁ => ∑ m₂, e m₁ m₂)
  obtain ⟨g₂, hg₂, hw₂⟩ := exists_window_sum_le hK₂M (fun m₂ => ∑ i₁, e (g₁ i₁) m₂)
  have : Nonempty (Fin K₁) := ⟨⟨0, hK₁⟩⟩
  have : Nonempty (Fin K₂) := ⟨⟨0, hK₂⟩⟩
  refine ⟨fun i₁ i₂ => enc (g₁ i₁) (g₂ i₂), fun y => Function.invFun g₁ (dec₁ y),
    fun y => Function.invFun g₂ (dec₂ y), ?_⟩
  rw [bcCodeErr_eq] at herr ⊢
  -- the sub-code error mass is pointwise at most that of the parent code
  have hpt : ∀ i₁ i₂, pairErr W (fun i₁ i₂ => enc (g₁ i₁) (g₂ i₂))
      (fun y => Function.invFun g₁ (dec₁ y)) (fun y => Function.invFun g₂ (dec₂ y)) i₁ i₂ ≤
      e (g₁ i₁) (g₂ i₂) := by
    intro i₁ i₂
    rw [he_def]
    unfold pairErr
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs with hs hp hp
    · exact le_refl _
    · exfalso
      push Not at hp
      rcases hs with h | h
      · apply h; dsimp only; rw [hp.1]; exact Function.leftInverse_invFun hg₁ i₁
      · apply h; dsimp only; rw [hp.2]; exact Function.leftInverse_invFun hg₂ i₂
    · exact (W.power n).nonneg _ _
    · exact le_refl 0
  have hsub : ∑ i₁, ∑ i₂, pairErr W (fun i₁ i₂ => enc (g₁ i₁) (g₂ i₂))
      (fun y => Function.invFun g₁ (dec₁ y)) (fun y => Function.invFun g₂ (dec₂ y)) i₁ i₂ ≤
      ∑ i₁, ∑ i₂, e (g₁ i₁) (g₂ i₂) :=
    Finset.sum_le_sum fun i₁ _ => Finset.sum_le_sum fun i₂ _ => hpt i₁ i₂
  -- window bounds
  have hswap1 : ∑ i₁, ∑ i₂, e (g₁ i₁) (g₂ i₂) = ∑ i₂, ∑ i₁, e (g₁ i₁) (g₂ i₂) :=
    Finset.sum_comm
  have hswap2 : ∑ m₂, ∑ i₁, e (g₁ i₁) m₂ = ∑ i₁, ∑ m₂, e (g₁ i₁) m₂ := Finset.sum_comm
  rw [hswap2] at hw₂
  -- hw₁ : M₁ * ∑ i₁ ∑ m₂ e(g₁ i₁, m₂) ≤ K₁ * ∑ m₁ ∑ m₂ e
  -- hw₂ : M₂ * ∑ i₂ ∑ i₁ e(g₁ i₁, g₂ i₂) ≤ K₂ * ∑ i₁ ∑ m₂ e(g₁ i₁, m₂)
  set S := ∑ m₁, ∑ m₂, e m₁ m₂
  set T := ∑ i₁, ∑ m₂, e (g₁ i₁) m₂
  set U := ∑ i₂, ∑ i₁, e (g₁ i₁) (g₂ i₂)
  have hM₁ : (0 : ℝ) < M₁ := by exact_mod_cast lt_of_lt_of_le hK₁ hK₁M
  have hM₂ : (0 : ℝ) < M₂ := by exact_mod_cast lt_of_lt_of_le hK₂ hK₂M
  have hK₁r : (0 : ℝ) < K₁ := by exact_mod_cast hK₁
  have hK₂r : (0 : ℝ) < K₂ := by exact_mod_cast hK₂
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => he0 _ _
  have hkey : (M₁ : ℝ) * M₂ * U ≤ K₁ * K₂ * S := by
    calc (M₁ : ℝ) * M₂ * U = M₁ * (M₂ * U) := by ring
      _ ≤ M₁ * (K₂ * T) := mul_le_mul_of_nonneg_left hw₂ hM₁.le
      _ = K₂ * (M₁ * T) := by ring
      _ ≤ K₂ * (K₁ * S) := mul_le_mul_of_nonneg_left hw₁ hK₂r.le
      _ = K₁ * K₂ * S := by ring
  have hfinal : (1 : ℝ) / ((K₁ * K₂ : ℕ) : ℝ) * U ≤ (1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ) * S := by
    push_cast
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hkey]
  calc (1 : ℝ) / ((K₁ * K₂ : ℕ) : ℝ) * ∑ i₁, ∑ i₂, pairErr W (fun i₁ i₂ => enc (g₁ i₁) (g₂ i₂))
        (fun y => Function.invFun g₁ (dec₁ y)) (fun y => Function.invFun g₂ (dec₂ y)) i₁ i₂
      ≤ (1 : ℝ) / ((K₁ * K₂ : ℕ) : ℝ) * U := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hswap1]; exact hsub
    _ ≤ (1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ) * S := hfinal
    _ ≤ ε := herr

end Subcode

/-! ### Padding by one dummy input symbol -/

section Padding

variable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]

/-- `(Fin (n+1) → β) ≃ β × (Fin n → β)` by head and tail. -/
def headTailEquiv (n : ℕ) (β : Type*) : (Fin (n + 1) → β) ≃ β × (Fin n → β) where
  toFun y := (y 0, Fin.tail y)
  invFun p := Fin.cons p.1 p.2
  left_inv y := Fin.cons_self_tail y
  right_inv p := by simp

theorem pairErr_succ (W : BroadcastChannel X Y₁ Y₂) {n M₁ M₂ : ℕ} (x₀ : X)
    (enc : Fin M₁ → Fin M₂ → Fin n → X) (dec₁ : (Fin n → Y₁) → Fin M₁)
    (dec₂ : (Fin n → Y₂) → Fin M₂) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    pairErr W (fun m₁ m₂ => (Fin.cons x₀ (enc m₁ m₂) : Fin (n + 1) → X))
      (fun y => dec₁ (Fin.tail y)) (fun y => dec₂ (Fin.tail y)) m₁ m₂ =
      pairErr W enc dec₁ dec₂ m₁ m₂ := by
  unfold pairErr
  have key : ∀ (y₀ : Y₁ × Y₂) (t : Fin n → Y₁ × Y₂),
      (if dec₁ (Fin.tail (fun i => ((Fin.cons y₀ t : Fin (n + 1) → Y₁ × Y₂) i).1)) ≠ m₁ ∨
          dec₂ (Fin.tail (fun i => ((Fin.cons y₀ t : Fin (n + 1) → Y₁ × Y₂) i).2)) ≠ m₂
        then (W.power (n + 1)).trans (Fin.cons x₀ (enc m₁ m₂)) (Fin.cons y₀ t) else 0) =
      W.trans x₀ y₀ * (if dec₁ (fun i => (t i).1) ≠ m₁ ∨ dec₂ (fun i => (t i).2) ≠ m₂
        then (W.power n).trans (enc m₁ m₂) t else 0) := by
    intro y₀ t
    have ht1 : Fin.tail (fun i => ((Fin.cons y₀ t : Fin (n + 1) → Y₁ × Y₂) i).1) =
        fun i => (t i).1 := by
      funext i; simp [Fin.tail]
    have ht2 : Fin.tail (fun i => ((Fin.cons y₀ t : Fin (n + 1) → Y₁ × Y₂) i).2) =
        fun i => (t i).2 := by
      funext i; simp [Fin.tail]
    have hp : (W.power (n + 1)).trans (Fin.cons x₀ (enc m₁ m₂)) (Fin.cons y₀ t) =
        W.trans x₀ y₀ * (W.power n).trans (enc m₁ m₂) t := by
      simp only [DMC.power]
      rw [Fin.prod_univ_succ]
      simp
    rw [ht1, ht2, hp]
    split_ifs
    · rfl
    · simp
  calc ∑ y : Fin (n + 1) → Y₁ × Y₂,
        (if dec₁ (Fin.tail (fun i => (y i).1)) ≠ m₁ ∨ dec₂ (Fin.tail (fun i => (y i).2)) ≠ m₂
          then (W.power (n + 1)).trans (Fin.cons x₀ (enc m₁ m₂)) y else 0)
      = ∑ p : (Y₁ × Y₂) × (Fin n → Y₁ × Y₂),
        (if dec₁ (Fin.tail (fun i => ((Fin.cons p.1 p.2 : Fin (n + 1) → Y₁ × Y₂) i).1)) ≠ m₁ ∨
            dec₂ (Fin.tail (fun i => ((Fin.cons p.1 p.2 : Fin (n + 1) → Y₁ × Y₂) i).2)) ≠ m₂
          then (W.power (n + 1)).trans (Fin.cons x₀ (enc m₁ m₂)) (Fin.cons p.1 p.2) else 0) := by
        refine Fintype.sum_equiv (headTailEquiv n (Y₁ × Y₂)) _ _ (fun y => ?_)
        simp only [headTailEquiv, Equiv.coe_fn_mk, Fin.cons_self_tail]
    _ = ∑ y₀ : Y₁ × Y₂, ∑ t : Fin n → Y₁ × Y₂, W.trans x₀ y₀ *
          (if dec₁ (fun i => (t i).1) ≠ m₁ ∨ dec₂ (fun i => (t i).2) ≠ m₂
            then (W.power n).trans (enc m₁ m₂) t else 0) := by
        rw [Fintype.sum_prod_type]
        simp only [key]
    _ = ∑ t : Fin n → Y₁ × Y₂,
          (if dec₁ (fun i => (t i).1) ≠ m₁ ∨ dec₂ (fun i => (t i).2) ≠ m₂
            then (W.power n).trans (enc m₁ m₂) t else 0) := by
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, W.sum_one, one_mul]

/-- **Padding.** Appending one dummy input symbol (ignored by both decoders) keeps the error. -/
theorem HasBCCode.succ [Nonempty X] {W : BroadcastChannel X Y₁ Y₂} {n M₁ M₂ : ℕ} {ε : ℝ}
    (h : HasBCCode W n M₁ M₂ ε) : HasBCCode W (n + 1) M₁ M₂ ε := by
  obtain ⟨enc, dec₁, dec₂, herr⟩ := h
  refine ⟨fun m₁ m₂ => Fin.cons (Classical.arbitrary X) (enc m₁ m₂), fun y => dec₁ (Fin.tail y),
    fun y => dec₂ (Fin.tail y), ?_⟩
  rw [bcCodeErr_eq] at herr ⊢
  simp only [pairErr_succ]
  exact herr

theorem HasBCCode.pad [Nonempty X] {W : BroadcastChannel X Y₁ Y₂} {n M₁ M₂ : ℕ} {ε : ℝ}
    (h : HasBCCode W n M₁ M₂ ε) : ∀ r : ℕ, HasBCCode W (n + r) M₁ M₂ ε
  | 0 => h
  | r + 1 => (HasBCCode.pad h r).succ

end Padding

/-! ### The `k`-letter super-channel and blocking -/

section Blocking

variable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]

/-- Pairs of output words versus words of output pairs. -/
def pairArrowEquiv (k : ℕ) (Y₁ Y₂ : Type*) :
    (Fin k → Y₁) × (Fin k → Y₂) ≃ (Fin k → Y₁ × Y₂) where
  toFun y b := (y.1 b, y.2 b)
  invFun y := (fun b => (y b).1, fun b => (y b).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The `k`-letter super-channel `W^{⊗k}` of a two-receiver DMBC, viewed as a two-receiver
    DMBC with input `Fin k → X` and outputs `Fin k → Y₁`, `Fin k → Y₂`. -/
def bcPow (W : BroadcastChannel X Y₁ Y₂) (k : ℕ) :
    BroadcastChannel (Fin k → X) (Fin k → Y₁) (Fin k → Y₂) where
  trans x y := ∏ b : Fin k, W.trans (x b) (y.1 b, y.2 b)
  nonneg x y := Finset.prod_nonneg fun b _ => W.nonneg _ _
  sum_one x := by
    classical
    rw [Fintype.sum_equiv (pairArrowEquiv k Y₁ Y₂)
      (fun y : (Fin k → Y₁) × (Fin k → Y₂) => ∏ b, W.trans (x b) (y.1 b, y.2 b))
      (fun y : Fin k → Y₁ × Y₂ => ∏ b, W.trans (x b) (y b)) (fun _ => rfl)]
    rw [← Fintype.prod_sum (fun b y => W.trans (x b) y)]
    exact Finset.prod_eq_one fun b _ => W.sum_one (x b)

/-- Words of super-letters versus words of letters, through `finProdFinEquiv`. -/
def blockEquiv (m k : ℕ) (Y₁ Y₂ : Type*) :
    (Fin m → (Fin k → Y₁) × (Fin k → Y₂)) ≃ (Fin (m * k) → Y₁ × Y₂) where
  toFun y j := ((y (finProdFinEquiv.symm j).1).1 (finProdFinEquiv.symm j).2,
    (y (finProdFinEquiv.symm j).1).2 (finProdFinEquiv.symm j).2)
  invFun y i := (fun b => (y (finProdFinEquiv (i, b))).1, fun b => (y (finProdFinEquiv (i, b))).2)
  left_inv y := by
    funext i
    simp only [Equiv.symm_apply_apply]
  right_inv y := by
    funext j
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

theorem pairErr_block (W : BroadcastChannel X Y₁ Y₂) {m k M₁ M₂ : ℕ}
    (enc : Fin M₁ → Fin M₂ → Fin m → Fin k → X)
    (dec₁ : (Fin m → Fin k → Y₁) → Fin M₁) (dec₂ : (Fin m → Fin k → Y₂) → Fin M₂)
    (m₁ : Fin M₁) (m₂ : Fin M₂) :
    pairErr W
      (fun m₁ m₂ j => enc m₁ m₂ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
      (fun y => dec₁ (fun i b => y (finProdFinEquiv (i, b))))
      (fun y => dec₂ (fun i b => y (finProdFinEquiv (i, b)))) m₁ m₂ =
      pairErr (bcPow W k) enc dec₁ dec₂ m₁ m₂ := by
  unfold pairErr
  symm
  refine Fintype.sum_equiv (blockEquiv m k Y₁ Y₂) _ _ (fun y => ?_)
  have h1 : (fun i b => ((blockEquiv m k Y₁ Y₂ y) (finProdFinEquiv (i, b))).1) =
      fun i => (y i).1 := by
    funext i b; simp only [blockEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  have h2 : (fun i b => ((blockEquiv m k Y₁ Y₂ y) (finProdFinEquiv (i, b))).2) =
      fun i => (y i).2 := by
    funext i b; simp only [blockEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  have hp : (W.power (m * k)).trans
      (fun j => enc m₁ m₂ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
      (blockEquiv m k Y₁ Y₂ y) = ((bcPow W k).power m).trans (enc m₁ m₂) y := by
    simp only [DMC.power, bcPow]
    rw [← Fintype.prod_equiv finProdFinEquiv
      (fun p : Fin m × Fin k => W.trans (enc m₁ m₂ p.1 p.2) ((y p.1).1 p.2, (y p.1).2 p.2)) _
      (fun p => by simp only [blockEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply])]
    rw [Fintype.prod_prod_type]
  simp only [h1, h2, hp]

/-- **Blocking.** A length-`m` code for the super-channel `bcPow W k` is a length-`m * k` code
    for `W` with the same message sets and the same average joint error. -/
theorem HasBCCode.of_bcPow {W : BroadcastChannel X Y₁ Y₂} {k m M₁ M₂ : ℕ} {ε : ℝ}
    (h : HasBCCode (bcPow W k) m M₁ M₂ ε) : HasBCCode W (m * k) M₁ M₂ ε := by
  obtain ⟨enc, dec₁, dec₂, herr⟩ := h
  refine ⟨fun m₁ m₂ j => enc m₁ m₂ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2,
    fun y => dec₁ (fun i b => y (finProdFinEquiv (i, b))),
    fun y => dec₂ (fun i b => y (finProdFinEquiv (i, b))), ?_⟩
  rw [bcCodeErr_eq] at herr ⊢
  simp only [pairErr_block]
  exact herr

/-- Message-count comparison used in blocking. -/
theorem exists_msgCount_le {k : ℕ} {R R' : ℝ} (hR : 0 ≤ R) (h : R = 0 ∨ (k : ℝ) * R < R') :
    ∃ B : ℕ, ∀ m ≥ B, ∀ n : ℕ, n < (m + 1) * k → msgCount n R ≤ msgCount m R' := by
  rcases h with h0 | hlt
  · refine ⟨0, fun m _ n _ => ?_⟩
    rw [h0, msgCount_zero_rate]
    exact one_le_msgCount m R'
  · refine ⟨Nat.ceil ((k : ℝ) * R / (R' - k * R)), fun m hm n hn => ?_⟩
    apply msgCount_mono
    have hpos : 0 < R' - k * R := by linarith
    have hm' : (k : ℝ) * R / (R' - k * R) ≤ m := le_trans (Nat.le_ceil _) (by exact_mod_cast hm)
    have hm'' : (k : ℝ) * R ≤ m * (R' - k * R) := (div_le_iff₀ hpos).mp hm'
    have hn' : (n : ℝ) ≤ (m + 1) * k := by exact_mod_cast hn.le
    calc (n : ℝ) * R ≤ ((m + 1) * k) * R := mul_le_mul_of_nonneg_right hn' hR
      _ = m * (k * R) + k * R := by ring
      _ ≤ m * (k * R) + m * (R' - k * R) := by linarith
      _ = m * R' := by ring

/-- **Achievability transfers from the super-channel.** If `(R₁', R₂')` is achievable for
    `bcPow W k`, then every `(R₁, R₂) ≥ 0` with `R_j = 0` or `k R_j < R_j'` is achievable for `W`
    (all blocklengths, including those not divisible by `k`, via padding and sub-codes). -/
theorem isBCAchievable_of_bcPow [Nonempty X] {W : BroadcastChannel X Y₁ Y₂} {k : ℕ}
    (hk : 1 ≤ k) {R₁' R₂' R₁ R₂ : ℝ} (h : IsBCAchievable (bcPow W k) R₁' R₂')
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (h₁ : R₁ = 0 ∨ (k : ℝ) * R₁ < R₁')
    (h₂ : R₂ = 0 ∨ (k : ℝ) * R₂ < R₂') : IsBCAchievable W R₁ R₂ := by
  rw [isBCAchievable_iff] at h ⊢
  obtain ⟨-, -, hach⟩ := h
  refine ⟨hR₁, hR₂, fun ε hε => ?_⟩
  obtain ⟨N', hN'⟩ := hach ε hε
  obtain ⟨B₁, hB₁⟩ := exists_msgCount_le hR₁ h₁
  obtain ⟨B₂, hB₂⟩ := exists_msgCount_le hR₂ h₂
  refine ⟨(N' + B₁ + B₂) * k, fun n hn => ?_⟩
  have hkpos : 0 < k := hk
  have hm : N' + B₁ + B₂ ≤ n / k := (Nat.le_div_iff_mul_le hkpos).mpr hn
  have hnr : n / k * k + n % k = n := by rw [mul_comm]; exact Nat.div_add_mod n k
  have hrk : n % k < k := Nat.mod_lt n hkpos
  have hn_lt : n < (n / k + 1) * k := by
    calc n = n / k * k + n % k := hnr.symm
      _ < n / k * k + k := by omega
      _ = (n / k + 1) * k := by ring
  have h1 := (hN' (n / k) (by omega)).of_bcPow
  have h2 := h1.pad (n % k)
  rw [hnr] at h2
  exact h2.subcode (one_le_msgCount _ _) (hB₁ (n / k) (by omega) n hn_lt)
    (one_le_msgCount _ _) (hB₂ (n / k) (by omega) n hn_lt)

theorem abs_div_sub_shrink_lt {x y k δ η : ℝ} (hk : 1 ≤ k) (hy : 0 ≤ y) (hη : 0 < η)
    (hxy : |x - y| < δ) : |x / k - max 0 (y / k - η)| < δ + η := by
  have hk0 : 0 < k := by linarith
  have h1 : |x / k - y / k| ≤ |x - y| := by
    rw [← sub_div, abs_div, abs_of_pos hk0]
    exact div_le_self (abs_nonneg _) hk
  have hyk : 0 ≤ y / k := div_nonneg hy hk0.le
  have h2 : |y / k - max 0 (y / k - η)| ≤ η := by
    rcases le_total (y / k - η) 0 with h | h
    · rw [max_eq_left h, sub_zero, abs_of_nonneg hyk]; linarith
    · rw [max_eq_right h]; rw [show y / k - (y / k - η) = η by ring, abs_of_pos hη]
  calc |x / k - max 0 (y / k - η)| ≤ |x / k - y / k| + |y / k - max 0 (y / k - η)| :=
        abs_sub_le _ _ _
    _ < δ + η := by linarith

theorem shrink_cond {y k η : ℝ} (hk : 1 ≤ k) (hη : 0 < η) :
    max 0 (y / k - η) = 0 ∨ k * max 0 (y / k - η) < y := by
  rcases le_total (y / k - η) 0 with h | h
  · exact Or.inl (max_eq_left h)
  · right
    rw [max_eq_right h]
    have hk0 : 0 < k := by linarith
    rw [mul_sub, mul_div_cancel₀ y hk0.ne']
    nlinarith

/-- **Capacity regions under blocking.** If `r` is in the capacity region of `bcPow W k`
    (`k ≥ 1`), then `r / k` is in the capacity region of `W`. -/
theorem mem_bcCapacityRegion_of_bcPow [Nonempty X] {W : BroadcastChannel X Y₁ Y₂} {k : ℕ}
    (hk : 1 ≤ k) {r : ℝ × ℝ} (hr : r ∈ bcCapacityRegion (bcPow W k)) :
    (r.1 / k, r.2 / k) ∈ bcCapacityRegion W := by
  unfold bcCapacityRegion at hr ⊢
  rw [Metric.mem_closure_iff] at hr ⊢
  intro ε hε
  obtain ⟨b, hb, hdist⟩ := hr (ε / 2) (by positivity)
  have hb' : IsBCAchievable (bcPow W k) b.1 b.2 := hb
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hη : (0 : ℝ) < ε / 4 := by positivity
  refine ⟨(max 0 (b.1 / k - ε / 4), max 0 (b.2 / k - ε / 4)), ?_, ?_⟩
  · exact isBCAchievable_of_bcPow hk hb' (le_max_left _ _) (le_max_left _ _)
      (shrink_cond hk' hη) (shrink_cond hk' hη)
  · rw [Prod.dist_eq] at hdist ⊢
    simp only [Real.dist_eq] at hdist ⊢
    have hd1 : |r.1 - b.1| < ε / 2 := lt_of_le_of_lt (le_max_left _ _) hdist
    have hd2 : |r.2 - b.2| < ε / 2 := lt_of_le_of_lt (le_max_right _ _) hdist
    have e1 := abs_div_sub_shrink_lt hk' hb'.1 hη hd1
    have e2 := abs_div_sub_shrink_lt hk' hb'.2.1 hη hd2
    exact max_lt (by linarith) (by linarith)

end Blocking

/-! ### Relabelling alphabets -/

section Relabel

variable {X Y₁ Y₂ X' Y₁' Y₂' : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
  [Fintype X'] [Fintype Y₁'] [Fintype Y₂']

/-- A broadcast channel with input and output alphabets relabelled by bijections. -/
def bcRelabel (W : BroadcastChannel X Y₁ Y₂) (eX : X ≃ X') (e₁ : Y₁ ≃ Y₁') (e₂ : Y₂ ≃ Y₂') :
    BroadcastChannel X' Y₁' Y₂' where
  trans x y := W.trans (eX.symm x) (e₁.symm y.1, e₂.symm y.2)
  nonneg x y := W.nonneg _ _
  sum_one x := by
    rw [← W.sum_one (eX.symm x)]
    exact Fintype.sum_equiv ((e₁.prodCongr e₂).symm) _ _ (fun _ => rfl)

theorem HasBCCode.relabel {W : BroadcastChannel X Y₁ Y₂} (eX : X ≃ X') (e₁ : Y₁ ≃ Y₁')
    (e₂ : Y₂ ≃ Y₂') {n M₁ M₂ : ℕ} {ε : ℝ} (h : HasBCCode W n M₁ M₂ ε) :
    HasBCCode (bcRelabel W eX e₁ e₂) n M₁ M₂ ε := by
  obtain ⟨enc, dec₁, dec₂, herr⟩ := h
  refine ⟨fun m₁ m₂ i => eX (enc m₁ m₂ i), fun y => dec₁ (fun i => e₁.symm (y i)),
    fun y => dec₂ (fun i => e₂.symm (y i)), ?_⟩
  rw [bcCodeErr_eq] at herr ⊢
  have hpe : ∀ m₁ m₂, pairErr (bcRelabel W eX e₁ e₂) (fun m₁ m₂ i => eX (enc m₁ m₂ i))
      (fun y => dec₁ (fun i => e₁.symm (y i))) (fun y => dec₂ (fun i => e₂.symm (y i))) m₁ m₂ =
      pairErr W enc dec₁ dec₂ m₁ m₂ := by
    intro m₁ m₂
    unfold pairErr
    symm
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) (e₁.prodCongr e₂)) _ _
      (fun y => ?_)
    simp [DMC.power, bcRelabel, Equiv.arrowCongr_apply]
  simp only [hpe]
  exact herr

theorem isBCAchievable_relabel {W : BroadcastChannel X Y₁ Y₂} (eX : X ≃ X') (e₁ : Y₁ ≃ Y₁')
    (e₂ : Y₂ ≃ Y₂') {R₁ R₂ : ℝ} (h : IsBCAchievable W R₁ R₂) :
    IsBCAchievable (bcRelabel W eX e₁ e₂) R₁ R₂ := by
  rw [isBCAchievable_iff] at h ⊢
  obtain ⟨h1, h2, h⟩ := h
  refine ⟨h1, h2, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => (hN n hn).relabel eX e₁ e₂⟩

theorem bcCapacityRegion_subset_relabel (W : BroadcastChannel X Y₁ Y₂) (eX : X ≃ X')
    (e₁ : Y₁ ≃ Y₁') (e₂ : Y₂ ≃ Y₂') :
    bcCapacityRegion W ⊆ bcCapacityRegion (bcRelabel W eX e₁ e₂) :=
  closure_mono fun _ hr => isBCAchievable_relabel eX e₁ e₂ hr

end Relabel

/-! ### Private messages as common-message codes with `R₀ = 0` -/

section Common

variable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]

open InfoTheory.Problems.MartonInnerBoundTightness

theorem exists_common_code (W : BroadcastChannel X Y₁ Y₂) {n M₀ M₁ M₂ : ℕ} (hM₀ : M₀ = 1)
    {ε : ℝ} (h : HasBCCode W n M₁ M₂ ε) :
    ∃ (enc : Fin M₀ → Fin M₁ → Fin M₂ → Fin n → X)
      (dec₁ : (Fin n → Y₁) → Fin M₀ × Fin M₁)
      (dec₂ : (Fin n → Y₂) → Fin M₀ × Fin M₂),
      ((1 : ℝ) / ((M₀ * M₁ * M₂ : ℕ) : ℝ)) *
        ∑ m₀ : Fin M₀, ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y₁ × Y₂,
          (if dec₁ (fun i => (y i).1) ≠ (m₀, m₁) ∨ dec₂ (fun i => (y i).2) ≠ (m₀, m₂)
          then (W.power n).trans (enc m₀ m₁ m₂) y else 0) ≤ ε := by
  subst hM₀
  obtain ⟨enc, dec₁, dec₂, herr⟩ := h
  refine ⟨fun _ => enc, fun y => (0, dec₁ y), fun y => (0, dec₂ y), ?_⟩
  unfold bcCodeErr at herr
  simpa [Fin.sum_univ_one, Prod.ext_iff] using herr

theorem isBCCommonAchievable_of_isBCAchievable (W : BroadcastChannel X Y₁ Y₂) {R₁ R₂ : ℝ}
    (h : IsBCAchievable W R₁ R₂) : IsBCCommonAchievable W 0 R₁ R₂ := by
  rw [isBCAchievable_iff] at h
  obtain ⟨h1, h2, h⟩ := h
  refine ⟨le_refl 0, h1, h2, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => exists_common_code W (msgCount_zero_rate n) (hN n hn)⟩

theorem mem_bcCommonCapacityRegion_of_mem (W : BroadcastChannel X Y₁ Y₂) {r : ℝ × ℝ}
    (hr : r ∈ bcCapacityRegion W) : ((0 : ℝ), r.1, r.2) ∈ bcCommonCapacityRegion W :=
  map_mem_closure (f := fun r : ℝ × ℝ => ((0 : ℝ), r.1, r.2)) (by fun_prop) hr
    (fun _ hp => isBCCommonAchievable_of_isBCAchievable W hp)

end Common

end InfoTheory.HLL
