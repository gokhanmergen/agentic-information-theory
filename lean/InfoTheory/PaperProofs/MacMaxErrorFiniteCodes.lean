import InfoTheory.Problems.MacDeterministicMaximalErrorCapacity
import InfoTheory.Known.Certificates.MacDeterministicMaximalErrorCapacity
import InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength

/-!
# Finite zero-error codes give maximal-error ray lower bounds on the frozen MAC objects

All statements are about the frozen objects `IsMacMaxErrorAchievable` and
`macMaxErrorRayCapacity` of `InfoTheory.Problems.MacDeterministicMaximalErrorCapacity`.

* `isMacMaxErrorAchievable_of_zeroError`: for an arbitrary two-user DM-MAC `W`, a single
  length-`n₀` code with message sets `α`, `β` and maximal error exactly `0` makes every rate
  pair `(r₁, r₂)` with `n₀ r₁ < log₂ |α|` (or `r₁ = 0`) and `n₀ r₂ < log₂ |β|` (or `r₂ = 0`)
  achievable under the frozen "all sufficiently large `n`, exact floor sizes" convention.
  (Block repetition of the inner code, zero padding, and restriction of the message sets.)
* `le_macMaxErrorRayCapacity_of_achievable`: achievable points on a ray lie below the ray
  capacity.
* `bac`: the binary adder MAC `y = x₁ + x₂` as a rational `macOfWeights` instance.
* `bac_rayCapacity_one_one_ge`: `log₂ 240 / 12 ≤ macMaxErrorRayCapacity bac 1 1`, from the
  six-bit `12 × 20` uniquely decodable pair, symmetrised to a length-12 `240 × 240` code.
* `bac_rayCapacity_one_one_le`: `macMaxErrorRayCapacity bac 1 1 ≤ log₂ 3 / 2`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.MacMaxErrorFiniteCodes

open InfoTheory InfoTheory.Problems.MacDeterministicMaximalErrorCapacity

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- Error probability of a block code with arbitrary message types (`macMsgPairError` is the
    special case `α = Fin M₁`, `β = Fin M₂`). -/
noncomputable def pairErr (W : DMC (X₁ × X₂) Y) (n : ℕ) {α β : Type*}
    [DecidableEq α] [DecidableEq β] (f₁ : α → Fin n → X₁) (f₂ : β → Fin n → X₂) (dec : (Fin n → Y) → α × β)
    (a : α) (b : β) : ℝ :=
  ∑ y : Fin n → Y,
    if dec y ≠ (a, b) then (∏ i : Fin n, W.trans (f₁ a i, f₂ b i) (y i)) else 0

lemma prod_nonneg_trans (W : DMC (X₁ × X₂) Y) {n : ℕ} (x : Fin n → X₁ × X₂)
    (y : Fin n → Y) : 0 ≤ ∏ i : Fin n, W.trans (x i) (y i) :=
  Finset.prod_nonneg fun _ _ => W.nonneg _ _

/-- Zero error means every wrongly decoded output has probability zero. -/
lemma prod_eq_zero_of_pairErr_eq_zero (W : DMC (X₁ × X₂) Y) {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f₁ : α → Fin n → X₁} {f₂ : β → Fin n → X₂} {dec : (Fin n → Y) → α × β}
    {a : α} {b : β} (h : pairErr W n f₁ f₂ dec a b = 0) (y : Fin n → Y)
    (hy : dec y ≠ (a, b)) : ∏ i : Fin n, W.trans (f₁ a i, f₂ b i) (y i) = 0 := by
  unfold pairErr at h
  have hnn : ∀ y' ∈ (Finset.univ : Finset (Fin n → Y)),
      0 ≤ (if dec y' ≠ (a, b) then (∏ i : Fin n, W.trans (f₁ a i, f₂ b i) (y' i)) else 0) := by
    intro y' _
    split_ifs
    · exact prod_nonneg_trans W (fun i => (f₁ a i, f₂ b i)) y'
    · exact le_rfl
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h y (Finset.mem_univ _)
  simpa [hy] using this

/-- A sum of nonnegative terms vanishing termwise is zero. -/
lemma pairErr_eq_zero_of (W : DMC (X₁ × X₂) Y) {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f₁ : α → Fin n → X₁} {f₂ : β → Fin n → X₂} {dec : (Fin n → Y) → α × β}
    {a : α} {b : β}
    (h : ∀ y, dec y ≠ (a, b) → ∃ i, W.trans (f₁ a i, f₂ b i) (y i) = 0) :
    pairErr W n f₁ f₂ dec a b = 0 := by
  unfold pairErr
  refine Finset.sum_eq_zero fun y _ => ?_
  split_ifs with hy
  · obtain ⟨i, hi⟩ := h y hy
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  · rfl

/-! ### Block repetition -/

section Block

variable [Nonempty X₁] [Nonempty X₂]

/-- Coordinate `n₀ * j + p` of the outer block code. -/
lemma blk_lt {n₀ k n : ℕ} (hk : n₀ * k ≤ n) (j : Fin k) (p : Fin n₀) : n₀ * j.val + p.val < n := by
  have : n₀ * j.val + p.val < n₀ * (j.val + 1) := by
    rw [Nat.mul_succ]; exact Nat.add_lt_add_left p.isLt _
  have h2 : n₀ * (j.val + 1) ≤ n₀ * k := Nat.mul_le_mul_left _ j.isLt
  omega

/-- Outer encoder: `k` blocks of the inner encoder, then padding. -/
noncomputable def blockEnc {Z : Type*} [Nonempty Z] {α : Type*} {n₀ : ℕ} (hn₀ : 0 < n₀)
    (k n : ℕ) (f : α → Fin n₀ → Z) (a : Fin k → α) (i : Fin n) : Z :=
  if h : i.val < n₀ * k then
    f (a ⟨i.val / n₀, (Nat.div_lt_iff_lt_mul hn₀).2 (by rw [Nat.mul_comm]; exact h)⟩)
      ⟨i.val % n₀, Nat.mod_lt _ hn₀⟩
  else Classical.arbitrary Z

lemma blockEnc_apply {Z : Type*} [Nonempty Z] {α : Type*} {n₀ : ℕ} (hn₀ : 0 < n₀)
    {k n : ℕ} (hk : n₀ * k ≤ n) (f : α → Fin n₀ → Z) (a : Fin k → α) (j : Fin k)
    (p : Fin n₀) :
    blockEnc hn₀ k n f a ⟨n₀ * j.val + p.val, blk_lt hk j p⟩ = f (a j) p := by
  unfold blockEnc
  have hlt : n₀ * j.val + p.val < n₀ * k := by
    have : n₀ * j.val + p.val < n₀ * (j.val + 1) := by
      rw [Nat.mul_succ]; exact Nat.add_lt_add_left p.isLt _
    exact lt_of_lt_of_le this (Nat.mul_le_mul_left _ j.isLt)
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  have hdiv : (n₀ * j.val + p.val) / n₀ = j.val := by
    rw [Nat.mul_add_div hn₀, Nat.div_eq_of_lt p.isLt, Nat.add_zero]
  have hmod : (n₀ * j.val + p.val) % n₀ = p.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.isLt]
  congr 1
  · congr 1; exact Fin.ext hdiv
  · exact Fin.ext hmod

/-- Outer decoder: decode each block with the inner decoder. -/
noncomputable def blockDec {α β : Type*} {n₀ k n : ℕ} (hk : n₀ * k ≤ n)
    (dec : (Fin n₀ → Y) → α × β) (y : Fin n → Y) : (Fin k → α) × (Fin k → β) :=
  (fun j => (dec fun p => y ⟨n₀ * j.val + p.val, blk_lt hk j p⟩).1,
   fun j => (dec fun p => y ⟨n₀ * j.val + p.val, blk_lt hk j p⟩).2)

/-- The block-repeated code of a zero-error code has zero error. -/
theorem pairErr_block_eq_zero (W : DMC (X₁ × X₂) Y) {α β : Type*} [DecidableEq α]
    [DecidableEq β] {n₀ : ℕ} (hn₀ : 0 < n₀)
    {k n : ℕ} (hk : n₀ * k ≤ n)
    (f₁ : α → Fin n₀ → X₁) (f₂ : β → Fin n₀ → X₂) (dec : (Fin n₀ → Y) → α × β)
    (hzero : ∀ a b, pairErr W n₀ f₁ f₂ dec a b = 0)
    (a : Fin k → α) (b : Fin k → β) :
    pairErr W n (blockEnc hn₀ k n f₁) (blockEnc hn₀ k n f₂) (blockDec hk dec) a b = 0 := by
  refine pairErr_eq_zero_of W fun y hy => ?_
  have hj : ∃ j : Fin k, dec (fun p => y ⟨n₀ * j.val + p.val, blk_lt hk j p⟩) ≠ (a j, b j) := by
    by_contra hall
    push Not at hall
    apply hy
    unfold blockDec
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · simp [hall j]
    · simp [hall j]
  obtain ⟨j, hjne⟩ := hj
  have hprod := prod_eq_zero_of_pairErr_eq_zero W (hzero (a j) (b j)) _ hjne
  obtain ⟨p, -, hp⟩ := Finset.prod_eq_zero_iff.mp hprod
  refine ⟨⟨n₀ * j.val + p.val, blk_lt hk j p⟩, ?_⟩
  rw [blockEnc_apply hn₀ hk, blockEnc_apply hn₀ hk]
  exact hp

end Block

/-! ### Restriction to `Fin M` message sets -/

/-- Restrict a zero-error code to message sets `Fin M₁`, `Fin M₂` that inject into it. -/
theorem exists_fin_code_of_pairErr_zero (W : DMC (X₁ × X₂) Y) {n : ℕ} {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (ι₁ : Fin M₁ ↪ α) (ι₂ : Fin M₂ ↪ β)
    (f₁ : α → Fin n → X₁) (f₂ : β → Fin n → X₂) (dec : (Fin n → Y) → α × β)
    (hzero : ∀ a b, pairErr W n f₁ f₂ dec a b = 0) :
    ∃ (g₁ : Fin M₁ → Fin n → X₁) (g₂ : Fin M₂ → Fin n → X₂)
      (d : (Fin n → Y) → Fin M₁ × Fin M₂),
      ∀ m₁ m₂, macMsgPairError W n M₁ M₂ g₁ g₂ d m₁ m₂ = 0 := by
  have : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  have : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
  refine ⟨fun m => f₁ (ι₁ m), fun m => f₂ (ι₂ m),
    fun y => (Function.invFun ι₁ (dec y).1, Function.invFun ι₂ (dec y).2), fun m₁ m₂ => ?_⟩
  have := pairErr_eq_zero_of (W := W) (n := n) (f₁ := fun m => f₁ (ι₁ m))
    (f₂ := fun m => f₂ (ι₂ m))
    (dec := fun y => (Function.invFun ι₁ (dec y).1, Function.invFun ι₂ (dec y).2))
    (a := m₁) (b := m₂) (fun y hy => by
      have hne : dec y ≠ (ι₁ m₁, ι₂ m₂) := by
        intro he
        apply hy
        rw [he]
        simp only
        rw [Function.leftInverse_invFun ι₁.injective m₁,
          Function.leftInverse_invFun ι₂.injective m₂]
      have hprod := prod_eq_zero_of_pairErr_eq_zero W (hzero (ι₁ m₁) (ι₂ m₂)) y hne
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
      exact ⟨i, hi⟩)
  exact this

/-! ### Message-set sizes -/

/-- For all large `n`, `max 1 ⌊2^(n r)⌋ ≤ |α|^(n / n₀)` when `n₀ r < log₂ |α|` or `r = 0`. -/
lemma eventually_size_le {n₀ A : ℕ} (hn₀ : 0 < n₀) (hA : 0 < A) {r : ℝ}
    (h : r = 0 ∨ (n₀ : ℝ) * r < Real.logb 2 A) :
    ∃ N : ℕ, ∀ n ≥ N, Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r))) ≤ A ^ (n / n₀) := by
  set L := Real.logb 2 (A : ℝ)
  have hL : 0 ≤ L := Real.logb_nonneg one_lt_two (by exact_mod_cast hA)
  have hn₀r : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  -- Key real inequality `n * r ≤ (n / n₀) * L` for large `n`.
  have hkey : ∃ N : ℕ, ∀ n ≥ N, (n : ℝ) * r ≤ ((n / n₀ : ℕ) : ℝ) * L := by
    rcases h with h0 | hlt
    · refine ⟨0, fun n _ => ?_⟩
      rw [h0, mul_zero]; positivity
    · obtain ⟨N, hN⟩ := exists_nat_gt ((n₀ : ℝ) * L / (L - n₀ * r))
      refine ⟨N, fun n hn => ?_⟩
      have hpos : 0 < L - n₀ * r := by linarith
      have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hbig : (n₀ : ℝ) * L ≤ n * (L - n₀ * r) := by
        have := (div_lt_iff₀ hpos).mp (lt_of_lt_of_le hN hnN)
        linarith
      have hdm : (n : ℝ) < n₀ * ((n / n₀ : ℕ) : ℝ) + n₀ := by
        have h1 := Nat.div_add_mod n n₀
        have h2 := Nat.mod_lt n hn₀
        have : n < n₀ * (n / n₀) + n₀ := by omega
        exact_mod_cast this
      -- multiply the target by `n₀ > 0`
      have : (n₀ : ℝ) * ((n : ℝ) * r) ≤ (n₀ : ℝ) * (((n / n₀ : ℕ) : ℝ) * L) := by
        have hk : ((n : ℝ) - n₀) * L ≤ (n₀ * ((n / n₀ : ℕ) : ℝ)) * L :=
          mul_le_mul_of_nonneg_right (by linarith) hL
        nlinarith
      exact le_of_mul_le_mul_left this hn₀r
  obtain ⟨N, hN⟩ := hkey
  refine ⟨N, fun n hn => ?_⟩
  have hAk : (1 : ℕ) ≤ A ^ (n / n₀) := Nat.one_le_pow _ _ hA
  refine max_le hAk (Nat.floor_le_of_le ?_)
  have hApow : ((A ^ (n / n₀) : ℕ) : ℝ) = (2 : ℝ) ^ (((n / n₀ : ℕ) : ℝ) * L) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2L : (2 : ℝ) ^ L = (A : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hA)
    rw [h2L, Real.rpow_natCast]
    push_cast
    ring
  rw [hApow]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hN n hn)

/-! ### Main achievability theorem -/

/-- **Finite zero-error certificates.** For any two-user DM-MAC `W`, one length-`n₀` code with
    zero maximal error and message sets `α`, `β` makes every pair `(r₁, r₂)` with
    `r₁ = 0 ∨ n₀ r₁ < log₂ |α|` and `r₂ = 0 ∨ n₀ r₂ < log₂ |β|` achievable in the frozen sense. -/
theorem isMacMaxErrorAchievable_of_zeroError [Nonempty X₁] [Nonempty X₂]
    (W : DMC (X₁ × X₂) Y) {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Nonempty α] [Nonempty β]
    {n₀ : ℕ} (hn₀ : 0 < n₀)
    (f₁ : α → Fin n₀ → X₁) (f₂ : β → Fin n₀ → X₂) (dec : (Fin n₀ → Y) → α × β)
    (hzero : ∀ a b, pairErr W n₀ f₁ f₂ dec a b = 0)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (h₁ : r₁ = 0 ∨ (n₀ : ℝ) * r₁ < Real.logb 2 (Fintype.card α))
    (h₂ : r₂ = 0 ∨ (n₀ : ℝ) * r₂ < Real.logb 2 (Fintype.card β)) :
    IsMacMaxErrorAchievable W r₁ r₂ := by
  obtain ⟨N₁, hN₁⟩ := eventually_size_le hn₀ Fintype.card_pos h₁
  obtain ⟨N₂, hN₂⟩ := eventually_size_le hn₀ Fintype.card_pos h₂
  refine ⟨hr₁, hr₂, fun ε hε => ⟨max N₁ N₂, fun n hn => ?_⟩⟩
  dsimp only
  set k := n / n₀
  have hk : n₀ * k ≤ n := Nat.mul_div_le n n₀
  set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r₁)))
  set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r₂)))
  have hM₁ : M₁ ≤ Fintype.card (Fin k → α) := by
    rw [Fintype.card_fun, Fintype.card_fin]; exact hN₁ n (le_of_max_le_left hn)
  have hM₂ : M₂ ≤ Fintype.card (Fin k → β) := by
    rw [Fintype.card_fun, Fintype.card_fin]; exact hN₂ n (le_of_max_le_right hn)
  let ι₁ : Fin M₁ ↪ (Fin k → α) :=
    (Fin.castLEEmb hM₁).trans (Fintype.equivFin (Fin k → α)).symm.toEmbedding
  let ι₂ : Fin M₂ ↪ (Fin k → β) :=
    (Fin.castLEEmb hM₂).trans (Fintype.equivFin (Fin k → β)).symm.toEmbedding
  obtain ⟨g₁, g₂, d, hd⟩ := exists_fin_code_of_pairErr_zero W
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) ι₁ ι₂
    (blockEnc hn₀ k n f₁) (blockEnc hn₀ k n f₂) (blockDec hk dec)
    (pairErr_block_eq_zero W hn₀ hk f₁ f₂ dec hzero)
  exact ⟨g₁, g₂, d, fun m₁ m₂ => by rw [hd m₁ m₂]; exact hε.le⟩

/-- Achievable points on a ray lie below the ray capacity. -/
theorem le_macMaxErrorRayCapacity_of_achievable [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : DMC (X₁ × X₂) Y) {α β t : ℝ} (_hα : 0 ≤ α) (_hβ : 0 ≤ β) (hsum : 0 < α + β)
    (ht : 0 ≤ t) (hach : IsMacMaxErrorAchievable W (t * α) (t * β)) :
    t ≤ macMaxErrorRayCapacity W α β := by
  unfold macMaxErrorRayCapacity
  have hbdd : BddAbove { t : ℝ | 0 ≤ t ∧ IsMacMaxErrorAchievable W (t * α) (t * β) } := by
    refine ⟨(Real.logb 2 (Fintype.card X₁ : ℝ) + Real.logb 2 (Fintype.card X₂ : ℝ)) / (α + β),
      ?_⟩
    rintro s ⟨_hs, hs⟩
    have hc :=
      InfoTheory.Known.Certificates.MacDeterministicMaximalErrorCapacity.macMaxError_le_log_card
        W hs
    rw [le_div_iff₀ hsum]
    nlinarith [hc.1, hc.2.1]
  exact le_csSup hbdd ⟨ht, hach⟩

/-! ### Zero-error codes for deterministic channels -/

/-- If `W` is deterministic with output map `g` and the joint output map of a code is
    injective, then some decoder has zero error. -/
theorem exists_dec_zero_of_injective (W : DMC (X₁ × X₂) Y) (g : X₁ × X₂ → Y)
    (hW : ∀ x y, y ≠ g x → W.trans x y = 0) {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    (f₁ : α → Fin n → X₁) (f₂ : β → Fin n → X₂)
    (hinj : Function.Injective fun p : α × β => fun i => g (f₁ p.1 i, f₂ p.2 i)) :
    ∃ dec : (Fin n → Y) → α × β, ∀ a b, pairErr W n f₁ f₂ dec a b = 0 := by
  refine ⟨Function.invFun fun p : α × β => fun i => g (f₁ p.1 i, f₂ p.2 i), fun a b => ?_⟩
  refine pairErr_eq_zero_of W fun y hy => ?_
  by_contra hall
  push Not at hall
  apply hy
  have hy' : y = fun i => g (f₁ a i, f₂ b i) := by
    funext i
    by_contra hne
    exact hall i (hW _ _ hne)
  rw [hy']
  exact Function.leftInverse_invFun hinj (a, b)

/-! ### The binary adder MAC -/

/-- Weights of the binary adder MAC `y = x₁ + x₂ ∈ {0, 1, 2}`. -/
def bacWeights : Fin 2 → Fin 2 → Fin 3 → ℕ :=
  fun a b y => if y.val = a.val + b.val then 1 else 0

lemma bacWeights_pos : ∀ x₁ x₂, 0 < ∑ y, bacWeights x₁ x₂ y := by decide

/-- The binary adder MAC as a rational instance of the frozen statement. -/
noncomputable def bac : DMC (Fin 2 × Fin 2) (Fin 3) := macOfWeights bacWeights bacWeights_pos

/-- Output map of the adder. -/
def bacOut (x : Fin 2 × Fin 2) : Fin 3 :=
  ⟨x.1.val + x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩

lemma bac_trans_eq_zero (x : Fin 2 × Fin 2) (y : Fin 3) (hy : y ≠ bacOut x) :
    bac.trans x y = 0 := by
  have hv : bacWeights x.1 x.2 y = 0 := by
    unfold bacWeights
    split_ifs with h
    · exact absurd (Fin.ext h) hy
    · rfl
  change ((bacWeights x.1 x.2 y : ℕ) : ℝ) / _ = 0
  rw [hv]
  simp

/-! ### The symmetrised `240 × 240` code of length 12 -/

open InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength

/-- Concatenation of two six-bit words. -/
def cat6 (u v : Fin 6 → Fin 2) (i : Fin 12) : Fin 2 :=
  if h : i.val < 6 then u ⟨i.val, h⟩ else v ⟨i.val - 6, by omega⟩

lemma cat6_lo (u v : Fin 6 → Fin 2) (i : Fin 6) :
    cat6 u v ⟨i.val, by omega⟩ = u i := by
  unfold cat6; rw [dite_eq_left_of_eq_true (eq_true i.isLt)]

lemma cat6_hi (u v : Fin 6 → Fin 2) (i : Fin 6) :
    cat6 u v ⟨i.val + 6, by omega⟩ = v i := by
  unfold cat6
  have h : ¬ ((⟨i.val + 6, by omega⟩ : Fin 12).val < 6) := by simp
  rw [dite_eq_right_of_eq_false (eq_false h)]
  congr 1

/-- User 1 sends `(a, b) ∈ A × B` as `a ‖ b`. -/
def symEnc₁ (p : codeA × codeB) : Fin 12 → Fin 2 := cat6 p.1.1 p.2.1

/-- User 2 sends `(b', a') ∈ B × A` as `b' ‖ a'`. -/
def symEnc₂ (p : codeB × codeA) : Fin 12 → Fin 2 := cat6 p.1.1 p.2.1

lemma bacOut_val (x : Fin 2 × Fin 2) : (bacOut x).val = x.1.val + x.2.val := rfl

theorem sym_injective :
    Function.Injective fun p : (codeA × codeB) × (codeB × codeA) =>
      fun i => bacOut (symEnc₁ p.1 i, symEnc₂ p.2 i) := by
  rintro ⟨⟨a, b⟩, ⟨b', a'⟩⟩ ⟨⟨c, d⟩, ⟨d', c'⟩⟩ he
  have hcoord : ∀ i : Fin 12,
      (symEnc₁ (a, b) i).val + (symEnc₂ (b', a') i).val =
        (symEnc₁ (c, d) i).val + (symEnc₂ (d', c') i).val := by
    intro i
    have := congrArg Fin.val (congrFun he i)
    simpa [bacOut_val] using this
  have hlo := code_isAdderMACCode a.1 a.2 c.1 c.2 b'.1 b'.2 d'.1 d'.2 (fun i => by
    have := hcoord ⟨i.val, by omega⟩
    simpa [symEnc₁, symEnc₂, cat6_lo] using this)
  have hhi := code_isAdderMACCode a'.1 a'.2 c'.1 c'.2 b.1 b.2 d.1 d.2 (fun i => by
    have := hcoord ⟨i.val + 6, by omega⟩
    simp only [symEnc₁, symEnc₂, cat6_hi] at this
    omega)
  obtain ⟨h1, h2⟩ := hlo
  obtain ⟨h3, h4⟩ := hhi
  have ea : a = c := Subtype.ext h1
  have eb' : b' = d' := Subtype.ext h2
  have ea' : a' = c' := Subtype.ext h3
  have eb : b = d := Subtype.ext h4
  subst ea eb' ea' eb
  rfl

lemma card_symA : Fintype.card (codeA × codeB) = 240 := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, codeA_card, codeB_card]

lemma card_symB : Fintype.card (codeB × codeA) = 240 := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, codeA_card, codeB_card]

instance : Nonempty (codeA × codeB) := by
  rw [← Fintype.card_pos_iff, card_symA]; norm_num

instance : Nonempty (codeB × codeA) := by
  rw [← Fintype.card_pos_iff, card_symB]; norm_num

/-- Every symmetric rate `t` with `12 t < log₂ 240` is achievable on the adder MAC. -/
theorem bac_achievable_sym {t : ℝ} (ht : 0 ≤ t) (hlt : 12 * t < Real.logb 2 240) :
    IsMacMaxErrorAchievable bac t t := by
  obtain ⟨dec, hdec⟩ := exists_dec_zero_of_injective bac bacOut bac_trans_eq_zero
    symEnc₁ symEnc₂ sym_injective
  refine isMacMaxErrorAchievable_of_zeroError bac (n₀ := 12) (by norm_num)
    symEnc₁ symEnc₂ dec hdec ht ht (Or.inr ?_) (Or.inr ?_)
  · rw [card_symA]; exact_mod_cast hlt
  · rw [card_symB]; exact_mod_cast hlt

/-- **Lower bound.** `log₂ 240 / 12 ≤ macMaxErrorRayCapacity bac 1 1` (≈ 0.65850). -/
theorem bac_rayCapacity_one_one_ge :
    Real.logb 2 240 / 12 ≤ macMaxErrorRayCapacity bac 1 1 := by
  have hnn : 0 ≤ macMaxErrorRayCapacity bac 1 1 :=
    InfoTheory.Known.Certificates.MacDeterministicMaximalErrorCapacity.macMaxErrorRayCapacity_nonneg
      bac (by norm_num) (by norm_num) (by norm_num)
  by_contra hcon
  push Not at hcon
  set c := (macMaxErrorRayCapacity bac 1 1 + Real.logb 2 240 / 12) / 2
  have hc0 : 0 ≤ c := by
    have : 0 ≤ Real.logb 2 (240 : ℝ) := Real.logb_nonneg one_lt_two (by norm_num)
    positivity
  have hcdef : 2 * c = macMaxErrorRayCapacity bac 1 1 + Real.logb 2 240 / 12 := by
    simp only [c]; ring
  have hcl : 12 * c < Real.logb 2 240 := by linarith
  have hle := le_macMaxErrorRayCapacity_of_achievable bac (α := 1) (β := 1) (by norm_num)
    (by norm_num) (by norm_num) hc0 (by simpa using bac_achievable_sym hc0 hcl)
  linarith

/-- **Upper bound.** `macMaxErrorRayCapacity bac 1 1 ≤ log₂ 3 / 2` (≈ 0.79248), from the
    certificate's output-cardinality converse. -/
theorem bac_rayCapacity_one_one_le :
    macMaxErrorRayCapacity bac 1 1 ≤ Real.logb 2 3 / 2 := by
  unfold macMaxErrorRayCapacity
  refine csSup_le ⟨0, le_rfl, by
    simpa using
      InfoTheory.Known.Certificates.MacDeterministicMaximalErrorCapacity.isMacMaxErrorAchievable_zero
        bac⟩ ?_
  rintro t ⟨_ht, hach⟩
  have hc :=
    InfoTheory.Known.Certificates.MacDeterministicMaximalErrorCapacity.macMaxError_le_log_card
      bac hach
  have h3 := hc.2.2
  simp only [Fintype.card_fin, Nat.cast_ofNat, mul_one] at h3
  linarith

/-- The finite certificate beats time sharing of the axis points, `1/2 < log₂ 240 / 12`. -/
theorem half_lt_logb_240_div_12 : (1 : ℝ) / 2 < Real.logb 2 240 / 12 := by
  have h : (6 : ℝ) < Real.logb 2 240 := by
    rw [Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num)]
    norm_num
  linarith

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.MacMaxErrorFiniteCodes.pairErr_block_eq_zero,
      ``InfoTheory.PaperProofs.MacMaxErrorFiniteCodes.isMacMaxErrorAchievable_of_zeroError,
      ``InfoTheory.PaperProofs.MacMaxErrorFiniteCodes.le_macMaxErrorRayCapacity_of_achievable,
      ``InfoTheory.PaperProofs.MacMaxErrorFiniteCodes.exists_dec_zero_of_injective,
      ``InfoTheory.PaperProofs.MacMaxErrorFiniteCodes.sym_injective,
      ``InfoTheory.PaperProofs.MacMaxErrorFiniteCodes.bac_achievable_sym,
      ``InfoTheory.PaperProofs.MacMaxErrorFiniteCodes.bac_rayCapacity_one_one_ge,
      ``InfoTheory.PaperProofs.MacMaxErrorFiniteCodes.bac_rayCapacity_one_one_le,
      ``InfoTheory.PaperProofs.MacMaxErrorFiniteCodes.half_lt_logb_240_div_12] do
    let axioms ← Lean.collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on non-standard axiom {ax}"

end InfoTheory.PaperProofs.MacMaxErrorFiniteCodes
