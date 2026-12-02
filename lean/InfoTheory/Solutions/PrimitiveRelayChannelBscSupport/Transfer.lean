import InfoTheory.Problems.PrimitiveRelayChannelBsc
import InfoTheory.Bridge.ChannelAchievability

/-!
# Raw-forwarding block codes for the primitive relay channel

Fix a block length `L ≥ 1` and statistics `sd : (Fin L → Bool) → T` (destination) and
`sr : (Fin L → Bool) → Bool` (relay). The *block channel* `blockChannel W L s` maps an input
letter `x` to the law of `s(Y^L)`, `Y^L ~ W^L(· | x, …, x)`, with `s v = (sd (v.1), sr (v.2))`.

`achievable_of_blockChannel`: if `R L < I(V; P_X)` for this block channel `V`, then `R` is
achievable over the primitive relay channel with relay rate `R₀ = 1 / L`. The scheme
repeats each letter of a good code for `V` `L` times; the relay forwards the one bit
`sr(Y_r^L)` per block uncompressed, which fits since `2^{⌊n / L⌋} ≤ ⌊2^{n / L}⌋`; the destination
forms `sd(Y^L)` per block and decodes the `V`-code. Shorter message sets are handled by keeping
the best messages of the `V`-code (`exists_inj_avg_le`).
-/

open scoped BigOperators

namespace InfoTheory.Solutions.PrimitiveRelayChannelBscSupport

open InfoTheory

/-! ### Choosing the best `M` of `M'` messages -/

theorem exists_finset_avg_le {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (M : ℕ) (hM : 1 ≤ M) :
    ∀ s : Finset ι, M ≤ s.card →
      ∃ t ⊆ s, t.card = M ∧ (∑ i ∈ t, f i) * s.card ≤ (∑ i ∈ s, f i) * M := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs
    rcases eq_or_lt_of_le hs with h | h
    · exact ⟨s, subset_refl _, h.symm, by rw [h]⟩
    · have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image s f hne
      have hcard : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem ha
      obtain ⟨t, hts, htc, hT⟩ := ih (s.erase a) (Finset.erase_ssubset ha) (by omega)
      refine ⟨t, hts.trans (Finset.erase_subset a s), htc, ?_⟩
      have hsum : ∑ i ∈ s, f i = ∑ i ∈ s.erase a, f i + f a := by
        rw [← Finset.sum_erase_add s f ha]
      have hS' : ∑ i ∈ s.erase a, f i ≤ f a * (s.erase a).card := by
        rw [mul_comm, ← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun i hi => hmax i (Finset.mem_of_mem_erase hi)
      have hn' : (1 : ℝ) ≤ (s.erase a).card := by
        have : 1 ≤ (s.erase a).card := by omega
        exact_mod_cast this
      have hscard : (s.card : ℝ) = (s.erase a).card + 1 := by
        rw [hcard]; push_cast [show 1 ≤ s.card by omega]; ring
      rw [hscard, hsum]
      set T := ∑ i ∈ t, f i
      set S' := ∑ i ∈ s.erase a, f i
      set n' : ℝ := ((s.erase a).card : ℝ)
      have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
      -- `T ≤ f a * M` from `T n' ≤ S' M ≤ f a n' M`
      have hTa : T ≤ f a * M := by
        have h1 : T * n' ≤ f a * M * n' := by nlinarith
        exact le_of_mul_le_mul_right h1 (by linarith)
      nlinarith

theorem exists_inj_avg_le {M M' : ℕ} (hM : 1 ≤ M) (hMM : M ≤ M') (f : Fin M' → ℝ) :
    ∃ g : Fin M → Fin M', Function.Injective g ∧
      (1 / (M : ℝ)) * ∑ m, f (g m) ≤ (1 / (M' : ℝ)) * ∑ j, f j := by
  obtain ⟨t, -, htc, hT⟩ := exists_finset_avg_le f M hM Finset.univ (by simpa using hMM)
  let e : t ≃ Fin M := t.equivFin.trans (finCongr htc)
  refine ⟨fun m => (e.symm m).1, fun m m' h => e.symm.injective (Subtype.ext h), ?_⟩
  have hsum : ∑ m, f (e.symm m).1 = ∑ i ∈ t, f i := by
    rw [Equiv.sum_comp e.symm (fun i : t => f i.1)]
    exact Finset.sum_coe_sort t f
  rw [hsum]
  simp only [Finset.card_univ, Fintype.card_fin] at hT
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hM'r : (0 : ℝ) < M' := by exact_mod_cast (lt_of_lt_of_le hM hMM)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul, div_le_div_iff₀ hMr hM'r]
  linarith

/-! ### Block channel -/

section Block

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Block channel: input letter `x`, output `s(Y^L)` with `Y^L ~ W^L(· | x, …, x)`. -/
noncomputable def blockChannel {Z : Type*} [Fintype Z] [DecidableEq Z] (W : DMC α β) (L : ℕ)
    (s : (Fin L → β) → Z) : DMC α Z where
  trans x z := ∑ v : Fin L → β, if s v = z then ∏ l, W.trans x (v l) else 0
  nonneg x z := Finset.sum_nonneg fun v _ => by
    split_ifs
    · exact Finset.prod_nonneg fun l _ => W.nonneg _ _
    · exact le_rfl
  sum_one x := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (W.power L).sum_one (fun _ => x)

/-- Index split `Fin (k L + r) ≃ (Fin k × Fin L) ⊕ Fin r`. -/
def blockEquiv (k L r : ℕ) : (Fin k × Fin L) ⊕ Fin r ≃ Fin (k * L + r) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

/-- Splitting `y : Fin (k L + r) → β` into `k` blocks of length `L` and a tail. -/
def blockSplit (k L r : ℕ) :
    (Fin k → Fin L → β) × (Fin r → β) ≃ (Fin (k * L + r) → β) where
  toFun YY i := Sum.elim (fun bl => YY.1 bl.1 bl.2) YY.2 ((blockEquiv k L r).symm i)
  invFun y := (fun b l => y (blockEquiv k L r (Sum.inl (b, l))),
    fun j => y (blockEquiv k L r (Sum.inr j)))
  left_inv YY := by
    obtain ⟨Y, Y'⟩ := YY
    simp
  right_inv y := by
    funext i
    dsimp only
    rcases h : (blockEquiv k L r).symm i with bl | j
    · simp only [Sum.elim_inl, Prod.mk.eta]
      rw [← h, Equiv.apply_symm_apply]
    · simp only [Sum.elim_inr]
      rw [← h, Equiv.apply_symm_apply]

/-- Repetition-block encoder: block `b` carries the letter `x' b`; the tail carries `a`. -/
def blockEnc {k L r : ℕ} (x' : Fin k → α) (a : α) (i : Fin (k * L + r)) : α :=
  Sum.elim (fun bl => x' bl.1) (fun _ => a) ((blockEquiv k L r).symm i)

/-- The blocks of `y`. -/
def blocks {k L r : ℕ} (y : Fin (k * L + r) → β) (b : Fin k) (l : Fin L) : β :=
  y (blockEquiv k L r (Sum.inl (b, l)))

theorem block_sum (W : DMC α β) {k L r : ℕ} (x' : Fin k → α) (a : α)
    (G : (Fin k → Fin L → β) → ℝ) :
    ∑ y : Fin (k * L + r) → β, G (blocks y) * (W.power (k * L + r)).trans (blockEnc x' a) y
      = ∑ Y : Fin k → Fin L → β, G Y * ∏ b, ∏ l, W.trans (x' b) (Y b l) := by
  rw [← (blockSplit k L r).sum_comp]
  have hprod : ∀ YY : (Fin k → Fin L → β) × (Fin r → β),
      (W.power (k * L + r)).trans (blockEnc x' a) (blockSplit k L r YY) =
        (∏ b, ∏ l, W.trans (x' b) (YY.1 b l)) * ∏ j, W.trans a (YY.2 j) := by
    intro YY
    show ∏ i, W.trans (blockEnc x' a i) (blockSplit k L r YY i) = _
    rw [← (blockEquiv k L r).prod_comp]
    simp only [Fintype.prod_sum_type, blockEnc, blockSplit, Equiv.coe_fn_mk,
      Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Fintype.prod_prod_type]
  have hblk : ∀ YY : (Fin k → Fin L → β) × (Fin r → β), blocks (blockSplit k L r YY) = YY.1 := by
    intro YY
    funext b l
    simp [blocks, blockSplit]
  simp only [hprod, hblk]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun Y _ => ?_
  dsimp only
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have : ∑ Y' : Fin r → β, ∏ j, W.trans a (Y' j) = 1 := (W.power r).sum_one (fun _ => a)
  rw [this, mul_one]

theorem block_power {Z : Type*} [Fintype Z] [DecidableEq Z] (W : DMC α β) (L k : ℕ)
    (s : (Fin L → β) → Z) (x' : Fin k → α) (z : Fin k → Z) :
    ((blockChannel W L s).power k).trans x' z =
      ∑ Y : Fin k → Fin L → β,
        if (fun b => s (Y b)) = z then ∏ b, ∏ l, W.trans (x' b) (Y b l) else 0 := by
  show ∏ b, (∑ v : Fin L → β, if s v = z b then ∏ l, W.trans (x' b) (v l) else 0) = _
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [Finset.prod_ite_zero]
  congr 1
  simp only [Finset.mem_univ, true_implies, funext_iff]

theorem block_push {Z : Type*} [Fintype Z] [DecidableEq Z] (W : DMC α β) (L k : ℕ)
    (s : (Fin L → β) → Z) (x' : Fin k → α) (F : (Fin k → Z) → ℝ) :
    ∑ Y : Fin k → Fin L → β, F (fun b => s (Y b)) * ∏ b, ∏ l, W.trans (x' b) (Y b l) =
      ∑ z, F z * ((blockChannel W L s).power k).trans x' z := by
  simp_rw [block_power, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Y _ => ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

end Block

/-! ### The transfer theorem -/

section Transfer

open InfoTheory.Problems.PrimitiveRelayChannelBsc InfoTheory.Bridge

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- Statistic of a block of `(Y, Y_r)` pairs. -/
def pairStat {L : ℕ} (sd : (Fin L → Bool) → T) (sr : (Fin L → Bool) → Bool)
    (v : Fin L → Bool × Bool) : T × Bool :=
  (sd (fun l => (v l).1), sr (fun l => (v l).2))

/-- Relay index encoding of `k` bits into `Fin M₀` when `2^k ≤ M₀`. -/
noncomputable def bitsEnc {k M₀ : ℕ} (h : 2 ^ k ≤ M₀) (v : Fin k → Bool) : Fin M₀ :=
  Fin.castLE (by simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h)
    (Fintype.equivFin (Fin k → Bool) v)

noncomputable def bitsDec {k M₀ : ℕ} (j : Fin M₀) : Fin k → Bool :=
  if hj : j.1 < Fintype.card (Fin k → Bool) then (Fintype.equivFin (Fin k → Bool)).symm ⟨j.1, hj⟩
  else fun _ => false

theorem bitsDec_enc {k M₀ : ℕ} (h : 2 ^ k ≤ M₀) (v : Fin k → Bool) :
    bitsDec (bitsEnc h v) = v := by
  unfold bitsDec bitsEnc
  simp only [Fin.coe_castLE]
  rw [dif_pos (Fintype.equivFin (Fin k → Bool) v).2]
  simp

/-- Error of one message: transfer of a block-channel code to the relay channel. -/
theorem msg_error_le (W : DMC Bool (Bool × Bool)) {L k r M₀ M' : ℕ} (hk : 2 ^ k ≤ M₀)
    (sd : (Fin L → Bool) → T) (sr : (Fin L → Bool) → Bool) (x' : Fin k → Bool)
    (dec' : (Fin k → T × Bool) → Fin M') (j : Fin M') {M : ℕ} (back : Fin M' → Fin M) (m : Fin M)
    (hback : back j = m) :
    ∑ y : Fin (k * L + r) → Bool × Bool,
        (if back (dec' (fun b => (sd (fun l => (blocks (fun i => (y i).1) b l)),
            bitsDec (bitsEnc hk (fun b => sr (fun l => blocks (fun i => (y i).2) b l))) b)))
          ≠ m then (W.power (k * L + r)).trans (blockEnc x' false) y else 0)
      ≤ ∑ z : Fin k → T × Bool,
          if dec' z ≠ j then ((blockChannel W L (pairStat sd sr)).power k).trans x' z else 0 := by
  simp_rw [bitsDec_enc]
  have hpt : ∀ y : Fin (k * L + r) → Bool × Bool,
      (if back (dec' (fun b => (sd (fun l => (blocks (fun i => (y i).1) b l)),
            sr (fun l => blocks (fun i => (y i).2) b l)))) ≠ m
        then (W.power (k * L + r)).trans (blockEnc x' false) y else 0)
      ≤ (if dec' (fun b => pairStat sd sr (blocks y b)) ≠ j then (1 : ℝ) else 0) *
          (W.power (k * L + r)).trans (blockEnc x' false) y := by
    intro y
    have hnn := (W.power (k * L + r)).nonneg (blockEnc x' false) y
    have heq : (fun b => (sd (fun l => (blocks (fun i => (y i).1) b l)),
        sr (fun l => blocks (fun i => (y i).2) b l))) = fun b => pairStat sd sr (blocks y b) := rfl
    rw [heq]
    by_cases hj : dec' (fun b => pairStat sd sr (blocks y b)) = j
    · rw [hj, hback]; simp
    · rw [if_pos hj, one_mul]
      split_ifs <;> linarith
  refine (Finset.sum_le_sum fun y _ => hpt y).trans (le_of_eq ?_)
  rw [block_sum W x' false (fun Y => if dec' (fun b => pairStat sd sr (Y b)) ≠ j then 1 else 0)]
  rw [block_push W L k (pairStat sd sr) x' (fun z => if dec' z ≠ j then 1 else 0)]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp

/-- **Raw-forwarding achievability.** Any `R ≥ 0` with `R L < I(V; P_X)` for the block channel
    `V` is achievable over the primitive BSC relay channel with relay rate `1 / L`. -/
theorem achievable_of_blockChannel (p : ℝ) (h10 : 0 ≤ p) (h11 : p ≤ 1) (h20 : 0 ≤ p)
    (h21 : p ≤ 1) {L : ℕ} (hL : 0 < L) (sd : (Fin L → Bool) → T) (sr : (Fin L → Bool) → Bool)
    (Px : ProbDist Bool) (R : ℝ) (hR0 : 0 ≤ R)
    (hR : R * L < (blockChannel (bscRelayBroadcast p p h10 h11 h20 h21) L
      (pairStat sd sr)).mutualInfo Px) :
    IsPrimitiveBscAchievable p p h10 h11 h20 h21 (1 / (L : ℝ)) R := by
  set W := bscRelayBroadcast p p h10 h11 h20 h21 with hW
  set V := blockChannel W L (pairStat sd sr) with hV
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set R' := (R * L + V.mutualInfo Px) / 2 with hR'
  have hRL0 : 0 ≤ R * L := mul_nonneg hR0 hLr.le
  have hR'0 : 0 ≤ R' := by rw [hR']; linarith
  have hR'I : R' < V.mutualInfo Px := by rw [hR']; linarith
  have hRR' : R * L < R' := by rw [hR']; linarith
  refine ⟨hR0, ?_⟩
  dsimp only
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := dmc_achievable_lt_mutualInfo V Px hR'0 hR'I hε
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (R' * L / (R' - R * L))
  refine ⟨N₁ * L + N₂, fun n hn => ?_⟩
  obtain ⟨k, r, hr, hnkr⟩ : ∃ k r, r < L ∧ n = k * L + r :=
    ⟨n / L, n % L, Nat.mod_lt n hL, (Nat.div_add_mod' n L).symm⟩
  have hn' : (n : ℝ) = k * L + r := by exact_mod_cast hnkr
  have hrL : (r : ℝ) < L := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hnN : (N₁ : ℝ) * L + N₂ ≤ n := by exact_mod_cast hn
  have hN₁0 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
  have hk : N₁ ≤ k := by
    by_contra hcon
    push_neg at hcon
    have h1 : ((k : ℝ) + 1) ≤ N₁ := by exact_mod_cast hcon
    have h2 : ((k : ℝ) + 1) * L ≤ N₁ * L := mul_le_mul_of_nonneg_right h1 hLr.le
    have h3 : (0 : ℝ) ≤ N₂ := Nat.cast_nonneg _
    nlinarith
  have hnR : (n : ℝ) * R ≤ k * R' := by
    have h1 : (k : ℝ) * L > n - L := by linarith
    have hpos : 0 < R' - R * L := by linarith
    have h2 : R' * L < N₂ * (R' - R * L) := (div_lt_iff₀ hpos).mp hN₂
    have h3 : (N₂ : ℝ) ≤ n := by nlinarith
    have h4 : R' * L < n * (R' - R * L) :=
      lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right h3 hpos.le)
    have h5 : (n - L) * R' ≤ k * L * R' := mul_le_mul_of_nonneg_right h1.le hR'0
    have h6 : n * R * L ≤ k * R' * L := by nlinarith
    exact le_of_mul_le_mul_right h6 hLr
  have hpow2 : (2 : ℝ) ^ (k : ℕ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 / L)) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [mul_one_div, le_div_iff₀ hLr]
    linarith
  have hM₀ : 2 ^ k ≤ Nat.max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * (1 / L))⌋₊ := by
    rw [Nat.max_eq_max]
    exact le_trans (Nat.le_floor (by push_cast; exact hpow2)) (le_max_right _ _)
  have hM1 : 1 ≤ Nat.max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R)⌋₊ := by
    rw [Nat.max_eq_max]; exact le_max_left _ _
  have hMM : Nat.max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R)⌋₊ ≤ max 1 ⌊(2 : ℝ) ^ ((k : ℝ) * R')⌋₊ := by
    rw [Nat.max_eq_max]
    exact max_le_max le_rfl
      (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le (by norm_num) hnR))
  obtain ⟨enc', dec', herr⟩ := hN₁ k hk
  have hM'1 : 1 ≤ max 1 ⌊(2 : ℝ) ^ ((k : ℝ) * R')⌋₊ := le_max_left _ _
  subst hnkr
  obtain ⟨g, hg, havg⟩ := exists_inj_avg_le hM1 hMM
    (fun j => ∑ z : Fin k → T × Bool,
      if dec' z ≠ j then (V.power k).trans (enc' j) z else 0)
  haveI : Nonempty (Fin (Nat.max 1 ⌊(2 : ℝ) ^ (((k * L + r : ℕ) : ℝ) * R)⌋₊)) := ⟨⟨0, hM1⟩⟩
  refine ⟨fun m => blockEnc (enc' (g m)) false,
    fun yr => bitsEnc hM₀ (fun b => sr (fun l => blocks yr b l)),
    fun y1 j0 => Function.invFun g (dec' (fun b => (sd (fun l => blocks y1 b l), bitsDec j0 b))),
    ?_⟩
  dsimp only
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ =>
    msg_error_le W hM₀ sd sr (enc' (g m)) dec' (g m) (Function.invFun g) m
      (Function.leftInverse_invFun hg m)) (by positivity)) ?_
  refine le_trans havg (le_trans (le_of_eq ?_) herr)
  unfold dmcAvgError
  rw [if_neg (by omega)]

end Transfer

end InfoTheory.Solutions.PrimitiveRelayChannelBscSupport
