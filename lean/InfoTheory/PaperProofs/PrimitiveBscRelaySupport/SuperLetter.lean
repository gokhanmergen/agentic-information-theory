import InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.Transfer

/-! General finite-alphabet primitive relay codes and the super-letter padding argument. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge
open InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport (blockEquiv blockSplit blocks exists_inj_avg_le)

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- The message or relay alphabet size at a specified blocklength and rate. -/
noncomputable def primitiveCodeSize (n : ℕ) (r : ℝ) : ℕ :=
  max 1 ⌊(2:ℝ)^((n:ℝ)*r)⌋₊

lemma primitiveCodeSize_pos (n : ℕ) (r : ℝ) : 0 < primitiveCodeSize n r :=
  zero_lt_one.trans_le (le_max_left _ _)

private lemma codeSize_le_of_exponent_le {n m : ℕ} {r s : ℝ}
    (h : (n:ℝ)*r ≤ (m:ℝ)*s) : primitiveCodeSize n r ≤ primitiveCodeSize m s :=
  max_le_max le_rfl (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le (by norm_num) h))

/-- Conditional error of a deterministic primitive relay code on one message. -/
noncomputable def primitiveMessageError (W : DMC X (Y × Z)) {n M K : ℕ}
    (enc : Fin M → Fin n → X) (relay : (Fin n → Z) → Fin K)
    (dec : (Fin n → Y) → Fin K → Fin M) (m : Fin M) : ℝ := by
  classical
  exact ∑ out : Fin n → Y × Z,
    if dec (fun i => (out i).1) (relay (fun i => (out i).2)) ≠ m
    then (W.power n).trans (enc m) out else 0

/-- The all-sufficiently-large-blocklength primitive relay achievability predicate. -/
def IsPrimitiveAchievable (W : DMC X (Y × Z)) (R₀ R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M := primitiveCodeSize n R
    let K := primitiveCodeSize n R₀
    ∃ (enc : Fin M → Fin n → X) (relay : (Fin n → Z) → Fin K)
      (dec : (Fin n → Y) → Fin K → Fin M),
      (1 / (M:ℝ)) * ∑ m, primitiveMessageError W enc relay dec m ≤ ε

/-- Operational capacity of a finite primitive relay channel. -/
noncomputable def primitiveCapacity (W : DMC X (Y × Z)) (R₀ : ℝ) : ℝ :=
  sSup {R | IsPrimitiveAchievable W R₀ R}

/-- The arbitrary-channel definition recovers the frozen BSC achievability predicate. -/
theorem primitiveAchievable_bsc_iff {p₁ p₂ R₀ R : ℝ} (h10 : 0 ≤ p₁) (h11 : p₁ ≤ 1)
    (h20 : 0 ≤ p₂) (h21 : p₂ ≤ 1) :
    IsPrimitiveAchievable (bscRelayBroadcast p₁ p₂ h10 h11 h20 h21) R₀ R ↔
      IsPrimitiveBscAchievable p₁ p₂ h10 h11 h20 h21 R₀ R := by
  rfl

/-- The arbitrary-channel definition recovers the frozen capacity for BSC components. -/
theorem primitiveCapacity_bsc_eq {p₁ p₂ R₀ : ℝ} (h10 : 0 ≤ p₁) (h11 : p₁ ≤ 1)
    (h20 : 0 ≤ p₂) (h21 : p₂ ≤ 1) :
    primitiveCapacity (bscRelayBroadcast p₁ p₂ h10 h11 h20 h21) R₀ =
      primitiveBscRelayCapacity p₁ p₂ h10 h11 h20 h21 R₀ := by
  rfl

/-- The length-L memoryless block channel with separate destination and relay outputs. -/
def primitiveBlockChannel (W : DMC X (Y × Z)) (L : ℕ) :
    DMC (Fin L → X) ((Fin L → Y) × (Fin L → Z)) where
  trans x out := (W.power L).trans x (zipEquiv Y Z L out)
  nonneg x out := (W.power L).nonneg x (zipEquiv Y Z L out)
  sum_one x := by
    rw [(zipEquiv Y Z L).sum_comp]
    exact (W.power L).sum_one x

private def blockOutputEquiv (k L : ℕ) :
    (Fin k → Fin L → Y × Z) ≃ (Fin k → (Fin L → Y) × (Fin L → Z)) where
  toFun out b := (zipEquiv Y Z L).symm (out b)
  invFun out b := zipEquiv Y Z L (out b)
  left_inv out := funext fun b => (zipEquiv Y Z L).apply_symm_apply (out b)
  right_inv out := funext fun b => (zipEquiv Y Z L).symm_apply_apply (out b)

private lemma block_padding_sum (W : DMC X (Y × Z)) {k L r : ℕ}
    (x : Fin k → Fin L → X) (fill : X)
    (F : (Fin k → (Fin L → Y) × (Fin L → Z)) → ℝ) :
    ∑ out : Fin (k * L + r) → Y × Z, F (blockOutputEquiv k L (blocks out)) *
      (W.power (k * L + r)).trans (blockSplit k L r (x, fun _ => fill)) out =
    ∑ out, F out * ((primitiveBlockChannel W L).power k).trans x out := by
  rw [← (blockSplit k L r).sum_comp, Fintype.sum_prod_type]
  have hprod (out : (Fin k → Fin L → Y × Z) × (Fin r → Y × Z)) :
      (W.power (k * L + r)).trans (blockSplit k L r (x, fun _ => fill)) (blockSplit k L r out) =
        (∏ b, ∏ l, W.trans (x b l) (out.1 b l)) * ∏ j, W.trans fill (out.2 j) := by
    change (∏ i, W.trans (blockSplit k L r (x, fun _ => fill) i) (blockSplit k L r out i)) = _
    rw [← (blockEquiv k L r).prod_comp]
    simp only [Fintype.prod_sum_type, blockSplit, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
      Sum.elim_inl, Sum.elim_inr, Fintype.prod_prod_type]
  have hblocks (out : (Fin k → Fin L → Y × Z) × (Fin r → Y × Z)) :
      blocks (blockSplit k L r out) = out.1 := by
    funext b l
    simp [blocks, blockSplit]
  simp only [hprod, hblocks]
  rw [← (blockOutputEquiv (Y := Y) (Z := Z) k L).sum_comp]
  refine Finset.sum_congr rfl fun out _ => ?_
  simp only [← mul_assoc, ← Finset.mul_sum, blockOutputEquiv, DMC.power, primitiveBlockChannel,
    Equiv.coe_fn_mk, Equiv.apply_symm_apply]
  rw [show ∑ tail : Fin r → Y × Z, ∏ j, W.trans fill (tail j) = 1 from
    (W.power r).sum_one (fun _ => fill), mul_one]

private lemma padded_message_error_le (W : DMC X (Y × Z)) {k L r M M' K K' : ℕ}
    (g : Fin M → Fin M') (back : Fin M' → Fin M) (hback : Function.LeftInverse back g)
    (f : Fin K' → Fin K) (unpack : Fin K → Fin K') (hunpack : Function.LeftInverse unpack f)
    (fill : X) (enc : Fin M' → Fin k → Fin L → X) (relay : (Fin k → Fin L → Z) → Fin K')
    (dec : (Fin k → Fin L → Y) → Fin K' → Fin M') (m : Fin M) :
    primitiveMessageError W
      (fun j => blockSplit k L r (enc (g j), fun _ => fill))
      (fun z => f (relay (blocks z)))
      (fun y j => back (dec (blocks y) (unpack j))) m ≤
    primitiveMessageError (primitiveBlockChannel W L) enc relay dec (g m) := by
  classical
  let F (out : Fin k → (Fin L → Y) × (Fin L → Z)) : ℝ :=
    if dec (fun b => (out b).1) (relay (fun b => (out b).2)) ≠ g m then 1 else 0
  have hsum := block_padding_sum W (enc (g m)) fill F (r := r)
  unfold primitiveMessageError
  have hu (j : Fin K') : unpack (f j) = j := hunpack j
  simp only [hu]
  calc
    _ ≤ ∑ out : Fin (k * L + r) → Y × Z, F (blockOutputEquiv k L (blocks out)) *
        (W.power (k * L + r)).trans (blockSplit k L r (enc (g m), fun _ => fill)) out := by
      refine Finset.sum_le_sum fun out _ => ?_
      let j := dec (blocks (fun i => (out i).1)) (relay (blocks (fun i => (out i).2)))
      change (if back j ≠ m then _ else 0) ≤ (if j ≠ g m then 1 else 0) * _
      by_cases h : j = g m
      · simp [h, hback m]
      · rw [ite_eq_left h, one_mul]
        split_ifs
        · exact le_rfl
        · exact (W.power (k * L + r)).nonneg _ _
    _ = _ := hsum.trans (Finset.sum_congr rfl fun out _ => by dsimp only [F]; split_ifs <;> simp)

/-- Transfer a super-letter code to every sufficiently large physical blocklength.
The scaled message rate has slack for padding and subcode selection. The pipe cost
can use its entire scaled budget, since the relay ignores the incomplete block. -/
theorem primitiveAchievable_of_superLetter [Nonempty X] (W : DMC X (Y × Z))
    {L : ℕ} (hL : 0 < L) {R₀ R T S : ℝ}
    (hR₀ : 0 ≤ R₀) (hR : 0 ≤ R) (hmsg : R * L < S) (hpipe : T ≤ R₀ * L)
    (h : IsPrimitiveAchievable (primitiveBlockChannel W L) T S) :
    IsPrimitiveAchievable W R₀ R := by
  classical
  have hLr : (0:ℝ) < L := Nat.cast_pos.mpr hL
  have hgap : 0 < S - R * L := sub_pos.mpr hmsg
  refine ⟨hR, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h.2 ε hε
  obtain ⟨N', hN'⟩ := exists_nat_gt (S * L / (S - R * L))
  refine ⟨(N + 1) * L + N', fun n hn => ?_⟩
  obtain ⟨k, r, hr, hnkr⟩ : ∃ k r, r < L ∧ n = k * L + r :=
    ⟨n / L, n % L, Nat.mod_lt n hL, (Nat.div_add_mod' n L).symm⟩
  have hnBlock : (n:ℝ) = (k:ℝ) * L + r := by exact_mod_cast hnkr
  have hrL : (r:ℝ) < L := by exact_mod_cast hr
  have hk : N ≤ k := by
    by_contra! hkn
    have hl : k + 1 ≤ N := hkn
    have hmul : (k + 1) * L ≤ (N + 1) * L + N' :=
      (Nat.mul_le_mul_right L (hl.trans (Nat.le_succ N))).trans (Nat.le_add_right _ _)
    have hlt : n < (k+1)*L := by rw [hnkr, Nat.add_mul, one_mul]; omega
    omega
  have hN'n : (N':ℝ) ≤ n := by exact_mod_cast (Nat.le_add_left N' ((N+1)*L)).trans hn
  have hmsgSize : primitiveCodeSize n R ≤ primitiveCodeSize k S := by
    apply codeSize_le_of_exponent_le
    have hlarge := (div_lt_iff₀ hgap).mp (hN'.trans_le hN'n)
    have htail := mul_le_mul_of_nonneg_right (show (n:ℝ)-L ≤ (k:ℝ)*L by linarith) h.1
    apply le_of_mul_le_mul_right _ hLr
    nlinarith only [hlarge, htail]
  have hpipeSize : primitiveCodeSize k T ≤ primitiveCodeSize n R₀ := by
    apply codeSize_le_of_exponent_le
    have hscaled := mul_le_mul_of_nonneg_left hpipe (Nat.cast_nonneg k)
    have hphys := mul_le_mul_of_nonneg_right (show (k:ℝ)*L ≤ n by linarith [Nat.cast_nonneg (α := ℝ) r]) hR₀
    linarith only [hscaled, hphys]
  obtain ⟨enc, relay, dec, herr⟩ := hN k hk
  dsimp only at herr ⊢
  let f := Fin.castLE hpipeSize
  have : Nonempty (Fin (primitiveCodeSize k T)) := ⟨⟨0, primitiveCodeSize_pos k T⟩⟩
  let unpack := Function.invFun f
  have hf : Function.LeftInverse unpack f := Function.leftInverse_invFun (Fin.castLE_injective hpipeSize)
  obtain ⟨g, hg, havg⟩ := exists_inj_avg_le (primitiveCodeSize_pos n R) hmsgSize
    (primitiveMessageError (primitiveBlockChannel W L) enc relay dec)
  have : Nonempty (Fin (primitiveCodeSize n R)) := ⟨⟨0, primitiveCodeSize_pos n R⟩⟩
  let back := Function.invFun g
  have hback : Function.LeftInverse back g := Function.leftInverse_invFun hg
  let fill : X := Classical.choice inferInstance
  subst n
  refine ⟨fun j => blockSplit k L r (enc (g j), fun _ => fill), fun z => f (relay (blocks z)),
    fun y j => back (dec (blocks y) (unpack j)), ?_⟩
  exact (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun m _ => padded_message_error_le W g back hback f unpack hf fill enc relay dec m)
    (by positivity)).trans (havg.trans herr)

end InfoTheory.PaperProofs.PrimitiveBscRelay
