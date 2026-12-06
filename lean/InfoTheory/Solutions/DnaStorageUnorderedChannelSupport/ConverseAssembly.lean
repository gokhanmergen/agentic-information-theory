import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.DeletionConcatenation
import InfoTheory.Known.Certificates.DnaStorageUnorderedChannel
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.TaggedSplit

/-!
# From finite row domination to a shuffled strong converse

This module isolates the decoding-region argument. The row restriction and
comparison law may be constructed on any finite augmented output space.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

open Problems.DnaStorageUnorderedChannel

/-- The average success for the frozen channel and decoder. -/
noncomputable def shuffledSuccess (d : ℝ) {M L K : ℕ}
    (enc : Fin K → Fin M → Fin L → Bool)
    (dec : (Fin M → Σ k : Fin (L + 1), Fin k.val → Bool) → Fin K) : ℝ :=
  (K : ℝ)⁻¹ * ∑ msg : Fin K,
    ∑ y : Fin M → Σ k : Fin (L + 1), Fin k.val → Bool,
      if dec y = msg then ∏ i : Fin M,
        deletionProb d (List.ofFn (enc msg i)) (List.ofFn (y i).2) else 0

/-- The complementary event gives exactly the error used in the frozen achievability definition. -/
theorem shuffledSuccess_add_error (d : ℝ) {M L K : ℕ} (hK : 0 < K)
    (enc : Fin K → Fin M → Fin L → Bool)
    (dec : (Fin M → Σ k : Fin (L + 1), Fin k.val → Bool) → Fin K) :
    shuffledSuccess d enc dec +
      (K : ℝ)⁻¹ * (∑ msg : Fin K,
        ∑ y : Fin M → Σ k : Fin (L + 1), Fin k.val → Bool,
          if dec y ≠ msg then ∏ i : Fin M,
            deletionProb d (List.ofFn (enc msg i)) (List.ofFn (y i).2) else 0) = 1 := by
  classical
  unfold shuffledSuccess
  rw [← mul_add, ← Finset.sum_add_distrib]
  have hsum (msg : Fin K) :
      (∑ y : Fin M → Σ k : Fin (L + 1), Fin k.val → Bool,
        ((if dec y = msg then ∏ i : Fin M,
          deletionProb d (List.ofFn (enc msg i)) (List.ofFn (y i).2) else 0) +
        (if dec y ≠ msg then ∏ i : Fin M,
          deletionProb d (List.ofFn (enc msg i)) (List.ofFn (y i).2) else 0))) = 1 := by
    calc
      _ = ∑ y : Fin M → Σ k : Fin (L + 1), Fin k.val → Bool,
          ∏ i : Fin M, deletionProb d (List.ofFn (enc msg i)) (List.ofFn (y i).2) := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        by_cases h : dec y = msg <;> simp [h]
      _ = 1 := by
        rw [← Fintype.prod_sum (fun (i : Fin M) (z : Σ k : Fin (L + 1), Fin k.val → Bool) =>
          deletionProb d (List.ofFn (enc msg i)) (List.ofFn z.2))]
        exact Finset.prod_eq_one fun i _ => deletionProb_sum_one d _ L (by simp)
  simp_rw [← Finset.sum_add_distrib, hsum]
  simp [show (K : ℝ) ≠ 0 by exact_mod_cast hK.ne']

/-- A common reference of mass one pays the likelihood factor only once
because the decoding regions are disjoint. -/
theorem finite_success_le_of_dominated_restriction {Y : Type*} [Fintype Y] {K : ℕ}
    (hK : 0 < K) (W G : Fin K → Y → ℝ) (Q : ProbDist Y) (dec : Y → Fin K)
    {A δ : ℝ}
    (hrest : ∀ i y, G i y ≤ W i y)
    (hmass : ∀ i, (∑ y, (W i y - G i y)) ≤ δ)
    (hdom : ∀ i y, G i y ≤ A * Q.pmf y) :
    ((K : ℝ)⁻¹ * ∑ i : Fin K, ∑ y, if dec y = i then W i y else 0) ≤ δ + A / K := by
  classical
  have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
  have hpoint (i : Fin K) (y : Y) :
      (if dec y = i then W i y else 0) ≤
        (W i y - G i y) + if dec y = i then A * Q.pmf y else 0 := by
    by_cases h : dec y = i
    · simp only [h, ↓reduceIte]
      linarith [hdom i y]
    · simpa [h] using sub_nonneg.mpr (hrest i y)
  have hdec : (∑ i : Fin K, ∑ y, if dec y = i then A * Q.pmf y else 0) = A := by
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, Q.sum_one]
  calc
    _ ≤ (K : ℝ)⁻¹ * ∑ i : Fin K, ∑ y,
          ((W i y - G i y) + if dec y = i then A * Q.pmf y else 0) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun y _ => hpoint i y) (inv_nonneg.mpr hK'.le)
    _ = (K : ℝ)⁻¹ * ((∑ i : Fin K, ∑ y, (W i y - G i y)) + A) := by
      simp_rw [Finset.sum_add_distrib (f := fun y => W _ y - G _ y)]
      rw [Finset.sum_add_distrib, hdec]
    _ ≤ (K : ℝ)⁻¹ * ((K : ℝ) * δ + A) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hK'.le)
      refine add_le_add ?_ le_rfl
      exact (Finset.sum_le_sum fun i _ => hmass i).trans_eq (by simp)
    _ = _ := by field_simp

/-- A finite augmented channel suffices for the frozen decoder, provided
decoding on it preserves success. -/
theorem shuffledSuccess_le_of_augmented_restriction {M L K : ℕ} (hK : 0 < K) (d : ℝ)
    (enc : Fin K → Fin M → Fin L → Bool)
    (dec : (Fin M → Σ k : Fin (L + 1), Fin k.val → Bool) → Fin K)
    {Y : Type*} [Fintype Y] (W G : Fin K → Y → ℝ)
    (Q : ProbDist Y) (observable : Y → Fin M → Σ k : Fin (L + 1), Fin k.val → Bool)
    {A δ : ℝ}
    (hs : shuffledSuccess d enc dec =
      (K : ℝ)⁻¹ * ∑ i : Fin K, ∑ y, if dec (observable y) = i then W i y else 0)
    (hrest : ∀ i y, G i y ≤ W i y)
    (hmass : ∀ i, (∑ y, (W i y - G i y)) ≤ δ)
    (hdom : ∀ i y, G i y ≤ A * Q.pmf y) :
    shuffledSuccess d enc dec ≤ δ + A / K := by
  rw [hs]
  exact finite_success_le_of_dominated_restriction hK W G Q (dec ∘ observable) hrest hmass hdom

/-- Restrictions on a prefix row and on each conditional suffix row combine
on the paired output, with multiplicative domination and additive lost mass. -/
theorem prefix_suffix_restriction {Y Z : Type*} [Fintype Y] [Fintype Z]
    (P Q : ProbDist Y) (V : ProbDist Z) (W : Y → ProbDist Z)
    (G : Y → ℝ) (H : Y → Z → ℝ) {A B δ ε : ℝ}
    (hG : ∀ y, 0 ≤ G y ∧ G y ≤ P.pmf y ∧ G y ≤ A * Q.pmf y)
    (hH : ∀ y z, 0 ≤ H y z ∧ H y z ≤ (W y).pmf z ∧ H y z ≤ B * V.pmf z)
    (hδ : ∑ y, (P.pmf y - G y) ≤ δ)
    (hε : ∀ y, (∑ z, ((W y).pmf z - H y z)) ≤ ε) :
    (∀ a : Y × Z, G a.1 * H a.1 a.2 ≤ P.pmf a.1 * (W a.1).pmf a.2) ∧
    (∀ a : Y × Z, G a.1 * H a.1 a.2 ≤ (A * B) * (Q.prod V).pmf a) ∧
    (∑ a : Y × Z, (P.pmf a.1 * (W a.1).pmf a.2 - G a.1 * H a.1 a.2)) ≤ δ + ε := by
  refine ⟨fun a => mul_le_mul (hG a.1).2.1 (hH a.1 a.2).2.1 (hH a.1 a.2).1
    (P.nonneg _), ?_, ?_⟩
  · intro a
    have h := mul_le_mul (hG a.1).2.2 (hH a.1 a.2).2.2 (hH a.1 a.2).1
      ((hG a.1).1.trans (hG a.1).2.2)
    change _ ≤ (A * B) * (Q.pmf a.1 * V.pmf a.2)
    convert h using 1
    ring
  rw [Fintype.sum_prod_type]
  have hpoint (y : Y) (z : Z) : P.pmf y * (W y).pmf z - G y * H y z =
      (P.pmf y - G y) * (W y).pmf z + G y * ((W y).pmf z - H y z) := by ring
  have hy (y : Y) : (∑ z, ((P.pmf y - G y) * (W y).pmf z + G y * ((W y).pmf z - H y z))) ≤
      (P.pmf y - G y) + G y * ε := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (W y).sum_one, mul_one]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hε y) (hG y).1) _
  have he : 0 ≤ ε := by
    obtain ⟨y, _hy⟩ : ∃ y, 0 < P.pmf y := by
      by_contra! hn
      have hzero y := le_antisymm (hn y) (P.nonneg y)
      simpa [hzero] using P.sum_one
    exact (Finset.sum_nonneg fun z _ => sub_nonneg.mpr (hH y z).2.1).trans (hε y)
  simp_rw [hpoint]
  calc
    _ ≤ ∑ y, ((P.pmf y - G y) + G y * ε) := Finset.sum_le_sum fun y _ => hy y
    _ ≤ δ + 1 * ε := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      apply add_le_add hδ
      exact mul_le_mul_of_nonneg_right
        ((Finset.sum_le_sum fun y _ => (hG y).2.1).trans_eq P.sum_one) he
    _ = δ + ε := by rw [one_mul]

/-- The block infimum supplies a finite block below any strictly larger rate. -/
theorem exists_deletionBlock_below (d r : ℝ) (hr : binaryDeletionCapacity d < r) :
    ∃ b : ℕ, 0 < b ∧ binaryDeletionMaxMI d b / b < r := by
  have hne :
      { u : ℝ | ∃ b : ℕ, 0 < b ∧ u = binaryDeletionMaxMI d b / (b : ℝ) }.Nonempty :=
    ⟨_, 1, Nat.one_pos, rfl⟩
  obtain ⟨u, ⟨b, hb, rfl⟩, hu⟩ := (csInf_lt_iff
    (Known.binaryDeletionCapacity_set_bddBelow d) hne).mp hr
  exact ⟨b, hb, hu⟩

/-- Transfer strict-rate achievability and a pointwise rate upper bound
to the exact supremum in the frozen definition. -/
theorem shuffledCapacity_eq_of_rateBounds (d β c : ℝ)
    (hupper : ∀ r, IsShuffledDeletionAchievable d β r → r ≤ c)
    (hlower : ∀ r, 0 ≤ r → r < c → IsShuffledDeletionAchievable d β r) :
    shuffledDeletionCapacity d β = c := by
  let rates := {r : ℝ | IsShuffledDeletionAchievable d β r}
  have hzero : (0 : ℝ) ∈ rates := Known.Certificates.DnaStorageUnorderedChannel.zero_achievable d β
  have hne : rates.Nonempty := ⟨0, hzero⟩
  have hbounded : BddAbove rates := ⟨c, fun r hr => hupper r hr⟩
  change sSup rates = c
  apply le_antisymm (csSup_le hne fun r hr => hupper r hr)
  by_contra hn
  have hlt : sSup rates < c := lt_of_not_ge hn
  have h0 := le_csSup hbounded hzero
  let r := (sSup rates + c) / 2
  have hr : r ∈ rates := hlower r (by dsimp [r]; linarith) (by dsimp [r]; linarith)
  have hle := le_csSup hbounded hr
  dsimp [r] at hle
  linarith

/-- Once the clipped law and strict positivity hold, the frozen
large-`β` conclusion follows with `β₀ = 1 + 1 / C`. -/
theorem frozenStatement_of_clippedCapacity
    (hpositive : ∀ d, 0 < d → d < 1 → 0 < binaryDeletionCapacity d)
    (hclipped : ∀ d β, 0 < d → d < 1 → 1 < β →
      shuffledDeletionCapacity d β = max 0 (binaryDeletionCapacity d - 1 / β)) :
    Statement := by
  intro d hd₀ hd₁
  let C := binaryDeletionCapacity d
  have hC : 0 < C := hpositive d hd₀ hd₁
  refine ⟨1 + 1 / C, by linarith [one_div_pos.mpr hC], fun β hβ => ?_⟩
  have hβ' : 1 < β := lt_of_lt_of_le (by linarith [one_div_pos.mpr hC]) hβ
  rw [hclipped d β hd₀ hd₁ hβ', max_eq_right]
  have hCβ : 1 / C ≤ β := by linarith
  have hβ₀ : 0 < β := by linarith
  have hmul : 1 ≤ β * C := (div_le_iff₀ hC).mp hCβ
  exact sub_nonneg.mpr ((div_le_iff₀ hβ₀).mpr (by simpa [mul_comm] using hmul))

/-- A uniform exponential success bound above a cutoff excludes all
higher achievable rates, with the exact floors in the frozen definition. -/
theorem shuffledAchievable_le_of_strongConverse (d β cutoff : ℝ)
    (hβ : 1 < β) (hc : 0 ≤ cutoff)
    (hsc : ∀ r : ℝ, cutoff < r → ∃ a : ℝ, 0 < a ∧ ∃ M₀ : ℕ,
      ∀ (M : ℕ), M₀ ≤ M → 2 ≤ M →
        let L : ℕ := Nat.floor (β * log2 (M : ℝ))
        ∀ (K : ℕ) (enc : Fin K → Fin M → Fin L → Bool) (dec : (Fin M → Trace L) → Fin K),
          (∀ σ : Fin M ≃ Fin M, ∀ y, dec (y ∘ σ) = dec y) →
          (2 : ℝ) ^ (((M * L : ℕ) : ℝ) * r) ≤ K →
            shuffledSuccess d enc dec ≤ Real.exp (-a * ((M * L : ℕ) : ℝ)))
    {R : ℝ} (hR : IsShuffledDeletionAchievable d β R) : R ≤ cutoff := by
  by_contra h
  have hlt : cutoff < R := lt_of_not_ge h
  let r := (cutoff + R) / 2
  have hr : cutoff < r := by dsimp [r]; linarith
  have hr' : r < R := by dsimp [r]; linarith
  obtain ⟨a, ha, Msc, hsc'⟩ := hsc r hr
  obtain ⟨Mcode, hcode⟩ := hR.2 (1 / 2) (by norm_num)
  obtain ⟨A, hA⟩ := exists_nat_ge (1 / (R - r))
  obtain ⟨B, hB⟩ := exists_nat_ge (Real.log 4 / a)
  let M := max (max Msc Mcode) (max 2 (max A B))
  have hMsc : Msc ≤ M := by dsimp [M]; omega
  have hMcode : Mcode ≤ M := by dsimp [M]; omega
  have hM₂ : 2 ≤ M := by dsimp [M]; omega
  have hMA : A ≤ M := by dsimp [M]; omega
  have hMB : B ≤ M := by dsimp [M]; omega
  let L : ℕ := Nat.floor (β * log2 (M : ℝ))
  let K : ℕ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ (((M * L : ℕ) : ℝ) * R)))
  let N : ℝ := ((M * L : ℕ) : ℝ)
  have hlog : 1 ≤ log2 (M : ℝ) := by
    unfold log2
    apply (le_div_iff₀ (Real.log_pos (by norm_num))).2
    rw [one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hM₂)
  have hL : 1 ≤ L := Nat.le_floor (by
    simp only [Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ β by linarith)])
  have hN : (M : ℝ) ≤ N := by
    change (M : ℝ) ≤ ((M * L : ℕ) : ℝ)
    exact_mod_cast Nat.le_mul_of_pos_right M (by omega : 0 < L)
  have hNR : 1 ≤ N * (R - r) := by
    apply (div_le_iff₀ (sub_pos.mpr hr')).mp
    exact hA.trans ((show (A : ℝ) ≤ M by exact_mod_cast hMA).trans hN)
  have hpow : 1 + (2 : ℝ) ^ (N * r) ≤ (2 : ℝ) ^ (N * R) := by
    have hu : 1 ≤ (2 : ℝ) ^ (N * r) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (hc.trans hr.le))
    calc
      _ ≤ (2 : ℝ) ^ (N * r) + 2 ^ (N * r) := add_le_add_left hu _
      _ = (2 : ℝ) ^ (N * r + 1) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hK : (2 : ℝ) ^ (N * r) ≤ K := by
    have hf := Nat.lt_floor_add_one ((2 : ℝ) ^ (N * R))
    have hk : (Nat.floor ((2 : ℝ) ^ (N * R)) : ℝ) ≤ K := by
      exact_mod_cast le_max_right 1 (Nat.floor ((2 : ℝ) ^ (N * R)))
    linarith
  obtain ⟨enc, dec, hdec, herr⟩ := hcode M hMcode hM₂
  have hperm (σ : Fin M ≃ Fin M) (y : Fin M → Trace L) : dec (y ∘ σ) = dec y :=
    hdec σ σ.bijective y
  have hsucc := hsc' M hMsc hM₂ K enc dec hperm hK
  have hsmall : Real.exp (-a * N) ≤ 1 / 4 := by
    have hbN := (div_le_iff₀ ha).mp (hB.trans ((show (B : ℝ) ≤ M by exact_mod_cast hMB).trans hN))
    rw [show (1 / 4 : ℝ) = Real.exp (-Real.log 4) by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
    exact Real.exp_le_exp.mpr (by linarith)
  have hs := shuffledSuccess_add_error d (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)) enc dec
  rw [← one_div] at hs
  have hsucc' : shuffledSuccess d enc dec ≤ 1 / 4 := hsucc.trans hsmall
  linarith

run_cmd do
  for decl in [``shuffledSuccess, ``shuffledSuccess_add_error,
      ``finite_success_le_of_dominated_restriction, ``shuffledSuccess_le_of_augmented_restriction,
      ``prefix_suffix_restriction, ``exists_deletionBlock_below,
      ``shuffledCapacity_eq_of_rateBounds, ``frozenStatement_of_clippedCapacity,
      ``shuffledAchievable_le_of_strongConverse] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
