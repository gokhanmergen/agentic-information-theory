import InfoTheory.Known.Certificates.PrimitiveRelayChannelBsc
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.TestEntropy

/-! The destination cut for primitive relay codes. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.PrimitiveRelayChannelBsc
open InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport (map_fst_eq map_snd_eq)

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

private lemma code_projection {M : Type} [Fintype M] (W : DMC Bool (Bool × Bool)) (n : ℕ)
    (P : ProbDist M) (enc : M → Fin n → Bool) :
    ((dmcPrecomp (W.power n) enc).joint P).map (fun t => (t.1, fun i => (t.2 i).1)) =
      (dmcPrecomp ((marginalFst W).power n) enc).joint P := by
  classical
  refine probDist_eq_of_pmf ?_
  rintro ⟨m, a⟩
  simp only [ProbDist.map, Fintype.sum_prod_type, Prod.mk.injEq]
  rw [Finset.sum_eq_single m]
  · simp only [true_and, DMC.joint, dmcPrecomp]
    rw [sum_tuple_pair_split]
    rw [Finset.sum_eq_single a]
    · simp only [if_true]
      rw [← Finset.mul_sum, marginalFst_power_trans]
    · intro b _ hb
      simp [hb]
    · simp
  · intro b _ hb
    simp [hb]
  · simp

private lemma relay_index_information_bound {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (P : ProbDist (A × B × C)) :
    mutualInfo P ≤ mutualInfo (P.map (fun t => (t.1,t.2.1))) +
      shannonEntropy (P.map fun t => t.2.2) := by
  let Q := P.map (fun t => (t.1,t.2.1))
  let e : A × B × C ≃ C × (A × B) :=
    (Equiv.prodAssoc A B C).symm.trans (Equiv.prodComm (A × B) C)
  have hsub := shannonEntropy_subadd P.snd
  have hHQ : shannonEntropy Q ≤ shannonEntropy P := by
    have hf := condEntropy_nonneg (P.map e)
    unfold condEntropy at hf
    rw [shannonEntropy_map_equiv, ← map_snd_eq_snd (P.map e), map_comp_eq] at hf
    exact sub_nonneg.mp hf
  have hq : Q.fst = P.fst := by rw [map_fst_eq, map_fst_eq_fst]
  have hb : Q.snd = P.snd.fst := by
    rw [map_snd_eq, ← map_fst_eq_fst P.snd, ← map_snd_eq_snd P, map_comp_eq]
    rfl
  have hc : P.map (fun t => t.2.2) = P.snd.snd := by
    rw [← map_snd_eq_snd P.snd, ← map_snd_eq_snd P, map_comp_eq]
    rfl
  change mutualInfo P ≤ mutualInfo Q + _
  unfold mutualInfo
  rw [hq, hb, hc]
  linarith only [hHQ, hsub]

private lemma projected_error {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]
    (P : ProbDist Ω) (msg : Ω → A) (obs : Ω → B) (decode : B → A) :
    estErrorProb (P.map (fun a => (msg a, obs a))) decode =
      by classical exact ∑ a : Ω, if decode (obs a) ≠ msg a then P.pmf a else 0 := by
  classical
  unfold estErrorProb
  let Q := P.map (fun a => (msg a, obs a))
  calc
    _ = ∑ b : A × B, Q.pmf b * (if decode b.2 ≠ b.1 then (1:ℝ) else 0) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    _ = ∑ a : Ω, P.pmf a * (if decode (obs a) ≠ msg a then (1:ℝ) else 0) :=
      (sum_pmf_mul_comp P (fun a => (msg a, obs a))
        (fun b : A × B => if decode b.2 ≠ b.1 then (1:ℝ) else 0)).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> ring

private lemma destination_finite_bound {p₁ p₂ : ℝ} (h10 : 0 ≤ p₁) (h11 : p₁ ≤ 1)
    (h20 : 0 ≤ p₂) (h21 : p₂ ≤ 1) {n M K : ℕ} (hM : 2 ≤ M)
    (enc : Fin M → Fin n → Bool) (relay : (Fin n → Bool) → Fin K)
    (dec : (Fin n → Bool) → Fin K → Fin M) :
    let W := bscRelayBroadcast p₁ p₂ h10 h11 h20 h21
    let err := ((1 : ℝ) / (M : ℝ)) * ∑ m : Fin M, ∑ y : Fin n → Bool × Bool,
      if dec (fun i => (y i).1) (relay (fun i => (y i).2)) ≠ m
      then (W.power n).trans (enc m) y else 0
    (1-err) * log2 (M:ℝ) ≤ 1 + (n:ℝ)*(1-binaryEntropy p₁) + log2 (K:ℝ) := by
  classical
  dsimp only
  let W := bscRelayBroadcast p₁ p₂ h10 h11 h20 h21
  let G (y : Fin n → Bool × Bool) := ((fun i => (y i).1), relay (fun i => (y i).2))
  let d (v : (Fin n → Bool) × Fin K) := dec v.1 v.2
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin K) := ⟨relay (fun _ => false)⟩
  let P := (dmcPrecomp (W.power n) enc).joint (ProbDist.uniform (α := Fin M))
  let Q := P.map (fun t => (t.1, G t.2))
  let ε := estErrorProb Q d
  have hM' : 2 ≤ Fintype.card (Fin M) := by simpa using hM
  have hF := fano_inequality Q d hM'
  simp only [Fintype.card_fin] at hF
  change condEntropy Q ≤ binaryEntropy ε + ε*log2 ((M:ℝ)-1) at hF
  have hε0 : 0 ≤ ε := estErrorProb_nonneg _ _
  have hε1 : ε ≤ 1 := estErrorProb_le_one _ _
  have hlog : log2 ((M:ℝ)-1) ≤ log2 (M:ℝ) := by
    have hm : (2:ℝ) ≤ M := by exact_mod_cast hM
    unfold log2
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith))
      (Real.log_pos one_lt_two).le
  have hcond : condEntropy Q ≤ 1 + ε*log2 (M:ℝ) :=
    hF.trans (add_le_add (binaryEntropy_le_one hε0 hε1) (mul_le_mul_of_nonneg_left hlog hε0))
  have hHQ : shannonEntropy Q.fst = log2 (M:ℝ) := by
    rw [map_fst_eq, map_fst_eq_fst, dmc_joint_fst, shannonEntropy_uniform, Fintype.card_fin]
  have hcap :
      mutualInfo (Q.map (fun t => (t.1,t.2.1))) ≤ (n:ℝ)*(1-binaryEntropy p₁) := by
    change mutualInfo ((P.map (fun t => (t.1, G t.2))).map _) ≤ _
    rw [map_comp_eq]
    change mutualInfo (P.map (fun t => (t.1, fun i => (t.2 i).1))) ≤ _
    rw [code_projection, marginalFst_bscRelayBroadcast, dmcPrecomp_mutualInfo_eq,
      ← bsc_capacity h10 h11]
    exact dmcPower_mutualInfo_le_mul_capacity _ n _
  have hpipe : shannonEntropy (Q.map (fun t => t.2.2)) ≤ log2 (K:ℝ) := by
    simpa only [Fintype.card_fin] using shannonEntropy_le_log2_card (Q.map (fun t => t.2.2))
  have hMI := (relay_index_information_bound Q).trans (add_le_add hcap hpipe)
  have hHQ : shannonEntropy Q.fst = log2 (M:ℝ) := by
    change shannonEntropy ((P.map (fun t => (t.1, G t.2))).fst) = _
    rw [map_fst_eq, map_fst_eq_fst, dmc_joint_fst, shannonEntropy_uniform, Fintype.card_fin]
  have hcond : condEntropy Q ≤ 1 + ε*log2 (M:ℝ) :=
    hF.trans (add_le_add (binaryEntropy_le_one hε0 hε1) (mul_le_mul_of_nonneg_left hlog hε0))
  have he : ε = ((1 : ℝ) / (M : ℝ)) * ∑ m : Fin M, ∑ y : Fin n → Bool × Bool,
      if d (G y) ≠ m then (W.power n).trans (enc m) y else 0 := by
    unfold ε Q
    rw [projected_error P Prod.fst (fun t => G t.2) d]
    simp only [P, Fintype.sum_prod_type, DMC.joint, dmcPrecomp, ProbDist.uniform, Fintype.card_fin]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  change (1 - (((1 : ℝ) / (M : ℝ)) * ∑ m : Fin M, ∑ y : Fin n → Bool × Bool,
    if d (G y) ≠ m then (W.power n).trans (enc m) y else 0)) * log2 (M:ℝ) ≤ _
  rw [← he]
  unfold condEntropy at hcond
  unfold mutualInfo at hMI
  rw [hHQ] at hMI
  nlinarith only [hcond, hMI]


private lemma log2_of_two_rpow (x : ℝ) : log2 ((2:ℝ)^x) = x := by
  unfold log2
  rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)]
  field_simp [(Real.log_pos one_lt_two).ne']

private lemma log2_le_of_pos {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_pos one_lt_two).le

/-- The destination cut in Kim's 2007 Allerton Proposition 1, Eq. (2), for the
operational primitive BSC capacity. The proof applies Fano to the joint decoder
observation, with a counting bound on the relay integer's entropy. -/
theorem primitiveBscRelayCapacity_le_destinationCut {p₁ p₂ : ℝ} (h10 : 0 ≤ p₁)
    (h11 : p₁ ≤ 1) (h20 : 0 ≤ p₂) (h21 : p₂ ≤ 1) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    primitiveBscRelayCapacity p₁ p₂ h10 h11 h20 h21 R₀ ≤ 1 - binaryEntropy p₁ + R₀ := by
  apply csSup_le ⟨0, isPrimitive_zero h10 h11 h20 h21 R₀⟩
  intro R hR
  change IsPrimitiveBscAchievable p₁ p₂ h10 h11 h20 h21 R₀ R at hR
  by_contra! hlt
  have hRpos : 0 < R := by linarith only [hlt, hR₀, binaryEntropy_le_one h10 h11]
  let Δ := R - (1 - binaryEntropy p₁ + R₀)
  have hΔ : 0 < Δ := sub_pos.mpr hlt
  let δ := min (1/2) (Δ/(4*R))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1/2 := min_le_left _ _
  have hδR : δ*R ≤ Δ/4 := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right (1/2) (Δ/(4*R))) hRpos.le
    field_simp [hRpos.ne'] at hh
    linarith only [hh]
  obtain ⟨N, hN⟩ := hR.2 δ hδ0
  obtain ⟨N', hN'⟩ := exists_nat_gt (max (1/R) (4/Δ))
  let n := max N N'
  have hlarge : max (1/R) (4/Δ) < (n:ℝ) := hN'.trans_le (by
    exact_mod_cast le_max_right N N')
  have hnR : 1 < (n:ℝ)*R := (div_lt_iff₀ hRpos).mp ((le_max_left _ _).trans_lt hlarge)
  have hnΔ : 4 < (n:ℝ)*Δ := (div_lt_iff₀ hΔ).mp ((le_max_right _ _).trans_lt hlarge)
  let M := max 1 (Nat.floor ((2:ℝ)^((n:ℝ)*R)))
  let K := max 1 (Nat.floor ((2:ℝ)^((n:ℝ)*R₀)))
  have hpow : (2:ℝ) ≤ (2:ℝ)^((n:ℝ)*R) := by
    nth_rw 1 [← Real.rpow_one (2:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hnR.le
  have hM : 2 ≤ M := (Nat.le_floor (by simpa using hpow)).trans (le_max_right _ _)
  have hMpow : (2:ℝ)^((n:ℝ)*R - 1) ≤ (M:ℝ) := by
    have h := Nat.lt_floor_add_one ((2:ℝ)^((n:ℝ)*R))
    have hm : (Nat.floor ((2:ℝ)^((n:ℝ)*R)) : ℝ) ≤ M := Nat.cast_le.mpr (le_max_right _ _)
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_one]
    linarith only [h, hm, hpow]
  have hKpow : (K:ℝ) ≤ (2:ℝ)^((n:ℝ)*R₀) := by
    dsimp only [K]
    rw [Nat.cast_max, Nat.cast_one]
    apply max_le
    · exact Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR₀)
    · exact Nat.floor_le (Real.rpow_nonneg (by norm_num) _)
  have hlogM : (n:ℝ)*R-1 ≤ log2 (M:ℝ) := by
    rw [← log2_of_two_rpow ((n:ℝ)*R-1)]
    exact log2_le_of_pos (Real.rpow_pos_of_pos (by norm_num) _) hMpow
  have hlogK : log2 (K:ℝ) ≤ (n:ℝ)*R₀ := by
    rw [← log2_of_two_rpow ((n:ℝ)*R₀)]
    exact log2_le_of_pos (Nat.cast_pos.mpr (natMax_one_pos _)) hKpow
  obtain ⟨enc, relay, dec, herr⟩ := hN n (le_max_left _ _)
  have hfinite := destination_finite_bound h10 h11 h20 h21 hM enc relay dec
  dsimp only at herr hfinite
  have hfin := (mul_le_mul (sub_le_sub_left herr 1) hlogM
    (sub_nonneg.mpr hnR.le) (by linarith only [herr, hδ1])).trans hfinite
  have hterm : (n:ℝ)*(δ*R) ≤ (n:ℝ)*(Δ/4) :=
    mul_le_mul_of_nonneg_left hδR (Nat.cast_nonneg _)
  have hnδ : 0 ≤ δ := hδ0.le
  dsimp only [Δ] at hnΔ hterm
  nlinarith only [hfin, hlogK, hterm, hnδ, hnΔ]


/-- Each primitive BSC code can be used with any larger pipe rate. -/
theorem primitiveBscRelayCapacity_mono {p₁ p₂ : ℝ} (h10 : 0 ≤ p₁)
    (h11 : p₁ ≤ 1) (h20 : 0 ≤ p₂) (h21 : p₂ ≤ 1) :
    Monotone (primitiveBscRelayCapacity p₁ p₂ h10 h11 h20 h21) := by
  intro a b hab
  apply csSup_le_csSup (isPrimitive_bddAbove h10 h11 h20 h21 b)
    ⟨0, isPrimitive_zero h10 h11 h20 h21 a⟩
  intro R hR
  change IsPrimitiveBscAchievable p₁ p₂ h10 h11 h20 h21 a R at hR
  change IsPrimitiveBscAchievable p₁ p₂ h10 h11 h20 h21 b R
  refine ⟨hR.1, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hR.2 ε hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨enc, relay, dec, h⟩ := hN n hn
  dsimp only at h ⊢
  let A := max 1 (Nat.floor ((2:ℝ)^((n:ℝ)*a)))
  let B := max 1 (Nat.floor ((2:ℝ)^((n:ℝ)*b)))
  have hAB : A ≤ B := max_le_max le_rfl (Nat.floor_le_floor
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg n))))
  have : Nonempty (Fin A) := ⟨⟨0, natMax_one_pos _⟩⟩
  let f : Fin A → Fin B := Fin.castLE hAB
  have hf : ∀ j, Function.invFun f (f j) = j :=
    Function.leftInverse_invFun (Fin.castLE_injective hAB)
  refine ⟨enc, f ∘ relay, fun y j => dec y (Function.invFun f j), ?_⟩
  simpa only [Function.comp_apply, hf] using h

end InfoTheory.PaperProofs.PrimitiveBscRelay
