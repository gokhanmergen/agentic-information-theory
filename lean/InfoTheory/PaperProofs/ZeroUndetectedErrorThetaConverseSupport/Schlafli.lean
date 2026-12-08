import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.RankFlags
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Numerics

/-! Exact integer certificates for the Schläfli complement. -/

open scoped BigOperators Classical Matrix

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

private def schlafliMask : Fin 27 → ℕ :=
  ![130944, 1974080, 14823104, 52710848, 88640448, 110168000, 127038, 1970237, 14819387, 52707383, 88637487, 110166047, 132120771, 119275845, 81396297, 45483089, 23988321, 117555590, 79798922, 44131474, 23128226, 68784908, 34952468, 17619236, 9647640, 4897320, 2522160]

private def schlafliAdj (i j : Fin 27) : Bool := (schlafliMask i).testBit j.val

private theorem schlafliAdj_symm : ∀ i j, schlafliAdj i j = schlafliAdj j i := by decide
private theorem schlafliAdj_loop : ∀ i, schlafliAdj i i = false := by decide

/-- The ten-regular Schläfli complement, ordered as the six (a_i),
six (b_i), and fifteen (c_{ij}) lines on a cubic surface. -/
def schlafliComplement : SimpleGraph (Fin 27) where
  Adj i j := schlafliAdj i j = true
  symm := ⟨fun i j h => (schlafliAdj_symm i j) ▸ h⟩
  loopless := ⟨fun i h => by have he := schlafliAdj_loop i; rw [h] at he; cases he⟩

theorem schlafli_regular (i : Fin 27) :
    (Finset.univ.filter (schlafliComplement.Adj i)).card = 10 := by
  have h : ∀ i : Fin 27, (Finset.univ.filter (fun j => schlafliAdj i j = true)).card = 10 := by decide
  convert h i using 2
  ext j
  constructor <;> intro hj <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩

private def schlafliInt (i j : Fin 27) : ℤ := if schlafliAdj i j then 1 else 0

private def schlafliProjector (i j : Fin 27) : ℤ :=
  (if i=j then 3 else 0) + 1 - 3*schlafliInt i j

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem schlafliProjector_mul :
    ∀ i j, (∑ k, schlafliProjector i k * schlafliProjector k j) = 18*schlafliProjector i j := by
  decide

private def schlafliLine : Fin 27 → Fin 7 → ℤ :=
  ![![0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1],
    ![2, 0, -1, -1, -1, -1, -1],
    ![2, -1, 0, -1, -1, -1, -1],
    ![2, -1, -1, 0, -1, -1, -1],
    ![2, -1, -1, -1, 0, -1, -1],
    ![2, -1, -1, -1, -1, 0, -1],
    ![2, -1, -1, -1, -1, -1, 0],
    ![1, -1, -1, 0, 0, 0, 0],
    ![1, -1, 0, -1, 0, 0, 0],
    ![1, -1, 0, 0, -1, 0, 0],
    ![1, -1, 0, 0, 0, -1, 0],
    ![1, -1, 0, 0, 0, 0, -1],
    ![1, 0, -1, -1, 0, 0, 0],
    ![1, 0, -1, 0, -1, 0, 0],
    ![1, 0, -1, 0, 0, -1, 0],
    ![1, 0, -1, 0, 0, 0, -1],
    ![1, 0, 0, -1, -1, 0, 0],
    ![1, 0, 0, -1, 0, -1, 0],
    ![1, 0, 0, -1, 0, 0, -1],
    ![1, 0, 0, 0, -1, -1, 0],
    ![1, 0, 0, 0, -1, 0, -1],
    ![1, 0, 0, 0, 0, -1, -1]]

private def schlafliSign (k : Fin 7) : ℤ := if k=0 then -1 else 1

set_option maxHeartbeats 0 in
private theorem schlafliLine_fits :
    ∀ i j, (∑ k, schlafliLine i k * (schlafliSign k * schlafliLine j k)) =
      (if i=j then 1 else 0) - schlafliInt i j := by
  decide

private noncomputable def schlafliFitting (i j : Fin 27) : ℝ :=
  (if i=j then 1 else 0) - schlafliInt i j

private theorem schlafli_fitting_rank : (Matrix.of schlafliFitting).rank ≤ 7 := by
  let A : Matrix (Fin 27) (Fin 7) ℝ := Matrix.of fun i k => schlafliLine i k
  let B : Matrix (Fin 7) (Fin 27) ℝ := Matrix.of fun k j => (schlafliSign k : ℝ) * schlafliLine j k
  have he : Matrix.of schlafliFitting = A*B := by
    ext i j
    have hh := congrArg (Int.cast : ℤ → ℝ) (schlafliLine_fits i j)
    push_cast at hh
    simpa [schlafliFitting,A,B,Matrix.mul_apply] using hh.symm
  rw [he]
  exact (Matrix.rank_mul_le_left A B).trans (A.rank_le_width)

private theorem schlafli_theta_body : InThetaBody schlafliComplement (fun _ => 1/3) := by
  let c (i : Option (Fin 27)) (j : Option (Fin 27)) : ℝ :=
    match i,j with
    | none,none => 1
    | some _,none => 1/3
    | none,some _ => 0
    | some i,some j => schlafliProjector i j / (18 : ℝ)
  let B : Matrix (Option (Fin 27)) (Option (Fin 27)) ℝ :=
    Matrix.of fun i j => ∑ k, c i k * c j k
  have hb (i j : Fin 27) : B (some i) (some j) = 1/9 + schlafliProjector i j / (18 : ℝ) := by
    simp only [B, Matrix.of_apply, Fintype.sum_option, c]
    have hs (k : Fin 27) : schlafliProjector j k = schlafliProjector k j := by
      unfold schlafliProjector schlafliInt
      rw [schlafliAdj_symm j k]
      by_cases h : j=k
      · subst k; rfl
      · simp [h,Ne.symm h]
    have hh := congrArg (Int.cast : ℤ → ℝ) (schlafliProjector_mul i j)
    push_cast at hh
    simp_rw [hs, div_mul_div_comm, ← Finset.sum_div, hh]
    ring
  have hd (i : Fin 27) : B (some i) (some i) = 1/3 := by
    rw [hb]
    norm_num [schlafliProjector,schlafliInt,schlafliAdj_loop i]
  refine ⟨B, ⟨posSemidef_gram c, ?_, ?_, ?_⟩, hd⟩
  · simp [B,c,Fintype.sum_option]
  · intro i
    rw [hd]
    simp [B,c,Fintype.sum_option]
  · intro i j h
    rw [hb]
    have he : schlafliAdj i j = true := h
    norm_num [schlafliProjector,schlafliInt,he,h.ne]

/-- The rational Schläfli-complement channel of noise probability `1/200`. -/
noncomputable def noisySchlafli : DMC (Fin 27) (Fin 27) :=
  graphNoise schlafliComplement 10 schlafli_regular (by decide) (1/200) (by norm_num) (by norm_num)

/-- An exact dual lower bound for the noisy Schläfli complement. -/
theorem noisySchlafli_theta_ge :
    (199/200 : ℝ)*log2 9 - binaryEntropy (1/200) ≤ thetaCirc noisySchlafli := by
  have hh := graphNoise_dual_lower schlafliComplement 10 schlafli_regular (by decide)
    (ε := 1/200) (by norm_num) (by norm_num) schlafli_theta_body
    (by norm_num [nsmul_eq_mul] : 0 < ∑ _ : Fin 27, (1/3 : ℝ))
    (a := 1/200) (by norm_num) (by norm_num)
  refine le_trans (le_of_eq ?_) hh
  change _ = log2 (∑ _ : Fin 27, ((1-(1/200 : ℝ)) * (1/3 : ℝ))^(1-(1/200 : ℝ)) *
    ((1/200 : ℝ) / (Fintype.card (Fin 27) : ℝ))^(1/200 : ℝ))
  have hs : ((1-(1/200 : ℝ)) * (1/3 : ℝ))^(1-(1/200 : ℝ)) *
      ((1/200 : ℝ) / (Fintype.card (Fin 27) : ℝ))^(1/200 : ℝ) =
        ((199/600 : ℝ))^(199/200 : ℝ) * (1/5400 : ℝ)^(1/200 : ℝ) := by
    norm_num
  simp_rw [hs]
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]
  simp only [binaryEntropy,negPLogP,if_neg (by norm_num : ¬ (1/200 : ℝ) ≤ 0),
    if_neg (by norm_num : ¬ 1-(1/200 : ℝ) ≤ 0),log2]
  rw [Real.log_mul (by norm_num) (mul_ne_zero (Real.rpow_pos_of_pos (by norm_num) _).ne'
      (Real.rpow_pos_of_pos (by norm_num) _).ne'),
    Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
    Real.log_rpow (by norm_num),Real.log_rpow (by norm_num),
    show (199/600 : ℝ) = (199/200)/3 by norm_num,
    show (1/5400 : ℝ) = (1/200)/27 by norm_num,
    Real.log_div (by norm_num : (199/200 : ℝ) ≠ 0) (by norm_num),
    Real.log_div (by norm_num : (1/200 : ℝ) ≠ 0) (by norm_num),
    show (27 : ℝ) = 3^3 by norm_num,
    Real.log_pow, show (9 : ℝ) = 3^2 by norm_num,Real.log_pow]
  norm_num
  ring

private theorem graphNoise_rankFlag_le {X F : Type*} [Fintype X] [Nonempty X] [Field F]
    (G : SimpleGraph X) (d : ℕ) (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d)
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (A : Matrix X X F) (ha : ∀ x, A x x ≠ 0) (hs : ∀ x y, x ≠ y → ¬ G.Adj x y → A x y = 0)
    {r : ℕ} (hr : A.rank ≤ r) :
    rankFlagBound (graphNoise G d hreg hd ε hε hε₁) F ≤
      (1-ε)*log2 (r : ℝ) + ε*log2 (Fintype.card X : ℝ) := by
  classical
  let W := graphNoise G d hreg hd ε hε hε₁
  let N : ℝ := Fintype.card X
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hε' := sub_pos.mpr hε₁
  let p (x y : X) := if G.Adj x y then ε/d else 0
  have hp (x y : X) : 0 ≤ p x y := by unfold p; split_ifs <;> positivity
  have hsum (x : X) : (∑ y, p x y) = ε := by
    unfold p
    rw [← Finset.sum_filter,Finset.sum_const,hreg,nsmul_eq_mul,mul_div_cancel₀ _ hd'.ne']
  let L : DMC X (Option X) := ⟨fun x j => j.elim (1-ε) (p x),
    fun x j => by cases j; exact hε'.le; exact hp _ _, by
      intro x; rw [Fintype.sum_option]; change 1-ε + ∑ y, p x y = 1; rw [hsum]; ring⟩
  let K (x : X) (j : Option X) (y : X) : ℝ :=
    j.elim (if x=y then 1-ε else 0) (fun z => if y=z then p x y else 0)
  let B (j : Option X) : Matrix X X F := j.elim A (fun z =>
    Matrix.vecMulVec (fun x => if G.Adj x z then 1 else 0) (fun y => if y=z then 1 else 0))
  let R : RankFlagSplit W F (Option X) :=
    { law := L
      mass := K
      nonneg := fun x j y => by
        cases j <;> simp only [K,Option.elim_none,Option.elim_some] <;> split_ifs <;>
          first | exact hε'.le | exact hp _ _ | rfl
      left := fun x j => by cases j <;> simp [K,L]
      right := fun x y => by
        rw [Fintype.sum_option]
        change (if x=y then 1-ε else 0) + (∑ j, if y=j then p x y else 0) = W.trans x y
        by_cases h : x=y
        · subst y; simp [W,graphNoise,p]
        · simp [W,graphNoise,p,h]
      matrix := B
      supported := fun j x y hz => by
        have hn : ¬ (x=y ∨ G.Adj x y) := fun h =>
          ((positive_graphNoise_iff G d hreg hd ε hε hε₁ _ _).mpr h).ne' hz
        have hxy : x ≠ y := fun h => hn (Or.inl h)
        have hA : ¬ G.Adj x y := fun h => hn (Or.inr h)
        cases j with
        | none => exact hs x y hxy hA
        | some z =>
          by_cases h : y=z
          · subst z; simp [B,Matrix.vecMulVec_apply,hA]
          · simp [B,Matrix.vecMulVec_apply,h]
      fits := fun x j y h => by
        cases j with
        | none =>
          have hxy : x=y := by by_contra hn; simp [K,hn] at h
          subst y; exact ha x
        | some z =>
          have hy : y=z := by by_contra hn; simp [K,hn] at h
          subst z
          have had : G.Adj x y := by by_contra hn; simp [K,p,hn] at h
          simp [B,Matrix.vecMulVec_apply,had] }
  let Q : ProbDist (Option X) := ⟨fun j => j.elim (1-ε) (fun _ => ε/N),
    fun j => by cases j; exact hε'.le; exact div_nonneg hε.le hN.le, by
      rw [Fintype.sum_option]
      simp only [Option.elim_none,Option.elim_some,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
      change 1-ε + N*(ε/N) = 1
      rw [mul_div_cancel₀ _ hN.ne']
      ring⟩
  apply rankFlagBound_le_of_finite_reference R Q (fun j => by
    cases j; exact hε'; exact div_pos hε hN)
  intro x
  have hB (y) : (B (some y)).rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have hrank : rankFlagRow R x ≤ (1-ε)*log2 (r : ℝ) := by
    unfold rankFlagRow
    rw [Fintype.sum_option]
    refine (add_le_add
      (mul_le_mul_of_nonneg_left (log2_nat_mono hr) hε'.le)
      (Finset.sum_nonpos fun y _ => ?_)).trans_eq (add_zero _)
    have h : log2 (((B (some y)).rank : ℕ) : ℝ) ≤ 0 :=
      (log2_nat_mono (hB y)).trans_eq (by norm_num [log2])
    exact mul_nonpos_of_nonneg_of_nonpos (hp x y) h
  have hKL : klDivergence (rankFlagLawRow R x) Q ≤ ε*log2 N := by
    unfold klDivergence
    rw [Fintype.sum_option]
    have he (y : X) : (if p x y ≤ 0 then 0 else p x y * log2 (p x y/(ε/N))) =
        p x y * log2 (N/d) := by
      have hratio : (ε/(d : ℝ))/(ε/N) = N/d := by field_simp
      by_cases h : G.Adj x y
      · simp [p,h,(div_pos hε hd').not_ge,hratio]
      · simp [p,h]
    change (if 1-ε ≤ 0 then 0 else (1-ε)*log2 ((1-ε)/(1-ε))) +
      (∑ y, if p x y ≤ 0 then 0 else p x y * log2 (p x y/(ε/N))) ≤ _
    simp_rw [he, ← Finset.sum_mul,hsum]
    simp only [if_neg hε'.not_ge,div_self hε'.ne',show log2 1 = 0 by simp [log2],
      mul_zero,zero_add]
    apply mul_le_mul_of_nonneg_left _ hε.le
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos hN hd') (div_le_self hN.le (by exact_mod_cast hd)))
      (Real.log_nonneg (by norm_num))
  exact (add_le_add hKL hrank).trans_eq (add_comm _ _)

/-- The rank flags beat the compatibility theta value by more than
`0.29` bits on the noisy Schläfli complement. -/
theorem noisySchlafli_rankFlag_gap :
    rankFlagBound noisySchlafli ℝ + 29/100 < thetaCirc noisySchlafli := by
  have hdiag (x : Fin 27) : schlafliFitting x x ≠ 0 := by
    norm_num [schlafliFitting,schlafliInt,schlafliAdj_loop x]
  have hoff (x y : Fin 27) (h : x ≠ y) (hn : ¬ schlafliComplement.Adj x y) :
      schlafliFitting x y = 0 := by
    have he : schlafliAdj x y = false := Bool.eq_false_iff.mpr hn
    simp [schlafliFitting,schlafliInt,h,he]
  have h := graphNoise_rankFlag_le schlafliComplement 10 schlafli_regular (by decide)
    (ε := 1/200) (by norm_num) (by norm_num) (Matrix.of schlafliFitting)
    hdiag hoff schlafli_fitting_rank
  have h' : rankFlagBound noisySchlafli ℝ ≤ (199/200 : ℝ)*log2 7 + (1/200 : ℝ)*log2 27 := by
    norm_num [noisySchlafli,Fintype.card_fin] at h ⊢
    exact h
  exact (add_le_add_left h' _).trans_lt (schlafli_expressions_separated.trans_le noisySchlafli_theta_ge)

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
