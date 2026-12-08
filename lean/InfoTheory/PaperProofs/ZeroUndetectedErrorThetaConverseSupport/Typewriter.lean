import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.RankFlags

/-! A cyclic typewriter on which the rank-flag bound is strictly smaller. -/

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {q : ℕ} [NeZero q]

private theorem typewriter_one_ne_zero (hq : 3 ≤ q) : (1 : ZMod q) ≠ 0 := by
  intro h
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd 1 q).mp (by simpa using h)
  have hh' := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (by simp; omega)
  omega

private theorem typewriter_two_ne_zero (hq : 3 ≤ q) : (2 : ZMod q) ≠ 0 := by
  intro h
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 q).mp (by simpa using h)
  have hh' := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (by simp; omega)
  omega

private theorem typewriter_sum {R : Type*} [AddCommMonoid R] (x : ZMod q) (hq : 3 ≤ q) (a b : R) :
    (∑ y : ZMod q, if y = x then a else if y = x+1 then b else 0) = a+b := by
  have hn : x ≠ x+1 := by intro h; exact typewriter_one_ne_zero hq (by linear_combination -h)
  have he (y : ZMod q) :
      (if y = x then a else if y=x+1 then b else 0) =
      (if y=x then a else 0) + (if y=x+1 then b else 0) := by
    by_cases h : y=x
    · subst y; simp [hn]
    · simp [h]
  simp_rw [he,Finset.sum_add_distrib]
  simp

/-- The directed cyclic typewriter with probability `ε` of shifting forward. -/
noncomputable def cyclicTypewriter (hq : 3 ≤ q) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
    DMC (ZMod q) (ZMod q) where
  trans x y := if y=x then 1-ε else if y=x+1 then ε else 0
  nonneg _ _ := by split_ifs <;> linarith
  sum_one x := by rw [typewriter_sum x hq]; ring

private theorem typewriter_support (hq : 3 ≤ q) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (x y : ZMod q) : 0 < (cyclicTypewriter hq ε hε hε₁).trans x y ↔ y=x ∨ y=x+1 := by
  unfold cyclicTypewriter
  by_cases h : y=x <;> by_cases h' : y=x+1 <;> simp [h,h',hε,sub_pos.mpr hε₁,typewriter_one_ne_zero hq]

/-- The compatibility theta functional of the cyclic typewriter is its
Shannon capacity. -/
theorem cyclicTypewriter_thetaCirc (hq : 3 ≤ q) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    thetaCirc (cyclicTypewriter hq ε hε hε₁) = log2 (q : ℝ) - binaryEntropy ε ∧
      (cyclicTypewriter hq ε hε hε₁).capacity = log2 (q : ℝ) - binaryEntropy ε := by
  classical
  let W := cyclicTypewriter hq ε hε hε₁
  let G := compatGraph W
  let label (p : Supp W) : Fin 2 := if p.val.2 = p.val.1 then 0 else 1
  let u (p : Supp W) : ℝ := if p.val.2 = p.val.1 then 1-ε else ε
  have hneq (p p' : Supp W) (h : G.Adj p p') : label p ≠ label p' := by
    have h₁ := (typewriter_support hq hε hε₁ _ _).mp h.2.1
    have h₂ := (typewriter_support hq hε hε₁ _ _).mp h.2.2
    have he₁ := (typewriter_support hq hε hε₁ _ _).mp p.property
    have he₂ := (typewriter_support hq hε hε₁ _ _).mp p'.property
    by_cases hp : p.val.2 = p.val.1 <;> by_cases hp' : p'.val.2 = p'.val.1
    · exfalso
      rw [hp'] at h₁
      rw [hp] at h₂
      have e₁ := h₁.resolve_left (Ne.symm h.1)
      have e₂ := h₂.resolve_left h.1
      exact typewriter_two_ne_zero hq (by linear_combination -e₁-e₂)
    · simp [label,hp,hp']
    · simp [label,hp,hp']
    · exfalso
      rw [he₂.resolve_left hp'] at h₁
      rw [he₁.resolve_left hp] at h₂
      have e₁ := h₁.resolve_right (fun e => h.1 (add_right_cancel e).symm)
      have e₂ := h₂.resolve_right (fun e => h.1 (add_right_cancel e))
      exact typewriter_two_ne_zero hq (by linear_combination e₁+e₂)
  let a (p : Supp W) (i : Fin 2) : ℝ := if i=label p then 1 else 0
  let c (i : Fin 2) : ℝ := if i=0 then Real.sqrt (1-ε) else Real.sqrt ε
  have ha : IsOrthonormalRep Gᶜ 2 a := by
    constructor
    · intro p
      simp [a,ite_pow]
    · intro p p' hne h
      have hpq : G.Adj p p' := by
        by_contra! hn
        exact h ⟨hne,hn⟩
      have hn := hneq p p' hpq
      simp [a,hn.symm]
  have hc : ∑ i, c i^2 = 1 := by
    simp [Fin.sum_univ_two,c,Real.sq_sqrt hε.le,Real.sq_sqrt (sub_nonneg.mpr hε₁.le)]
  have hu : InThetaBody G u := by
    have h := thetaBody_of_rep ha hc
    rw [compl_compl] at h
    convert h using 1
    funext p
    by_cases hp : p.val.2 = p.val.1 <;>
      simp [a,c,label,u,hp,Real.sq_sqrt hε.le,Real.sq_sqrt (sub_nonneg.mpr hε₁.le)]
  have hN : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hε' := sub_pos.mpr hε₁
  have hrow (x : ZMod q) : rowGeom W u x = (1-ε)^(1-ε) * ε^ε := by
    let f (y : ZMod q) : ℝ := if y=x then (1-ε)^(1-ε) else 1
    let g (y : ZMod q) : ℝ := if y=x+1 then ε^ε else 1
    have hf : (∏ y, f y) = (1-ε)^(1-ε) := by simp [f,Finset.prod_ite_eq']
    have hg : (∏ y, g y) = ε^ε := by simp [g,Finset.prod_ite_eq']
    rw [← hf, ← hg, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro y _
    by_cases hy : y=x
    · subst y
      have hn : x ≠ x+1 := by intro h; exact typewriter_one_ne_zero hq (by linear_combination -h)
      have hp : 0 < W.trans x x := (typewriter_support hq hε hε₁ _ _).mpr (Or.inl rfl)
      rw [supportWeight_of_pos _ hp]
      simp [f,g,u,W,cyclicTypewriter,hn]
    · by_cases hy' : y=x+1
      · have hp : 0 < W.trans x y := (typewriter_support hq hε hε₁ _ _).mpr (Or.inr hy')
        rw [supportWeight_of_pos _ hp]
        simp [f,g,u,W,cyclicTypewriter,hy,hy',typewriter_one_ne_zero hq]
      · have hz : W.trans x y = 0 := by simp [W,cyclicTypewriter,hy,hy']
        simp [f,g,hy,hy',hz]
  have hlo : log2 (q : ℝ) - binaryEntropy ε ≤ thetaCirc W := by
    obtain ⟨v,_,hm,he⟩ := thetaCircDual_attained W
    have hh := hm u hu
    simp_rw [hrow] at hh
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ZMod.card] at hh
    rw [thetaCirc_eq_thetaCircDual W,he]
    have hp : 0 < (q : ℝ) * ((1-ε)^(1-ε) * ε^ε) :=
      mul_pos hN (mul_pos (Real.rpow_pos_of_pos hε' _) (Real.rpow_pos_of_pos hε _))
    have hd := div_le_div_of_nonneg_right (Real.log_le_log hp hh) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    refine le_trans (le_of_eq ?_) hd
    simp only [binaryEntropy,negPLogP,if_neg hε.not_ge,if_neg hε'.not_ge,log2]
    rw [Real.log_mul hN.ne' (mul_pos (Real.rpow_pos_of_pos hε' _) (Real.rpow_pos_of_pos hε _)).ne',
      Real.log_mul (Real.rpow_pos_of_pos hε' _).ne' (Real.rpow_pos_of_pos hε _).ne',
      Real.log_rpow hε',Real.log_rpow hε]
    ring
  have hup : W.capacity ≤ log2 (q : ℝ) - binaryEntropy ε := by
    apply csSup_le (Known.capacity_set_nonempty W)
    rintro _ ⟨P,rfl⟩
    rw [Known.mutualInfo_eq_entropy_output_sub]
    have ht (x : ZMod q) : (∑ y, negPLogP (W.trans x y)) = binaryEntropy ε := by
      unfold W cyclicTypewriter
      simp only [apply_ite negPLogP, show negPLogP 0 = 0 by simp [negPLogP]]
      rw [typewriter_sum _ hq]
      unfold binaryEntropy
      ring
    simp_rw [ht, ← Finset.sum_mul,P.sum_one,one_mul]
    have h := Bridge.shannonEntropy_le_log2_card ((W.joint P).snd)
    rw [ZMod.card] at h
    linarith
  have hθ := thetaCirc_le_capacity W
  exact ⟨le_antisymm (hθ.trans hup) hlo, le_antisymm hup (hlo.trans hθ)⟩

private noncomputable def typewriterMatrix (F : Type*) [Field F] : Matrix (ZMod q) (ZMod q) F :=
  Matrix.of fun x y => if y=x then 1 else if y=x+1 then -1 else 0

private theorem typewriterMatrix_rank (F : Type*) [Field F] (hq : 3 ≤ q) :
    (typewriterMatrix (q := q) F).rank ≤ q-1 := by
  let A := typewriterMatrix (q := q) F
  have hk : (fun _ : ZMod q => (1:F)) ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker]
    funext x
    change (∑ y, (if y=x then (1:F) else if y=x+1 then -1 else 0)*1) = 0
    simp only [mul_one]
    rw [typewriter_sum x hq, add_neg_cancel]
  have hp : 0 < Module.finrank F (LinearMap.ker A.mulVecLin) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨_,hk⟩,fun h => one_ne_zero (congrFun (congrArg Subtype.val h) 0)⟩
  have hh : A.rank + Module.finrank F (LinearMap.ker A.mulVecLin) = q := by
    simpa [Matrix.rank,Module.finrank_pi_fintype,ZMod.card] using
      A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank ≤ q-1
  omega

/-- A full-support flag and output flags give a rank cost below the typewriter
theta bound at low shift probability. -/
theorem cyclicTypewriter_rankFlag_le (F : Type*) [Field F] (hq : 3 ≤ q)
    {ε : ℝ} (hε : 0 < ε) (hs : ε < 1/(q : ℝ)) :
    rankFlagBound (cyclicTypewriter hq ε hε (by
      have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
      exact hs.trans_le (by simpa using one_div_le_one_div_of_le one_pos hq'))) F ≤
      (1-ε)*log2 ((q : ℝ)-1) := by
  classical
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hε₁ := hs.trans ((div_lt_one (zero_lt_one.trans hq')).mpr hq')
  let W := cyclicTypewriter hq ε hε hε₁
  let N : ℝ := q
  have hN : 0 < N := zero_lt_one.trans hq'
  have hne (x : ZMod q) : x ≠ x+1 := by
    intro h
    exact typewriter_one_ne_zero hq (by linear_combination -h)
  let p₀ := 1-N*ε
  have hp₀ : 0 < p₀ := by
    have h := (lt_div_iff₀ hN).mp hs
    unfold p₀
    linarith
  let p (x y : ZMod q) := if y=x then (N-1)*ε else if y=x+1 then ε else 0
  have hp (x y : ZMod q) : 0 ≤ p x y := by
    unfold p
    split_ifs <;> first | exact mul_nonneg (sub_nonneg.mpr hq'.le) hε.le | exact hε.le | rfl
  let A (j : Option (ZMod q)) : Matrix (ZMod q) (ZMod q) F := j.elim (typewriterMatrix F)
    (fun y => Matrix.vecMulVec (fun x => if y=x ∨ y=x+1 then 1 else 0)
      (fun z => if z=y then 1 else 0))
  let L : DMC (ZMod q) (Option (ZMod q)) :=
    ⟨fun x j => j.elim p₀ (p x), fun x j => by cases j; exact hp₀.le; exact hp _ _, by
      intro x
      rw [Fintype.sum_option]
      change p₀ + (∑ y, p x y) = 1
      unfold p p₀
      rw [typewriter_sum _ hq]
      ring⟩
  let K (x : ZMod q) (j : Option (ZMod q)) (y : ZMod q) : ℝ :=
    j.elim (if y=x then p₀ else 0) (fun z => if y=z then p x z else 0)
  let R : RankFlagSplit W F (Option (ZMod q)) :=
    { law := L
      mass := K
      nonneg := fun x j y => by
        cases j <;> simp only [K,Option.elim_none,Option.elim_some] <;> split_ifs <;>
          first | exact hp₀.le | exact hp _ _ | rfl
      left := fun x j => by cases j <;> simp [K,L]
      right := fun x y => by
        rw [Fintype.sum_option]
        change (if y=x then p₀ else 0) + (∑ j, if y=j then p x j else 0) = W.trans x y
        by_cases hy : y=x <;> by_cases hy' : y=x+1 <;>
          simp [W,cyclicTypewriter,hy,hy',p,p₀,typewriter_one_ne_zero hq] <;> ring
      matrix := A
      supported := fun j x y hz => by
        have hn : ¬(y=x ∨ y=x+1) := by
          intro h
          exact ((typewriter_support hq hε hε₁ x y).mpr h).ne' hz
        have h1 : y ≠ x := fun h => hn (Or.inl h)
        have h2 : y ≠ x+1 := fun h => hn (Or.inr h)
        cases j with
        | none => simp [A,typewriterMatrix,h1,h2]
        | some z =>
          by_cases hz : y=z
          · subst z; simp [A,Matrix.vecMulVec_apply,hn]
          · simp [A,Matrix.vecMulVec_apply,hz]
      fits := fun x j y h => by
        cases j with
        | none =>
          have he : y=x := by by_contra hn; simp [K,hn] at h
          simp [A,typewriterMatrix,he]
        | some z =>
          have he : y=z := by by_contra hn; simp [K,hn] at h
          subst z
          have he' : y=x ∨ y=x+1 := by
            by_contra! hn
            simp [K,p,hn.1,hn.2] at h
          simp [A,Matrix.vecMulVec_apply,he'] }
  let Q : ProbDist (Option (ZMod q)) := ⟨fun j => j.elim p₀ (fun _ => ε),
    fun j => by cases j; exact hp₀.le; exact hε.le, by
      rw [Fintype.sum_option]
      simp [nsmul_eq_mul,ZMod.card,p₀,N]⟩
  apply rankFlagBound_le_of_finite_reference R Q (fun j => by cases j; exact hp₀; exact hε)
  intro x
  have h1 : ∀ y : ZMod q, (A (some y)).rank ≤ 1 :=
    fun y => Matrix.rank_vecMulVec_le _ _
  have hrank : rankFlagRow R x ≤ p₀ * log2 (N-1) := by
    unfold rankFlagRow
    rw [Fintype.sum_option]
    have hA := log2_nat_mono (typewriterMatrix_rank F hq)
    rw [Nat.cast_sub (by omega),Nat.cast_one] at hA
    refine (add_le_add
      (mul_le_mul_of_nonneg_left hA hp₀.le) (Finset.sum_nonpos fun y _ => ?_)).trans_eq (add_zero _)
    have h : log2 (((A (some y)).rank : ℕ) : ℝ) ≤ 0 :=
      (log2_nat_mono (h1 y)).trans_eq (by norm_num [log2])
    exact mul_nonpos_of_nonneg_of_nonpos (hp x y) h
  have hKL : klDivergence (rankFlagLawRow R x) Q = (N-1)*ε*log2 (N-1) := by
    unfold klDivergence
    rw [Fintype.sum_option]
    have he (y : ZMod q) : (if p x y ≤ 0 then 0 else p x y * log2 (p x y/ε)) =
        if y=x then (N-1)*ε*log2 (N-1) else if y=x+1 then 0 else 0 := by
      have hp' : 0 < (N-1)*ε := mul_pos (sub_pos.mpr hq') hε
      by_cases h : y=x <;> by_cases h' : y=x+1 <;>
        simp [p,h,h',hp'.not_ge,hε.not_ge,mul_div_cancel_right₀ _ hε.ne',
          div_self hε.ne',log2,typewriter_one_ne_zero hq]
    change (if p₀ ≤ 0 then 0 else p₀*log2 (p₀/p₀)) +
      (∑ y, if p x y ≤ 0 then 0 else p x y * log2 (p x y/ε)) = _
    simp_rw [he]
    rw [typewriter_sum _ hq]
    simp [hp₀.not_ge,div_self hp₀.ne',log2]
  rw [hKL]
  refine (add_le_add_right hrank _).trans_eq ?_
  unfold p₀
  ring

private theorem typewriter_rank_expression_lt (hq : 3 ≤ q) {ε : ℝ} (hε : 0 < ε)
    (hs : ε < 1/(q : ℝ)) :
    (1-ε)*log2 ((q : ℝ)-1) < log2 (q : ℝ) - binaryEntropy ε := by
  let N : ℝ := q
  have hN₁ : 1 < N := by dsimp [N]; exact_mod_cast (show 1 < q by omega)
  have hN : 0 < N := zero_lt_one.trans hN₁
  have hn : 0 < N-1 := sub_pos.mpr hN₁
  have hs₁ : 0 < 1/N := div_pos one_pos hN
  have hs₂ : 0 < 1-1/N := sub_pos.mpr ((div_lt_one hN).mpr hN₁)
  have hε' : 0 < 1-ε := by linarith
  let P : ProbDist Bool := ⟨fun x => if x then ε else 1-ε,
    fun x => by cases x; exact hε'.le; exact hε.le, by simp⟩
  let Q : ProbDist Bool := ⟨fun x => if x then 1/N else 1-1/N,
    fun x => by cases x; exact hs₂.le; exact hs₁.le, by simp⟩
  have hac : AbsCont P Q := by
    intro x hx
    cases x
    · exact (hs₂.ne' hx).elim
    · exact (hs₁.ne' hx).elim
  have hpos : 0 < klDivergence P Q := by
    by_contra! h
    have he := (Bridge.klDivergence_eq_zero_iff P Q hac).mp
      (le_antisymm h (Bridge.klDivergence_nonneg P Q hac))
    have hh := congrArg (fun D : ProbDist Bool => D.pmf true) he
    exact hs.ne hh
  have he : klDivergence P Q = log2 N - binaryEntropy ε - (1-ε)*log2 (N-1) := by
    unfold klDivergence
    simp only [P,Q,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
      if_neg hε.not_ge,if_neg hε'.not_ge, binaryEntropy,negPLogP,log2]
    rw [show 1-1/N = (N-1)/N by field_simp [hN.ne'],
      Real.log_div hε.ne' hs₁.ne', Real.log_div hε'.ne' (div_pos hn hN).ne',
      Real.log_div (by norm_num : (1:ℝ) ≠ 0) hN.ne',
      Real.log_div hn.ne' hN.ne',Real.log_one]
    ring
  rw [he] at hpos
  exact sub_pos.mp hpos

/-- On every cyclic typewriter with shift probability less than the reciprocal
alphabet size, rank flags strictly improve the theta converse. -/
theorem cyclicTypewriter_rankFlag_lt (F : Type*) [Field F] (hq : 3 ≤ q)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hs : ε < 1/(q : ℝ)) :
    rankFlagBound (cyclicTypewriter hq ε hε hε₁) F < thetaCirc (cyclicTypewriter hq ε hε hε₁) := by
  rw [(cyclicTypewriter_thetaCirc hq hε hε₁).1]
  exact (cyclicTypewriter_rankFlag_le F hq hε hs).trans_lt (typewriter_rank_expression_lt hq hε hs)

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
