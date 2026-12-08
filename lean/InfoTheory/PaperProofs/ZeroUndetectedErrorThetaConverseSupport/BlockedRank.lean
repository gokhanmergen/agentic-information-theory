import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.RankFlags
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Pentagon
import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.CycleRanks

/-! Rank estimates for matrices supported on pentagon blocks. -/

open scoped BigOperators Classical Matrix

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

open HaemersQuantumFunctionalBarrier in
private theorem fractional_product_ge {X Y F : Type*} [Fintype X] [Fintype Y] [Field F]
    (G : SimpleGraph X) (H : SimpleGraph Y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hG : a ≤ fractionalMinrank F G) (hH : b ≤ fractionalMinrank F H) :
    a*b ≤ fractionalMinrank F (strongProd G H) := by
  classical
  let I : Matrix ((X × Y) × Fin 1) ((X × Y) × Fin 1) F := 1
  have hI : FractionalFits (strongProd G H) I := by
    refine ⟨fun x => ?_, fun x y hxy _ => ?_⟩
    · ext i j; simp [I,matrixBlock,Matrix.one_apply]
    · ext i j; simp [I,matrixBlock,Matrix.one_apply,hxy]
  unfold fractionalMinrank
  refine le_csInf ⟨_,1,I,by decide,hI,rfl⟩ ?_
  rintro _ ⟨k,M,hk,hM,rfl⟩
  let e : X × (Y × Fin k) ≃ (X × Y) × Fin k := (Equiv.prodAssoc X Y (Fin k)).symm
  let B := M.submatrix e e
  let l := ⌈b*k⌉₊
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hl : 0 < l := Nat.ceil_pos.mpr (mul_pos hb hk')
  have hdiag (x : X) : FractionalFits H (matrixBlock B x x) := by
    refine ⟨fun y => ?_, fun y z hn ha => ?_⟩
    · exact hM.1 (x,y)
    · exact hM.2 (x,y) (x,z) (fun hh => hn (congrArg Prod.snd hh))
        (fun hh => hh.2.2.elim hn ha)
  have hle (x : X) : l ≤ (matrixBlock B x x).rank := by
    apply Nat.ceil_le.mpr
    exact (le_div_iff₀ hk').mp (hH.trans (fractionalMinrank_le hk (hdiag x)))
  obtain ⟨C,hC,hCr⟩ := fractional_diagonal_compression B hle (G := G) (fun x y hn ha => by
    ext i j
    exact congrFun (congrFun (hM.2 (x,i.1) (y,j.1) (fun hh => hn (congrArg Prod.fst hh))
      (fun hh => hh.2.1.elim hn ha)) i.2) j.2)
  have hC' : a * (l : ℝ) ≤ (C.rank : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr hl)).mp (hG.trans (fractionalMinrank_le hl hC))
  have hB' : (C.rank : ℝ) ≤ M.rank := by exact_mod_cast hCr.trans_eq (Matrix.rank_submatrix M e e)
  apply (le_div_iff₀ hk').mpr
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (Nat.le_ceil _) ha).trans (hC'.trans hB')

open HaemersQuantumFunctionalBarrier in
private theorem fractional_ge_of_reindex {X Y F : Type*} [Fintype X] [Fintype Y] [Field F]
    {G : SimpleGraph X} {H : SimpleGraph Y} (e : X ≃ Y)
    (he : ∀ x y, H.Adj (e x) (e y) → G.Adj x y) {a : ℝ}
    (ha : a ≤ fractionalMinrank F G) : a ≤ fractionalMinrank F H := by
  classical
  let I : Matrix (Y × Fin 1) (Y × Fin 1) F := 1
  have hI : FractionalFits H I := by
    refine ⟨fun x => ?_, fun x y hxy _ => ?_⟩
    · ext i j; simp [I,matrixBlock,Matrix.one_apply]
    · ext i j; simp [I,matrixBlock,Matrix.one_apply,hxy]
  unfold fractionalMinrank
  refine le_csInf ⟨_,1,I,by decide,hI,rfl⟩ ?_
  rintro _ ⟨k,M,hk,hM,rfl⟩
  let f := e.prodCongr (Equiv.refl (Fin k))
  let A := M.submatrix f f
  have hA : FractionalFits G A := by
    refine ⟨fun x => hM.1 (e x), fun x y hn hab => ?_⟩
    exact hM.2 (e x) (e y) (fun h => hn (e.injective h)) (fun h => hab (he x y h))
  exact ha.trans ((fractionalMinrank_le hk hA).trans_eq (by rw [Matrix.rank_submatrix M f f]))

open HaemersQuantumFunctionalBarrier in
private theorem fractional_pentagon_power_ge (F : Type*) [Field F] (n : ℕ) :
    (5/2 : ℝ)^n ≤ fractionalMinrank F (strongPower (cycleGraph 5) n) := by
  induction n with
  | zero =>
    unfold fractionalMinrank
    let I : Matrix ((Fin 0 → ZMod 5) × Fin 1) ((Fin 0 → ZMod 5) × Fin 1) F := 1
    have hI : FractionalFits (strongPower (cycleGraph 5) 0) I := by
      refine ⟨fun x => ?_, fun x y hn _ => (hn (Subsingleton.elim _ _)).elim⟩
      ext i j
      simp [I,matrixBlock,Matrix.one_apply]
    refine le_csInf ⟨_,1,I,by decide,hI,rfl⟩ ?_
    rintro _ ⟨k,M,hk,hM,rfl⟩
    have hh (x : Fin 0 → ZMod 5) : (1 : Matrix (Fin k) (Fin k) F).rank ≤ M.rank := by
      rw [← hM.1 x]
      exact Matrix.rank_submatrix_le M (fun i => (x,i)) (fun i => (x,i))
    have h := hh (fun i => i.elim0)
    simp only [Matrix.rank_one,Fintype.card_fin] at h
    rw [pow_zero,one_le_div (Nat.cast_pos.mpr hk)]
    exact_mod_cast h
  | succ n ih =>
    have hG : (5/2 : ℝ) ≤ fractionalMinrank F (cycleGraph 5) := by
      simpa using (fractionalMinrank_oddCycle_ge (F := F) 2 (by decide))
    apply fractional_ge_of_reindex (G := strongProd (cycleGraph 5) (strongPower (cycleGraph 5) n))
      (e := (Fin.consEquiv (fun _ : Fin (n+1) => ZMod 5)))
    · intro x y h
      refine ⟨fun hxy => h.1 (congrArg _ hxy), h.2 0, ?_⟩
      by_cases he : x.2 = y.2
      · exact Or.inl he
      · exact Or.inr ⟨he, fun i => h.2 i.succ⟩
    · rw [pow_succ']
      exact fractional_product_ge _ _ (by norm_num) (by positivity) hG ih

open HaemersQuantumFunctionalBarrier in
private theorem partial_diagonal_rank {V F : Type*} [Fintype V] [AddGroup V] [Field F]
    (G : SimpleGraph V) (hG : ∀ a x y, G.Adj (a+x) (a+y) → G.Adj x y)
    (A : Matrix V V F) (hzero : ∀ x y, x ≠ y → ¬ G.Adj x y → A x y = 0)
    {a : ℝ} (ha : a ≤ fractionalMinrank F G) :
    a * (Fintype.card {x // A x x ≠ 0} : ℝ) ≤ (Fintype.card V : ℝ) * A.rank := by
  classical
  let b := Fintype.card {x // A x x ≠ 0}
  by_cases hb : b=0
  · change a*(b : ℝ) ≤ _; rw [hb,Nat.cast_zero,mul_zero]; positivity
  have hb' : 0 < b := Nat.pos_of_ne_zero hb
  obtain ⟨L,R,hLR⟩ := matrix_rank_factor A
  let B : Matrix (V × V) (V × V) F :=
    Matrix.of fun i j => if i.2=j.2 then A (i.2+i.1) (i.2+j.1) else 0
  let P : Matrix (V × V) (V × Fin A.rank) F :=
    Matrix.of fun i j => if i.2=j.1 then L (i.2+i.1) j.2 else 0
  let Q : Matrix (V × Fin A.rank) (V × V) F :=
    Matrix.of fun i j => if i.1=j.2 then R i.2 (j.2+j.1) else 0
  have he : P*Q = B := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single i.2]
    · by_cases h : i.2=j.2
      · have hh := congrFun (congrFun hLR (i.2+i.1)) (i.2+j.1)
        simpa [P,Q,B,h,Matrix.mul_apply] using hh
      · simp [P,Q,B,h]
    · intro t _ hn
      simp [P,Q,hn,Ne.symm hn]
    · simp
  have hdiag (v : V) : b ≤ (matrixBlock B v v).rank := by
    have h : matrixBlock B v v = Matrix.diagonal (fun x => A (x+v) (x+v)) := by
      ext i j
      by_cases h : i=j <;> simp [matrixBlock,B,Matrix.diagonal_apply,h]
    rw [h, Matrix.rank_diagonal]
    exact (Fintype.card_congr ((Equiv.addRight v).subtypeEquiv (fun _ => Iff.rfl))).ge
  have hsep (v w : V) (hne : v ≠ w) (hn : ¬ G.Adj v w) : matrixBlock B v w = 0 := by
    ext i j
    by_cases hij : i=j
    · simp [matrixBlock,B,hij,hzero _ _ (fun h => hne (add_left_cancel h)) (fun h => hn (hG _ _ _ h))]
    · simp [matrixBlock,B,hij]
  obtain ⟨C,hC,hCr⟩ := fractional_diagonal_compression B hdiag hsep
  have h := (le_div_iff₀ (Nat.cast_pos.mpr hb')).mp (ha.trans (fractionalMinrank_le hb' hC))
  have hr : C.rank ≤ Fintype.card V * A.rank := by
    apply hCr.trans
    rw [← he]
    exact (Matrix.rank_mul_le_left P Q).trans (by simpa using P.rank_le_card_width)
  exact h.trans (by exact_mod_cast hr)

private def pentagonBox (I : Type*) : SimpleGraph (I → ZMod 5) where
  Adj x y := x ≠ y ∧ ∀ i, x i = y i ∨ (cycleGraph 5).Adj (x i) (y i)
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun i => (h.2 i).elim (fun h => Or.inl h.symm)
    (fun h => Or.inr h.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open HaemersQuantumFunctionalBarrier in
private theorem fractional_pentagonBox_ge (I F : Type*) [Fintype I] [Field F] :
    (5/2 : ℝ)^(Fintype.card I) ≤ fractionalMinrank F (pentagonBox I) := by
  let f := Fintype.equivFin I
  apply fractional_ge_of_reindex (G := strongPower (cycleGraph 5) (Fintype.card I))
    (e := Equiv.arrowCongr f.symm (Equiv.refl (ZMod 5)))
  · intro x y h
    refine ⟨fun he => h.1 (congrArg _ he), fun i => ?_⟩
    simpa [f] using h.2 (f.symm i)
  · exact fractional_pentagon_power_ge F _

private theorem pentagonBox_translation {I : Type*} (a x y : I → ZMod 5)
    (h : (pentagonBox I).Adj (a+x) (a+y)) : (pentagonBox I).Adj x y := by
  refine ⟨fun he => h.1 (congrArg (a+·) he),fun i => ?_⟩
  rcases h.2 i with hi | hi
  · exact Or.inl (add_left_cancel hi)
  · right
    refine ⟨fun he => hi.1 (congrArg (a i+·) he),?_⟩
    simpa [Pi.add_apply,add_sub_add_left_eq_sub] using hi.2

private theorem partial_pentagonBox_rank (I F : Type*) [Fintype I] [Field F]
    (B : Matrix (I → ZMod 5) (I → ZMod 5) F)
    (hB : ∀ x y, x ≠ y → ¬ (pentagonBox I).Adj x y → B x y = 0) :
    (5/2 : ℝ)^(Fintype.card I) * (Fintype.card {x // B x x ≠ 0} : ℝ) ≤
      (Fintype.card (I → ZMod 5) : ℝ) * B.rank :=
  partial_diagonal_rank (V := I → ZMod 5) (F := F) (pentagonBox I)
    (fun a x y h => pentagonBox_translation a x y h) B hB
    (a := (5/2 : ℝ)^(Fintype.card I)) (fractional_pentagonBox_ge I F)

private abbrev Word (n : ℕ) := Fin n → ZMod 5

private def pentagonActive {n : ℕ} {F : Type*} [Field F] (A : Matrix (Word n) (Word n) F)
    (s : Finset (Fin n)) (x : Word n) : Prop :=
  ∃ y, A x y ≠ 0 ∧ ∀ i ∈ s, x i = y i

private theorem noisyPentagon_power_support {n : ℕ} {x y : Word n}
    (h : (noisyPentagon.power n).trans x y ≠ 0) :
    ∀ i, x i = y i ∨ (cycleGraph 5).Adj (x i) (y i) := by
  intro i
  have hne : noisyPentagon.trans (x i) (y i) ≠ 0 := by
    intro he
    exact h (Finset.prod_eq_zero (Finset.mem_univ i) he)
  exact (positive_graphNoise_iff _ _ _ _ _ _ _ _ _).mp
    (lt_of_le_of_ne (noisyPentagon.nonneg _ _) (Ne.symm hne))

set_option maxHeartbeats 1000000 in
private theorem pentagon_active_card {n : ℕ} {F : Type*} [Field F] (A : Matrix (Word n) (Word n) F)
    (hA : ∀ x y, (noisyPentagon.power n).trans x y = 0 → A x y = 0)
    (s : Finset (Fin n)) :
    (Fintype.card {x // pentagonActive A s x} : ℝ) ≤
      ((2 : ℝ)^s.card * (5 : ℝ)^sᶜ.card) * A.rank := by
  classical
  let I := {i : Fin n // i ∈ s}
  letI : DecidableEq I := Classical.decEq I
  let J := {i : Fin n // i ∉ s}
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ s) (fun _ => ZMod 5)
  let row (u : I → ZMod 5) (v : J → ZMod 5) := e.symm (u,v)
  have hrow (u : I → ZMod 5) (v : J → ZMod 5) (i : I) : row u v i = u i := by
    change (e (e.symm (u,v))).1 i = _
    rw [Equiv.apply_symm_apply]
  have hbound (v : J → ZMod 5) :
      (Fintype.card {u // pentagonActive A s (row u v)} : ℝ) ≤ (2:ℝ)^s.card * A.rank := by
    let y (u : I → ZMod 5) : Word n :=
      if h : pentagonActive A s (row u v) then h.choose else row u v
    have hy (u : I → ZMod 5) (i : I) : y u i = u i := by
      unfold y
      split_ifs with h
      · exact (h.choose_spec.2 i i.property).symm.trans (hrow u v i)
      · exact hrow u v i
    let B : Matrix (I → ZMod 5) (I → ZMod 5) F := A.submatrix (fun u => row u v) y
    have hB (u u' : I → ZMod 5) (hne : u ≠ u') (hn : ¬ (pentagonBox I).Adj u u') :
        B u u' = 0 := by
      by_contra hb
      have hh : (noisyPentagon.power n).trans (row u v) (y u') ≠ 0 := fun h => hb (hA _ _ h)
      apply hn
      refine ⟨hne,fun i => ?_⟩
      simpa only [hrow,hy] using noisyPentagon_power_support hh i.val
    have hact (u : I → ZMod 5) : B u u ≠ 0 ↔ pentagonActive A s (row u v) := by
      constructor
      · exact fun hb => ⟨y u,hb,fun i hi => (hrow u v ⟨i,hi⟩).trans (hy u ⟨i,hi⟩).symm⟩
      · intro ha
        change A (row u v) (y u) ≠ 0
        unfold y
        rw [dif_pos ha]
        exact ha.choose_spec.1
    have h := partial_pentagonBox_rank I F B hB
    have hcard : Fintype.card {u : I → ZMod 5 // B u u ≠ 0} =
        Fintype.card {u : I → ZMod 5 // pentagonActive A s (row u v)} :=
      Fintype.card_congr (Equiv.subtypeEquivRight hact)
    have hC : Fintype.card I = s.card := Fintype.card_coe s
    have hF : (Fintype.card (I → ZMod 5) : ℝ) = (5 : ℝ)^s.card := by
      simp [Fintype.card_fun, ZMod.card, hC]
    simp only [← Nat.card_eq_fintype_card] at h hcard hC hF
    rw [hcard, hC, hF] at h
    have hr : (B.rank : ℝ) ≤ A.rank := by exact_mod_cast Matrix.rank_submatrix_le A (fun u => row u v) y
    have h' := h.trans (mul_le_mul_of_nonneg_left hr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) s.card))
    have hpos : (0:ℝ) < (5/2)^s.card := by positivity
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [← mul_assoc, ← mul_pow, show (5/2 : ℝ)*2 = 5 by norm_num]
    simpa only [Nat.card_eq_fintype_card] using h'
  have hcard : Fintype.card {x // pentagonActive A s x} =
      ∑ v : J → ZMod 5, Fintype.card {u // pentagonActive A s (row u v)} := by
    let swap := e.trans (Equiv.prodComm (I → ZMod 5) (J → ZMod 5))
    let p (v : J → ZMod 5) (u : I → ZMod 5) := pentagonActive A s (row u v)
    have hp (x : Word n) : pentagonActive A s x ↔ p (swap x).1 (swap x).2 := by
      change pentagonActive A s x ↔ pentagonActive A s (e.symm ((e x).1,(e x).2))
      rw [Prod.eta,Equiv.symm_apply_apply]
    let f := (swap.subtypeEquiv hp).trans (Equiv.subtypeProdEquivSigmaSubtype p)
    rw [Fintype.card_congr f,Fintype.card_sigma]
  have hJ : Fintype.card J = sᶜ.card := by
    let f : J ≃ {i // i ∈ sᶜ} := Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm)
    exact (Fintype.card_congr f).trans (Fintype.card_coe sᶜ)
  rw [hcard,Nat.cast_sum]
  have h := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hbound v)
  simpa [nsmul_eq_mul,Fintype.card_fun,ZMod.card,hJ,mul_assoc,mul_left_comm,mul_comm] using h

private noncomputable def pentagonRankWeight {n : ℕ} (η : ℝ) (x y : Word n) : ℝ :=
  ∏ i, ((if x i=y i then (1-η)/2 else 0) + η/5)

private theorem pentagonRankWeight_sum_le {n : ℕ} {F : Type*} [Field F] (A : Matrix (Word n) (Word n) F)
    (hA : ∀ x y, (noisyPentagon.power n).trans x y = 0 → A x y = 0)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) (S : Finset (Word n)) (y : Word n → Word n)
    (hy : ∀ x ∈ S, A x (y x) ≠ 0) :
    (∑ x ∈ S, pentagonRankWeight η x (y x)) ≤ A.rank := by
  classical
  unfold pentagonRankWeight
  simp_rw [Fintype.prod_add]
  rw [Finset.sum_comm]
  let a := (1-η)/2
  let b := η/5
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hη') (by norm_num)
  have hb : 0 ≤ b := div_nonneg hη.le (by norm_num)
  have hterm (s : Finset (Fin n)) (x : Word n) :
      (∏ i ∈ s, if x i = y x i then a else 0)*(∏ _ ∈ sᶜ, b) =
        if ∀ i ∈ s, x i = y x i then a^s.card * b^sᶜ.card else 0 := by
    rw [Finset.prod_const]
    by_cases he : ∀ i ∈ s, x i = y x i
    · rw [if_pos he, Finset.prod_congr rfl (fun i hi => if_pos (he i hi)), Finset.prod_const]
    · push Not at he
      obtain ⟨i,hi,hne⟩ := he
      rw [if_neg (fun hh => hne (hh i hi)), Finset.prod_eq_zero hi (if_neg hne), zero_mul]
  have hcount (s : Finset (Fin n)) :
      (∑ x ∈ S, if ∀ i ∈ s, x i = y x i then a^s.card*b^sᶜ.card else 0) ≤
        (A.rank : ℝ) * ((1-η)^s.card * η^sᶜ.card) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : (S.filter fun x => ∀ i ∈ s, x i = y x i).card ≤ Fintype.card {x // pentagonActive A s x} := by
      let f : {x // x ∈ S.filter (fun x => ∀ i ∈ s, x i = y x i)} → {x // pentagonActive A s x} :=
        fun x => ⟨x.val,⟨y x.val,hy _ (Finset.mem_filter.mp x.property).1,(Finset.mem_filter.mp x.property).2⟩⟩
      rw [← Fintype.card_coe]
      apply Fintype.card_le_of_injective f
      intro x x' he
      apply Subtype.ext
      exact congrArg (fun z : {z // pentagonActive A s z} => z.val) he
    have hh := (show ((S.filter fun x => ∀ i ∈ s, x i = y x i).card : ℝ) ≤
      Fintype.card {x // pentagonActive A s x} by exact_mod_cast hc).trans (pentagon_active_card A hA s)
    have he := mul_le_mul_of_nonneg_right hh (mul_nonneg (pow_nonneg ha s.card) (pow_nonneg hb sᶜ.card))
    refine he.trans_eq ?_
    unfold a b
    rw [div_pow, div_pow]
    field_simp
  simp_rw [show ((1-η)/2) = a from rfl, show η/5 = b from rfl, hterm]
  refine (Finset.sum_le_sum fun s _ => hcount s).trans_eq ?_
  rw [← Finset.mul_sum]
  have h : (∑ s : Finset (Fin n), (1-η)^s.card * η^sᶜ.card) = 1 := by
    have he := Fintype.prod_add (fun _ : Fin n => 1-η) (fun _ => η)
    simpa [Finset.prod_const] using he.symm
  rw [h,mul_one]

private noncomputable def pentagonOneWeight (x y : ZMod 5) : ℝ :=
  (if x=y then (1-(1/60 : ℝ))/2 else 0) + (1/60 : ℝ)/5

private theorem pentagonOneWeight_pos (x y : ZMod 5) : 0 < pentagonOneWeight x y := by
  unfold pentagonOneWeight
  split_ifs <;> norm_num

private noncomputable def pentagonRowLog : ℝ :=
  (99/100 : ℝ)*log2 (99/200) + (1/100 : ℝ)*log2 (1/300)

private theorem pentagon_row_logWeight (x : ZMod 5) :
    ∑ y, noisyPentagon.trans x y * log2 (pentagonOneWeight x y) = pentagonRowLog := by
  have ht (y : ZMod 5) : noisyPentagon.trans x y * log2 (pentagonOneWeight x y) =
      if x=y then (99/100 : ℝ)*log2 (99/200) else
        if (cycleGraph 5).Adj x y then (1/200 : ℝ)*log2 (1/300) else 0 := by
    by_cases h : x=y <;> by_cases h' : (cycleGraph 5).Adj x y <;>
      norm_num [noisyPentagon,graphNoise,pentagonOneWeight,h,h']
  simp_rw [ht]
  rw [cycle_triple_sum _ (by decide)]
  unfold pentagonRowLog
  ring

private theorem pentagon_block_logWeight {n : ℕ} (x : Word n) :
    (∑ y, (noisyPentagon.power n).trans x y * log2 (pentagonRankWeight (1/60) x y)) =
      (n : ℝ)*pentagonRowLog := by
  have hlog (y : Word n) : log2 (pentagonRankWeight (1/60) x y) =
      ∑ i, log2 (pentagonOneWeight (x i) (y i)) := by
    unfold pentagonRankWeight log2
    change Real.log (∏ i, pentagonOneWeight (x i) (y i)) / _ = _
    rw [Real.log_prod (fun i _ => (pentagonOneWeight_pos (x i) (y i)).ne'), Finset.sum_div]
  simp_rw [hlog,Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (i : Fin n) :
      (∑ y, (noisyPentagon.power n).trans x y * log2 (pentagonOneWeight (x i) (y i))) =
        pentagonRowLog := by
    let f (j : Fin n) (y : ZMod 5) := noisyPentagon.trans (x j) y *
      (if j=i then log2 (pentagonOneWeight (x j) y) else 1)
    have hf (y : Word n) : (noisyPentagon.power n).trans x y * log2 (pentagonOneWeight (x i) (y i)) =
        ∏ j, f j (y j) := by
      unfold f
      rw [Finset.prod_mul_distrib,Finset.prod_ite_eq',if_pos (Finset.mem_univ i)]
      rfl
    simp_rw [hf]
    rw [← Fintype.prod_sum f]
    have hg (j : Fin n) : (∑ y, f j y) = if j=i then pentagonRowLog else 1 := by
      unfold f
      by_cases hj : j=i
      · simp [hj,pentagon_row_logWeight]
      · simp [hj,noisyPentagon.sum_one]
    simp_rw [hg]
    simp
  simp [he,nsmul_eq_mul]

private theorem pentagon_row_log_formula :
    log2 5 + pentagonRowLog =
      log2 (5/2) - binaryEntropy (1/100) - (1/100 : ℝ)*log2 (3/2) := by
  unfold pentagonRowLog
  simp only [binaryEntropy,negPLogP,if_neg (by norm_num : ¬(1/100 : ℝ) ≤ 0),
    if_neg (by norm_num : ¬ 1-(1/100 : ℝ) ≤ 0),log2]
  rw [show (99/200 : ℝ) = (1-1/100)/2 by norm_num, show (1/300 : ℝ) = (1/100)/3 by norm_num,
    Real.log_div (by norm_num : (1-1/100 : ℝ) ≠ 0) (by norm_num),
    Real.log_div (by norm_num : (1/100 : ℝ) ≠ 0) (by norm_num),
    Real.log_div (by norm_num : (5 : ℝ) ≠ 0) (by norm_num),
    Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num)]
  ring

/-- The pentagon rank-flag lower bound holds over every field and at every
blocklength. -/
theorem noisyPentagon_blocked_rankFlag_lower (F : Type*) [Field F] (n : ℕ) :
    (n : ℝ)*(log2 (5/2) - binaryEntropy (1/100) - (1/100 : ℝ)*log2 (3/2)) ≤
      rankFlagBound (noisyPentagon.power n) F := by
  let w := pentagonRankWeight (n := n) (1/60)
  have hw (x y : Word n) : 0 < w x y := Finset.prod_pos fun i _ => pentagonOneWeight_pos (x i) (y i)
  have h := rankFlagBound_ge_of_weights (W := noisyPentagon.power n) (F := F) w hw
    (fun A hA S y hy => pentagonRankWeight_sum_le A hA (by norm_num) (by norm_num) S y hy)
  refine le_trans (le_of_eq ?_) h
  have hrow (x : Word n) :
      (∑ y, (ProbDist.uniform : ProbDist (Word n)).pmf x * (noisyPentagon.power n).trans x y *
          log2 (w x y)) = (ProbDist.uniform : ProbDist (Word n)).pmf x * ((n : ℝ)*pentagonRowLog) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [pentagon_block_logWeight]
  simp_rw [hrow, ← Finset.sum_mul, ProbDist.sum_one,one_mul]
  simp only [Word,Fintype.card_fun,ZMod.card,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  have hlog : log2 ((5 : ℝ)^n) = (n : ℝ)*log2 5 := by
    unfold log2
    rw [Real.log_pow,mul_div_assoc]
  rw [hlog, ← mul_add, pentagon_row_log_formula]

/-- The theta converse improves on every normalized positive-blocklength
rank-flag bound of the noisy pentagon by more than `0.08` bits. -/
theorem noisyPentagon_blocked_rankFlag_gap (F : Type*) [Field F] {n : ℕ} (hn : 0 < n) :
    thetaCirc noisyPentagon + 8/100 < rankFlagBound (noisyPentagon.power n) F / (n : ℝ) := by
  have hh : log2 (5/2) - binaryEntropy (1/100) - (1/100 : ℝ)*log2 (3/2) ≤
      rankFlagBound (noisyPentagon.power n) F / (n : ℝ) := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hn : 0 < (n : ℝ))).mpr
    rw [mul_comm]
    exact noisyPentagon_blocked_rankFlag_lower F n
  exact ((add_lt_add_left noisyPentagon_thetaCirc_lt _).trans pentagon_rank_expression_gt).trans_le hh

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
