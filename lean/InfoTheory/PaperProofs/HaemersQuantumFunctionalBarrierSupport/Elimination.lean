import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.Tensor

/-! Elimination of a tensor leg by simultaneous avoidance of the surviving diagonal rows. -/

namespace InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier

open WitsenhausenForestSubadditivity (MatrixFits haemersMinrank)
open scoped BigOperators

/-- There are enough scalars to avoid a list of at most `n` specified values. -/
def EnoughScalars (F : Type*) (n : ℕ) : Prop :=
  ∀ s : Finset F, s.card ≤ n → ∃ a : F, a ∉ s

theorem enoughScalars_infinite (F : Type*) [Infinite F] (n : ℕ) :
    EnoughScalars F n := fun s _ => Infinite.exists_notMem_finset s

theorem enoughScalars_finite {F : Type*} [Fintype F] {n : ℕ} (h : n < Fintype.card F) :
    EnoughScalars F n := by
  classical
  intro s hs
  by_contra! hh
  have he : s = Finset.univ := Finset.eq_univ_of_forall hh
  exact (not_lt_of_ge (he ▸ hs)) (by simpa using h)

private theorem avoid_hyperplanes {F E I : Type*} [Field F] [AddCommGroup E] [Module F E]
    {n : ℕ} (hF : EnoughScalars F n) (f : I → E →ₗ[F] F)
    (s : Finset I) (hs : s.card ≤ n) (hn : ∀ i ∈ s, ∃ x, f i x ≠ 0) :
    ∃ x, ∀ i ∈ s, f i x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha IH =>
    obtain ⟨x, hx⟩ := IH (by simpa [Finset.card_insert_of_notMem ha] using
      (show s.card ≤ n from (Finset.card_le_card (Finset.subset_insert a s)).trans hs))
      (fun i hi => hn i (Finset.mem_insert_of_mem hi))
    by_cases hax : f a x = 0
    · obtain ⟨y, hy⟩ := hn a (Finset.mem_insert_self ..)
      let bad : I → F := fun i => -(f i x) / f i y
      obtain ⟨c, hc⟩ := hF ((insert a s).image bad) (Finset.card_image_le.trans hs)
      refine ⟨x + c • y, fun i hi hz => hc (Finset.mem_image.mpr ⟨i, hi, ?_⟩)⟩
      rw [map_add, map_smul, smul_eq_mul] at hz
      by_cases hiy : f i y = 0
      · have hia : i ≠ a := fun e => hy (e ▸ hiy)
        have hix := hx i ((Finset.mem_insert.mp hi).resolve_left hia)
        simp [hiy, hix] at hz
      · exact (div_eq_iff hiy).mpr (by linear_combination -hz)
    · exact ⟨x, fun i hi => (Finset.mem_insert.mp hi).elim (fun e => e ▸ hax) (hx i)⟩

/-- A linear functional annihilating `U` and nonzero on all the specified vectors
outside it. The finite-field assumption is just the number of vectors to avoid. -/
theorem exists_annihilator_avoiding {F E V : Type*} [Field F] [AddCommGroup E] [Module F E]
    [Fintype V] (hF : EnoughScalars F (Fintype.card V)) (U : Submodule F E)
    (D : V → E) :
    ∃ l : E →ₗ[F] F, U ≤ LinearMap.ker l ∧ ∀ v, D v ∉ U → l (D v) ≠ 0 := by
  classical
  let A := (Finset.univ : Finset V).filter (fun v => D v ∉ U)
  let f (v : V) : (E ⧸ U →ₗ[F] F) →ₗ[F] F := LinearMap.applyₗ (R := F) (U.mkQ (D v))
  obtain ⟨l, hl⟩ := avoid_hyperplanes hF f A (Finset.card_filter_le ..) (by
    intro v hv
    have hmem : D v ∉ U := (Finset.mem_filter.mp hv).2
    obtain ⟨g, hgv, hg⟩ := Submodule.exists_le_ker_of_notMem hmem
    refine ⟨U.liftQ g hg, ?_⟩
    simpa [f] using hgv)
  refine ⟨l.comp U.mkQ, ?_, fun v hv => hl v (by simp [A, hv])⟩
  intro x hx
  have hker : x ∈ LinearMap.ker U.mkQ := by rw [U.ker_mkQ]; exact hx
  change l (U.mkQ x) = 0
  rw [LinearMap.mem_ker.mp hker, map_zero]

private theorem matrixRank_mul_le_card {V W I F : Type*} [Fintype V] [Fintype W]
    [Fintype I] [Field F] (L : Matrix V I F) (R : Matrix I W F) :
    (L * R).rank ≤ Fintype.card I :=
  (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)

private def diagonalRows {d : ℕ} {V F : Type*} (T : Tensor (d + 2) V F) :
    Matrix V V F := fun v w => T (Fin.cons w (fun _ => v))

private theorem diagonalRows_fits {d : ℕ} {V F : Type*} [Field F] {G : SimpleGraph V}
    {T : Tensor (d + 2) V F} (hT : CliqueFits G T) : MatrixFits G (diagonalRows T) := by
  refine ⟨fun v => ?_, ?_⟩
  · have he : Fin.cons v (fun _ : Fin (d + 1) => v) = fun _ => v := by
      funext i
      cases i using Fin.cases <;> rfl
    simpa [diagonalRows, he] using hT.1 v
  · intro v w hne hbad
    by_contra h
    exact (hT.2 _ h (Fin.succ 0) 0).elim hne hbad

private theorem base_matrixRank {V F I : Type*} [Fintype V] [Fintype I] [Field F]
    {T : Tensor 2 V F} {terms : I → CutTerm 1 V F} (h : Decomposes T terms) :
    (diagonalRows T).rank ≤ Fintype.card I := by
  classical
  have hc (i : I) : (terms i).cut = {0} := by
    obtain ⟨j, hj⟩ := (terms i).other
    have h0 := (terms i).first_mem
    fin_cases j
    · contradiction
    · ext k
      fin_cases k <;> simp_all
  let L : Matrix V I F := fun v i => (terms i).right (fun _ => v)
  let R : Matrix I V F := fun i w => (terms i).left (fun _ => w)
  have he : L * R = diagonalRows T := by
    ext v w
    change (∑ i, L v i * R i w) = T (Fin.cons w (fun _ => v))
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    have hleft : R i w = (terms i).left (Fin.cons w (fun _ => v)) := by
      apply (terms i).left_dep
      intro j hj
      have he : j = 0 := by simpa [hc] using hj
      subst j
      rfl
    have hright : L v i = (terms i).right (Fin.cons w (fun _ => v)) := by
      apply (terms i).right_dep
      intro j hj
      fin_cases j
      · simp [hc] at hj
      · rfl
    simp [CutTerm.eval, hleft, hright, mul_comm]
  rw [← he]
  exact matrixRank_mul_le_card L R

private theorem matrixRank_glue {V F : Type*} [Fintype V] [Field F]
    (p : V → Prop) [DecidablePred p] (A : Matrix {v // p v} {v // p v} F)
    (B : Matrix {v // ¬ p v} {v // ¬ p v} F) :
    ∃ C : Matrix V V F, C.rank ≤ A.rank + B.rank ∧
      (∀ v w (hv : p v) (hw : p w), C v w = A ⟨v, hv⟩ ⟨w, hw⟩) ∧
      (∀ v w (hv : ¬ p v) (hw : ¬ p w), C v w = B ⟨v, hv⟩ ⟨w, hw⟩) ∧
      (∀ v w, (p v ↔ ¬ p w) → C v w = 0) := by
  classical
  obtain ⟨LA, RA, hA⟩ := matrix_rank_factor A
  obtain ⟨LB, RB, hB⟩ := matrix_rank_factor B
  let L : Matrix V (Fin A.rank ⊕ Fin B.rank) F := fun v i => match i with
    | .inl a => if hv : p v then LA ⟨v, hv⟩ a else 0
    | .inr b => if hv : ¬ p v then LB ⟨v, hv⟩ b else 0
  let R : Matrix (Fin A.rank ⊕ Fin B.rank) V F := fun i w => match i with
    | .inl a => if hw : p w then RA a ⟨w, hw⟩ else 0
    | .inr b => if hw : ¬ p w then RB b ⟨w, hw⟩ else 0
  refine ⟨L * R, (matrixRank_mul_le_card L R).trans_eq (by simp), ?_, ?_, ?_⟩
  · intro v w hv hw
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simpa [Matrix.mul_apply, L, R, hv, hw] using
      congrArg (fun M : Matrix _ _ F => M ⟨v, hv⟩ ⟨w, hw⟩) hA
  · intro v w hv hw
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simpa [Matrix.mul_apply, L, R, hv, hw] using
      congrArg (fun M : Matrix _ _ F => M ⟨v, hv⟩ ⟨w, hw⟩) hB
  · intro v w h
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    by_cases hv : p v
    · simp [L, R, hv, h.mp hv]
    · simp [L, R, hv,
        Classical.not_not.mp (fun hn => hv (h.mpr hn))]

private theorem matrixRank_rows_in_span {V W I F : Type*} [Fintype V] [Fintype W] [Fintype I]
    [Field F] (A : Matrix V W F) (z : I → W → F)
    (hz : ∀ v, A v ∈ Submodule.span F (Set.range z)) : A.rank ≤ Fintype.card I := by
  classical
  let := Fintype.ofFinite (Set.range z)
  rw [Matrix.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono (Submodule.span_le.mpr (by rintro _ ⟨v, rfl⟩; exact hz v))).trans
    ((finrank_span_le_card (Set.range z)).trans (by rw [Set.toFinset_card]; exact Fintype.card_range_le z))

private theorem contract_apply {F V : Type*} [Field F] [Fintype V]
    (l : (V → F) →ₗ[F] F) (f : V → F) (h : ∀ w, f w = 0) : l f = 0 := by
  rw [show f = 0 from funext h, map_zero]

private noncomputable def contractTerm {d : ℕ} {V F : Type*} [Field F] (p : V → Prop)
    (l : (V → F) →ₗ[F] F) (t : CutTerm (d + 2) V F) (ht : t.cut ≠ {0}) :
    CutTerm (d + 1) {v // p v} F := by
  classical
  let cut : Finset (Fin (d + 2)) := Finset.univ.filter (fun i => i.succ ∈ t.cut)
  let left : Tensor (d + 2) {v // p v} F :=
    fun x => l (fun w => t.left (Fin.cons w (fun i => (x i).val)))
  -- The arbitrary head used to evaluate the right factor can be taken from the input.
  let right : Tensor (d + 2) {v // p v} F :=
    fun x => t.right (Fin.cons (x 0).val (fun i => (x i).val))
  have hn : ∃ i, i ∈ cut := by
    by_contra! h
    apply ht
    ext j
    cases j using Fin.cases with
    | zero => simpa using t.first_mem
    | succ i => simpa [cut] using h i
  have ho : ∃ i, i ∉ cut := by
    obtain ⟨j, hj⟩ := t.other
    cases j using Fin.cases with
    | zero => exact (hj t.first_mem).elim
    | succ i => exact ⟨i, by simpa [cut] using hj⟩
  have hl : DependsOn cut left := by
    intro x y h
    apply congrArg l
    funext w
    apply t.left_dep
    intro j hj
    cases j using Fin.cases with
    | zero => rfl
    | succ i => exact congrArg Subtype.val (h i (by simpa [cut] using hj))
  have hr : DependsOn cutᶜ right := by
    intro x y h
    apply t.right_dep
    intro j hj
    cases j using Fin.cases with
    | zero => exact ((Finset.mem_compl.mp hj) t.first_mem).elim
    | succ i => exact congrArg Subtype.val (h i (by simpa [cut] using hj))
  exact if h : 0 ∈ cut then ⟨cut, h, ho, left, right, hl, hr⟩
    else ⟨cutᶜ, Finset.mem_compl.mpr h,
      by simpa using hn, right, left, hr, by simpa using hl⟩

private theorem contractTerm_eval {d : ℕ} {V F : Type*} [Field F] (p : V → Prop)
    (l : (V → F) →ₗ[F] F) (t : CutTerm (d + 2) V F) (ht : t.cut ≠ {0})
    (x : Fin (d + 2) → {v // p v}) :
    (contractTerm p l t ht).eval x = l (fun w => t.eval (Fin.cons w (fun i => (x i).val))) := by
  classical
  let y := fun i => (x i).val
  have hr (w : V) : t.right (Fin.cons w y) = t.right (Fin.cons (y 0) y) := by
    apply t.right_dep
    intro j hj
    cases j using Fin.cases with
    | zero => exact ((Finset.mem_compl.mp hj) t.first_mem).elim
    | succ i => rfl
  have he : l (fun w => t.eval (Fin.cons w y)) =
      l (fun w => t.left (Fin.cons w y)) * t.right (Fin.cons (y 0) y) := by
    simp only [CutTerm.eval, hr]
    rw [show (fun w => t.left (Fin.cons w y) * t.right (Fin.cons (y 0) y)) =
      t.right (Fin.cons (y 0) y) • (fun w => t.left (Fin.cons w y)) from
        funext fun w => mul_comm _ _]
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [he]
  unfold contractTerm
  dsimp only
  split <;> simp [CutTerm.eval, y, mul_comm]

private theorem cutSingleton_contract_zero {d : ℕ} {V F : Type*} [Field F]
    (l : (V → F) →ₗ[F] F) (t : CutTerm (d + 2) V F) (ht : t.cut = {0})
    (hl : l (fun w => t.left (fun _ => w)) = 0) (y : Fin (d + 2) → V) :
    l (fun w => t.eval (Fin.cons w y)) = 0 := by
  have ha (w : V) : t.left (Fin.cons w y) = t.left (fun _ => w) := by
    apply t.left_dep
    simp [ht]
  have hb (w : V) : t.right (Fin.cons w y) = t.right (Fin.cons (y 0) y) := by
    apply t.right_dep
    intro j hj
    cases j using Fin.cases with
    | zero => simp [ht] at hj
    | succ i => rfl
  simp only [CutTerm.eval, ha, hb]
  rw [show (fun w => t.left (fun _ => w) * t.right (Fin.cons (y 0) y)) =
    t.right (Fin.cons (y 0) y) • (fun w => t.left (fun _ => w)) from
    funext fun w => mul_comm _ _, map_smul, hl, smul_zero]

private theorem exists_fittingMatrix_of_decomp {F : Type*} [Field F] (d : ℕ)
    {V I : Type*} [Fintype V] [Fintype I] (hF : EnoughScalars F (Fintype.card V))
    {G : SimpleGraph V} {T : Tensor (d + 2) V F} (hT : CliqueFits G T)
    {terms : I → CutTerm (d + 1) V F} (h : Decomposes T terms) :
    ∃ A : Matrix V V F, MatrixFits G A ∧ A.rank ≤ Fintype.card I := by
  classical
  induction d generalizing V I with
  | zero => exact ⟨diagonalRows T, diagonalRows_fits hT, base_matrixRank h⟩
  | succ d IH =>
    let single (i : I) : Prop := (terms i).cut = {0}
    let z (i : {i // single i}) : V → F := fun w => (terms i).left (fun _ => w)
    let U := Submodule.span F (Set.range z)
    let D := diagonalRows T
    let p (v : V) : Prop := D v ∉ U
    let A := {v // p v}
    let B := {v // ¬ p v}
    obtain ⟨l, hlU, hlp⟩ := exists_annihilator_avoiding hF U D
    let TB : Matrix B B F := D.submatrix Subtype.val Subtype.val
    have hTB : MatrixFits (G.comap (Subtype.val : B → V)) TB := by
      have hf := diagonalRows_fits hT
      exact ⟨fun v => hf.1 v.val, fun v w hw hbad =>
        hf.2 v.val w.val (fun e => hw (Subtype.ext e)) hbad⟩
    let restrict : (V → F) →ₗ[F] (B → F) := LinearMap.funLeft F F Subtype.val
    have hTB_rank : TB.rank ≤ Fintype.card {i // single i} := by
      apply matrixRank_rows_in_span TB (fun i => restrict (z i))
      intro v
      have hv : D v.val ∈ U := Classical.not_not.mp v.property
      have he : Submodule.map restrict U =
          Submodule.span F (Set.range (fun i => restrict (z i))) := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      exact he ▸ Submodule.mem_map_of_mem hv
    let TC : Tensor (d + 2) A F := fun x => l (fun w => T (Fin.cons w (fun i => (x i).val)))
    have hTC : CliqueFits (G.comap (Subtype.val : A → V)) TC := by
      refine ⟨fun v => hlp v.val v.property, ?_⟩
      intro x hn i j
      by_contra! hbad
      apply hn
      exact contract_apply l _ (fun w => by
        by_contra hw
        exact (hT.2 _ hw i.succ j.succ).elim (fun e => hbad.1 (Subtype.ext e)) hbad.2)
    let remain (i : {i // ¬ single i}) := contractTerm p l (terms i) i.property
    have hremain : Decomposes TC remain := by
      intro x
      let y := fun i => (x i).val
      have hsum : (fun w => T (Fin.cons w y)) =
          ∑ i, (fun w => (terms i).eval (Fin.cons w y)) := by
        funext w
        simpa only [Finset.sum_apply] using h (Fin.cons w y)
      change l (fun w => T (Fin.cons w y)) = _
      rw [hsum, map_sum]
      rw [← Fintype.sum_subtype_add_sum_subtype single]
      have hz (i : {i // single i}) :
          l (fun w => (terms i).eval (Fin.cons w y)) = 0 := by
        apply cutSingleton_contract_zero l (terms i) i.property _ y
        exact hlU (Submodule.subset_span (Set.mem_range_self i))
      rw [Finset.sum_eq_zero (fun i _ => hz i), zero_add]
      exact Finset.sum_congr rfl (fun i _ => (contractTerm_eval p l (terms i) i.property x).symm)
    have hFA : EnoughScalars F (Fintype.card A) := fun s hs =>
      hF s (hs.trans (Fintype.card_le_of_injective _ Subtype.val_injective))
    obtain ⟨TA, hTA, hrankA⟩ := IH hFA hTC hremain
    obtain ⟨C, hrank, ha, hb, hc⟩ := matrixRank_glue p TA TB
    refine ⟨C, ⟨?_, ?_⟩, ?_⟩
    · intro v
      by_cases hv : p v
      · rw [ha v v hv hv]
        exact hTA.1 _
      · rw [hb v v hv hv]
        exact hTB.1 _
    · intro v w hw hbad
      by_cases hv : p v <;> by_cases hww : p w
      · rw [ha v w hv hww]
        exact hTA.2 _ _ (fun e => hw (congrArg Subtype.val e)) hbad
      · exact hc v w (by simp [hv, hww])
      · exact hc v w (by simp [hv, hww])
      · rw [hb v w hv hww]
        exact hTB.2 _ _ (fun e => hw (congrArg Subtype.val e)) hbad
    · apply hrank.trans ((Nat.add_le_add hrankA hTB_rank).trans_eq ?_)
      rw [add_comm]
      exact Fintype.card_sum.symm.trans
        (Fintype.card_congr (Equiv.sumCompl single))

theorem minrank_le_partitionRank {V F : Type*} [Fintype V] [Field F] {d : ℕ}
    {G : SimpleGraph V} {T : Tensor (d + 2) V F}
    (hF : EnoughScalars F (Fintype.card V)) (hT : CliqueFits G T) :
    haemersMinrank F G ≤ partitionRank T := by
  obtain ⟨terms, ht⟩ := hasPartitionDecomp_partitionRank T
  obtain ⟨A, hA, hrank⟩ := exists_fittingMatrix_of_decomp d hF hT ht
  simpa using (minrank_le_matrixRank hA).trans hrank

noncomputable def minFittingRank {V F : Type*} [Fintype V] [Field F] {d : ℕ}
    (G : SimpleGraph V) (rank : Tensor (d + 2) V F → ℕ) : ℕ :=
  sInf {r | ∃ T, CliqueFits G T ∧ rank T = r}

theorem minFittingRanks_eq_minrank {V F : Type*} [Fintype V] [Field F] (G : SimpleGraph V)
    (d : ℕ) (hF : EnoughScalars F (Fintype.card V)) :
    minFittingRank G (partitionRank (d := d) (F := F)) = haemersMinrank F G ∧
    minFittingRank G (sliceRank (d := d) (F := F)) = haemersMinrank F G := by
  obtain ⟨A, hA, hr⟩ := matrixFits_minrank (F := F) G
  have hf := cliqueFits_matrixLift hA d
  have hs := (sliceRank_matrixLift_le A d).trans_eq hr
  have hp := partitionRank_le_sliceRank (matrixLift d A)
  constructor
  · apply le_antisymm
    · exact (Nat.sInf_le (s := {r | ∃ T, CliqueFits G T ∧ partitionRank (d := d) T = r})
        ⟨_, hf, rfl⟩).trans (hp.trans hs)
    · apply le_csInf (s := {r | ∃ T, CliqueFits G T ∧ partitionRank (d := d) T = r})
        ⟨_, _, hf, rfl⟩
      rintro _ ⟨T, hT, rfl⟩
      exact minrank_le_partitionRank hF hT
  · apply le_antisymm
    · exact (Nat.sInf_le (s := {r | ∃ T, CliqueFits G T ∧ sliceRank (d := d) T = r})
        ⟨_, hf, rfl⟩).trans hs
    · apply le_csInf (s := {r | ∃ T, CliqueFits G T ∧ sliceRank (d := d) T = r})
        ⟨_, _, hf, rfl⟩
      rintro _ ⟨T, hT, rfl⟩
      exact (minrank_le_partitionRank hF hT).trans (partitionRank_le_sliceRank T)

end InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier
