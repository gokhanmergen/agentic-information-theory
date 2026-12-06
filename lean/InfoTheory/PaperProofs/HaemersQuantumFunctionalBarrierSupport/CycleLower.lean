import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.Fractional

/-! Bukh–Cox's odd-cycle lower bound via overlapping adjacent block subspaces. -/

namespace InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier

open WitsenhausenForestSubadditivity (haemersMinrank)
open InfoTheory
open scoped BigOperators

private def Separated {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ ¬ G.Adj u v

private theorem separated_symm {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : Separated G u v) : Separated G v u :=
  ⟨h.1.symm, fun ha => h.2 ha.symm⟩

private structure BlockRep {V : Type*} (G : SimpleGraph V) (F E : Type*) [Field F]
    [AddCommGroup E] [Module F E] (b : ℕ) where
  put : V → (Fin b → F) →ₗ[F] E
  get : V → E →ₗ[F] (Fin b → F)
  same : ∀ v x, get v (put v x) = x
  apart : ∀ {u v}, Separated G u v → ∀ x, get u (put v x) = 0

private theorem fractionalFactors {V F : Type*} [Fintype V] [Field F] {b : ℕ}
    {G : SimpleGraph V} {M : Matrix (V × Fin b) (V × Fin b) F}
    (hM : FractionalFits G M) :
    Nonempty (BlockRep G F (Fin M.rank → F) b) := by
  classical
  obtain ⟨L, R, he⟩ := matrix_rank_factor M
  let l (v : V) := (L.submatrix (fun i => (v, i)) id).mulVecLin
  let r (v : V) := (R.submatrix id (fun i => (v, i))).mulVecLin
  have hcomp (u v : V) : (l u).comp (r v) = (matrixBlock M u v).mulVecLin := by
    change (Matrix.toLin' _).comp (Matrix.toLin' _) = Matrix.toLin' _
    rw [← Matrix.toLin'_mul]
    congr 1
    change L.submatrix (fun i => (u, i)) (Equiv.refl _) *
      R.submatrix (Equiv.refl _) (fun i => (v, i)) = _
    rw [Matrix.submatrix_mul_equiv, he]
    rfl
  refine ⟨⟨r, l, fun v x => ?_, fun {u v} h x => ?_⟩⟩
  · change ((l v).comp (r v)) x = x
    rw [hcomp, hM.1]
    simp
  · change ((l u).comp (r v)) x = 0
    rw [hcomp, hM.2 u v h.1 h.2]
    simp

section Subspaces

variable {V F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
variable {G : SimpleGraph V} {b : ℕ}

private def blockSpace (B : BlockRep G F E b) (v : V) : Submodule F E :=
  LinearMap.range (B.put v)

omit [FiniteDimensional F E] in
private theorem finrank_blockSpace (B : BlockRep G F E b) (v : V) :
    Module.finrank F (blockSpace B v) = b := by
  rw [blockSpace, LinearMap.finrank_range_of_inj
    (Function.LeftInverse.injective (B.same v))]
  simp

omit [FiniteDimensional F E] in
private theorem blockSpace_le_ker (B : BlockRep G F E b) {u v : V}
    (h : Separated G u v) : blockSpace B v ≤ (B.get u).ker := by
  rintro _ ⟨x, rfl⟩
  exact B.apart h x

omit [FiniteDimensional F E] in
private theorem get_injective_on_block (B : BlockRep G F E b) {v : V} {x : E}
    (hx : x ∈ blockSpace B v) (h0 : B.get v x = 0) : x = 0 := by
  obtain ⟨z, rfl⟩ := hx
  rw [B.same v] at h0
  rw [h0, map_zero]

private theorem blockSpace_disjoint (B : BlockRep G F E b) {u v : V}
    (h : Separated G u v) : Disjoint (blockSpace B u) (blockSpace B v) := by
  rw [Submodule.disjoint_def]
  exact fun _ hu hv => get_injective_on_block B hu ((blockSpace_le_ker B h) hv)

private theorem edgeSpace_finrank_add_le (B : BlockRep G F E b) {I : Type*} [Fintype I]
    (u v : V) (a : I → V)
    (hu : ∀ i, Separated G (a i) u) (hv : ∀ i, Separated G (a i) v)
    (ha : ∀ i j, i ≠ j → Separated G (a i) (a j)) :
    Module.finrank F (blockSpace B u ⊔ blockSpace B v : Submodule F E) +
      Fintype.card I * b ≤ Module.finrank F E := by
  classical
  let S := blockSpace B u ⊔ blockSpace B v
  let T := I → Fin b → F
  let combine : (S × T) →ₗ[F] E :=
    { toFun := fun p => p.1.val + ∑ i, B.put (a i) (p.2 i)
      map_add' := by
        intro p q
        change (p.1.val + q.1.val) + (∑ i, B.put (a i) (p.2 i + q.2 i)) = _
        simp only [map_add, Finset.sum_add_distrib]
        abel
      map_smul' := by
        intro c p
        change c • p.1.val + (∑ i, B.put (a i) (c • p.2 i)) = _
        simp only [map_smul, Finset.smul_sum, smul_add, RingHom.id_apply] }
  have hget (p : S × T) (i : I) : B.get (a i) (combine p) = p.2 i := by
    have hS : S ≤ (B.get (a i)).ker :=
      sup_le (blockSpace_le_ker B (hu i)) (blockSpace_le_ker B (hv i))
    change B.get (a i) (p.1.val + ∑ j, B.put (a j) (p.2 j)) = _
    rw [map_add, show B.get (a i) p.1.val = 0 from hS p.1.property, zero_add, map_sum,
      Finset.sum_eq_single i]
    · exact B.same _ _
    · exact fun j _ hj => B.apart (ha i j hj.symm) _
    · simp
  have hinj : Function.Injective combine := by
    intro p q he
    have hq : p.2 = q.2 := funext fun i => by
      simpa only [hget] using congrArg (B.get (a i)) he
    apply Prod.ext _ hq
    apply Subtype.ext
    change p.1.val + (∑ j, B.put (a j) (p.2 j)) =
      q.1.val + (∑ j, B.put (a j) (q.2 j)) at he
    rw [hq] at he
    exact add_right_cancel he
  have hf := combine.finrank_le_finrank_of_injective hinj
  have hT : Module.finrank F T = Fintype.card I * b := by
    change Module.finrank F (I → Fin b → F) = _
    rw [Module.finrank_pi_fintype]
    simp
  rwa [Module.finrank_prod, hT] at hf

private theorem edge_intersection_lower (B : BlockRep G F E b) {I : Type*} [Fintype I]
    (u v : V) (a : I → V)
    (hu : ∀ i, Separated G (a i) u) (hv : ∀ i, Separated G (a i) v)
    (ha : ∀ i j, i ≠ j → Separated G (a i) (a j)) :
    (Fintype.card I + 2) * b ≤ Module.finrank F E +
      Module.finrank F (blockSpace B u ⊓ blockSpace B v : Submodule F E) := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq (blockSpace B u) (blockSpace B v)
  rw [finrank_blockSpace, finrank_blockSpace] at he
  have h := edgeSpace_finrank_add_le B u v a hu hv ha
  rw [add_mul, two_mul]
  omega

private theorem two_intersections_upper (B : BlockRep G F E b) (u v w : V)
    (h : Separated G v w) :
    Module.finrank F (blockSpace B u ⊓ blockSpace B v : Submodule F E) +
      Module.finrank F (blockSpace B u ⊓ blockSpace B w : Submodule F E) ≤ b := by
  let S := blockSpace B u ⊓ blockSpace B v
  let T := blockSpace B u ⊓ blockSpace B w
  have hd : Disjoint S T := (blockSpace_disjoint B h).mono inf_le_right inf_le_right
  have he := Submodule.finrank_sup_add_finrank_inf_eq S T
  rw [hd.eq_bot, finrank_bot, add_zero] at he
  rw [← he, ← finrank_blockSpace B u]
  exact Submodule.finrank_mono (sup_le inf_le_left inf_le_left)

end Subspaces

private theorem cycle_adj_val {n : ℕ} [NeZero n] (hn : 1 < n)
    {u v : ZMod n} (h : (cycleGraph n).Adj u v) :
    u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val + 1 = n ∧ v.val = 0) ∨ (v.val + 1 = n ∧ u.val = 0) := by
  have step (x y : ZMod n) (he : x - y = 1) :
      y.val + 1 = x.val ∨ (y.val + 1 = n ∧ x.val = 0) := by
    have hxy : x = y + 1 := by linear_combination he
    have hval := congrArg ZMod.val hxy
    rw [ZMod.val_add, ZMod.val_one'' (by omega)] at hval
    have hy := ZMod.val_lt y
    by_cases hs : y.val + 1 < n
    · exact Or.inl (by rw [Nat.mod_eq_of_lt hs] at hval; exact hval.symm)
    · have ht : y.val + 1 = n := by omega
      exact Or.inr ⟨ht, by simpa [ht] using hval⟩
  rcases h.2 with h | h
  · rcases step u v h with ht | ht
    · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr (Or.inr ht))
  · rcases step v u h with ht | ht
    · exact Or.inl ht
    · exact Or.inr (Or.inr (Or.inl ht))

private theorem cycle_separated_neg {n : ℕ} {x y : ZMod n}
    (h : Separated (cycleGraph n) x y) : Separated (cycleGraph n) (-x) (-y) := by
  refine ⟨fun he => h.1 (neg_injective he), fun ha => h.2 ⟨h.1, ?_⟩⟩
  rcases ha.2 with hv | hv
  · exact Or.inr (by linear_combination hv)
  · exact Or.inl (by linear_combination hv)

private theorem oddCycle_block_lower {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (m : ℕ) (hm : 2 ≤ m) {b : ℕ}
    (B : BlockRep (cycleGraph (2 * m + 1)) F E b) :
    (2 * m + 1) * b ≤ 2 * Module.finrank F E := by
  let n := 2 * m + 1
  let : NeZero n := ⟨by omega⟩
  let a (i : Fin (m - 1)) : ZMod n := (2 * i.val + 3 : ℕ)
  have ha (i : Fin (m - 1)) : (a i).val = 2 * i.val + 3 := by
    exact ZMod.val_natCast_of_lt (by have := i.isLt; omega)
  have hs0 (i : Fin (m - 1)) : Separated (cycleGraph n) (a i) 0 := by
    have hv := ha i
    have hi := i.isLt
    refine ⟨fun he => ?_, fun he => ?_⟩
    · have hh := congrArg ZMod.val he
      simp only [hv, ZMod.val_zero] at hh
      omega
    · have hh := cycle_adj_val (by omega) he
      simp only [hv, ZMod.val_zero] at hh
      omega
  have h1 : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
  have hs1 (i : Fin (m - 1)) : Separated (cycleGraph n) (a i) 1 := by
    have hv := ha i
    have hi := i.isLt
    refine ⟨fun he => ?_, fun he => ?_⟩
    · have hh := congrArg ZMod.val he
      omega
    · have hh := cycle_adj_val (by omega) he
      omega
  have hsa (i j : Fin (m - 1)) (hne : i ≠ j) :
      Separated (cycleGraph n) (a i) (a j) := by
    have hi := i.isLt
    have hj := j.isLt
    have hval : i.val ≠ j.val := fun he => hne (Fin.ext he)
    have hva := ha i
    have hvb := ha j
    refine ⟨fun he => ?_, fun he => ?_⟩
    · have hh := congrArg ZMod.val he
      omega
    · have hh := cycle_adj_val (by omega) he
      omega
  have hm1 : (-1 : ZMod n).val = 2 * m := ZMod.val_neg_one _
  have hsep : Separated (cycleGraph n) (1 : ZMod n) (-1) := by
    refine ⟨fun he => ?_, fun he => ?_⟩
    · have hh := congrArg ZMod.val he
      omega
    · have hh := cycle_adj_val (by omega) he
      omega
  have ha0 := edge_intersection_lower B (0 : ZMod n) 1 a hs0 hs1 hsa
  have ha1 := edge_intersection_lower B (0 : ZMod n) (-1) (fun i => -a i)
    (fun i => by simpa using cycle_separated_neg (hs0 i))
    (fun i => cycle_separated_neg (hs1 i))
    (fun i j hne => cycle_separated_neg (hsa i j hne))
  have hsum := two_intersections_upper B (0 : ZMod n) 1 (-1) hsep
  rw [Fintype.card_fin, show m - 1 + 2 = m + 1 by omega, add_mul, one_mul] at ha0 ha1
  rw [show (2 * m + 1) * b = m * b + m * b + b by ring, two_mul]
  omega

theorem fractionalMinrank_oddCycle_ge {F : Type*} [Field F]
    (m : ℕ) (hm : 2 ≤ m) [NeZero (2 * m + 1)] :
    ((2 * m + 1 : ℕ) : ℝ) / 2 ≤ fractionalMinrank F (cycleGraph (2 * m + 1)) := by
  classical
  unfold fractionalMinrank
  let I : Matrix (ZMod (2 * m + 1) × Fin 1) (ZMod (2 * m + 1) × Fin 1) F := 1
  have hI : FractionalFits (cycleGraph (2 * m + 1)) I := by
    refine ⟨fun v => ?_, fun v w hw _ => ?_⟩
    · ext i j
      simp [I, matrixBlock, Matrix.one_apply]
    · ext i j
      simp [I, matrixBlock, hw]
  refine le_csInf ⟨_, 1, I, one_pos, hI, rfl⟩ ?_
  rintro _ ⟨b, M, hb, hM, rfl⟩
  obtain ⟨B⟩ := fractionalFactors hM
  have hr := oddCycle_block_lower m hm B
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
  apply (le_div_iff₀ (by exact_mod_cast hb : 0 < (b : ℝ))).mpr
  have hcast : ((2 * m + 1 : ℕ) : ℝ) * b ≤ 2 * (M.rank : ℝ) := by exact_mod_cast hr
  linarith

end InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier
