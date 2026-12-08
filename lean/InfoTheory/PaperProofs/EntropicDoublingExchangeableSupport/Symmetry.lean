import InfoTheory.PaperProofs.EntropicDoublingExchangeableSupport.Projection
import Mathlib.Tactic.FinCases

/-! Exact invariant-subspace searches for permutations within blocks. -/

namespace InfoTheory.PaperProofs.EntropicDoublingExchangeable

open scoped BigOperators Classical
open Finset

variable {n b : ℕ}

noncomputable def permute (e : Equiv.Perm (Fin n)) : Word n ≃ₗ[ZMod 2] Word n :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e

@[simp] lemma permute_apply (e : Equiv.Perm (Fin n)) (x : Word n) (i : Fin n) :
    permute e x i = x (e i) := rfl

def BlockExchangeable (P : ProbDist (Word n)) (block : Fin n → Fin b) : Prop :=
  ∀ e : Equiv.Perm (Fin n), (∀ i, block (e i) = block i) → P.map (permute e) = P

def Exchangeable (P : ProbDist (Word n)) : Prop :=
  ∀ e : Equiv.Perm (Fin n), P.map (permute e) = P

private def BlockInvariant (W : Space n) (block : Fin n → Fin b) : Prop :=
  ∀ e : Equiv.Perm (Fin n), (∀ i, block (e i) = block i) → W.map (permute e).toLinearMap = W

private lemma swap_preserves {block : Fin n → Fin b} {i j : Fin n} (h : block i = block j) :
    ∀ k, block (Equiv.swap i j k) = block k := by
  intro k
  by_cases hi : k = i
  · simp [hi, h]
  by_cases hj : k = j
  · simp [hj, h]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

private def pairWord (i j : Fin n) : Word n := Pi.single i 1 + Pi.single j 1

private lemma pairWord_swap (i j a c : Fin n) :
    permute (Equiv.swap a c) (pairWord i j) =
      pairWord (Equiv.swap a c i) (Equiv.swap a c j) := by
  classical
  ext k
  simp only [permute_apply, pairWord, Pi.add_apply, Pi.single_apply]
  have h (s : Fin n) : (Equiv.swap a c k = s) = (k = Equiv.swap a c s) := by
    exact propext ((Equiv.swap a c).eq_symm_apply.symm.trans (by rw [Equiv.symm_swap]))
  simp only [h]

private theorem swap_diff (x : Word n) (i j : Fin n) :
    x + permute (Equiv.swap i j) x = (x i + x j) • pairWord i j := by
  classical
  by_cases hij : i = j
  · subst j
    simp [pairWord, ZModModule.add_self, permute, LinearEquiv.funCongrLeft]
  ext k
  by_cases hi : k = i
  · subst k
    simp [hij, pairWord, Pi.smul_apply, Pi.add_apply]
  by_cases hj : k = j
  · subst k
    simp [hij, pairWord, Pi.smul_apply, Pi.add_apply, add_comm]
  simp [pairWord, Pi.smul_apply, Pi.add_apply, hi, hj,
    Equiv.swap_apply_of_ne_of_ne hi hj, ZModModule.add_self]

private lemma add_eq_one_of_ne {x y : ZMod 2} (h : x ≠ y) : x + y = 1 := by
  fin_cases x <;> fin_cases y <;> first | exact (h rfl).elim | decide

private lemma BlockInvariant.swap_mem {W : Space n} {block : Fin n → Fin b}
    (hW : BlockInvariant W block) {x : Word n} (hx : x ∈ W) {i j : Fin n}
    (hij : block i = block j) : permute (Equiv.swap i j) x ∈ W := by
  rw [← hW _ (swap_preserves hij)]
  exact ⟨x, hx, rfl⟩

private lemma BlockInvariant.pairWord_mem {W : Space n} {block : Fin n → Fin b}
    (hW : BlockInvariant W block) {i j : Fin n} {x : Word n} (hx : x ∈ W)
    (hij : block i = block j) (hd : x i ≠ x j) {u v : Fin n}
    (hu : block u = block i) (hv : block v = block i) :
    pairWord u v ∈ W := by
  have hs := W.add_mem hx (hW.swap_mem hx hij)
  rw [swap_diff, add_eq_one_of_ne hd, one_smul] at hs
  have hpair (k : Fin n) (hk : block k = block i) : pairWord i k ∈ W := by
    by_cases hki : k = i
    · simp [hki, pairWord, ZModModule.add_self]
    have h := hW.swap_mem hs (hij.symm.trans hk.symm)
    rwa [pairWord_swap, Equiv.swap_apply_of_ne_of_ne (fun h => hd (congrArg x h)) (Ne.symm hki),
      Equiv.swap_apply_left] at h
  have h := W.add_mem (hpair u hu) (hpair v hv)
  have he : pairWord i u + pairWord i v = pairWord u v := by
    unfold pairWord
    rw [add_add_add_comm, ZModModule.add_self, zero_add]
  rwa [he] at h

/-- Block coordinates that are unrestricted on active blocks and constant on the others. -/
noncomputable def blockUpper (block : Fin n → Fin b) (active : Set (Fin b)) : Space n :=
  ⨅ (p : {p : Fin n × Fin n // block p.1 = block p.2 ∧ block p.1 ∉ active}),
    LinearMap.ker ((LinearMap.proj p.1.1 : Word n →ₗ[ZMod 2] ZMod 2) - LinearMap.proj p.1.2)

theorem mem_blockUpper {block : Fin n → Fin b} {active : Set (Fin b)} {x : Word n} :
    x ∈ blockUpper block active ↔
      ∀ i j, block i = block j → block i ∉ active → x i = x j := by
  simp only [blockUpper, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.proj_apply, sub_eq_zero]
  exact ⟨fun h i j he ha => h ⟨(i, j), he, ha⟩, fun h p => h _ _ p.property.1 p.property.2⟩

/-- The sum of the even-weight subspaces supported on the active blocks. -/
noncomputable def blockLower (block : Fin n → Fin b) (active : Set (Fin b)) : Space n :=
  Submodule.span (ZMod 2) {x | ∃ i j, block i = block j ∧ block i ∈ active ∧ x = pairWord i j}

private theorem pairWord_mem_lower (block : Fin n → Fin b) (active : Set (Fin b)) {i j : Fin n}
    (hij : block i = block j) (hi : block i ∈ active) : pairWord i j ∈ blockLower block active :=
  Submodule.subset_span ⟨i, j, hij, hi, rfl⟩

theorem blockLower_le_upper (block : Fin n → Fin b) (active : Set (Fin b)) :
    blockLower block active ≤ blockUpper block active := by
  classical
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, j, hij, hi, rfl⟩
  change pairWord i j ∈ blockUpper block active
  rw [mem_blockUpper]
  intro u v huv hu
  have hiu : i ≠ u := fun he => hu (he ▸ hi)
  have hiv : i ≠ v := fun he => hu (huv.symm ▸ he ▸ hi)
  have hj : block j ∈ active := hij ▸ hi
  have hju : j ≠ u := fun he => hu (he ▸ hj)
  have hjv : j ≠ v := fun he => hu (huv.symm ▸ he ▸ hj)
  simp [pairWord, hiu, hiv, hju, hjv]

/-- A block-invariant subspace belongs to one of the intervals indexed by subsets of blocks. -/
theorem blockInvariant_mem_interval (block : Fin n → Fin b) (W : Space n)
    (hW : BlockInvariant W block) :
    ∃ active : Set (Fin b), blockLower block active ≤ W ∧ W ≤ blockUpper block active := by
  let active : Set (Fin b) :=
    {j | ∃ x ∈ W, ∃ a c, block a = j ∧ block c = j ∧ x a ≠ x c}
  refine ⟨active, Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨i, j, hij, hi, rfl⟩
    obtain ⟨x, hx, a, c, ha, hc, hd⟩ := hi
    exact hW.pairWord_mem hx (ha.trans hc.symm) hd ha.symm (hij.symm.trans ha.symm)
  · intro x hx
    exact mem_blockUpper.mpr fun i j hij hi => by
      by_contra h
      exact hi ⟨x, hx, i, j, rfl, hij.symm, h⟩

/-- At least one nearest subspace lies in the indicated union of intervals. -/
theorem blockExchangeable_minimizer (P : ProbDist (Word n)) (block : Fin n → Fin b)
    (hP : BlockExchangeable P block) :
    ∃ (active : Set (Fin b)) (W : Space n), IsMinimizer P W ∧
      blockLower block active ≤ W ∧ W ≤ blockUpper block active := by
  obtain ⟨L, _, hL, _⟩ := minimizers_extremal P
  obtain ⟨active, hlo, hup⟩ := blockInvariant_mem_interval block L
    (fun e he => extremal_minimizers_invariant P _ (hP e he) _ (Or.inl hL))
  exact ⟨active, L, hL.1, hlo, hup⟩

private noncomputable def blockParity (block : Fin n → Fin b) (j : Fin b) :
    Word n →ₗ[ZMod 2] ZMod 2 :=
  ∑ i ∈ univ.filter (fun i => block i = j), LinearMap.proj i

private lemma blockParity_apply (block : Fin n → Fin b) (j : Fin b) (x : Word n) :
    blockParity block j x = ∑ i ∈ univ.filter (fun i => block i = j), x i := by
  simp [blockParity, LinearMap.sum_apply]

private theorem blockParity_single (block : Fin n → Fin b) (j : Fin b) (i : Fin n)
    (c : ZMod 2) : blockParity block j (Pi.single i c) = if block i = j then c else 0 := by
  rw [blockParity_apply]
  simp [Pi.single_apply]

private theorem blockParity_pair (block : Fin n → Fin b) (j : Fin b) {u v : Fin n}
    (h : block u = block v) : blockParity block j (pairWord u v) = 0 := by
  rw [pairWord, map_add, blockParity_single, blockParity_single, h, ZModModule.add_self]

private theorem blockUpper_lift_constant {block : Fin n → Fin b} (active : Set (Fin b))
    (rep : Fin b → Fin n) (y : Fin b → ZMod 2) :
    (fun i => if block i ∈ active then (Pi.single (rep (block i)) (y (block i)) : Word n) i
      else y (block i)) ∈ blockUpper block active := by
  refine mem_blockUpper.mpr fun i j hij hi => ?_
  simp [hij, show block j ∉ active from hij ▸ hi]

/-- Each of the search intervals has a quotient with one binary coordinate per block. -/
theorem blockInterval_quotient (block : Fin n → Fin b) (hb : Function.Surjective block)
    (active : Set (Fin b)) :
    Nonempty (((blockUpper block active) ⧸
      (blockLower block active).comap (blockUpper block active).subtype) ≃ₗ[ZMod 2] Word b) := by
  let rep := Function.surjInv hb
  have hr : Function.RightInverse rep block := Function.rightInverse_surjInv hb
  let S := blockUpper block active
  let B := blockLower block active
  let sig : S →ₗ[ZMod 2] Word b := LinearMap.pi fun j =>
    (if j ∈ active then blockParity block j else LinearMap.proj (rep j)).comp S.subtype
  have hs (x : S) (j : Fin b) : sig x j =
      if j ∈ active then blockParity block j x else x.val (rep j) := by
    simp only [sig, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.subtype_apply]
    split_ifs <;> rfl
  have hsurj : Function.Surjective sig := by
    intro y
    let x : Word n := fun i =>
      if block i ∈ active then (Pi.single (rep (block i)) (y (block i)) : Word n) i else y (block i)
    refine ⟨⟨x, blockUpper_lift_constant active rep y⟩, ?_⟩
    funext j
    rw [hs]
    by_cases hj : j ∈ active
    · rw [ite_eq_left hj, blockParity_apply]
      have he (i : Fin n) (hi : i ∈ Finset.univ.filter (fun i => block i = j)) :
          x i = (Pi.single (rep j) (y j) : Word n) i := by
        have h := (Finset.mem_filter.mp hi).2
        simp [x, h, hj]
      rw [Finset.sum_congr rfl he, ← blockParity_apply, blockParity_single, hr j, ite_eq_left rfl]
    · simp [x, hj, hr j]
  have hker : LinearMap.ker sig = B.comap S.subtype := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · intro hx
      have hinact (i : Fin n) (hi : block i ∉ active) : x.val i = 0 := by
        have hz := congrFun hx (block i)
        rw [hs, ite_eq_right hi] at hz
        rw [mem_blockUpper.mp x.property i (rep (block i)) (hr (block i)).symm hi]
        exact hz
      have hpar (j : Fin b) : blockParity block j x = 0 := by
        by_cases hj : j ∈ active
        · simpa [hs, hj] using congrFun hx j
        · rw [blockParity_apply]
          exact Finset.sum_eq_zero fun i hi => hinact i ((Finset.mem_filter.mp hi).2 ▸ hj)
      have hp : ∑ i, (x.val i) • pairWord i (rep (block i)) ∈ B := by
        refine B.sum_mem fun i _ => ?_
        by_cases hi : block i ∈ active
        · exact B.smul_mem _ (pairWord_mem_lower block active (hr (block i)).symm hi)
        · simp [hinact i hi]
      have hrep : (∑ i, (x.val i) • Pi.single (rep (block i)) (1 : ZMod 2)) = (0 : Word n) := by
        rw [← Finset.sum_fiberwise (s := Finset.univ) (g := block)]
        refine Finset.sum_eq_zero fun j _ => ?_
        have he (i : Fin n) (hi : i ∈ Finset.univ.filter (fun i => block i = j)) :
            (x.val i) • Pi.single (rep (block i)) (1 : ZMod 2) =
              (x.val i) • Pi.single (rep j) (1 : ZMod 2) := by
          rw [(Finset.mem_filter.mp hi).2]
        rw [Finset.sum_congr rfl he, ← Finset.sum_smul, ← blockParity_apply, hpar, zero_smul]
      have hxsum : (∑ i, (x.val i) • Pi.single i (1 : ZMod 2)) = x.val := by
        simpa [Pi.basisFun_apply] using (Pi.basisFun (ZMod 2) (Fin n)).sum_repr x.val
      simp only [pairWord, smul_add, Finset.sum_add_distrib, hrep, hxsum, add_zero] at hp
      exact hp
    · intro hx
      funext j
      rw [hs]
      by_cases hj : j ∈ active
      · rw [ite_eq_left hj]
        have h : B ≤ LinearMap.ker (blockParity block j) := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨u, v, huv, -, rfl⟩
          exact blockParity_pair block j huv
        exact h hx
      · rw [ite_eq_right hj]
        have h : B ≤ LinearMap.ker (LinearMap.proj (rep j)) := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨u, v, huv, hu, rfl⟩
          have hv : block v ∈ active := huv ▸ hu
          have hne (i : Fin n) (hi : block i ∈ active) : i ≠ rep j :=
            fun e => by rw [e, hr j] at hi; exact hj hi
          change (pairWord u v) (rep j) = 0
          simp [pairWord, hne u hu, hne v hv]
        exact h hx
  exact ⟨hker ▸ sig.quotKerEquivOfSurjective hsurj⟩

/-- The repetition line, including the zero-dimensional convention. -/
noncomputable def repetition (n : ℕ) : Space n :=
  blockUpper (fun _ => (0 : Fin 1)) ∅

/-- The even-weight hyperplane. -/
noncomputable def evenWeight (n : ℕ) : Space n :=
  LinearMap.ker (blockParity (fun _ => (0 : Fin 1)) 0)

/-- A permutation-invariant law attains its minimum among the zero, repetition,
even-weight and full subspaces. -/
theorem exchangeable_minimizer (P : ProbDist (Word n)) (hP : Exchangeable P) :
    ∃ W, IsMinimizer P W ∧ (W = ⊥ ∨ W = repetition n ∨ W = evenWeight n ∨ W = ⊤) := by
  let block : Fin n → Fin 1 := fun _ => 0
  obtain ⟨active, W, hW, hlo, hup⟩ :=
    blockExchangeable_minimizer P block (fun e _ => hP e)
  refine ⟨W, hW, ?_⟩
  by_cases hn : n = 0
  · subst n
    exact Or.inl (Subsingleton.elim _ _)
  have hb : Function.Surjective block := by
    intro j
    exact ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Subsingleton.elim _ _⟩
  obtain ⟨E⟩ := blockInterval_quotient block hb active
  have hdim := E.finrank_eq
  simp at hdim
  have hin : blockLower block active ≤ blockUpper block active := hlo.trans hup
  have hWdim : Module.finrank (ZMod 2) (blockUpper block active) =
      Module.finrank (ZMod 2) (blockLower block active) + 1 := by
    have h := Submodule.finrank_quotient_add_finrank
      ((blockLower block active).comap (blockUpper block active).subtype)
    rw [hdim] at h
    have he := (Submodule.comapSubtypeEquivOfLe hin).finrank_eq
    rw [he] at h
    omega
  have heq : W = blockLower block active ∨ W = blockUpper block active := by
    have h1 := Submodule.finrank_mono hlo
    have h2 := Submodule.finrank_mono hup
    rcases (show Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) (blockLower block active) ∨
      Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) (blockUpper block active) by omega) with h | h
    · exact Or.inl (Submodule.eq_of_le_of_finrank_eq hlo h.symm).symm
    · exact Or.inr (Submodule.eq_of_le_of_finrank_eq hup h)
  by_cases ha : (0 : Fin 1) ∈ active
  · have htop : blockUpper block active = ⊤ := by
      ext x
      simp [mem_blockUpper, block, ha]
    have hev : blockLower block active = evenWeight n := by
      apply Submodule.eq_of_le_of_finrank_eq
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, j, hij, -, rfl⟩
        exact blockParity_pair block 0 hij
      · have hd := (evenWeight n).finrank_quotient_add_finrank
        have hs : Function.Surjective (blockParity block 0) := by
          intro y
          obtain ⟨i, -⟩ := hb 0
          exact ⟨Pi.single i y, by simp [blockParity_single, block]⟩
        have hq := (LinearMap.quotKerEquivOfSurjective (blockParity block 0) hs).finrank_eq
        change Module.finrank (ZMod 2) (Word n ⧸ evenWeight n) = _ at hq
        simp [hq] at hd
        rw [htop, finrank_top] at hWdim
        simp at hWdim
        omega
    rw [htop, hev] at heq
    exact Or.inr (Or.inr heq)
  · have hbot : blockLower block active = ⊥ := by
      unfold blockLower
      rw [show {x : Word n | ∃ i j, block i = block j ∧ block i ∈ active ∧
          x = pairWord i j} = ∅ by ext x; simp [block, ha], Submodule.span_empty]
    have hr : active = ∅ := by
      ext j
      have h : j = 0 := Subsingleton.elim _ _
      simp [h, ha]
    rw [hbot, hr] at heq
    exact heq.elim Or.inl (fun h => Or.inr (Or.inl h))

-- Check the axiom dependencies of the exported results.
run_cmd do
  for result in #[
      ``permute,
      ``BlockExchangeable,
      ``Exchangeable,
      ``blockUpper,
      ``mem_blockUpper,
      ``blockLower,
      ``blockLower_le_upper,
      ``blockInvariant_mem_interval,
      ``blockExchangeable_minimizer,
      ``blockInterval_quotient,
      ``repetition,
      ``evenWeight,
      ``exchangeable_minimizer] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropicDoublingExchangeable
