import InfoTheory.Solutions.PolarCodeScalingExponentSupport.FrozenRecursion

/-! Reindex the exact tensor observations into observations of the child channel. -/

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open Problems.PolarCodeScalingExponent

private def rowPrefixIndex {ℓ m : ℕ} (a : Fin ℓ) (b : Fin (ℓ ^ m)) :
    ((Fin a.val × Fin (ℓ ^ m)) ⊕ Fin b.val) ≃ Fin (rowMajorIndex ℓ m (a, b)).val :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (by rw [rowMajorIndex_val, Nat.mul_comm a.val, Nat.add_comm])))

private theorem rowPrefixIndex_left {ℓ m : ℕ} (a : Fin ℓ) (b : Fin (ℓ ^ m))
    (i : Fin a.val) (s : Fin (ℓ ^ m)) :
    (rowPrefixIndex a b (Sum.inl (i, s))).val =
      (rowMajorIndex ℓ m (beforeIndex a i, s)).val := rfl

private theorem rowPrefixIndex_right {ℓ m : ℕ} (a : Fin ℓ) (b : Fin (ℓ ^ m))
    (s : Fin b.val) :
    (rowPrefixIndex a b (Sum.inr s)).val =
      (rowMajorIndex ℓ m (a, ⟨s.val, s.isLt.trans b.isLt⟩)).val := by
  change a.val * ℓ ^ m + s.val = s.val + ℓ ^ m * a.val
  ac_rfl

/-- Completing any specified prefix by setting all remaining raw bits to zero. -/
noncomputable def completePrefix {ℓ m : ℕ} (hℓ : 0 < ℓ) (t : Fin (ℓ ^ m))
    (pre : Fin t.val → ZMod 2) : PolarWord ℓ m :=
  fun j => let s := (polarIndexEquiv ℓ m hℓ).symm j
    if h : s.val < t.val then pre ⟨s.val, h⟩ else 0

@[simp]
theorem polarPrefix_completePrefix {ℓ m : ℕ} (hℓ : 0 < ℓ) (t : Fin (ℓ ^ m))
    (pre : Fin t.val → ZMod 2) : polarPrefix hℓ t (completePrefix hℓ t pre) = pre := by
  funext s
  unfold polarPrefix completePrefix
  simp only [← polarIndexEquiv_apply, Equiv.symm_apply_apply, s.isLt, dite_true]

private noncomputable def prefixRowsEquiv {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (a : Fin ℓ) (b : Fin (ℓ ^ m)) :
    (Fin (rowMajorIndex ℓ m (a, b)).val → ZMod 2) ≃
      (Fin a.val → PolarWord ℓ m) × (Fin b.val → ZMod 2) := by
  let e := rowPrefixIndex a b
  let j := polarIndexEquiv ℓ m hℓ
  exact {
    toFun := fun pre =>
      (fun i k => pre (e (Sum.inl (i, j.symm k))), fun s => pre (e (Sum.inr s)))
    invFun := fun parts s =>
      match e.symm s with
      | Sum.inl (i, k) => parts.1 i (j k)
      | Sum.inr t => parts.2 t
    left_inv := by
      intro pre
      funext s
      obtain ⟨s, rfl⟩ := e.surjective s
      rcases s with ⟨i, k⟩ | s <;> simp only [e.symm_apply_apply, j.symm_apply_apply]
    right_inv := by
      intro parts
      apply Prod.ext
      · funext i k
        simp only [e.symm_apply_apply, j.apply_symm_apply]
      · funext s
        simp only [e.symm_apply_apply]
  }

private theorem prefixRowsEquiv_prefix {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (a : Fin ℓ) (b : Fin (ℓ ^ m)) (u : PolarWord ℓ (m + 1)) :
    prefixRowsEquiv hℓ a b (polarPrefix hℓ (rowMajorIndex ℓ m (a, b)) u) =
      ((fun i => tensorWordRows ℓ m u (beforeIndex a i)),
        polarPrefix hℓ b (tensorWordRows ℓ m u a)) := by
  apply Prod.ext
  · funext i j
    obtain ⟨s, rfl⟩ := (polarIndexEquiv ℓ m hℓ).surjective j
    let t := rowMajorIndex ℓ m (a, b)
    have h (s : Fin (ℓ ^ m)) :
        (⟨(rowPrefixIndex a b (Sum.inl (i, s))).val,
            (rowPrefixIndex a b (Sum.inl (i, s))).isLt.trans t.isLt⟩ : Fin (ℓ ^ (m + 1))) =
          rowMajorIndex ℓ m (beforeIndex a i, s) :=
      Fin.ext (rowPrefixIndex_left a b i s)
    change u (polarIdx ℓ (m + 1) hℓ
      ⟨(rowPrefixIndex a b (Sum.inl (i, (polarIndexEquiv ℓ m hℓ).symm
        ((polarIndexEquiv ℓ m hℓ) s)))).val, _⟩) =
          u (Fin.cons (beforeIndex a i) (polarIdx ℓ m hℓ s))
    rw [(polarIndexEquiv ℓ m hℓ).symm_apply_apply, h, polarIdx_rowMajor]
  · funext s
    let t := rowMajorIndex ℓ m (a, b)
    have h : (⟨(rowPrefixIndex a b (Sum.inr s)).val,
      (rowPrefixIndex a b (Sum.inr s)).isLt.trans t.isLt⟩ : Fin (ℓ ^ (m + 1))) =
        rowMajorIndex ℓ m (a, ⟨s.val, s.isLt.trans b.isLt⟩) :=
      Fin.ext (rowPrefixIndex_right a b s)
    change u (polarIdx ℓ (m + 1) hℓ ⟨(rowPrefixIndex a b (Sum.inr s)).val, _⟩) =
      u (Fin.cons a (polarIdx ℓ m hℓ ⟨s.val, s.isLt.trans b.isLt⟩))
    rw [h, polarIdx_rowMajor]

/-- Split the physical output by column and encode the earlier prefix
rows. Each column then contains one observation of the child channel. -/
noncomputable def tensorObservationEquiv {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (hG : IsInvertibleKernel ℓ G)
    (W : FiniteBMS) (a : Fin ℓ) (b : Fin (ℓ ^ m)) :
    (((Fin (m + 1) → Fin ℓ) → W.Output) ×
        (Fin (rowMajorIndex ℓ m (a, b)).val → ZMod 2)) ≃
      (((Fin m → Fin ℓ) → (W.child G a).Output) × (Fin b.val → ZMod 2)) := by
  let r := prefixRowsEquiv hℓ a b
  let e := Equiv.ofBijective (polarEncode ℓ m G) (polarEncode_bijective ℓ m G hG)
  exact {
    toFun := fun o =>
      ((fun j => ((fun k => o.1 (Fin.cons k j)), fun i => e ((r o.2).1 i) j)), (r o.2).2)
    invFun := fun o =>
      ((fun j => (o.1 (Fin.tail j)).1 (j 0)),
        r.symm ((fun i => e.symm (fun j => (o.1 j).2 i)), o.2))
    left_inv := by
      intro o
      apply Prod.ext
      · funext j
        change o.1 (Fin.cons (j 0) (Fin.tail j)) = o.1 j
        rw [Fin.cons_self_tail]
      · change r.symm ((fun i => e.symm (e ((r o.2).1 i))), (r o.2).2) = o.2
        simp only [e.symm_apply_apply, Prod.eta, r.symm_apply_apply]
    right_inv := by
      intro o
      apply Prod.ext
      · funext j
        apply Prod.ext
        · funext k
          let v : Fin (m + 1) → Fin ℓ := Fin.cons k j
          change (o.1 (Fin.tail v)).1 (v 0) = (o.1 j).1 k
          simp [v]
        · funext i
          change e ((r (r.symm ((fun i => e.symm (fun j => (o.1 j).2 i)), o.2))).1 i) j =
            (o.1 j).2 i
          rw [r.apply_symm_apply, e.apply_symm_apply]
      · change (r (r.symm ((fun i => e.symm (fun j => (o.1 j).2 i)), o.2))).2 = o.2
        rw [r.apply_symm_apply]
  }

theorem tensorObservationEquiv_prefix {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (hG : IsInvertibleKernel ℓ G)
    (W : FiniteBMS) (a : Fin ℓ) (b : Fin (ℓ ^ m))
    (y : (Fin (m + 1) → Fin ℓ) → W.Output) (u : PolarWord ℓ (m + 1)) :
    tensorObservationEquiv hℓ G hG W a b (y, polarPrefix hℓ (rowMajorIndex ℓ m (a, b)) u) =
      ((fun j => ((fun k => y (Fin.cons k j)),
          fun i => polarEncode ℓ m G (tensorWordRows ℓ m u (beforeIndex a i)) j)),
        polarPrefix hℓ b (tensorWordRows ℓ m u a)) := by
  unfold tensorObservationEquiv
  change ((fun j => ((fun k => y (Fin.cons k j)), fun i =>
      polarEncode ℓ m G ((prefixRowsEquiv hℓ a b
        (polarPrefix hℓ (rowMajorIndex ℓ m (a, b)) u)).1 i) j)),
    (prefixRowsEquiv hℓ a b (polarPrefix hℓ (rowMajorIndex ℓ m (a, b)) u)).2) = _
  rw [prefixRowsEquiv_prefix]

run_cmd do
  for decl in [``polarPrefix_completePrefix, ``tensorObservationEquiv_prefix] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
