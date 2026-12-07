import InfoTheory.Known.ZeroError

/-! An explicit Lovász representation from a regular graph's two-walk identity. -/

namespace InfoTheory.PaperProofs.ShannonUnionProductAntiflag

open InfoTheory.Known

private noncomputable def delta {V : Type*} [DecidableEq V] (x y : V) : ℝ :=
  if x = y then 1 else 0

/-- For an adjacency matrix (A) with row sum (d) and
(A^2=s^2 I+((d^2-s^2)/n)J), the centered matrix
(I+A/s-(1+d/s)J/n) is twice an orthogonal projection. This gives
an orthonormal representation with handle value (n/(1+d/s)). -/
theorem theta_le_of_two_walks {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) (A : V → V → ℝ) {d s : ℝ} (hs : 0 < s) (hd : 0 ≤ d)
    (hSymm : ∀ x y, A x y = A y x)
    (hDiag : ∀ x, A x x = 0)
    (hZero : ∀ x y, ¬ G.Adj x y → A x y = 0)
    (hRow : ∀ x, ∑ y, A x y = d)
    (hSquare : ∀ x y, ∑ z, A x z * A y z =
      (if x = y then s ^ 2 else 0) + (d ^ 2 - s ^ 2) / Fintype.card V) :
    lovaszTheta G ≤ (Fintype.card V : ℝ) / (1 + d / s) := by
  classical
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by simpa [n] using (Fintype.card_pos (α := V))
  let a : ℝ := (1 + d / s) / n
  have ha : 0 < a := by dsimp [a]; positivity
  let M (x y : V) : ℝ := delta x y + A x y / s
  let B (x y : V) : ℝ := (M x y - a) / Real.sqrt 2
  have hds (x : V) (f : V → ℝ) : ∑ z, delta x z * f z = f x := by
    simp [delta]
  have hMrow (x : V) : ∑ z, M x z = 1 + d / s := by
    simp [M, delta, Finset.sum_add_distrib, ← Finset.sum_div, hRow]
  have hMproduct (x y : V) :
      ∑ z, M x z * M y z = 2 * M x y + (d ^ 2 - s ^ 2) / n / s ^ 2 := by
    calc
      _ = ∑ z, (delta x z * delta y z + delta x z * (A y z / s) +
          delta y z * (A x z / s) + (A x z * A y z) / s ^ 2) := by
        apply Finset.sum_congr rfl
        intro z _
        simp [M]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_div, hds, hSquare]
        rw [hSymm y x]
        change delta y x + A x y / s + A x y / s +
          ((if x = y then s ^ 2 else 0) + (d ^ 2 - s ^ 2) / n) / s ^ 2 = _
        by_cases h : x = y
        · subst y
          simp [delta, M]
          field_simp
          <;> ring
        · have h' : y ≠ x := fun he => h he.symm
          simp [delta, M, h, h']
          ring
  have hB (x y : V) : ∑ z, B x z * B y z = M x y - a := by
    have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    calc
      _ = ∑ z, (M x z * M y z - a * M x z - a * M y z + a ^ 2) / 2 := by
        apply Finset.sum_congr rfl
        intro z _
        dsimp [B]
        rw [div_mul_div_comm, ← pow_two, hsqrt]
        ring
      _ = _ := by
        rw [← Finset.sum_div]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hMproduct, hMrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change (2 * M x y + (d ^ 2 - s ^ 2) / n / s ^ 2 -
          a * (1 + d / s) - a * (1 + d / s) + n * a ^ 2) / 2 = M x y - a
        dsimp [a]
        field_simp
        <;> ring
  let e := Fintype.equivFin V
  let u (x : V) : Fin (Fintype.card V + 1) → ℝ :=
    Fin.cons (Real.sqrt a) (fun i => B x (e.symm i))
  let c : Fin (Fintype.card V + 1) → ℝ := Fin.cons 1 (fun _ => 0)
  have hgram (x y : V) : ∑ i, u x i * u y i = M x y := by
    dsimp [u]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← pow_two, Real.sq_sqrt ha.le]
    have he : (∑ i, B x (e.symm i) * B y (e.symm i)) = ∑ z, B x z * B y z :=
      e.symm.sum_comp (fun z => B x z * B y z)
    rw [he, hB]
    ring
  refine csInf_le (lovaszTheta_set_bddBelow G) ⟨_, u, c, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    simpa [pow_two, M, delta, hDiag] using hgram x x
  · intro x y hne hno
    simpa [M, delta, hne, hZero x y hno] using hgram x y
  · simp [c, Fin.sum_univ_succ]
  · intro x
    have hcx : ∑ i, c i * u x i = Real.sqrt a := by
      simp [c, u, Fin.sum_univ_succ]
    rw [hcx, Real.sq_sqrt ha.le]
    refine ⟨(Real.sqrt_pos.2 ha).ne', ?_⟩
    dsimp [a, n]
    rw [one_div, inv_div]

end InfoTheory.PaperProofs.ShannonUnionProductAntiflag
