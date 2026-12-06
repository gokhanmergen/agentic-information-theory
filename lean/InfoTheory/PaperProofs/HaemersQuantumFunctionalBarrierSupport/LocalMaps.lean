import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.Tensor

namespace InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier

open scoped BigOperators Classical

/-- A product of linear maps acting independently on the tensor legs, in coordinates. -/
noncomputable def localMap {q : ℕ} {V W : Type*} [Fintype V]
    (L : Fin q → W → V → ℂ) (T : Tensor q V ℂ) : Tensor q W ℂ :=
  fun y => ∑ x : Fin q → V, T x * ∏ i, L i (y i) (x i)

theorem localMap_select {q : ℕ} {V W : Type*} [Fintype V] [DecidableEq V]
    (f : Fin q → W → V) (a : Fin q → W → ℂ) (T : Tensor q V ℂ) :
    localMap (fun i w v => if v = f i w then a i w else 0) T =
      fun y => T (fun i => f i (y i)) * ∏ i, a i (y i) := by
  funext y
  unfold localMap
  rw [Finset.sum_eq_single (fun i => f i (y i))]
  · simp
  · intro x _ hx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ f i (y i) := by
      by_contra! h
      exact hx (funext h)
    have hz : (∏ j, (if x j = f j (y j) then a j (y j) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hz, mul_zero]
  · simp

end InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier
