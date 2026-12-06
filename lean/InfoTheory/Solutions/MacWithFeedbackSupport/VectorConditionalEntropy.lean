import InfoTheory.Solutions.MacWithFeedbackSupport.BlockMarkovStates
import InfoTheory.Known.Operational

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Bridge (shannonEntropy_map_equiv map_comp_eq)
open InfoTheory.Known.Operational (map_snd_eq_snd)

variable {Y C : Type*} [Fintype Y] [Fintype C]

private def lastSymbolEquiv (n : ℕ) : ((Fin (n + 1) → Y) × C) ≃ Y × (Fin n → Y) × C where
  toFun p := (p.1 (Fin.last n), Fin.init p.1, p.2)
  invFun p := (Fin.snoc p.2.1 p.1, p.2.2)
  left_inv p := by rcases p with ⟨y, c⟩; simp
  right_inv p := by rcases p with ⟨z, y, c⟩; simp

open Classical in
private theorem entropy_last_symbol (n : ℕ) (P : ProbDist ((Fin (n + 1) → Y) × C)) :
    condEntropy P = condEntropy (P.map (fun p => (Fin.init p.1, p.2))) +
      condEntropy (P.map (lastSymbolEquiv n)) := by
  let D := P.map (fun p => (Fin.init p.1, p.2))
  let E := P.map (lastSymbolEquiv n)
  have hD : D.snd = P.snd := by
    rw [← map_snd_eq_snd, ← map_snd_eq_snd]
    exact map_comp_eq _ _ _
  have hE : E.snd = D := by
    rw [← map_snd_eq_snd]
    exact map_comp_eq _ _ _
  have he := shannonEntropy_map_equiv (lastSymbolEquiv n) P
  change condEntropy P = condEntropy D + condEntropy E
  unfold condEntropy
  rw [hD, hE, show shannonEntropy E = shannonEntropy P from he]
  ring

open Classical in
/-- Chain rule for a vector conditioned on a finite context. Each summand conditions
on the same context and on the vector prefix before that coordinate. -/
theorem condEntropy_vector {n : ℕ} (P : ProbDist ((Fin n → Y) × C)) :
    condEntropy P = ∑ i : Fin n, condEntropy (P.map (fun t => (t.1 i, (blockPrefix t.1 i, t.2)))) := by
  induction n with
  | zero =>
    simp only [Fin.sum_univ_zero]
    let e : ((Fin 0 → Y) × C) ≃ C :=
      { toFun := Prod.snd
        invFun := fun c => (Fin.elim0, c)
        left_inv := by rintro ⟨y, c⟩; exact Prod.ext (funext fun i => i.elim0) rfl
        right_inv := fun _ => rfl }
    have h := shannonEntropy_map_equiv e P
    change shannonEntropy (P.map Prod.snd) = shannonEntropy P at h
    rw [map_snd_eq_snd] at h
    exact sub_eq_zero.mpr h.symm
  | succ n ih =>
    rw [entropy_last_symbol, Fin.sum_univ_castSucc, ih]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_comp_eq]
    rfl

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.condEntropy_vector
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
