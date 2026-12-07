import InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport.FeedbackLaw
import InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport.EntropyGap

open scoped BigOperators

namespace InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport

open Bridge Known.Operational

variable {n : ℕ} {M R : Type*} [Fintype M] [Fintype R]

private theorem fresh_bob (P : ProbDist M) (Pr : ProbDist R) (enc : Encoder n M R)
    (i : Fin n) {C : Type*} [Fintype C] (context : M → (Fin i.val → Output) → C) :
    let S := source (n := n) P Pr
    let c := fun s => context (message s) (history i (bob enc s))
    Hc S (fun s => bob enc s i) c = 1 + Hc S (fun s => word enc s i) c / 2 := by
  dsimp only
  apply Hc_erase (b := fun s => bobMask s i)
  let c (s : FeedbackSample n M R) := context (message s) (history i (bob enc s))
  let w (s : FeedbackSample n M R) := word enc s i
  let S := source (n := n) P Pr
  have h : S.map (fun s => ((c s, w s), bobMask s i, eveMask s i)) =
      (S.map (fun s => (c s,w s))).prod (fair.prod fair) :=
    fresh_word_history P Pr enc i (fun m y _ => context m y)
  have hm := congrArg (ProbDist.map (fun t : (C × Symbol) × Bool × Bool =>
    (id t.1, Prod.fst t.2))) h
  rw [map_comp_eq, map_prod', map_id', map_fst_eq_fst, prod_fst'] at hm
  exact hm

/-- A finite-block converse before the reliability and weak-secrecy terms are inserted. -/
theorem block_converse (hn : 0 < n) (P : ProbDist M) (Pr : ProbDist R) (enc : Encoder n M R) :
    let S := source (n := n) P Pr
    (3 / 2 : ℝ) * I S message (bob enc) - I S message (eve enc) ≤ (191 / 64 : ℝ) * n := by
  dsimp only
  let S := source (n := n) P Pr
  let Y := bob enc
  let Z := eve enc
  let s := ∑ i : Fin n, Hc S (fun t => word enc t i) (fun t => (history i (Y t), message t))
  have hyM : Hc S Y message = n + s / 2 := by
    rw [Hc_pi_chain]
    simp_rw [show ∀ i : Fin n, Hc S (fun t => Y t i) (fun t => (history i (Y t), message t)) =
        1 + Hc S (fun t => word enc t i) (fun t => (history i (Y t), message t)) / 2
      from fun i => fresh_bob P Pr enc i (fun m y => (y,m))]
    simp [Finset.sum_add_distrib, ← Finset.sum_div, s]
  have hy : H S Y ≤ 3 * (n : ℝ) := by
    rw [← Hc_const_right S Y (), Hc_pi_chain]
    have h (i : Fin n) : Hc S (fun t => Y t i) (fun t => (history i (Y t), ())) ≤ 3 := by
      rw [fresh_bob P Pr enc i (fun _ y => (y, ()))]
      have hc := Hc_card S (fun t => word enc t i) (fun t => (history i (Y t), ()))
      rw [log2_symbol] at hc
      linarith
    calc
      _ ≤ ∑ _ : Fin n, (3 : ℝ) := Finset.sum_le_sum fun i _ => h i
      _ = _ := by simp [mul_comm]
  let J := S.map (fun t => (word enc t,bobMask t))
  let G := J.fst.prod (fairMask n)
  have hJ : J.snd = fairMask n := by
    simpa only [J, snd_map_pair] using source_bobMask (n := n) P Pr
  have hY : H J (fun t => eraseBlock t.1 t.2) = H S Y := H_push _ _ _
  have hZ : H G (fun t => eraseBlock t.1 t.2) = H S Z := by
    have h := source_word_eveMask P Pr enc
    have hG : G = (S.map (word enc)).prod (fairMask n) := by
      dsimp only [G, J]
      rw [fst_map_pair]
    rw [hG, ← h, H_push]
    rfl
  have hb : Hc J (fun t => eraseBlock t.1 t.2) Prod.snd ≤ 2 * (n : ℝ) := by
    have hh := H_masked J hJ
    rw [hY] at hh
    linarith
  have hgap := erasure_gap hn J hJ hb
  rw [hY, hZ] at hgap
  have hYZ : Hc S (fun t => (Y t,Z t)) message ≤ 2 * (n : ℝ) + (3 / 4) * s := by
    let V (t : FeedbackSample n M R) (i : Fin n) := (Y t i,Z t i)
    have hV : Hc S (fun t => (Y t,Z t)) message = Hc S V message :=
      le_antisymm (Hc_le_of_fun S _ _ _ (fun w _ => (fun i => (w i).1,fun i => (w i).2))
        (fun _ _ => rfl))
        (Hc_le_of_fun S _ _ _ (fun w _ i => (w.1 i,w.2 i)) (fun _ _ => rfl))
    rw [hV, Hc_pi_chain]
    have hlocal (i : Fin n) : Hc S (fun t => V t i) (fun t => (history i (V t), message t)) ≤
        2 + (3 / 4) * Hc S (fun t => word enc t i) (fun t => (history i (Y t), message t)) := by
      let c (t : FeedbackSample n M R) := (history i (V t), message t)
      have he : Hc S (fun t => V t i) c = 2 + (3 / 4) * Hc S (fun t => word enc t i) c :=
        Hc_erase_pair S (fun t => word enc t i) c (fun t => (bobMask t i,eveMask t i))
          (fresh_word_history P Pr enc i (fun m y z => ((fun j => (y j,z j)),m)))
      change Hc S (fun t => V t i) c ≤ _
      rw [he]
      have hd := Hc_drop S (fun t => word enc t i) c (fun t => (history i (Y t), message t))
        (fun t => ((fun j => (t.1 j).1), t.2)) (fun _ _ => rfl)
      linarith
    calc
      _ ≤ _ := Finset.sum_le_sum fun i _ => hlocal i
      _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, s, mul_comm]
  have hzM : Hc S Z message ≤ Hc S (fun t => (Y t,Z t)) message :=
    Hc_le_of_fun S Z _ _ (fun y _ => y.2) (fun _ _ => rfl)
  change (3 / 2 : ℝ) * I S message Y - I S message Z ≤ _
  rw [I_symm S message Y, I_symm S message Z, I_eq, I_eq, hyM]
  linarith

end InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport
