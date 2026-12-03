import InfoTheory.Problems.PolarCodeScalingExponent

/-!
The frozen bit-channel likelihood is equivariant under translation by any
input word. The relevant translation shifts the observed BSC word by the
corresponding encoded word and shifts the genie-aided prefix by the raw word.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open InfoTheory.Problems.PolarCodeScalingExponent

theorem polarEncode_add (ℓ m : ℕ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (u v : (Fin m → Fin ℓ) → ZMod 2) :
    polarEncode ℓ m G (u + v) =
      polarEncode ℓ m G u + polarEncode ℓ m G v := by
  funext j
  simp only [polarEncode, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem bsc_trans_add_xor (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a b : ZMod 2) (y : Bool) :
    (bsc p hp0 hp1).trans (decide (a + b = 1)) (Bool.xor y (decide (b = 1))) =
      (bsc p hp0 hp1).trans (decide (a = 1)) y := by
  fin_cases a <;> fin_cases b <;> cases y <;> rfl

/-- Translate the prefix and current bit together with the channel output.
    The likelihood is unchanged, including the uniform summation over
    future frozen and information bits. -/
theorem bitChannelLik_translate (ℓ m : ℕ) (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (t : Fin (ℓ ^ m)) (y : (Fin m → Fin ℓ) → Bool)
    (pre : Fin t.1 → ZMod 2) (b : ZMod 2)
    (v : (Fin m → Fin ℓ) → ZMod 2) :
    bitChannelLik ℓ m hℓ G p hp0 hp1 t
      (fun j => Bool.xor (y j) (decide (polarEncode ℓ m G v j = 1)))
      (fun s => pre s + v (polarIdx ℓ m hℓ ⟨s.1, Nat.lt_trans s.2 t.2⟩))
      (b + v (polarIdx ℓ m hℓ t)) =
    bitChannelLik ℓ m hℓ G p hp0 hp1 t y pre b := by
  classical
  unfold bitChannelLik
  rw [← Equiv.sum_comp (Equiv.addRight v) _]
  refine Finset.sum_congr rfl ?_
  intro u _
  have hshift : Equiv.addRight v u = u + v := rfl
  rw [hshift]
  simp only [Pi.add_apply, add_left_inj, polarEncode_add, bsc_trans_add_xor]

/-- Translation at a frozen coordinate preserves the plain SC decision
    when the shift leaves the current input bit unchanged. -/
theorem scDecoder_translate_of_zero (ℓ m : ℕ) (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (t : Fin (ℓ ^ m)) (y : (Fin m → Fin ℓ) → Bool)
    (pre : Fin t.1 → ZMod 2) (v : (Fin m → Fin ℓ) → ZMod 2)
    (hv : v (polarIdx ℓ m hℓ t) = 0) :
    scDecoder ℓ m hℓ G p hp0 hp1 t
      (fun j => Bool.xor (y j) (decide (polarEncode ℓ m G v j = 1)))
      (fun s => pre s + v (polarIdx ℓ m hℓ ⟨s.1, Nat.lt_trans s.2 t.2⟩)) =
    scDecoder ℓ m hℓ G p hp0 hp1 t y pre := by
  unfold scDecoder
  have hzero := bitChannelLik_translate ℓ m hℓ G p hp0 hp1 t y pre 0 v
  have hone := bitChannelLik_translate ℓ m hℓ G p hp0 hp1 t y pre 1 v
  rw [hv, add_zero] at hzero hone
  rw [hzero, hone]

run_cmd do
  for decl in [``polarEncode_add, ``bitChannelLik_translate, ``scDecoder_translate_of_zero] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
