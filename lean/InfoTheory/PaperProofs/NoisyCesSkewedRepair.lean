import InfoTheory.Bridge.Coding

/-!
# Skewed repair inputs beat fair inputs on the modified noisy CES family

Instance (attempt `2026-12-08-claude-opus-5-5-skewed-repair.md`, problem
`correlated-sources-over-mac`): `(U,V)` uniform on `{00,01,11}`; MAC `W_e` sends `x₁+x₂` through
the ternary symmetric channel with rows `(1-e, e/2, e/2)` on inputs `00, 01, 11`, and input `10`
gives a uniform ternary output.  In nats, with `klTer x := D((x,(1-x)/2,(1-x)/2) ‖ unif₃)`:

* `C_e · ln 2 = klTer (1 - e)`;
* for independent repair inputs `P(X₁=1)=1/3, P(X₂=1)=2/3` the output law is
  `(p_e, (1-p_e)/2, (1-p_e)/2)` up to relabelling, `p_e = 13/27 - 2e/9`, and
  `I_e = (8/9) C_e - (log₂ 3 - h₃(p_e))`; for fair inputs `I = (3/4) C_e`.

Hence `I_e > (3/4) C_e` is equivalent to `klTer (13/27 - 2e/9) < (5/36) · klTer (1 - e)`,
which is `skewed_beats_fair` below (for every `0 < e < 2/3`).  Proof: χ²-upper bound
(`log y ≤ y - 1`) on the left, binary Pinsker on the right.
-/

open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.NoisyCesSkewedRepair

/-- `klTer x = D((x, (1-x)/2, (1-x)/2) ‖ uniform on 3 letters)` in nats (equal to the binary
divergence `kl(x ‖ 1/3)`). -/
noncomputable def klTer (x : ℝ) : ℝ :=
  x * Real.log (3 * x) + (1 - x) * Real.log (3 * (1 - x) / 2)

/-- χ² upper bound: `klTer x ≤ (9/2)(x - 1/3)²` for `0 < x < 1`. -/
theorem klTer_le_quad {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    klTer x ≤ 9 / 2 * (x - 1 / 3) ^ 2 := by
  have ha : Real.log (3 * x) ≤ 3 * x - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hb : Real.log (3 * (1 - x) / 2) ≤ 3 * (1 - x) / 2 - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have ha' := mul_le_mul_of_nonneg_left ha h0.le
  have hb' := mul_le_mul_of_nonneg_left hb (by linarith : (0 : ℝ) ≤ 1 - x)
  unfold klTer
  nlinarith

/-- Binary Pinsker at `q = 1/3`: `2 (x - 1/3)² ≤ klTer x` for `0 < x < 1`. -/
theorem pinsker_klTer {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    2 * (x - 1 / 3) ^ 2 ≤ klTer x := by
  let P : ProbDist Bool :=
    { pmf := fun b => if b then x else 1 - x
      nonneg := fun b => by cases b <;> simp <;> linarith
      sum_one := by simp }
  let Q : ProbDist Bool :=
    { pmf := fun b => if b then 1 / 3 else 2 / 3
      nonneg := fun b => by cases b <;> norm_num
      sum_one := by simp; norm_num }
  have hac : AbsCont P Q := by
    intro b hb
    cases b <;> simp [Q] at hb
  have key := pinsker_bool P Q hac
  have hl2 : Real.log 2 ≠ 0 := by positivity
  have hkl : Real.log 2 * klDivergence P Q = klTer x := by
    unfold klDivergence klTer
    rw [Fintype.sum_bool]
    have hx : ¬ x ≤ 0 := by linarith
    have hx' : ¬ 1 - x ≤ 0 := by linarith
    simp only [P, Q, ite_true, Bool.false_eq_true, ite_false, hx, hx', log2]
    have e1 : x / (1 / 3) = 3 * x := by ring
    have e2 : (1 - x) / (2 / 3) = 3 * (1 - x) / 2 := by ring
    rw [e1, e2]
    field_simp
  simp only [P, Q, ite_true] at key
  linarith

/-- **Skewed repair beats fair repair.**  For every `0 < e < 2/3`,
`klTer (13/27 - 2e/9) < (5/36) · klTer (1 - e)`, i.e. `I_e > (3/4) C_e`. -/
theorem skewed_beats_fair {e : ℝ} (he0 : 0 < e) (he1 : e < 2 / 3) :
    klTer (13 / 27 - 2 * e / 9) < 5 / 36 * klTer (1 - e) := by
  have hA := klTer_le_quad (x := 13 / 27 - 2 * e / 9) (by linarith) (by linarith)
  have hB := pinsker_klTer (x := 1 - e) (by linarith) (by linarith)
  have ht : 0 < 2 / 3 - e := by linarith
  nlinarith [sq_pos_of_pos ht]

run_cmd do
  for result in #[``klTer_le_quad, ``pinsker_klTer, ``skewed_beats_fair] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyCesSkewedRepair
