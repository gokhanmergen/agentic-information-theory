import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Decisions
import Mathlib.Analysis.LocallyConvex.Separation

/-! Strict integer inequalities separate every point outside the Core almost-entropic cone. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Set InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped BigOperators

private theorem convex_almostEntropic (n : ℕ) :
    Convex ℝ {h : Vector n | InAlmostEntropicCone n h} := by
  intro x hx y hy a b ha hb _
  exact almostEntropic_add (almostEntropic_smul hx ha) (almostEntropic_smul hy hb)

private theorem closed_almostEntropic (n : ℕ) :
    IsClosed {h : Vector n | InAlmostEntropicCone n h} := by
  have he : {h : Vector n | InAlmostEntropicCone n h} = closure {h | IsEntropicVector n h} :=
    Set.ext fun _ => almostEntropic_iff_mem_closure
  rw [he]
  exact isClosed_closure

private theorem linearFunctional_pairing {n : ℕ} (f : Vector n →L[ℝ] ℝ) :
    ∃ c : Vector n, ∀ h, f h = pairing c h := by
  classical
  let c : Vector n := fun S => f (Pi.single S 1)
  refine ⟨c, fun h => ?_⟩
  have hsum : h = ∑ S : Finset (Fin n), h S • Pi.single S (1 : ℝ) := by
    ext T
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  calc
    f h = f (∑ S : Finset (Fin n), h S • Pi.single S 1) := congrArg f hsum
    _ = pairing c h := by simp [c, pairing, map_sum, mul_comm]

theorem exists_strict_separator {n : ℕ} (hn : 0 < n) {x : Vector n}
    (hx : ¬ InAlmostEntropicCone n x) :
    ∃ c : Vector n, 0 < support c ∧ pairing c x < 0 := by
  obtain ⟨f, a, hxa, h₀⟩ := geometric_hahn_banach_point_closed
    (convex_almostEntropic n) (closed_almostEntropic n) hx
  obtain ⟨c, hc⟩ := linearFunctional_pairing f
  have ha : a < 0 := by
    simpa using h₀ 0 (almostEntropic_zero n)
  have hcx : pairing c x < 0 := by simpa only [← hc x] using hxa.trans ha
  have hNonneg : c ∈ dual n := by
    intro h hh
    by_contra! hp
    let t := (a - 1) / pairing c h
    have ht : 0 ≤ t := by
      exact (div_pos_of_neg_of_neg (by linarith) hp).le
    have hlt := h₀ (t • h) (almostEntropic_smul hh ht)
    rw [hc, pairing_smul_right, div_mul_cancel₀ _ hp.ne] at hlt
    linarith
  let ε := (-pairing c x) / (2 * (|x Finset.univ| + 1))
  have hε : 0 < ε := by
    apply div_pos (neg_pos.mpr hcx)
    positivity
  refine ⟨c + ε • topCoord n, ?_, ?_⟩
  · apply hε.trans_le ((le_support_iff hn).2 fun h hh => ?_)
    have hp := hNonneg h hh.1
    simp only [pairing_add_left, pairing_smul_left, pairing_topCoord, hh.2, mul_one]
    linarith
  · simp only [pairing_add_left, pairing_smul_left, pairing_topCoord]
    have hp := mul_le_mul_of_nonneg_left (le_abs_self (x Finset.univ)) hε.le
    have he : ε * (2 * (|x Finset.univ| + 1)) = -pairing c x := by
      unfold ε
      apply div_mul_cancel₀
      positivity
    nlinarith

/-- A separating coefficient vector can be chosen in the frozen integer encoding. -/
theorem exists_integer_strict_separator {n : ℕ} (hn : 0 < n) {x : Vector n}
    (hx : ¬ InAlmostEntropicCone n x) :
    ∃ p : Finset (Fin n) → ℤ,
      0 < support (fun S => (p S : ℝ)) ∧ pairing (fun S => (p S : ℝ)) x < 0 := by
  obtain ⟨c, hpos, hneg⟩ := exists_strict_separator hn hx
  let U : Set (Vector n) := interior (dual n) ∩ {d | pairing d x < 0}
  have hopen : IsOpen U :=
    isOpen_interior.inter (isOpen_lt (continuous_pairing_left x) continuous_const)
  have hu : c ∈ U := ⟨(interior_iff_support_pos hn).2 hpos, hneg⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen c hu
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk0 : (0 : ℝ) < k := (div_pos zero_lt_one hε).trans hk
  have hkε : 1 / (k : ℝ) < ε := by
    rw [div_lt_iff₀ hk0]
    simpa only [mul_comm] using (div_lt_iff₀ hε).1 hk
  let p : Finset (Fin n) → ℤ := fun S => ⌊(k : ℝ) * c S⌋
  let y : Vector n := fun S => (p S : ℝ) / k
  have hy : y ∈ U := by
    apply hball
    apply lt_of_le_of_lt ((dist_pi_le_iff (div_nonneg zero_le_one hk0.le)).2 ?_) hkε
    intro S
    rw [Real.dist_eq, abs_le]
    have hp := Int.floor_le ((k : ℝ) * c S)
    have hp' := Int.lt_floor_add_one ((k : ℝ) * c S)
    have he : y S * k = p S := div_mul_cancel₀ _ hk0.ne'
    constructor
    · rw [← neg_div, div_le_iff₀ hk0]
      change -1 ≤ (y S - c S) * k
      nlinarith only [he, hp']
    · rw [le_div_iff₀ hk0]
      change (y S - c S) * k ≤ 1
      nlinarith only [he, hp]
  have hyS (S) : (p S : ℝ) = ((k : ℝ) • y) S := by
    change (p S : ℝ) = (k : ℝ) * ((p S : ℝ) / k)
    field_simp
  have hyp : 0 < support y := (interior_iff_support_pos hn).1 hy.1
  refine ⟨p, ?_, ?_⟩ <;> simp only [hyS]
  · apply (mul_pos hk0 hyp).trans_le
    apply (le_support_iff hn).2
    intro h hh
    rw [pairing_smul_left]
    exact mul_le_mul_of_nonneg_left (support_le hn hh) hk0.le
  · rw [pairing_smul_left]
    exact mul_neg_of_pos_of_neg hk0 hy.2

/-- A uniformly enumerable system cuts out the almost-entropic cone if it consists
of valid inequalities and separates every point outside the cone. -/
def CompleteRESystem : Prop :=
  ∃ system : IneqCode → Prop, REPred system ∧
    (∀ c, system c → IIP c) ∧
    ∀ n : ℕ, 0 < n → ∀ x : Vector n, ¬ InAlmostEntropicCone n x →
      ∃ c : IneqCode, ∃ e : c.arity = n, system c ∧
        c.evaluate (fun S => x (S.map (finCongr e).toEmbedding)) < 0

theorem complete_system_of_re_strict (h : REPred SIIP) : CompleteRESystem := by
  refine ⟨SIIP, h, fun c hc => (IIP_iff_weakOn c).2
    (weakOn_of_strictOn ((SIIP_iff_strictOn c).1 hc)), ?_⟩
  intro n hn x hx
  obtain ⟨p, hp, hx'⟩ := exists_integer_strict_separator hn hx
  obtain ⟨c, e, hcoeff, _⟩ := IIP_covers_frozen n hn (fun m => p (maskSubset n m.1))
  subst n
  have hev (g : Vector c.arity) :
      c.evaluate g = pairing (fun S => (p S : ℝ)) g := by
    unfold IneqCode.evaluate pairing
    simp only [hcoeff, Fin.cast_refl, id_eq]
    exact InfoTheory.Known.Certificates.LinearInformationInequalityDecidability.sum_maskSubset _
      (fun S => (p S : ℝ) * g S)
  have hvec : c.vector = fun S => (p S : ℝ) := by
    ext S
    classical
    let g : Vector c.arity := fun T => if T = S then 1 else 0
    have heval := IneqCode.pairing_vector c g
    rw [hev] at heval
    simpa [g, pairing, mul_ite] using heval
  refine ⟨c, rfl, ?_, ?_⟩
  · simpa [SIIP, hvec] using hp
  · simpa [hev] using hx'

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.exists_strict_separator,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.exists_integer_strict_separator,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.complete_system_of_re_strict] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
