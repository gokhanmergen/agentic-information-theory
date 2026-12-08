import InfoTheory.Problems.InsertionDeletionChannel

/-!
# Gallager's insertion–deletion channel: the zero-capacity edge and its chords

All results are about the exact objects of
`InfoTheory.Problems.InsertionDeletionChannel` (`idsProb`, `idsMI`, `idsMaxMI`,
`idsCapacity`).

* `idsProb_hyp`: on the edge `p_d + p_i = 1` the transition law depends on the input only
  through its length.
* `idsMI_hyp`, `idsMaxMI_hyp`, `idsCapacity_hyp`: hence `I(X^n;Y) = 0` for every input law,
  and `C_IDS(p_d, p_i) = 0` on the whole edge `p_d + p_i = 1`.
* `idsMI_pointMass`, `idsMaxMI_nonneg`, `idsCapacity_nonneg`: `C_IDS ≥ 0` for all real
  parameters (no normalisation or boundedness of `idsMI` is needed: a point-mass input gives
  `I = 0`, and a real `sSup` of an unbounded set is `0`).
* `statement_of_mixture_on_edge`: the Jensen inequality of the Statement holds whenever the
  mixture lies on the edge.
* `edgeChords_iff`: the Jensen inequality holds on **every chord with one endpoint on the
  zero-capacity edge** if and only if the two vertex-thinning inequalities hold:
  `TD` (thinning toward the all-deletion vertex `(1,0)`) and `TI` (thinning toward the
  all-replacement vertex `(0,1)`).
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.InsertionDeletionZeroEdge

open InfoTheory InfoTheory.Problems.InsertionDeletionChannel

/-- On the edge `pd + pi = 1` the keep-branch has weight `0`, so the transition law depends on
the input word only through its length. -/
theorem idsProb_hyp {pd pi : ℝ} (h : pd + pi = 1) :
    ∀ (x x' : List Bool), x.length = x'.length → ∀ y : List Bool,
      idsProb pd pi x y = idsProb pd pi x' y := by
  have hq : 1 - pd - pi = 0 := by linarith
  intro x
  induction x with
  | nil =>
    intro x' hl y
    cases x' with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons a xs ih =>
    intro x' hl y
    cases x' with
    | nil => simp at hl
    | cons a' xs' =>
      have hl' : xs.length = xs'.length := by simpa using hl
      match y with
      | [] => simp only [idsProb, ih xs' hl' []]
      | [b] => simp only [idsProb, hq, zero_mul, ite_self, ih xs' hl' [b]]
      | b₁ :: b₂ :: ys =>
        simp only [idsProb, hq, zero_mul, ite_self, ih xs' hl' (b₁ :: b₂ :: ys),
          ih xs' hl' ys]

/-- On the edge `pd + pi = 1`, `I(X^n; Y) = 0` for every input law. -/
theorem idsMI_hyp {pd pi : ℝ} (h : pd + pi = 1) (n : ℕ) (P : ProbDist (Fin n → Bool)) :
    idsMI pd pi n P = 0 := by
  have key : ∀ (x : Fin n → Bool) (l : List Bool),
      idsProb pd pi (List.ofFn x) l = idsProb pd pi (List.ofFn (fun _ : Fin n => false)) l :=
    fun x l => idsProb_hyp h _ _ (by simp) l
  unfold idsMI
  simp only [key]
  simp only [← Finset.sum_mul, P.sum_one, one_mul, sub_self]

theorem idsMaxMI_hyp {pd pi : ℝ} (h : pd + pi = 1) (n : ℕ) : idsMaxMI pd pi n = 0 := by
  unfold idsMaxMI
  have : { m : ℝ | ∃ P : ProbDist (Fin n → Bool), m = idsMI pd pi n P } = {0} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, idsMI_hyp h]
    exact ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨ProbDist.uniform, hm⟩⟩
  rw [this, csSup_singleton]

/-- **Zero-capacity edge.** `C_IDS(p_d, p_i) = 0` whenever `p_d + p_i = 1`. -/
theorem idsCapacity_hyp {pd pi : ℝ} (h : pd + pi = 1) : idsCapacity pd pi = 0 := by
  unfold idsCapacity
  have : { r : ℝ | ∃ n : ℕ, 0 < n ∧ r = idsMaxMI pd pi n / (n : ℝ) } = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, idsMaxMI_hyp h, zero_div]
    exact ⟨fun ⟨_, _, hr⟩ => hr, fun hr => ⟨1, one_pos, hr⟩⟩
  rw [this, csInf_singleton]

/-- Point-mass input law. -/
noncomputable def pointMass {α : Type*} [Fintype α] [DecidableEq α] (a : α) : ProbDist α where
  pmf := fun b => if b = a then 1 else 0
  nonneg := fun b => by split_ifs <;> norm_num
  sum_one := by simp

/-- A deterministic input carries no information: `I(X^n; Y) = 0` for a point mass. -/
theorem idsMI_pointMass (pd pi : ℝ) (n : ℕ) (x₀ : Fin n → Bool) :
    idsMI pd pi n (pointMass x₀) = 0 := by
  unfold idsMI pointMass
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    sub_self]

theorem idsMaxMI_nonneg (pd pi : ℝ) (n : ℕ) : 0 ≤ idsMaxMI pd pi n := by
  unfold idsMaxMI
  set S := { m : ℝ | ∃ P : ProbDist (Fin n → Bool), m = idsMI pd pi n P }
  have h0 : (0 : ℝ) ∈ S := ⟨pointMass (fun _ => false), (idsMI_pointMass pd pi n _).symm⟩
  by_cases hb : BddAbove S
  · exact le_csSup hb h0
  · rw [Real.sSup_of_not_bddAbove hb]

/-- `C_IDS(p_d, p_i) ≥ 0` for all real parameters. -/
theorem idsCapacity_nonneg (pd pi : ℝ) : 0 ≤ idsCapacity pd pi := by
  unfold idsCapacity
  apply Real.sInf_nonneg
  rintro r ⟨n, _, rfl⟩
  exact div_nonneg (idsMaxMI_nonneg pd pi n) (Nat.cast_nonneg n)

/-- The Jensen inequality of the Statement holds whenever the mixture lies on the
zero-capacity edge. -/
theorem statement_of_mixture_on_edge (pd pi qd qi lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hm : (lam * pd + (1 - lam) * qd) + (lam * pi + (1 - lam) * qi) = 1) :
    idsCapacity (lam * pd + (1 - lam) * qd) (lam * pi + (1 - lam) * qi) ≤
      lam * idsCapacity pd pi + (1 - lam) * idsCapacity qd qi := by
  rw [idsCapacity_hyp hm]
  have := idsCapacity_nonneg pd pi
  have := idsCapacity_nonneg qd qi
  have : 0 ≤ 1 - lam := by linarith
  positivity

/-- Thinning toward the all-deletion vertex `(1, 0)`:
`C(λ p + (1-λ)(1,0)) ≤ λ C(p)`. (Proved in prose by revealing the deletion mask; not
formalized here.) -/
def TD : Prop :=
  ∀ pd pi lam : ℝ, 0 ≤ pd → 0 ≤ pi → pd + pi ≤ 1 → 0 ≤ lam → lam ≤ 1 →
    idsCapacity (lam * pd + (1 - lam) * 1) (lam * pi + (1 - lam) * 0) ≤ lam * idsCapacity pd pi

/-- Thinning toward the all-replacement vertex `(0, 1)`:
`C(λ p + (1-λ)(0,1)) ≤ λ C(p)`. (Open.) -/
def TI : Prop :=
  ∀ pd pi lam : ℝ, 0 ≤ pd → 0 ≤ pi → pd + pi ≤ 1 → 0 ≤ lam → lam ≤ 1 →
    idsCapacity (lam * pd + (1 - lam) * 0) (lam * pi + (1 - lam) * 1) ≤ lam * idsCapacity pd pi

/-- The Jensen inequality of the Statement on every chord with one endpoint `(hd, hi)` on the
zero-capacity edge `hd + hi = 1`. -/
def EdgeChords : Prop :=
  ∀ pd pi hd hi lam : ℝ, 0 ≤ pd → 0 ≤ pi → pd + pi ≤ 1 → 0 ≤ hd → 0 ≤ hi → hd + hi = 1 →
    0 ≤ lam → lam ≤ 1 →
    idsCapacity (lam * pd + (1 - lam) * hd) (lam * pi + (1 - lam) * hi) ≤
      lam * idsCapacity pd pi + (1 - lam) * idsCapacity hd hi

theorem edgeChords_of_TD_TI (hD : TD) (hI : TI) : EdgeChords := by
  intro pd pi hd hi lam hpd hpi hp hhd hhi hh hl0 hl1
  rw [idsCapacity_hyp hh, mul_zero, add_zero]
  rcases eq_or_lt_of_le hl0 with hl | hl
  · -- `lam = 0`: the mixture is the edge point itself.
    subst hl
    have e : (0 * pd + (1 - 0) * hd) + (0 * pi + (1 - 0) * hi) = 1 := by linarith
    rw [idsCapacity_hyp e]; simp
  · -- `lam > 0`: split off the deletion-vertex weight, then thin toward `(0,1)`.
    set s := 1 - (1 - lam) * hd with hs
    have hhd1 : hd ≤ 1 := by linarith
    have hsl : lam ≤ s := by
      have : 0 ≤ (1 - lam) * (1 - hd) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hs0 : 0 < s := lt_of_lt_of_le hl hsl
    have hs1 : s ≤ 1 := by
      have : 0 ≤ (1 - lam) * hd := mul_nonneg (by linarith) hhd
      linarith
    set t := lam / s with ht
    have ht0 : 0 ≤ t := div_nonneg hl0 hs0.le
    have ht1 : t ≤ 1 := (div_le_one hs0).mpr hsl
    have hst : s * t = lam := by rw [ht]; field_simp
    -- the intermediate point `m' = t p + (1 - t) (0, 1)`
    have hm'd : 0 ≤ t * pd + (1 - t) * 0 := by simp; exact mul_nonneg ht0 hpd
    have hm'i : 0 ≤ t * pi + (1 - t) * 1 := by nlinarith
    have hm' : (t * pd + (1 - t) * 0) + (t * pi + (1 - t) * 1) ≤ 1 := by nlinarith
    have step1 := hD _ _ s hm'd hm'i hm' hs0.le hs1
    have step2 := hI pd pi t hpd hpi hp ht0 ht1
    have e1 : s * (t * pd + (1 - t) * 0) + (1 - s) * 1 = lam * pd + (1 - lam) * hd := by
      have : s * (t * pd) = lam * pd := by rw [← mul_assoc, hst]
      rw [hs] at this ⊢; nlinarith
    have e2 : s * (t * pi + (1 - t) * 1) + (1 - s) * 0 = lam * pi + (1 - lam) * hi := by
      have : s * (t * pi) = lam * pi := by rw [← mul_assoc, hst]
      have hi' : hi = 1 - hd := by linarith
      rw [hi']
      have : s * (1 - t) = s - lam := by rw [mul_sub, mul_one, hst]
      rw [hs] at this ⊢; nlinarith
    rw [e1, e2] at step1
    calc idsCapacity (lam * pd + (1 - lam) * hd) (lam * pi + (1 - lam) * hi)
        ≤ s * idsCapacity (t * pd + (1 - t) * 0) (t * pi + (1 - t) * 1) := step1
      _ ≤ s * (t * idsCapacity pd pi) := mul_le_mul_of_nonneg_left step2 hs0.le
      _ = lam * idsCapacity pd pi := by rw [← mul_assoc, hst]

theorem TD_of_edgeChords (hE : EdgeChords) : TD := by
  intro pd pi lam hpd hpi hp hl0 hl1
  have := hE pd pi 1 0 lam hpd hpi hp zero_le_one le_rfl (by norm_num) hl0 hl1
  rw [idsCapacity_hyp (by norm_num : (1 : ℝ) + 0 = 1), mul_zero, add_zero] at this
  simpa using this

theorem TI_of_edgeChords (hE : EdgeChords) : TI := by
  intro pd pi lam hpd hpi hp hl0 hl1
  have := hE pd pi 0 1 lam hpd hpi hp le_rfl zero_le_one (by norm_num) hl0 hl1
  rw [idsCapacity_hyp (by norm_num : (0 : ℝ) + 1 = 1), mul_zero, add_zero] at this
  simpa using this

/-- **Reduction.** Joint convexity along every chord ending on the zero-capacity edge is
equivalent to the two vertex-thinning inequalities. -/
theorem edgeChords_iff : EdgeChords ↔ TD ∧ TI :=
  ⟨fun h => ⟨TD_of_edgeChords h, TI_of_edgeChords h⟩, fun h => edgeChords_of_TD_TI h.1 h.2⟩

/-- The frozen Statement implies both vertex-thinning inequalities. -/
theorem TD_TI_of_statement (h : Statement) : TD ∧ TI := by
  refine edgeChords_iff.mp ?_
  intro pd pi hd hi lam hpd hpi hp hhd hhi hh hl0 hl1
  exact h pd pi hd hi lam hpd hpi hp hhd hhi hh.le hl0 hl1

run_cmd do
  for result in #[``idsProb_hyp, ``idsMI_hyp, ``idsMaxMI_hyp, ``idsCapacity_hyp,
      ``idsMI_pointMass, ``idsMaxMI_nonneg, ``idsCapacity_nonneg,
      ``statement_of_mixture_on_edge, ``edgeChords_of_TD_TI, ``TD_of_edgeChords,
      ``TI_of_edgeChords, ``edgeChords_iff, ``TD_TI_of_statement] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.InsertionDeletionZeroEdge
