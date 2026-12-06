import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set

namespace InfoTheory.Solutions.MacWithFeedbackSupport

/-- A weighted upper bound combining the sum of the private constraints and the joint constraint. -/
def weightedInformation (w : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - w) * p.1 + w * p.2

private theorem min_le_weightedInformation {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ) :
    min p.1 p.2 ≤ weightedInformation w p := by
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left p.1 p.2) (sub_nonneg.mpr hw.2)
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right p.1 p.2) hw.1
  unfold weightedInformation
  linarith only [h₁, h₂]

/-- The open quadrant above a cap on `min` is disjoint from the attainable information pairs.
Hahn–Banach produces a separating linear form whose two coefficients have the same sign. -/
theorem exists_weighted_isLUB {T : Set (ℝ × ℝ)} (hne : T.Nonempty) (hconv : Convex ℝ T)
    {cap : ℝ} (hc : IsLUB ((fun p : ℝ × ℝ => min p.1 p.2) '' T) cap) :
    ∃ w ∈ Icc (0 : ℝ) 1, IsLUB (weightedInformation w '' T) cap := by
  let Q : Set (ℝ × ℝ) := Ioi cap ×ˢ Ioi cap
  have hdisj : Disjoint Q T := by
    rw [Set.disjoint_left]
    intro p hp hpt
    exact (not_lt_of_ge (hc.1 (mem_image_of_mem _ hpt))) (lt_min hp.1 hp.2)
  obtain ⟨f, u, hQ, hT⟩ := geometric_hahn_banach_open
    ((convex_Ioi cap).prod (convex_Ioi cap)) (isOpen_Ioi.prod isOpen_Ioi) hconv hdisj
  change ∀ a ∈ Q, f a < u at hQ
  let a := f (1, 0)
  let b := f (0, 1)
  have hf (p : ℝ × ℝ) : f p = p.1 * a + p.2 * b := by
    have hp : p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) = p := by
      ext <;> simp
    rw [← hp, map_add, map_smul, map_smul]
    simp [a, b]
  let z : ℝ × ℝ := (cap + 1, cap + 1)
  have hz₁ : cap < cap + 1 := by linarith
  have hz : z ∈ Q := Set.mk_mem_prod hz₁ hz₁
  have ha : a ≤ 0 := by
    by_contra! ha
    let t := (u - f z) / a
    have ht : 0 < t := div_pos (sub_pos.mpr (hQ z hz)) ha
    have heq : t * a = u - f z := div_mul_cancel₀ _ ha.ne'
    have htQ : (z.1 + t, z.2) ∈ Q :=
      ⟨by change cap < z.1 + t; dsimp [z]; linarith, hz.2⟩
    have hlt := hQ _ htQ
    rw [hf] at hlt
    have hbase := hf z
    change (z.1 + t) * a + z.2 * b < u at hlt
    linarith only [hlt, heq, hbase]
  have hb : b ≤ 0 := by
    by_contra! hb
    let t := (u - f z) / b
    have ht : 0 < t := div_pos (sub_pos.mpr (hQ z hz)) hb
    have heq : t * b = u - f z := div_mul_cancel₀ _ hb.ne'
    have htQ : (z.1, z.2 + t) ∈ Q :=
      ⟨hz.1, by change cap < z.2 + t; dsimp [z]; linarith⟩
    have hlt := hQ _ htQ
    rw [hf] at hlt
    have hbase := hf z
    change z.1 * a + (z.2 + t) * b < u at hlt
    linarith only [hlt, heq, hbase]
  have hsum : 0 < -(a + b) := by
    by_contra! hn
    have ha₀ : a = 0 := by linarith
    have hb₀ : b = 0 := by linarith
    obtain ⟨p, hp⟩ := hne
    have hz' := hQ z hz
    have hp' := hT p hp
    simp only [hf, ha₀, hb₀, mul_zero, add_zero] at hz' hp'
    exact (not_lt_of_ge hp') hz'
  let w := -b / (-(a + b))
  have hw : w ∈ Icc (0 : ℝ) 1 := by
    exact ⟨div_nonneg (neg_nonneg.mpr hb) hsum.le, (div_le_one hsum).2 (by linarith)⟩
  have hcl : closure Q ⊆ {p | f p ≤ u} :=
    closure_minimal (fun p hp => (hQ p hp).le) (isClosed_le f.continuous continuous_const)
  have hcc : (cap, cap) ∈ closure Q := by
    rw [show Q = Ioi cap ×ˢ Ioi cap from rfl, closure_prod_eq, closure_Ioi]
    exact Set.mk_mem_prod self_mem_Ici self_mem_Ici
  have hbound (p : ℝ × ℝ) (hp : p ∈ T) : weightedInformation w p ≤ cap := by
    have hsep := (hcl hcc).trans (hT p hp)
    rw [hf, hf] at hsep
    unfold weightedInformation w
    suffices heq : 1 - -b / (-(a + b)) = -a / (-(a + b)) by
      rw [heq]
      calc
        _ = (-a * p.1 + -b * p.2) / (-(a + b)) := by ring
        _ ≤ cap := (div_le_iff₀ hsum).2 (by linarith only [hsep])
    apply (eq_div_iff hsum.ne').2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hsum.ne']
    ring
  refine ⟨w, hw, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hbound p hp
  · intro d hd
    apply hc.2
    rintro _ ⟨p, hp, rfl⟩
    exact (min_le_weightedInformation hw p).trans (hd (mem_image_of_mem _ hp))

/-- Supporting weight when the cap is attained on a compact set of information pairs. -/
theorem exists_supporting_weight {T : Set (ℝ × ℝ)} (hne : T.Nonempty)
    (hc : IsCompact T) (hconv : Convex ℝ T) :
    ∃ w ∈ Icc (0 : ℝ) 1, ∃ p ∈ T,
      weightedInformation w p = min p.1 p.2 ∧
      ∀ q ∈ T, weightedInformation w q ≤ min p.1 p.2 := by
  obtain ⟨p, hp, hmax⟩ := hc.exists_isMaxOn hne (continuous_fst.min continuous_snd).continuousOn
  have hcap : IsLUB ((fun q : ℝ × ℝ => min q.1 q.2) '' T) (min p.1 p.2) :=
    (show IsGreatest ((fun q : ℝ × ℝ => min q.1 q.2) '' T) (min p.1 p.2) from
      ⟨mem_image_of_mem _ hp, by
        rintro _ ⟨q, hq, rfl⟩
        exact hmax hq⟩).isLUB
  obtain ⟨w, hw, hweight⟩ := exists_weighted_isLUB hne hconv hcap
  exact ⟨w, hw, p, hp,
    le_antisymm (hweight.1 (mem_image_of_mem _ hp)) (min_le_weightedInformation hw p),
    fun _ hq => hweight.1 (mem_image_of_mem _ hq)⟩

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.exists_weighted_isLUB,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.exists_supporting_weight] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
