module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

variable {V B : Type*} [Fintype V] [Fintype B]

/-- A row of the covering LP, indexed by the true hypothesis and competitor in the
tree application. The coefficient is zero if the node is outside the true path. -/
def dose (D : V → B → ℝ) (x : V → ℝ) (k : B) : ℝ :=
  ∑ u, D u k * x u

def sampleObjective (s x : V → ℝ) : ℝ :=
  ∑ u, s u * x u

def DwellFeasible (D : V → B → ℝ) (x : V → ℝ) : Prop :=
  (∀ u, 0 ≤ x u) ∧ ∀ k, 1 ≤ dose D x k

def DwellDualFeasible (D : V → B → ℝ) (s : V → ℝ) (ν : B → ℝ) : Prop :=
  (∀ k, 0 ≤ ν k) ∧ ∀ u, (∑ k, D u k * ν k) ≤ s u

omit [Fintype B] in
/-- Positive sampling coefficients make the relevant feasible sublevel compact. -/
theorem dwell_minimum (D : V → B → ℝ) (s : V → ℝ) (hs : ∀ u, 0 < s u)
    {x₀ : V → ℝ} (hx₀ : DwellFeasible D x₀) :
    ∃ x, DwellFeasible D x ∧ IsMinOn (sampleObjective s) {y | DwellFeasible D y} x := by
  classical
  let C := sampleObjective s x₀
  let K := {x | DwellFeasible D x ∧ sampleObjective s x ≤ C}
  have hd (k : B) : Continuous (fun x : V → ℝ => dose D x k) := by
    unfold dose
    fun_prop
  have hc : Continuous (sampleObjective s) := by
    unfold sampleObjective
    fun_prop
  have hclosed : IsClosed K := by
    have hnonneg : IsClosed {x : V → ℝ | ∀ u, 0 ≤ x u} := by
      simpa only [Set.ofPred_forall] using
        (isClosed_iInter fun u : V => isClosed_le continuous_const (continuous_apply u))
    have hcover : IsClosed {x : V → ℝ | ∀ k, 1 ≤ dose D x k} := by
      simpa only [Set.ofPred_forall] using
        (isClosed_iInter fun k : B => isClosed_le continuous_const (hd k))
    exact (hnonneg.inter hcover).inter (isClosed_le hc continuous_const)
  have hbox : K ⊆ Icc 0 (fun u => C / s u) := by
    intro x hx
    refine ⟨hx.1.1, fun u => (le_div_iff₀ (hs u)).mpr ?_⟩
    calc
      x u * s u = s u * x u := mul_comm _ _
      _ ≤ sampleObjective s x := Finset.single_le_sum
        (fun v _ => mul_nonneg (hs v).le (hx.1.1 v)) (Finset.mem_univ u)
      _ ≤ C := hx.2
  obtain ⟨x, hx, hmin⟩ :=
    (isCompact_Icc.of_isClosed_subset hclosed hbox).exists_isMinOn
      ⟨x₀, hx₀, le_rfl⟩ hc.continuousOn
  refine ⟨x, hx.1, fun y hy => ?_⟩
  by_cases hyC : sampleObjective s y ≤ C
  · exact hmin (show y ∈ K from ⟨hy, hyC⟩)
  · exact hx.2.trans (le_of_not_ge hyC)

/-- Weak duality for the covering LP. -/
theorem dwell_weak_duality (D : V → B → ℝ) (s : V → ℝ)
    {x : V → ℝ} {ν : B → ℝ} (hx : DwellFeasible D x)
    (hν : DwellDualFeasible D s ν) : (∑ k, ν k) ≤ sampleObjective s x := by
  calc
    (∑ k, ν k) ≤ ∑ k, dose D x k * ν k := by
      apply Finset.sum_le_sum
      intro k _
      simpa using mul_le_mul_of_nonneg_right (hx.2 k) (hν.1 k)
    _ = ∑ u, (∑ k, D u k * ν k) * x u := by
      simp_rw [dose, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [mul_right_comm]
    _ ≤ sampleObjective s x := by
      exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hν.2 u) (hx.1 u)

/-- Strong duality in the form of the dwell-time LP in Lemma 1. Both extrema are attained.
The proof uses a supporting hyperplane to the convex set of attainable cost upper bounds
and requirement lower bounds at the optimal value. -/
theorem dwell_strong_duality (D : V → B → ℝ) (s : V → ℝ) (hs : ∀ u, 0 < s u)
    (hfeas : ∃ x, DwellFeasible D x) :
    ∃ x ν, DwellFeasible D x ∧ DwellDualFeasible D s ν ∧
      IsMinOn (sampleObjective s) {y | DwellFeasible D y} x ∧
      IsMaxOn (fun w : B → ℝ => ∑ k, w k) {w | DwellDualFeasible D s w} ν ∧
      sampleObjective s x = ∑ k, ν k := by
  classical
  obtain ⟨x₀, hx₀⟩ := hfeas
  obtain ⟨x, hx, hmin⟩ := dwell_minimum D s hs hx₀
  let v := sampleObjective s x
  let A : Set (ℝ × (B → ℝ)) :=
    {p | ∃ z : V → ℝ, (∀ u, 0 ≤ z u) ∧
      sampleObjective s z ≤ p.1 ∧ ∀ k, p.2 k ≤ dose D z k}
  let p : ℝ × (B → ℝ) := (v, fun _ => 1)
  have hp : p ∈ A := ⟨x, hx.1, le_rfl, hx.2⟩
  have hA : Convex ℝ A := by
    intro p₁ h₁ p₂ h₂ a b ha hb _
    obtain ⟨z₁, hz₁, hs₁, hd₁⟩ := h₁
    obtain ⟨z₂, hz₂, hs₂, hd₂⟩ := h₂
    refine ⟨fun u => a * z₁ u + b * z₂ u, fun u => add_nonneg (mul_nonneg ha (hz₁ u))
      (mul_nonneg hb (hz₂ u)), ?_, ?_⟩
    · change (∑ u, s u * (a * z₁ u + b * z₂ u)) ≤ a * p₁.1 + b * p₂.1
      simp_rw [mul_add, mul_left_comm (s _), Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hs₁ ha) (mul_le_mul_of_nonneg_left hs₂ hb)
    · intro k
      change a * p₁.2 k + b * p₂.2 k ≤ ∑ u, D u k * (a * z₁ u + b * z₂ u)
      simp_rw [mul_add, mul_left_comm (D _ _), Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (hd₁ k) ha)
        (mul_le_mul_of_nonneg_left (hd₂ k) hb)
  have hAint : (interior A).Nonempty := by
    let U : Set (ℝ × (B → ℝ)) := {q | 0 < q.1 ∧ ∀ k, q.2 k < 0}
    have hopen : IsOpen U := by
      have hright : IsOpen {q : ℝ × (B → ℝ) | ∀ k, q.2 k < 0} := by
        rw [Set.ofPred_forall]
        apply isOpen_iInter_of_finite
        intro k
        exact isOpen_lt (show Continuous (fun q : ℝ × (B → ℝ) => q.2 k) from
          (continuous_apply k).comp continuous_snd) continuous_const
      exact (isOpen_lt continuous_const continuous_fst).inter hright
    have hsub : U ⊆ A := fun q hq =>
      ⟨0, by simp, by simpa [sampleObjective] using hq.1.le,
        fun k => by simpa [dose] using (hq.2 k).le⟩
    exact ⟨(1, fun _ => -1), interior_maximal hsub hopen (by show 0 < (1 : ℝ) ∧ _; norm_num)⟩
  have hp_not : p ∉ interior A := by
    intro hpint
    let line : ℝ → ℝ × (B → ℝ) := fun t => (t, fun _ => 1)
    have hline : Continuous line := continuous_id.prodMk continuous_const
    have hsub : line ⁻¹' interior A ⊆ Ici v := by
      intro t ht
      obtain ⟨z, hz, hcost, hd⟩ := interior_subset ht
      have hzx : v ≤ sampleObjective s z := hmin (show DwellFeasible D z from ⟨hz, hd⟩)
      exact hzx.trans hcost
    have hbad := interior_maximal hsub (isOpen_interior.preimage hline)
      (show v ∈ line ⁻¹' interior A from hpint)
    simp at hbad
  obtain ⟨f, hf, hsupport⟩ := geometric_hahn_banach_of_nonempty_interior_point hA hp_not hAint
  have h0 : (0 : ℝ × (B → ℝ)) ∈ A := ⟨0, by simp, by simp [sampleObjective], by simp [dose]⟩
  have hscale {q : ℝ × (B → ℝ)} (hq : q ∈ A) :
      (2 : ℝ) • q ∈ A := by
    obtain ⟨z, hz, hs, hd⟩ := hq
    refine ⟨fun u => 2 * z u, fun u => mul_nonneg (by norm_num) (hz u), ?_, ?_⟩
    · change (∑ u, s u * (2 * z u)) ≤ 2 * q.1
      simp_rw [mul_left_comm (s _), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hs (by norm_num)
    · intro k
      change 2 * q.2 k ≤ ∑ u, D u k * (2 * z u)
      simp_rw [mul_left_comm (D _ _), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hd k) (by norm_num)
  have hfp : f p = 0 := by
    have hle := hsupport _ (hscale hp)
    simp only [map_smul, smul_eq_mul] at hle
    have hge : 0 ≤ f p := by simpa using hsupport _ h0
    linarith
  have hneg : ∀ q ∈ A, f q ≤ 0 := fun q hq => hfp ▸ hsupport q hq
  let lambda := -f (1, 0)
  let w : B → ℝ := fun k => f (0, Pi.single k 1)
  have hLam : 0 ≤ lambda := by
    have hn := hneg (1, 0) ⟨0, by simp, by simp [sampleObjective], by simp [dose]⟩
    linarith
  have hw (k : B) : 0 ≤ w k := by
    have hh : (-(0, Pi.single k 1) : ℝ × (B → ℝ)) ∈ A := by
      refine ⟨0, by simp, by simp [sampleObjective], fun j => ?_⟩
      change -((Pi.single k (1 : ℝ) : B → ℝ) j) ≤ dose D 0 j
      by_cases h : j = k <;> simp [h, dose]
    have hn := hneg _ hh
    rw [map_neg, neg_nonpos] at hn
    exact hn
  have hform (t : ℝ) (b : B → ℝ) : f (t, b) = -lambda * t + ∑ k, w k * b k := by
    have heq : (t, b) = t • ((1 : ℝ), (0 : B → ℝ)) +
        ∑ k : B, b k • ((0 : ℝ), Pi.single k (1 : ℝ)) := by
      classical
      ext1
      · simp [Prod.fst_sum]
      · funext j
        simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, mul_ite]
    rw [heq, map_add, map_smul, map_sum]
    simp_rw [map_smul, smul_eq_mul, lambda, neg_neg, w, mul_comm]
  have heq : v * lambda = ∑ k, w k := by
    have hh := hform v (fun _ => 1)
    change f p = _ at hh
    simp only [hfp, mul_one] at hh
    linarith
  have hLampos : 0 < lambda := by
    by_contra! hn
    have hLameq : lambda = 0 := le_antisymm hn hLam
    have hw0 (k : B) : w k = 0 := by
      have hle : w k ≤ ∑ j, w j := Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ k)
      rw [← heq, hLameq, mul_zero] at hle
      exact le_antisymm hle (hw k)
    apply hf
    apply DFunLike.ext
    rintro ⟨t, b⟩
    simp [hform, hLameq, hw0]
  let ν := fun k => w k / lambda
  have hν : DwellDualFeasible D s ν := by
    refine ⟨fun k => div_nonneg (hw k) hLam, fun u => ?_⟩
    have hrow : (s u, D u) ∈ A := by
      refine ⟨Pi.single u 1, fun j => ?_, ?_, fun k => ?_⟩
      · by_cases h : j = u <;> simp [h]
      · simp [sampleObjective, Pi.single_apply, mul_ite, eq_comm]
      · simp [dose, Pi.single_apply, mul_ite, eq_comm]
    have hn := hneg _ hrow
    rw [hform] at hn
    change (∑ k, D u k * (w k / lambda)) ≤ s u
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    apply (div_le_iff₀ hLampos).2
    simp_rw [mul_comm (D u _)]
    linarith
  have hv : v = ∑ k, ν k := by
    simp_rw [ν, ← Finset.sum_div]
    exact (eq_div_iff hLampos.ne').2 heq
  refine ⟨x, ν, hx, hν, hmin, fun w' hw' => ?_, hv⟩
  change (∑ k, w' k) ≤ ∑ k, ν k
  rw [← hv]
  exact dwell_weak_duality D s hx hw'

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
