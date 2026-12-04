module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.BellmanGlue
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroConverseBounds
public import Mathlib.Logic.Equiv.Sum

@[expose] public section

open Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

private theorem le_add_sum_csInf {Q : Type*} [Fintype Q] {T : Q → Type*}
    (f : ∀ q, T q → ℝ) (hne : ∀ q, Nonempty (T q)) {F cost : ℝ}
    (hoff : ∀ t : ∀ q, T q, F ≤ cost + ∑ q, f q (t q)) :
    F ≤ cost + ∑ q, sInf (range (f q)) := by
  classical
  by_contra! h
  let v (q : Q) := sInf (range (f q))
  let n := (Fintype.card Q : ℝ)
  let ε := (F - (cost + ∑ q, v q))/(n+1)
  have hn : 0 < n+1 := by positivity
  have hε : 0 < ε := div_pos (sub_pos.mpr h) hn
  have hw (q : Q) : ∃ x : T q, f q x ≤ v q+ε := by
    obtain ⟨w⟩ := hne q
    obtain ⟨_, ⟨t,rfl⟩, ht⟩ := exists_lt_of_csInf_lt ⟨_,mem_range_self w⟩
      (lt_add_of_pos_right (v q) hε)
    exact ⟨t,ht.le⟩
  choose t ht using hw
  have hsum := Finset.sum_le_sum fun q (_ : q ∈ (Finset.univ : Finset Q)) => ht q
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have heq : ε*(n+1) = F-(cost+∑ q, v q) := div_mul_cancel₀ _ hn.ne'
  linarith only [hoff t, hsum, heq, hε]

private theorem sum_classes {I Q : Type*} [Fintype I] [Fintype Q] (classOf : I → Q)
    [∀ q, Fintype {i // classOf i = q}] (f : I → ℝ) :
    (∑ q, ∑ i : {i // classOf i = q}, f i.val) = ∑ i, f i := by
  rw [← Fintype.sum_sigma' (fun q (i : {i // classOf i = q}) => f i.val)]
  exact Fintype.sum_equiv (Equiv.sigmaFiberEquiv classOf) _ _ (fun _ => rfl)

variable {H I Q A : Type*} [Fintype I] [Fintype Q] {hyp : I → H} {D : A → H → H → ℝ}
  {g : I → H → ℝ} {a b : A}

private theorem requiredTreeValue_le_switch_aux
    (classOf : I → Q) [∀ q, Fintype {i // classOf i = q}] (τ : ℝ) (hτ : 0 ≤ τ)
    (hsep : ∀ i j, classOf i ≠ classOf j → 0 < D b (hyp i) (hyp j))
    (hne : ∀ q, Nonempty (RequiredTree (fun i : {i // classOf i = q} => hyp i.val) D b
      (fun i j => max (g i.val j - τ*D a (hyp i.val) j) 0)))
    (prior : H → ℝ) (hp : ∀ i, 0 ≤ prior i) (s : A → ℝ) (c : A → A → ℝ) (κ : ℝ)
    (haa : c a a = 0) (φ ψ : ℝ → ℝ)
    (hφ : ∀ t : RequiredTree hyp D a g, ∀ i, 0 ≤ φ (t.cost s c κ i))
    (hsection : ∀ j, φ (s a*τ + κ*c a b + j) ≤ s a*τ + κ*c a b + ψ j) :
    sInf (range fun t : RequiredTree hyp D a g => ∑ i, prior (hyp i) * φ (t.cost s c κ i))
      ≤ (∑ i : I, prior (hyp i)) * (s a*τ + κ*c a b) +
        ∑ q, sInf (range fun t : RequiredTree (fun i : {i // classOf i = q} => hyp i.val) D b
          (fun i j => max (g i.val j - τ*D a (hyp i.val) j) 0) =>
          ∑ i, prior (hyp i.val) * ψ (t.cost s c κ i)) := by
  let k := s a*τ + κ*c a b
  refine le_add_sum_csInf _ hne fun sub => ?_
  obtain ⟨t, ht⟩ := requiredTree_glue classOf τ hτ hsep sub s c κ haa
  have hbelow : BddBelow (range fun t : RequiredTree hyp D a g =>
      ∑ i, prior (hyp i) * φ (t.cost s c κ i)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u,rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp _) (hφ u i)
  calc
    _ ≤ ∑ i, prior (hyp i) * φ (t.cost s c κ i) := csInf_le hbelow (mem_range_self t)
    _ ≤ ∑ i, prior (hyp i) * (k+ψ ((sub (classOf i)).cost s c κ ⟨i,rfl⟩)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [ht i]
      exact mul_le_mul_of_nonneg_left (hsection _) (hp _)
    _ = (∑ i : I, prior (hyp i))*k +
        ∑ i, prior (hyp i)*ψ ((sub (classOf i)).cost s c κ ⟨i,rfl⟩) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = _ := by
      congr 1
      rw [← sum_classes classOf (fun i => prior (hyp i) * ψ ((sub (classOf i)).cost s c κ ⟨i,rfl⟩))]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨i,hi⟩ := i
      subst q
      rfl

/-- Bellman inequality (B2) for the uncapped value, with a new class formed
at the zero-dwell probe. The feasible class trees need not attain their infima. -/
theorem requiredTreeValue_le_switch
    (classOf : I → Q) [∀ q, Fintype {i // classOf i = q}] (τ : ℝ) (hτ : 0 ≤ τ)
    (hsep : ∀ i j, classOf i ≠ classOf j → 0 < D b (hyp i) (hyp j))
    (hne : ∀ q, Nonempty (RequiredTree (fun i : {i // classOf i = q} => hyp i.val) D b
      (fun i j => max (g i.val j - τ*D a (hyp i.val) j) 0)))
    (prior : H → ℝ) (hp : ∀ i, 0 ≤ prior i) (s : A → ℝ) (c : A → A → ℝ) (κ : ℝ)
    (hs : ∀ a, 0 ≤ s a) (hc : ∀ a b, 0 ≤ c a b) (hκ : 0 ≤ κ)
    (haa : c a a = 0) :
    requiredTreeValue prior s c κ hyp D a g ≤
      (∑ i : I, prior (hyp i))*(s a*τ + κ*c a b) +
      ∑ q, requiredTreeValue prior s c κ (fun i : {i // classOf i = q} => hyp i.val) D b
        (fun i j => max (g i.val j - τ*D a (hyp i.val) j) 0) :=
  requiredTreeValue_le_switch_aux classOf τ hτ hsep hne prior hp s c κ haa id id
    (fun t i => t.cost_nonneg hs hc hκ i) (fun _ => le_rfl)

/-- The exact per-path capped Bellman inequality with one less
switch available in each new class. -/
theorem cappedRequiredTreeValue_le_switch
    (classOf : I → Q) [∀ q, Fintype {i // classOf i = q}] {τ : ℝ} (hτ : 0 ≤ τ)
    (hsep : ∀ i j, classOf i ≠ classOf j → 0 < D b (hyp i) (hyp j))
    (hne : ∀ q, Nonempty (RequiredTree (fun i : {i // classOf i = q} => hyp i.val) D b
      (fun i j => max (g i.val j - τ*D a (hyp i.val) j) 0)))
    (prior : H → ℝ) (hp : ∀ i, 0 ≤ prior i) (s : A → ℝ) (c : A → A → ℝ) (κ : ℝ)
    (hs : ∀ a, 0 ≤ s a) (hc : ∀ a b, 0 ≤ c a b) (hκ : 0 ≤ κ)
    (haa : c a a = 0) (r : ℕ) {floor : ℝ} (hf : 0 ≤ floor)
    (hpay : floor ≤ κ*c a b) :
    cappedRequiredTreeValue prior s c κ hyp D a g (((r:ℝ)+1)*floor) ≤
      (∑ i : I, prior (hyp i))*(s a*τ + κ*c a b) +
      ∑ q, cappedRequiredTreeValue prior s c κ (fun i : {i // classOf i = q} => hyp i.val) D b
        (fun i j => max (g i.val j - τ*D a (hyp i.val) j) 0) ((r:ℝ)*floor) := by
  have hp' : floor ≤ s a*τ + κ*c a b := by linarith only [hpay,mul_nonneg (hs a) hτ]
  apply requiredTreeValue_le_switch_aux classOf τ hτ hsep hne prior hp s c κ haa
    (fun j => min j (((r:ℝ)+1)*floor)) (fun j => min j ((r:ℝ)*floor))
    (fun t i => le_min (t.cost_nonneg hs hc hκ i) (by positivity))
  intro j
  simpa [add_sub_cancel_right] using
    (capped_continuation_cost_le (J := j) (r := (r:ℝ)+1) (costFloor := floor) hp')

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
