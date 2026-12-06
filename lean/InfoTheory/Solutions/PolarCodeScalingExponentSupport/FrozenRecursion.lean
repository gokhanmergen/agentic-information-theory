import InfoTheory.Solutions.PolarCodeScalingExponentSupport.LikelihoodFactor
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.SCError

/-!
# Exact recursion for the frozen BSC likelihood

At the next depth the current row is sent through independent copies of
the one-step bit-channel, expressed here using unnormalized likelihoods.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open Problems.PolarCodeScalingExponent

/-- Regard a tensor word as a table whose rows are indexed by its first digit. -/
def tensorWordRows (ℓ m : ℕ) : PolarWord ℓ (m + 1) ≃ (Fin ℓ → PolarWord ℓ m) where
  toFun u i j := u (Fin.cons i j)
  invFun v j := v (j 0) (Fin.tail j)
  left_inv u := by
    funext j
    change u (Fin.cons (j 0) (Fin.tail j)) = u j
    rw [Fin.cons_self_tail]
  right_inv v := by funext i j; simp [Fin.tail]

private theorem raw_prefix_rowMajor {ℓ m : ℕ} (hℓ : 0 < ℓ) (a : Fin ℓ) (b : Fin (ℓ ^ m))
    (u v : PolarWord ℓ (m + 1)) :
    polarPrefix hℓ (rowMajorIndex ℓ m (a, b)) u = polarPrefix hℓ (rowMajorIndex ℓ m (a, b)) v ↔
      (∀ i, i < a → tensorWordRows ℓ m u i = tensorWordRows ℓ m v i) ∧
      polarPrefix hℓ b (tensorWordRows ℓ m u a) =
        polarPrefix hℓ b (tensorWordRows ℓ m v a) := by
  let t := rowMajorIndex ℓ m (a, b)
  have htensor (i : Fin ℓ) (j : Fin (ℓ ^ m)) (hij : rowMajorIndex ℓ m (i, j) < t)
      (h : polarPrefix hℓ t u = polarPrefix hℓ t v) :
      u (Fin.cons i (polarIdx ℓ m hℓ j)) = v (Fin.cons i (polarIdx ℓ m hℓ j)) := by
    have h := congrFun h ⟨(rowMajorIndex ℓ m (i, j)).val, hij⟩
    change u (polarIdx ℓ (m + 1) hℓ (rowMajorIndex ℓ m (i, j))) =
      v (polarIdx ℓ (m + 1) hℓ (rowMajorIndex ℓ m (i, j))) at h
    rwa [polarIdx_rowMajor] at h
  constructor
  · intro h
    constructor
    · intro i hi
      funext j
      obtain ⟨s, rfl⟩ := (polarIndexEquiv ℓ m hℓ).surjective j
      exact htensor i s ((rowMajorIndex_lt_iff i a s b).mpr (Or.inl hi)) h
    · funext s
      let j : Fin (ℓ ^ m) := ⟨s.val, s.isLt.trans b.isLt⟩
      exact htensor a j ((rowMajorIndex_lt_iff a a j b).mpr (Or.inr ⟨rfl, s.isLt⟩)) h
  · rintro ⟨hprev, hcur⟩
    funext s
    let j : Fin (ℓ ^ (m + 1)) := ⟨s.val, s.isLt.trans t.isLt⟩
    obtain ⟨⟨i, k⟩, he⟩ := (rowMajorIndex ℓ m).surjective j
    have hlt : rowMajorIndex ℓ m (i, k) < t := by rw [he]; exact s.isLt
    change u (polarIdx ℓ (m + 1) hℓ j) = v (polarIdx ℓ (m + 1) hℓ j)
    rw [← he, polarIdx_rowMajor]
    rcases (rowMajorIndex_lt_iff i a k b).mp hlt with hi | ⟨rfl, hk⟩
    · exact congrFun (hprev i hi) _
    · exact congrFun hcur ⟨k.val, hk⟩

/-- Exact unnormalized recursive likelihood in the frozen scalar SC order.
The earlier raw rows determine the outer prefixes, and every later row is
summed over its entire alphabet. -/
theorem frozen_bitChannelLik_row_factor {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (hG : IsInvertibleKernel ℓ G)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (a : Fin ℓ) (b : Fin (ℓ ^ m))
    (y : PolarOutput ℓ (m + 1)) (u : PolarWord ℓ (m + 1)) (vbit : ZMod 2) :
    bitChannelLik ℓ (m + 1) hℓ G p hp₀ hp₁ (rowMajorIndex ℓ m (a, b)) y
      (polarPrefix hℓ (rowMajorIndex ℓ m (a, b)) u) vbit =
      ∑ v : PolarWord ℓ m,
        if polarPrefix hℓ b v = polarPrefix hℓ b (tensorWordRows ℓ m u a) ∧
            v (polarIdx ℓ m hℓ b) = vbit then
          ∏ j : Fin m → Fin ℓ, ∑ z : Fin ℓ → ZMod 2,
            if (∀ i, i < a → z i = polarEncode ℓ m G (tensorWordRows ℓ m u i) j) ∧
                z a = polarEncode ℓ m G v j then
              ∏ k : Fin ℓ, (bsc p hp₀ hp₁).trans (decide ((∑ i, z i * G i k) = 1))
                (y (Fin.cons k j))
            else 0
        else 0 := by
  classical
  let t := rowMajorIndex ℓ m (a, b)
  let r := tensorWordRows ℓ m
  let e := Equiv.ofBijective (polarEncode ℓ m G) (polarEncode_bijective ℓ m G hG)
  let accept (v : PolarWord ℓ m) :=
    polarPrefix hℓ b v = polarPrefix hℓ b (r u a) ∧ v (polarIdx ℓ m hℓ b) = vbit
  let w (j : Fin m → Fin ℓ) (z : Fin ℓ → ZMod 2) :=
    ∏ k : Fin ℓ, (bsc p hp₀ hp₁).trans (decide ((∑ i, z i * G i k) = 1)) (y (Fin.cons k j))
  have hweight (raw : PolarWord ℓ (m + 1)) :
      polarBscWeight G p hp₀ hp₁ raw y = ∏ j, w j (fun i => e (r raw i) j) := by
    unfold polarBscWeight
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin ℓ)).prod_comp, Fintype.prod_prod_type_right]
    simp only [Fin.consEquiv_apply, polarEncode_row_then_column]
    rfl
  have hfactor := tensor_likelihood_factor a e (r u) accept w
  refine Eq.trans ?_ (Eq.trans hfactor ?_)
  swap
  · exact Finset.sum_congr rfl fun v _ => by
      by_cases hv : accept v
      · have hv' : polarPrefix hℓ b v = polarPrefix hℓ b (tensorWordRows ℓ m u a) ∧
            v (polarIdx ℓ m hℓ b) = vbit := hv
        rw [ite_eq_left hv, ite_eq_left hv']
        rfl
      · have hv' : ¬ (polarPrefix hℓ b v = polarPrefix hℓ b (tensorWordRows ℓ m u a) ∧
            v (polarIdx ℓ m hℓ b) = vbit) := hv
        rw [ite_eq_right hv, ite_eq_right hv']
  unfold bitChannelLik
  rw [← r.symm.sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hcond :
      ((∀ s : Fin t.val, (r.symm z) (polarIdx ℓ (m + 1) hℓ ⟨s.val, s.isLt.trans t.isLt⟩) =
        polarPrefix hℓ t u s) ∧ (r.symm z) (polarIdx ℓ (m + 1) hℓ t) = vbit) ↔
        (∀ i, i < a → z i = r u i) ∧ accept (z a) := by
    change ((∀ s, polarPrefix hℓ t (r.symm z) s = polarPrefix hℓ t u s) ∧
      (r.symm z) (polarIdx ℓ (m + 1) hℓ t) = vbit) ↔ _
    rw [← funext_iff (f := polarPrefix hℓ t (r.symm z)) (g := polarPrefix hℓ t u),
      raw_prefix_rowMajor hℓ a b (r.symm z) u, polarIdx_rowMajor hℓ a b]
    change (((∀ i, i < a → r (r.symm z) i = r u i) ∧
        polarPrefix hℓ b (r (r.symm z) a) = polarPrefix hℓ b (r u a)) ∧
        r (r.symm z) a (polarIdx ℓ m hℓ b) = vbit) ↔ _
    simp only [r.apply_symm_apply, accept, and_assoc]
  change (if (∀ s : Fin t.val, (r.symm z) (polarIdx ℓ (m + 1) hℓ ⟨s.val, s.isLt.trans t.isLt⟩) =
       polarPrefix hℓ t u s) ∧ (r.symm z) (polarIdx ℓ (m + 1) hℓ t) = vbit
    then polarBscWeight G p hp₀ hp₁ (r.symm z) y else 0) = _
  by_cases hz : (∀ i, i < a → z i = r u i) ∧ accept (z a)
  · rw [ite_eq_left (hcond.mpr hz), ite_eq_left hz, hweight, r.apply_symm_apply]
  · rw [ite_eq_right (fun h => hz (hcond.mp h)), ite_eq_right hz]

run_cmd do
  let decl := ``frozen_bitChannelLik_row_factor
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
