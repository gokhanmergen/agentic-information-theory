import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.PairedTransport

/-! The exact Shearer deficit of a flat cube of independent spin pairs. -/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known.Operational
open Set

namespace InfoTheory.PaperProofs.ShearerGibbsStability

private def pairIndex (m : ℕ) : Fin m × Fin 2 ≃ Fin (m * 2) := finProdFinEquiv

/-- Identify a tuple of ordered spin pairs with a Boolean cube. -/
def flattenPairs (m : ℕ) : SpinPairs m ≃ (Fin (m * 2) → Bool) where
  toFun x i := let j := (pairIndex m).symm i
    if j.2 = 0 then (x j.1).1 else (x j.1).2
  invFun x j := (x (pairIndex m (j, 0)), x (pairIndex m (j, 1)))
  left_inv x := by
    funext j
    simp [show (1 : Fin 2) ≠ 0 by decide]
  right_inv x := by
    funext i
    obtain ⟨⟨j, b⟩, rfl⟩ := (pairIndex m).surjective i
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with rfl | rfl <;> simp [show (1 : Fin 2) ≠ 0 by decide]

/-- The paired source living on the ordinary cube of dimension `2m`. -/
noncomputable def flatPairedSource (m : ℕ) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    ProbDist (Fin (m * 2) → Bool) :=
  (pairedSource m t ht).map (flattenPairs m)

private theorem pairMass {m : ℕ} (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1)
    (x : Fin (m * 2) → Bool) :
    (flatPairedSource m t ht).pmf x =
      ∏ j, (1 / 2) * spinTransition t (x (pairIndex m (j, 0))) (x (pairIndex m (j, 1))) := by
  rw [flatPairedSource, map_equiv_pmf]
  rfl

private theorem flatPaired_siteEntropy {m : ℕ} (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1)
    (i : Fin (m * 2)) :
    siteEntropy (flatPairedSource m t ht) i = binaryEntropy ((1 - t) / 2) := by
  let μ := flatPairedSource m t ht
  obtain ⟨⟨j, b⟩, rfl⟩ := (pairIndex m).surjective i
  let i := pairIndex m (j, b)
  rw [siteEntropy_as_mean]
  have hrow (c : Complement (fun _ : Fin (m * 2) => Bool) i)
      (hc : (μ.map (dropSite i)).pmf c ≠ 0) :
      ∃ a : Bool, dmcRow (siteChannel μ i) c = dmcRow (spinChannel t ht) a := by
    classical
    let z := putSite i c false
    let a := if b = 0 then z (pairIndex m (j, 1)) else z (pairIndex m (j, 0))
    let W := (1 / 2) * ∏ k ∈ Finset.univ.erase j,
      (1 / 2) * spinTransition t (z (pairIndex m (k, 0))) (z (pairIndex m (k, 1)))
    have haway (v : Bool) (p : Fin m × Fin 2) (hp : p ≠ (j, b)) :
        putSite i c v (pairIndex m p) = z (pairIndex m p) := by
      have hp' : pairIndex m p ≠ i := (pairIndex m).injective.ne hp
      rw [insert_away _ _ _ _ hp']
      exact (insert_away _ _ _ _ hp').symm
    have hmass (v : Bool) : μ.pmf (putSite i c v) = W * spinTransition t a v := by
      rw [pairMass]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hout : (∏ k ∈ Finset.univ.erase j,
          (1 / 2) * spinTransition t (putSite i c v (pairIndex m (k, 0)))
            (putSite i c v (pairIndex m (k, 1)))) =
          ∏ k ∈ Finset.univ.erase j,
            (1 / 2) * spinTransition t (z (pairIndex m (k, 0))) (z (pairIndex m (k, 1))) := by
        apply Finset.prod_congr rfl
        intro k hk
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        rw [haway v _ (fun e => hkj (congrArg Prod.fst e)),
          haway v _ (fun e => hkj (congrArg Prod.fst e))]
      rw [hout]
      have hb : b = 0 ∨ b = 1 := by omega
      rcases hb with hb | hb
      · have hv : putSite i c v (pairIndex m (j, 0)) = v := by
          rw [← hb]; exact insert_at i c v
        rw [hv, haway v _ (by rw [hb]; intro he; exact (show (1 : Fin 2) ≠ 0 by decide) (congrArg Prod.snd he)),
          spinTransition_comm t v]
        simp only [a, hb, ite_true, W]
        ring
      · have hv : putSite i c v (pairIndex m (j, 1)) = v := by
          rw [← hb]; exact insert_at i c v
        rw [hv, haway v _ (by rw [hb]; intro he; exact (show (0 : Fin 2) ≠ 1 by decide) (congrArg Prod.snd he))]
        simp only [a, hb, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), W]
        ring
    have hW : (μ.map (dropSite i)).pmf c = W := by
      have h := congrArg (fun g : Bool → ℝ => ∑ v, g v) (funext fun v =>
        (siteChannel_weighted μ i c v).trans (hmass v))
      simpa only [← Finset.mul_sum, DMC.sum_one, spinTransition_sum, mul_one] using h
    refine ⟨a, probDist_eq_of_pmf fun v => ?_⟩
    apply mul_left_cancel₀ hc
    have h := (siteChannel_weighted μ i c v).trans (hmass v)
    rw [← hW] at h
    exact h
  change (∑ c, (μ.map (dropSite i)).pmf c * shannonEntropy (dmcRow (siteChannel μ i) c)) = _
  calc
    _ = ∑ c, (μ.map (dropSite i)).pmf c * binaryEntropy ((1 - t) / 2) := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : (μ.map (dropSite i)).pmf c = 0
      · simp [hc]
      · obtain ⟨a, h⟩ := hrow c hc
        rw [h, rowEntropy_spin]
    _ = _ := by rw [← Finset.sum_mul, ProbDist.sum_one, one_mul]

/-- The abstract paired budget used by the lower bound is exactly the
Shearer deficit of the flat paired law. -/
theorem flatPairedSource_deficit (m : ℕ) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    shearerDeficit (flatPairedSource m t ht) = m * binaryPairDeficit t := by
  unfold shearerDeficit
  simp_rw [flatPaired_siteEntropy]
  have h := shannonEntropy_map_equiv (flattenPairs m) (pairedSource m t ht)
  change shannonEntropy (flatPairedSource m t ht) = _ at h
  unfold pairedSource at h
  rw [shannonEntropy_iidDist, dmc_joint_shannonEntropy, fairBool_entropy] at h
  simp_rw [rowEntropy_spin, ← Finset.sum_mul, ProbDist.sum_one, one_mul] at h
  rw [h]
  simp [binaryPairDeficit]
  ring

/-- Pair-indexed normalized Hamming distance is the ordinary distance on
the flattened spin cube. -/
theorem pairedDistance_eq_normalizedHamming {m : ℕ} (x y : SpinPairs m) :
    pairedDistance x y = normalizedHamming (flattenPairs m x) (flattenPairs m y) := by
  unfold pairedDistance normalizedHamming hammingCount
  have h : (∑ i, mismatch (flattenPairs m x i) (flattenPairs m y i)) =
      ∑ j : Fin m, (mismatch (x j).1 (y j).1 + mismatch (x j).2 (y j).2) := by
    calc
      _ = ∑ p : Fin m × Fin 2, mismatch (flattenPairs m x (pairIndex m p))
          (flattenPairs m y (pairIndex m p)) := (Fintype.sum_equiv (pairIndex m) _ _ (fun _ => rfl)).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, flattenPairs, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
          ite_true, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
  rw [h, Nat.cast_mul, Nat.cast_ofNat, mul_comm (m : ℝ) 2]

/-- The paired lower bound with the Shearer deficit of the flattened law
as the information budget. -/
theorem flatPaired_transport_square_root {m : ℕ} (hm : 0 < m) {U : Type*} [Fintype U]
    (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) (1 / 4)) (J : ProbDist (SpinPairs m × U))
    (hJ : J.fst = pairedSource m t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (hbudget : mutualInfo J ≤ shearerDeficit
      (flatPairedSource m t ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    (R : U → ProbDist (SpinPairs m × SpinPairs m))
    (hRf : ∀ u, (R u).fst = conditionalRow J u)
    (hprod : ∀ u (j : Fin m), let Q := (R u).snd.map (fun x => x j); Q = Q.fst.prod Q.snd) :
    Real.sqrt (Real.log 2 * shearerDeficit
      (flatPairedSource m t ⟨by linarith [ht.1], by linarith [ht.2]⟩) / (m * 2 : ℕ)) / 16 ≤
      mean J.snd (fun u => mean (R u) (fun z =>
        normalizedHamming (flattenPairs m z.1) (flattenPairs m z.2))) := by
  rw [flatPairedSource_deficit] at hbudget ⊢
  simp_rw [← pairedDistance_eq_normalizedHamming]
  have h := paired_transport_square_root hm t ht J hJ hbudget R hRf hprod
  rw [Nat.cast_mul, Nat.cast_ofNat]
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hratio : Real.log 2 * ((m : ℝ) * binaryPairDeficit t) / ((m : ℝ) * 2) =
      Real.log 2 * binaryPairDeficit t / 2 := by field_simp
  rw [hratio]
  exact h

end InfoTheory.PaperProofs.ShearerGibbsStability
