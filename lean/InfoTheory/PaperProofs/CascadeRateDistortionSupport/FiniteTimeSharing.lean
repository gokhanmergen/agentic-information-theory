import InfoTheory.PaperProofs.CascadeRateDistortionSupport.FiniteInformation

/-!
# Finite time-sharing laws with a tagged conditioning alphabet

The tag remains part of the auxiliary. Entropy of the tagged law splits
into entropy of the tag and an average of conditional entropies.
-/

open scoped BigOperators
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CascadeRateDistortion

variable {I A : Type*} [Fintype I] [Fintype A]
variable {S B : I → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (B i)]

/-- Sample a tag, then sample from a finite distribution over its fiber. -/
def cascadeTaggedDist (p : ProbDist I) (q : (i : I) → ProbDist (S i)) : ProbDist (Sigma S) where
  pmf z := p.pmf z.1 * (q z.1).pmf z.2
  nonneg z := mul_nonneg (p.nonneg _) ((q z.1).nonneg _)
  sum_one := by
    rw [Fintype.sum_sigma]
    simp [← Finset.mul_sum, (q _).sum_one, p.sum_one]

/-- A tag-preserving deterministic map pushes each conditional law separately. -/
theorem cascadeTaggedDist_map (p : ProbDist I) (q : (i : I) → ProbDist (S i))
    (f : (i : I) → S i → B i) :
    (cascadeTaggedDist p q).map (fun z => ⟨z.1,f z.1 z.2⟩) =
      cascadeTaggedDist p (fun i => (q i).map (f i)) := by
  classical
  apply cascade_probDist_ext
  rintro ⟨i,b⟩
  simp only [ProbDist.map, cascadeTaggedDist]
  rw [Fintype.sum_sigma, Finset.sum_eq_single i, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : f i s = b <;> simp [h]
  · intro j _ hj
    exact Finset.sum_eq_zero fun s _ =>
      if_neg (fun h => hj (congrArg Sigma.fst h))
  · exact fun h => (h (Finset.mem_univ i)).elim

/-- Dropping the tag gives the corresponding finite average of the pushed PMFs. -/
theorem cascadeTaggedDist_untag_pmf (p : ProbDist I) (q : (i : I) → ProbDist (S i))
    (f : (i : I) → S i → A) (a : A) :
    ((cascadeTaggedDist p q).map (fun z => f z.1 z.2)).pmf a =
      ∑ i, p.pmf i * ((q i).map (f i)).pmf a := by
  classical
  simp only [ProbDist.map, cascadeTaggedDist]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : f i s = a <;> simp [h]

theorem cascadeTaggedDist_const_marginal (p : ProbDist I) (q : (i : I) → ProbDist (S i))
    (f : (i : I) → S i → A) (P : ProbDist A) (h : ∀ i, (q i).map (f i) = P) :
    (cascadeTaggedDist p q).map (fun z => f z.1 z.2) = P := by
  apply cascade_probDist_ext
  intro a
  rw [cascadeTaggedDist_untag_pmf]
  simp_rw [h]
  rw [← Finset.sum_mul, p.sum_one, one_mul]

theorem cascadeTaggedDist_entropy (p : ProbDist I) (q : (i : I) → ProbDist (S i)) :
    shannonEntropy (cascadeTaggedDist p q) =
      shannonEntropy p + ∑ i, p.pmf i * shannonEntropy (q i) := by
  change (∑ z : Sigma S, negPLogP (p.pmf z.1 * (q z.1).pmf z.2)) = _
  rw [Fintype.sum_sigma]
  have component (i : I) (s : S i) :
      negPLogP (p.pmf i * (q i).pmf s) =
        p.pmf i * negPLogP ((q i).pmf s) + (q i).pmf s * negPLogP (p.pmf i) :=
    negPLogP_mul (p.nonneg _) ((q i).nonneg _)
  simp_rw [component, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, (q _).sum_one,
    one_mul]
  unfold shannonEntropy
  ring

private def cascadeTaggedPairEquiv : (A × Sigma B) ≃ Sigma (fun i => A × B i) where
  toFun z := ⟨z.2.1,(z.1,z.2.2)⟩
  invFun z := (z.2.1,⟨z.1,z.2.2⟩)
  left_inv := fun ⟨a,⟨i,b⟩⟩ => rfl
  right_inv := fun ⟨i,⟨a,b⟩⟩ => rfl

set_option maxHeartbeats 600000 in
/-- Conditioning on the tag and a fiberwise variable averages the
fiberwise conditional entropies. -/
theorem cascadeConditionalEntropy_timeShare
    (p : ProbDist I) (q : (i : I) → ProbDist (S i))
    (a : (i : I) → S i → A) (b : (i : I) → S i → B i) :
    cascadeConditionalEntropy (cascadeTaggedDist p q) (fun z => a z.1 z.2)
      (fun z => (⟨z.1,b z.1 z.2⟩ : Sigma B)) =
      ∑ i, p.pmf i * cascadeConditionalEntropy (q i) (a i) (b i) := by
  have h := cascadeEntropy_reorder (cascadeTaggedDist p q)
    (fun z => (a z.1 z.2,(⟨z.1,b z.1 z.2⟩ : Sigma B))) cascadeTaggedPairEquiv
  change cascadeEntropy (cascadeTaggedDist p q)
    (fun z => (⟨z.1,(a z.1 z.2,b z.1 z.2)⟩ : Sigma (fun i => A × B i))) =
    cascadeEntropy (cascadeTaggedDist p q) (fun z => (a z.1 z.2,(⟨z.1,b z.1 z.2⟩ : Sigma B))) at h
  unfold cascadeConditionalEntropy
  rw [← h]
  unfold cascadeEntropy
  rw [cascadeTaggedDist_map p q (fun i s => (a i s,b i s)), cascadeTaggedDist_map p q b,
    cascadeTaggedDist_entropy, cascadeTaggedDist_entropy]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

theorem cascadeExpectation_tagged (p : ProbDist I) (q : (i : I) → ProbDist (S i))
    (f : (i : I) → S i → ℝ) :
    cascadeExpectation (cascadeTaggedDist p q) (fun z => f z.1 z.2) =
      ∑ i, p.pmf i * cascadeExpectation (q i) (f i) := by
  simp only [cascadeExpectation, cascadeTaggedDist, Fintype.sum_sigma, mul_assoc,
    Finset.mul_sum]

private def cascadeTaggedPairRightEquiv (C : Type*) :
    (Sigma B × C) ≃ Sigma (fun i => B i × C) where
  toFun z := ⟨z.1.1,(z.1.2,z.2)⟩
  invFun z := (⟨z.1,z.2.1⟩,z.2.2)
  left_inv := fun ⟨⟨i,b⟩,c⟩ => rfl
  right_inv := fun ⟨i,⟨b,c⟩⟩ => rfl

theorem cascadeConditionalEntropy_timeShare_right {C : Type*} [Fintype C]
    (p : ProbDist I) (q : (i : I) → ProbDist (S i))
    (a : (i : I) → S i → A) (b : (i : I) → S i → B i) (c : (i : I) → S i → C) :
    cascadeConditionalEntropy (cascadeTaggedDist p q) (fun z => a z.1 z.2)
      (fun z => ((⟨z.1,b z.1 z.2⟩ : Sigma B),c z.1 z.2)) =
      ∑ i, p.pmf i * cascadeConditionalEntropy (q i) (a i) (fun s => (b i s,c i s)) := by
  rw [← cascadeConditionalEntropy_condition_reorder _ _ _ (cascadeTaggedPairRightEquiv C)]
  exact cascadeConditionalEntropy_timeShare p q a (fun i s => (b i s,c i s))

theorem cascadeConditionalEntropy_timeShare_middle {C D : Type*} [Fintype C] [Fintype D]
    (p : ProbDist I) (q : (i : I) → ProbDist (S i))
    (a : (i : I) → S i → A) (b : (i : I) → S i → B i)
    (c : (i : I) → S i → C) (d : (i : I) → S i → D) :
    cascadeConditionalEntropy (cascadeTaggedDist p q) (fun z => a z.1 z.2)
      (fun z => (c z.1 z.2,(⟨z.1,b z.1 z.2⟩ : Sigma B),d z.1 z.2)) =
      ∑ i, p.pmf i * cascadeConditionalEntropy (q i) (a i) (fun s => (c i s,b i s,d i s)) := by
  let e := (Equiv.refl C |>.prodCongr (cascadeTaggedPairRightEquiv D)).trans
    (cascadeTaggedPairEquiv (A := C) (B := fun i => B i × D))
  rw [← cascadeConditionalEntropy_condition_reorder _ _ _ e]
  exact cascadeConditionalEntropy_timeShare p q a (fun i s => (c i s,b i s,d i s))

end InfoTheory.PaperProofs.CascadeRateDistortion
