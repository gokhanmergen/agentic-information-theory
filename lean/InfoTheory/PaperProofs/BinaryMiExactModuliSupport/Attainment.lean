import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.FiniteAlphabet

/-! Compactness and finite-alphabet attainment of the continuity moduli. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity

namespace InfoTheory.PaperProofs.BinaryMiExactModuli

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

theorem continuous_entropy_term : Continuous negPLogP := by
  have h : Continuous (fun p : ℝ => -p * log2 p) := by
    refine (Real.continuous_mul_log.neg.div_const (Real.log 2)).congr fun p => ?_
    simp only [Pi.neg_apply, log2]
    ring
  change Continuous (fun p : ℝ => if p ≤ 0 then 0 else -p * log2 p)
  exact Continuous.if_le continuous_const h continuous_id continuous_const (fun p hp => by simp [hp])

theorem continuous_Gu : Continuous (Gu : (X → ℝ) → ℝ) := by
  unfold Gu
  exact (continuous_finsetSum _ fun x _ => continuous_entropy_term.comp (continuous_apply x)).sub
    (continuous_entropy_term.comp (continuous_finsetSum _ fun x _ => continuous_apply x))

theorem continuous_block_information : Continuous (J : (X × Y → ℝ) → ℝ) := by
  unfold J rows columnEntropy
  apply Continuous.sub
  · exact continuous_Gu.comp (continuous_pi fun x => continuous_finsetSum _ fun y _ =>
      continuous_apply (x, y))
  · exact continuous_finsetSum _ fun y _ => continuous_Gu.comp (continuous_pi fun x =>
      continuous_apply (x, y))

theorem continuous_conditioned_information :
    Continuous (fun R : X × Y × Z → ℝ => ∑ z, J (block R z)) :=
  continuous_finsetSum _ fun z _ => continuous_block_information.comp
    (continuous_pi fun a => continuous_apply (a.1, a.2, z))

set_option maxHeartbeats 500000 in
/-- Compactness of the two probability simplexes intersected with the closed
total-variation constraint gives a maximizer of any continuous signed gap. -/
theorem exists_gap_maximum {A : Type*} [Fintype A] (g : (A → ℝ) → ℝ)
    (hg : Continuous g) (R : ProbDist A) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ P Q : ProbDist A, tvDistance P Q ≤ ε ∧
      ∀ P' Q' : ProbDist A, tvDistance P' Q' ≤ ε →
        g P'.pmf - g Q'.pmf ≤ g P.pmf - g Q.pmf := by
  let simplex : Set (A → ℝ) := {R | (∀ a, 0 ≤ R a) ∧ (∑ a, R a) = 1}
  have hc : IsCompact simplex := by
    have hclosed : IsClosed simplex := by
      have heq : simplex = (⋂ a, {F | 0 ≤ F a}) ∩ {F | ∑ a, F a = 1} := by
        ext F
        simp [simplex]
      rw [heq]
      exact (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter
        (isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const)
    refine (isCompact_univ_pi fun _ => isCompact_Icc (α := ℝ) (a := 0) (b := 1)).of_isClosed_subset
      hclosed fun F hF a _ => ⟨hF.1 a, ?_⟩
    exact (Finset.single_le_sum (fun b _ => hF.1 b) (Finset.mem_univ a)).trans_eq hF.2
  let dist (p : (A → ℝ) × (A → ℝ)) : ℝ := (1 / 2 : ℝ) * ∑ a, |p.1 a - p.2 a|
  have hd : Continuous dist := by
    unfold dist
    refine continuous_const.mul (continuous_finsetSum _ fun a _ =>
      ((((continuous_apply a).comp continuous_fst).sub
        ((continuous_apply a).comp continuous_snd))).abs)
  let choices := (simplex ×ˢ simplex) ∩ {p | dist p ≤ ε}
  have hn : choices.Nonempty := ⟨(R.pmf, R.pmf), ⟨⟨R.nonneg, R.sum_one⟩, ⟨R.nonneg, R.sum_one⟩⟩,
    show tvDistance R R ≤ ε by simpa [tvDistance_self] using hε⟩
  have hchoices : IsCompact choices := (hc.prod hc).inter_right (isClosed_le hd continuous_const)
  have hobj : Continuous (fun p : (A → ℝ) × (A → ℝ) => g p.1 - g p.2) :=
    (hg.comp continuous_fst).sub (hg.comp continuous_snd)
  obtain ⟨p, hp, hm⟩ := hchoices.exists_isMaxOn hn hobj.continuousOn
  have hp₁ : p.1 ∈ simplex := hp.1.1
  have hp₂ : p.2 ∈ simplex := hp.1.2
  refine ⟨⟨p.1, hp₁.1, hp₁.2⟩, ⟨p.2, hp₂.1, hp₂.2⟩, hp.2, ?_⟩
  intro P' Q' h
  have hq : (P'.pmf, Q'.pmf) ∈ choices :=
    ⟨⟨⟨P'.nonneg, P'.sum_one⟩, ⟨Q'.nonneg, Q'.sum_one⟩⟩, h⟩
  exact isMaxOn_iff.mp hm _ hq

/-- The unbounded-output MI modulus is attained on the d-by-d alphabet. -/
private theorem mi_modulus_attained_of_two_le {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ P Q : ProbDist (Fin d × Fin d), tvDistance P Q ≤ ε ∧
      (∀ x t, x ≠ t → P.pmf (x, t) = 0) ∧
      mutualInfo P - mutualInfo Q = miModulus d ε := by
  obtain ⟨p, q, ht, hmax⟩ := exists_gap_maximum J continuous_block_information (diagUnif d hd) hε
  simp only [← mi_eq_block] at hmax
  let e : Fin d ≃ Fin d := Equiv.refl _
  obtain ⟨P, Q, hPQ, hdiag, _, _, hI⟩ := mi_output_compression_fin e p q
  have hPQε := hPQ.trans ht
  have hPnonneg : 0 ≤ mutualInfo P - mutualInfo Q :=
    (by simpa using hmax p p (by rwa [tvDistance_self]) : 0 ≤ mutualInfo p - mutualInfo q).trans hI
  refine ⟨P, Q, hPQε, hdiag, le_antisymm ?_ ?_⟩
  · apply le_miModulus hd
    exact ⟨Fin d, Fin d, inferInstance, inferInstance, P, Q, by simp, hPQε,
      (abs_of_nonneg hPnonneg).symm⟩
  · apply csSup_le (miGapSet_nonempty hd hε)
    rintro t ⟨X, Y, _, _, A, B, hcard, hAB, rfl⟩
    suffices aux : ∀ {X Y : Type} [Fintype X] [Fintype Y]
        (A B : ProbDist (X × Y)), Fintype.card X = d → tvDistance A B ≤ ε →
          mutualInfo A - mutualInfo B ≤ mutualInfo P - mutualInfo Q by
      by_cases h : Fintype.card X ≤ Fintype.card Y
      · rw [min_eq_left h] at hcard
        exact abs_le.mpr ⟨by linarith [aux B A hcard (by rwa [tvDistance_comm])], aux A B hcard hAB⟩
      · rw [min_eq_right (le_of_not_ge h)] at hcard
        have hs := (tvDistance_map_le Prod.swap A B).trans hAB
        have hs' : tvDistance (B.map Prod.swap) (A.map Prod.swap) ≤ ε := by rwa [tvDistance_comm]
        have h1 := aux _ _ hcard hs
        have h2 := aux _ _ hcard hs'
        rw [mutualInfo_swap, mutualInfo_swap] at h1 h2
        exact abs_le.mpr ⟨by linarith, h1⟩
    intro X Y _ _ A B hc ht
    obtain ⟨A', B', ht', _, _, _, hAB⟩ := mi_output_compression_fin (Fintype.equivFinOfCardEq hc) A B
    exact hAB.trans ((hmax A' B' (ht'.trans ht)).trans hI)

/-- A one-symbol smaller alphabet makes every conditional information gap zero. -/
theorem cmi_gap_of_card_one {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (hcard : min (Fintype.card A) (Fintype.card B) = 1) (P Q : ProbDist (A × B × C)) :
    |condMutualInfo P - condMutualInfo Q| = 0 := by
  have hA : 1 ≤ Fintype.card A := hcard ▸ min_le_left _ _
  have hB : 1 ≤ Fintype.card B := hcard ▸ min_le_right _ _
  let : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  let : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  exact le_antisymm (by simpa [hcard, log2] using cmi_abs_sub_le_log P Q) (abs_nonneg _)

/-- The unbounded-output MI modulus is attained on the d-by-d alphabet for every
positive input dimension. -/
theorem mi_modulus_attained {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ P Q : ProbDist (Fin d × Fin d), tvDistance P Q ≤ ε ∧
      (∀ x t, x ≠ t → P.pmf (x, t) = 0) ∧
      mutualInfo P - mutualInfo Q = miModulus d ε := by
  by_cases hd' : 2 ≤ d
  · exact mi_modulus_attained_of_two_le hd' hε
  have : d = 1 := by omega
  subst d
  let R : ProbDist (Fin 1 × Fin 1) := ProbDist.uniform
  have hset : miGapSet 1 ε = {0} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
    · exact ⟨Fin 1, Fin 1, inferInstance, inferInstance, R, R, by simp,
        by rwa [tvDistance_self], by simp⟩
    · rintro t ⟨A, B, _, _, P, Q, hcard, _, rfl⟩
      simpa only [← mutualInfo_eq_withUnit] using cmi_gap_of_card_one hcard (withUnit P) (withUnit Q)
  refine ⟨R, R, by rwa [tvDistance_self], fun x t h => (h (Subsingleton.elim x t)).elim, ?_⟩
  rw [miModulus, hset, csSup_singleton, sub_self]

end InfoTheory.PaperProofs.BinaryMiExactModuli
