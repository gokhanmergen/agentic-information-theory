import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.Attainment
import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.Pivot

/-! Support reduction of the conditioning variable by pivoting the block weights. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity

namespace InfoTheory.PaperProofs.BinaryMiExactModuli

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

private lemma block_zero : J (0 : X × Y → ℝ) = 0 := by
  have h : rows (0 : X × Y → ℝ) = fun _ => 0 := by
    funext x
    change (∑ y : Y, (0 : ℝ)) = 0
    simp
  simp [J, h, columnEntropy, Gu_zero]

private lemma overlap_smul {c : ℝ} (hc : 0 ≤ c) (p q : X × Y → ℝ) :
    overlap (fun a => c * p a) (fun a => c * q a) = c * overlap p q := by
  simp only [overlap, mul_min_of_nonneg _ _ hc, Finset.mul_sum]

private lemma read_extended_sum {A B E : Type*} [Fintype A] [Fintype B] [Zero E]
    (e : A ↪ B) (R : A → E) (g : E → ℝ) (hg : g 0 = 0) :
    ∑ b, g (Function.extend e R 0 b) = ∑ a, g (R a) := by
  classical
  calc
    ∑ b, g (Function.extend e R 0 b) =
        ∑ b, Function.extend e (g ∘ R) 0 b := by
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : ∃ a, e a = b
      · obtain ⟨a, rfl⟩ := hb
        rw [e.injective.extend_apply, e.injective.extend_apply]
        rfl
      · simp [Function.extend_apply' _ _ _ hb, hg]
    _ = _ := Finset.sum_extend_zero_of_injective _ e.injective (fun _ => Finset.mem_univ _)

private lemma overlap_by_block {T : Type*} [Fintype T] (A B : ProbDist (X × Y × T)) :
    (∑ a, min (A.pmf a) (B.pmf a)) = ∑ t, overlap (block A.pmf t) (block B.pmf t) := by
  rw [sum_triple_reorder]
  simp [overlap, block, Fintype.sum_prod_type]

/-- Keep the marginals of each retained pair of blocks proportional to the
original block, while using at most three conditioning letters. -/
theorem cmi_three_letters (P Q : ProbDist (X × Y × Z)) :
    ∃ P' Q' : ProbDist (X × Y × Fin 3), tvDistance P' Q' = tvDistance P Q ∧
      condMutualInfo P - condMutualInfo Q ≤ condMutualInfo P' - condMutualInfo Q' := by
  classical
  let p (z : Z) := block P.pmf z
  let q (z : Z) := block Q.pmf z
  let mass (r : X × Y → ℝ) := ∑ a, r a
  have hp (z : Z) (a : X × Y) : 0 ≤ p z a := P.nonneg _
  have hq (z : Z) (a : X × Y) : 0 ≤ q z a := Q.nonneg _
  have hmassP : ∑ z, mass (p z) = 1 := by
    rw [← P.sum_one, sum_triple_reorder]
    simp [mass, p, block, Fintype.sum_prod_type]
  have hmassQ : ∑ z, mass (q z) = 1 := by
    rw [← Q.sum_one, sum_triple_reorder]
    simp [mass, q, block, Fintype.sum_prod_type]
  let w (z : Z) := (mass (p z) + mass (q z)) / 2
  have hw (z : Z) : 0 ≤ w z := div_nonneg
    (add_nonneg (Finset.sum_nonneg fun a _ => hp z a) (Finset.sum_nonneg fun a _ => hq z a)) (by norm_num)
  let U (z : Z) (a : X × Y) := (w z)⁻¹ * p z a
  let V (z : Z) (a : X × Y) := (w z)⁻¹ * q z a
  have hU (z) (a) : 0 ≤ U z a := mul_nonneg (inv_nonneg.mpr (hw z)) (hp z a)
  have hV (z) (a) : 0 ≤ V z a := mul_nonneg (inv_nonneg.mpr (hw z)) (hq z a)
  have hinitialP (z : Z) (a : X × Y) : w z * U z a = p z a := by
    by_cases hz : w z = 0
    · have hmassPz : mass (p z) = 0 := by
        change (mass (p z) + mass (q z)) / 2 = 0 at hz
        linarith [show 0 ≤ mass (p z) from Finset.sum_nonneg fun a _ => hp z a,
          show 0 ≤ mass (q z) from Finset.sum_nonneg fun a _ => hq z a]
      simp [hz, (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hp z a)).mp hmassPz a (Finset.mem_univ a)]
    · simp [U, hz]
  have hinitialQ (z : Z) (a : X × Y) : w z * V z a = q z a := by
    by_cases hz : w z = 0
    · have hmassQz : mass (q z) = 0 := by
        change (mass (p z) + mass (q z)) / 2 = 0 at hz
        linarith [show 0 ≤ mass (p z) from Finset.sum_nonneg fun a _ => hp z a,
          show 0 ≤ mass (q z) from Finset.sum_nonneg fun a _ => hq z a]
      simp [hz, (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hq z a)).mp hmassQz a (Finset.mem_univ a)]
    · simp [V, hz]
  have hmass_smul (c : ℝ) (r : X × Y → ℝ) :
      mass (fun a => c * r a) = c * mass r := by simp [mass, Finset.mul_sum]
  have hmassU (z : Z) : w z * mass (U z) = mass (p z) := by
    rw [← hmass_smul]
    simp only [hinitialP]
  have hmassV (z : Z) : w z * mass (V z) = mass (q z) := by
    rw [← hmass_smul]
    simp only [hinitialQ]
  have hwSum : ∑ z, w z = 1 := by
    change (∑ z, (mass (p z) + mass (q z)) / 2) = 1
    rw [← Finset.sum_div, Finset.sum_add_distrib, hmassP, hmassQ]
    norm_num
  let d (z : Z) := mass (U z) - mass (V z)
  let c (z : Z) := overlap (U z) (V z)
  let g (z : Z) := J (U z) - J (V z)
  obtain ⟨w', hw', hw'zero, hcard, hsum, hd, hc, hg⟩ := three_weight_pivot w d c g hw
  have hmoment : ∑ z, w z * d z = 0 := by
    simp [d, mul_sub, Finset.sum_sub_distrib, hmassU, hmassV, hmassP, hmassQ]
  have hmass_norm (z : Z) (hz : w z ≠ 0) : mass (U z) + mass (V z) = 2 := by
    apply mul_left_cancel₀ hz
    rw [mul_add, hmassU, hmassV]
    simp [w]
  let s := Finset.univ.filter (fun z => 0 < w' z)
  let e : s ↪ Fin 3 := s.equivFin.toEmbedding.trans (Fin.castLEEmb hcard)
  let r (z : Z) : (X × Y → ℝ) × (X × Y → ℝ) :=
    (fun a => w' z * U z a, fun a => w' z * V z a)
  let R := Function.extend e (fun z : s => r z) 0
  have hzero (z : Z) (hz : z ∉ s) : r z = 0 := by
    have h : w' z = 0 := (le_of_not_gt (fun h => hz (by simp [s, h]))).antisymm (hw' z)
    simp [r, h, Pi.zero_def]
  have hread (f : ((X × Y → ℝ) × (X × Y → ℝ)) → ℝ) (hf : f 0 = 0) :
      (∑ b, f (R b)) = ∑ z, f (r z) := by
    rw [show (∑ b, f (R b)) = ∑ z : s, f (r z) from read_extended_sum e _ f hf,
      ← Finset.sum_subtype s (fun _ => Iff.rfl) (fun z => f (r z))]
    exact Finset.sum_subset (Finset.subset_univ s) fun z _ hz => by rw [hzero z hz, hf]
  have hfirst (z : Z) : mass (r z).1 = w' z + w' z * d z / 2 := by
    rw [show mass (r z).1 = w' z * mass (U z) from hmass_smul _ _]
    by_cases hz : w z = 0
    · simp [hw'zero z hz]
    · dsimp only [d]
      nlinarith [congrArg (fun x => w' z * x) (hmass_norm z hz)]
  have hsecond (z : Z) : mass (r z).2 = w' z - w' z * d z / 2 := by
    rw [show mass (r z).2 = w' z * mass (V z) from hmass_smul _ _]
    by_cases hz : w z = 0
    · simp [hw'zero z hz]
    · dsimp only [d]
      nlinarith [congrArg (fun x => w' z * x) (hmass_norm z hz)]
  have hR₁ (b : Fin 3) (a : X × Y) : 0 ≤ (R b).1 a := by
    by_cases hb : ∃ z, e z = b
    · obtain ⟨z, rfl⟩ := hb
      rw [show R (e z) = r z from e.injective.extend_apply _ _ z]
      exact mul_nonneg (hw' z) (hU z a)
    · rw [show R b = 0 from Function.extend_apply' _ _ _ hb]
      exact le_rfl
  have hR₂ (b : Fin 3) (a : X × Y) : 0 ≤ (R b).2 a := by
    by_cases hb : ∃ z, e z = b
    · obtain ⟨z, rfl⟩ := hb
      rw [show R (e z) = r z from e.injective.extend_apply _ _ z]
      exact mul_nonneg (hw' z) (hV z a)
    · rw [show R b = 0 from Function.extend_apply' _ _ _ hb]
      exact le_rfl
  let P' : ProbDist (X × Y × Fin 3) :=
    { pmf := fun a => (R a.2.2).1 (a.1, a.2.1)
      nonneg := fun _ => hR₁ _ _
      sum_one := by
        rw [sum_triple_reorder]
        change (∑ b, ∑ x, ∑ y, (R b).1 (x, y)) = 1
        simp_rw [← Fintype.sum_prod_type]
        exact (hread (fun u => mass u.1) (by simp [mass])).trans (by
          rw [show (∑ z, mass (r z).1) = (∑ z, (w' z + w' z * d z / 2)) from
            Finset.sum_congr rfl (fun z _ => hfirst z), Finset.sum_add_distrib, ← Finset.sum_div,
            hsum, hwSum, hd, hmoment, zero_div, add_zero]) }
  let Q' : ProbDist (X × Y × Fin 3) :=
    { pmf := fun a => (R a.2.2).2 (a.1, a.2.1)
      nonneg := fun _ => hR₂ _ _
      sum_one := by
        rw [sum_triple_reorder]
        change (∑ b, ∑ x, ∑ y, (R b).2 (x, y)) = 1
        simp_rw [← Fintype.sum_prod_type]
        exact (hread (fun u => mass u.2) (by simp [mass])).trans (by
          rw [show (∑ z, mass (r z).2) = (∑ z, (w' z - w' z * d z / 2)) from
            Finset.sum_congr rfl (fun z _ => hsecond z), Finset.sum_sub_distrib, ← Finset.sum_div,
            hsum, hwSum, hd, hmoment, zero_div, sub_zero]) }
  refine ⟨P', Q', ?_, ?_⟩
  · rw [tvDistance_eq_one_sub_sum_min, tvDistance_eq_one_sub_sum_min,
      overlap_by_block P' Q', overlap_by_block P Q]
    congr 1
    change (∑ b, overlap (R b).1 (R b).2) = ∑ z, overlap (p z) (q z)
    rw [hread (fun u => overlap u.1 u.2) (by simp [overlap])]
    change (∑ z, overlap (fun a => w' z * U z a) (fun a => w' z * V z a)) = _
    simp_rw [overlap_smul (hw' _)]
    change (∑ z, w' z * c z) = _
    rw [hc]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp only [c]
    rw [← overlap_smul (hw z), show (fun a => w z * U z a) = p z from funext (hinitialP z),
      show (fun a => w z * V z a) = q z from funext (hinitialQ z)]
  · simp only [cmi_eq_sum_blocks, ← Finset.sum_sub_distrib]
    change (∑ z, (J (p z) - J (q z))) ≤ ∑ b, (J (R b).1 - J (R b).2)
    rw [hread (fun u => J u.1 - J u.2) (by simp [block_zero])]
    have hgain (z : Z) : J (r z).1 - J (r z).2 = w' z * g z := by
      change J (fun a => w' z * U z a) - J (fun a => w' z * V z a) = _
      rw [block_smul (hw' z) _ (hU z), block_smul (hw' z) _ (hV z)]
      exact (mul_sub _ _ _).symm
    have hinitial (z : Z) : w z * g z = J (p z) - J (q z) := by
      dsimp only [g]
      rw [mul_sub, ← block_smul (hw z) _ (hU z), ← block_smul (hw z) _ (hV z),
        show (fun a => w z * U z a) = p z from funext (hinitialP z),
        show (fun a => w z * V z a) = q z from funext (hinitialQ z)]
    simpa only [hgain, hinitial] using hg

/-- The unbounded-alphabet CMI modulus is attained on a d-by-d alphabet
with at most three conditioning letters. -/
private theorem cmi_modulus_attained_of_two_le {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ P Q : ProbDist (Fin d × Fin d × Fin 3), tvDistance P Q ≤ ε ∧
      condMutualInfo P - condMutualInfo Q = cmiModulus d ε := by
  let A := Fin d × Fin d × Fin 3
  have hd0 : 0 < d := by omega
  let i : A := (⟨0, hd0⟩, ⟨0, hd0⟩, 0)
  let R : ProbDist A :=
    { pmf := fun a => if a = i then 1 else 0
      nonneg := fun a => by split <;> norm_num
      sum_one := by simp }
  obtain ⟨p, q, ht, hmax⟩ := exists_gap_maximum _ continuous_conditioned_information R hε
  simp only [← cmi_eq_sum_blocks] at hmax
  have hnonneg : 0 ≤ condMutualInfo p - condMutualInfo q := by
    simpa using hmax p p (by rwa [tvDistance_self])
  refine ⟨p, q, ht, le_antisymm ?_ ?_⟩
  · exact le_cmiModulus hd ⟨Fin d, Fin d, Fin 3, inferInstance, inferInstance, inferInstance,
      p, q, by simp, ht, (abs_of_nonneg hnonneg).symm⟩
  · refine csSup_le (cmiGapSet_nonempty hd hε) ?_
    rintro t ⟨X, Y, Z, _, _, _, P, Q, hcard, hPQ, rfl⟩
    suffices aux : ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
        (P Q : ProbDist (X × Y × Z)), Fintype.card X = d → tvDistance P Q ≤ ε →
          condMutualInfo P - condMutualInfo Q ≤ condMutualInfo p - condMutualInfo q by
      by_cases h : Fintype.card X ≤ Fintype.card Y
      · rw [min_eq_left h] at hcard
        exact abs_le.mpr ⟨by linarith [aux Q P hcard (by rwa [tvDistance_comm])], aux P Q hcard hPQ⟩
      · rw [min_eq_right (le_of_not_ge h)] at hcard
        let swap (a : X × Y × Z) := (a.2.1, a.1, a.2.2)
        have hs := (tvDistance_map_le swap P Q).trans hPQ
        have hs' : tvDistance (Q.map swap) (P.map swap) ≤ ε := by rwa [tvDistance_comm]
        have h1 := aux _ _ hcard hs
        have h2 := aux _ _ hcard hs'
        change condMutualInfo (P.map _) - condMutualInfo (Q.map _) ≤ _ at h1
        change condMutualInfo (Q.map _) - condMutualInfo (P.map _) ≤ _ at h2
        rw [condMutualInfo_swapXY, condMutualInfo_swapXY] at h1 h2
        exact abs_le.mpr ⟨by linarith, h1⟩
    intro X Y Z _ _ _ P Q hc hPQ
    obtain ⟨P', Q', ht', _, _, _, hd'⟩ := cmi_output_compression P Q
    obtain ⟨P'', Q'', ht'', hd''⟩ := cmi_three_letters P' Q'
    let e := Fintype.equivFinOfCardEq hc
    let E := e.prodCongr (e.prodCongr (Equiv.refl (Fin 3)))
    have h := hmax (reindexDist E P'') (reindexDist E Q'') (by
      simp only [tv_reindex, ht'', le_trans ht' hPQ])
    exact hd'.trans (hd''.trans (by simpa only [E, cmi_reindex] using h))

/-- The unbounded-alphabet CMI modulus is attained on a d-by-d alphabet with
at most three conditioning letters for every positive input dimension. -/
theorem cmi_modulus_attained {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ P Q : ProbDist (Fin d × Fin d × Fin 3), tvDistance P Q ≤ ε ∧
      condMutualInfo P - condMutualInfo Q = cmiModulus d ε := by
  by_cases hd' : 2 ≤ d
  · exact cmi_modulus_attained_of_two_le hd' hε
  have : d = 1 := by omega
  subst d
  let R : ProbDist (Fin 1 × Fin 1 × Fin 3) :=
    { pmf := fun a => if a = (0, 0, 0) then 1 else 0
      nonneg := fun _ => by split <;> norm_num
      sum_one := by simp }
  have hset : cmiGapSet 1 ε = {0} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
    · exact ⟨Fin 1, Fin 1, Fin 3, inferInstance, inferInstance, inferInstance,
        R, R, by simp, by rwa [tvDistance_self], by simp⟩
    · rintro t ⟨A, B, C, _, _, _, P, Q, hcard, _, rfl⟩
      exact cmi_gap_of_card_one hcard P Q
  refine ⟨R, R, by rwa [tvDistance_self], ?_⟩
  rw [cmiModulus, hset, csSup_singleton, sub_self]

end InfoTheory.PaperProofs.BinaryMiExactModuli
