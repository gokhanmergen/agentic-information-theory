import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.Compression
import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.Thresholds

/-! Applying output compression to probability laws and conditioning blocks. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity

namespace InfoTheory.PaperProofs.BinaryMiExactModuli

variable {X Y Z W V : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [Fintype V]

/-- A conditioning block, with its original mass. -/
def block (R : X × Y × Z → ℝ) (z : Z) (a : X × Y) : ℝ := R (a.1, a.2, z)

theorem cmi_eq_sum_blocks (P : ProbDist (X × Y × Z)) :
    condMutualInfo P = ∑ z, J (block P.pmf z) := by
  rw [cmi_eq_Gu_sums]
  simp only [J, columnEntropy, block, Finset.sum_sub_distrib]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]

theorem mi_eq_block (P : ProbDist (X × Y)) : mutualInfo P = J P.pmf := by
  unfold J
  -- Expand the row entropy and cancel the joint and output entropies.
  have hrow : shannonEntropy P.fst = Gu (rows P.pmf) := by
    unfold Gu shannonEntropy rows ProbDist.fst
    rw [← Fintype.sum_prod_type, P.sum_one, nplp_one, sub_zero]
  rw [← hrow, columnEntropy, ← condEntropy_eq_sum_Gu]
  unfold mutualInfo condEntropy
  ring

theorem block_smul {c : ℝ} (hc : 0 ≤ c) (R : X × Y → ℝ) (hR : ∀ a, 0 ≤ R a) :
    J (fun a => c * R a) = c * J R := by
  have hrow (x : X) : rows (fun a => c * R a) x = c * rows R x := by
    simp [rows, Finset.mul_sum]
  have hh : rows (fun a => c * R a) = (fun x => c * rows R x) := funext hrow
  unfold J columnEntropy
  rw [hh, Gu_smul (v := rows R) hc (fun x => Finset.sum_nonneg (fun _ _ => hR _))]
  have hs (y : Y) : Gu (fun x => c * R (x, y)) = c * Gu (fun x => R (x, y)) :=
    Gu_smul hc (fun x => hR (x, y))
  simp_rw [hs]
  rw [← Finset.mul_sum]
  ring

theorem block_relabel (e : X ≃ W) (f : Y ≃ V) (R : X × Y → ℝ) :
    J (fun a : W × V => R (e.symm a.1, f.symm a.2)) = J R := by
  have hGu (v : X → ℝ) : Gu (fun w => v (e.symm w)) = Gu v := by
    unfold Gu
    rw [e.symm.sum_comp (fun x => negPLogP (v x)), e.symm.sum_comp v]
  have hf (x : X) : (∑ v : V, R (x, f.symm v)) = ∑ y, R (x, y) :=
    f.symm.sum_comp (fun y => R (x, y))
  have hr : rows (fun a : W × V => R (e.symm a.1, f.symm a.2)) = fun w => rows R (e.symm w) :=
    funext fun w => hf (e.symm w)
  have hcols (v : V) : Gu (fun w => R (e.symm w, f.symm v)) = Gu (fun x => R (x, f.symm v)) :=
    hGu (fun x => R (x, f.symm v))
  unfold J
  rw [hr, hGu]
  unfold columnEntropy
  simp_rw [hcols]
  exact congrArg (Gu (rows R) - ·) (f.symm.sum_comp (fun y => Gu (fun x => R (x, y))))

/-- For a signed information difference, compress every conditioning block while
preserving both input-conditioning marginals. -/
theorem cmi_output_compression (P Q : ProbDist (X × Y × Z)) :
    ∃ P' Q' : ProbDist (X × X × Z), tvDistance P' Q' ≤ tvDistance P Q ∧
      (∀ x t z, x ≠ t → P'.pmf (x, t, z) = 0) ∧
      (∀ z, rows (block P'.pmf z) = rows (block P.pmf z)) ∧
      (∀ z, rows (block Q'.pmf z) = rows (block Q.pmf z)) ∧
      condMutualInfo P - condMutualInfo Q ≤ condMutualInfo P' - condMutualInfo Q' := by
  classical
  have h (z : Z) := output_compression_block (block P.pmf z) (block Q.pmf z)
    (fun _ => P.nonneg _) (fun _ => Q.nonneg _)
  choose p q hp hq hd hpr hqr ho hj using h
  let pack (R : Z → X × X → ℝ) (hR : ∀ z a, 0 ≤ R z a)
      (S : ProbDist (X × Y × Z)) (hs : ∀ z, rows (R z) = rows (block S.pmf z)) :
      ProbDist (X × X × Z) :=
    { pmf := fun a => R a.2.2 (a.1, a.2.1)
      nonneg := fun a => hR _ _
      sum_one := by
        rw [sum_triple_reorder, ← S.sum_one, sum_triple_reorder]
        exact Finset.sum_congr rfl fun z _ =>
          Finset.sum_congr rfl fun x _ => congrFun (hs z) x }
  let P' := pack p hp P hpr
  let Q' := pack q hq Q hqr
  refine ⟨P', Q', ?_, fun x t z => hd z x t, hpr, hqr, ?_⟩
  · simp only [tvDistance_eq_one_sub_sum_min, sub_le_sub_iff_left]
    rw [sum_triple_reorder, sum_triple_reorder]
    refine Finset.sum_le_sum fun z _ => ?_
    simpa [overlap, Fintype.sum_prod_type, P', Q', pack, block] using ho z
  · simp only [cmi_eq_sum_blocks]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun z _ => hj z

/-- For a signed information difference, both laws can be compressed to the
square on the input alphabet with the higher-information candidate diagonal. -/
theorem mi_output_compression (P Q : ProbDist (X × Y)) :
    ∃ P' Q' : ProbDist (X × X), tvDistance P' Q' ≤ tvDistance P Q ∧
      (∀ x t, x ≠ t → P'.pmf (x, t) = 0) ∧ P'.fst = P.fst ∧ Q'.fst = Q.fst ∧
      mutualInfo P - mutualInfo Q ≤ mutualInfo P' - mutualInfo Q' := by
  obtain ⟨p, q, hp, hq, hd, hrp, hrq, ho, hj⟩ :=
    output_compression_block P.pmf Q.pmf P.nonneg Q.nonneg
  let pack (R : X × X → ℝ) (hR : ∀ a, 0 ≤ R a) (S : ProbDist (X × Y))
      (hrows : rows R = rows S.pmf) : ProbDist (X × X) :=
    { pmf := R
      nonneg := hR
      sum_one := by
        rw [Fintype.sum_prod_type, ← S.sum_one, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun x _ => congrFun hrows x }
  let P' := pack p hp P hrp
  let Q' := pack q hq Q hrq
  refine ⟨P', Q', ?_, hd, probDist_ext (congrFun hrp), probDist_ext (congrFun hrq), ?_⟩
  · simp only [tvDistance_eq_one_sub_sum_min, sub_le_sub_iff_left]
    exact ho
  · simpa only [mi_eq_block] using hj

/-- Relabel a finite probability law using a bijection of alphabets. -/
noncomputable def reindexDist {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (P : ProbDist A) : ProbDist B where
  pmf b := P.pmf (e.symm b)
  nonneg b := P.nonneg (e.symm b)
  sum_one := (e.symm.sum_comp P.pmf).trans P.sum_one

theorem tv_reindex {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (P Q : ProbDist A) :
    tvDistance (reindexDist e P) (reindexDist e Q) = tvDistance P Q := by
  unfold tvDistance
  rw [show (∑ b : B, |(reindexDist e P).pmf b - (reindexDist e Q).pmf b|) =
    ∑ a : A, |P.pmf a - Q.pmf a| from e.symm.sum_comp (fun a => |P.pmf a - Q.pmf a|)]

theorem mi_reindex (e : X ≃ W) (f : Y ≃ V) (P : ProbDist (X × Y)) :
    mutualInfo (reindexDist (e.prodCongr f) P) = mutualInfo P := by
  rw [mi_eq_block, mi_eq_block]
  exact block_relabel e f P.pmf

theorem cmi_reindex (e : X ≃ W) (f : Y ≃ V) (P : ProbDist (X × Y × Z)) :
    condMutualInfo (reindexDist (e.prodCongr (f.prodCongr (Equiv.refl Z))) P) =
      condMutualInfo P := by
  simp only [cmi_eq_sum_blocks]
  exact Finset.sum_congr rfl fun z _ => block_relabel e f (block P.pmf z)

/-- The square compression stated with a chosen indexing of the input alphabet. -/
theorem mi_output_compression_fin {d : ℕ} (e : X ≃ Fin d) (P Q : ProbDist (X × Y)) :
    ∃ P' Q' : ProbDist (Fin d × Fin d), tvDistance P' Q' ≤ tvDistance P Q ∧
      (∀ x t, x ≠ t → P'.pmf (x, t) = 0) ∧
      (∀ x, P'.fst.pmf (e x) = P.fst.pmf x) ∧ (∀ x, Q'.fst.pmf (e x) = Q.fst.pmf x) ∧
      mutualInfo P - mutualInfo Q ≤ mutualInfo P' - mutualInfo Q' := by
  obtain ⟨p, q, ht, hd, hp, hq, hi⟩ := mi_output_compression P Q
  refine ⟨reindexDist (e.prodCongr e) p, reindexDist (e.prodCongr e) q,
    (tv_reindex _ _ _).trans_le ht, ?_, ?_, ?_, ?_⟩
  · exact fun x t h => hd _ _ (fun he => h (e.symm.injective he))
  · intro x
    change (∑ y, p.pmf (e.symm (e x), e.symm y)) = _
    rw [e.symm_apply_apply, e.symm.sum_comp (fun y => p.pmf (x, y))]
    exact congrArg (fun s : ProbDist X => s.pmf x) hp
  · intro x
    change (∑ y, q.pmf (e.symm (e x), e.symm y)) = _
    rw [e.symm_apply_apply, e.symm.sum_comp (fun y => q.pmf (x, y))]
    exact congrArg (fun s : ProbDist X => s.pmf x) hq
  · simpa only [mi_reindex] using hi

/-- Relabel the compressed, possibly unnormalized tables by a chosen
bijection with the d-symbol alphabet. -/
theorem output_compression_block_fin {d : ℕ} (e : X ≃ Fin d) (P Q : X × Y → ℝ)
    (hP : ∀ a, 0 ≤ P a) (hQ : ∀ a, 0 ≤ Q a) :
    ∃ P' Q' : Fin d × Fin d → ℝ,
      (∀ a, 0 ≤ P' a) ∧ (∀ a, 0 ≤ Q' a) ∧
      (∀ x t, x ≠ t → P' (x, t) = 0) ∧
      (∀ x, rows P' (e x) = rows P x) ∧ (∀ x, rows Q' (e x) = rows Q x) ∧
      overlap P Q ≤ overlap P' Q' ∧ J P - J Q ≤ J P' - J Q' := by
  obtain ⟨p, q, hp, hq, hd, hpr, hqr, ho, hJ⟩ := output_compression_block P Q hP hQ
  let recode (R : X × X → ℝ) (a : Fin d × Fin d) := R (e.symm a.1, e.symm a.2)
  have hrows (R : X × X → ℝ) (x : X) : rows (recode R) (e x) = rows R x := by
    change (∑ y, R (e.symm (e x), e.symm y)) = ∑ y, R (x, y)
    rw [e.symm_apply_apply]
    exact e.symm.sum_comp (fun y => R (x, y))
  refine ⟨recode p, recode q, fun a => hp _, fun a => hq _,
    fun x t h => hd _ _ (fun he => h (e.symm.injective he)),
    fun x => (hrows p x).trans (congrFun hpr x), fun x => (hrows q x).trans (congrFun hqr x),
    ?_, ?_⟩
  · exact ho.trans_eq (((e.prodCongr e).symm.sum_comp fun a => min (p a) (q a)).symm)
  · have he (R : X × X → ℝ) : J (recode R) = J R := block_relabel e e R
    rwa [he, he]

end InfoTheory.PaperProofs.BinaryMiExactModuli
