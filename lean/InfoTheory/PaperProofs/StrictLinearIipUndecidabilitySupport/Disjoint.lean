import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Cone

/-! Restriction and deterministic extension of almost-entropic vectors and the disjoint sum. -/

open scoped BigOperators
open Set Finset

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open InfoTheory.Known

/-- Restrict entropy coordinates along an embedding of the ground set. -/
def restrictVector {m n : ℕ} (e : Fin m ↪ Fin n) (h : Vector n) : Vector m :=
  fun S => h (S.map e)

/-- Adjoin constant random variables outside an embedded ground set. -/
noncomputable def extendVector {m n : ℕ} (e : Fin m ↪ Fin n) (h : Vector m) : Vector n :=
  fun S => h (S.preimage e e.injective.injOn)

theorem restrictVector_almostEntropic {m n : ℕ} (e : Fin m ↪ Fin n) {h : Vector n}
    (hh : InAlmostEntropicCone n h) : InAlmostEntropicCone m (restrictVector e h) := by
  classical
  intro ε hε
  obtain ⟨g, ⟨k, P, hP⟩, hclose⟩ := hh ε hε
  refine ⟨restrictVector e g, ?_, fun S => hclose (S.map e)⟩
  let f (a : Fin n → Fin k) (i : Fin m) := a (e i)
  refine ⟨k, P.map f, fun S => ?_⟩
  unfold restrictVector
  rw [hP]
  have hEq : shannonEntropy (P.map (fun a (i : S) => a (e i))) =
      shannonEntropy (P.map (fun a (i : S.map e) => a i.1)) := by
    apply MapEntropy.entropy_map_eq_of_ker
    intro a b
    simp only [funext_iff]
    constructor
    · intro hm i
      exact hm ⟨e i.1, mem_map.2 ⟨i.1, i.2, rfl⟩⟩
    · intro hm i
      rcases mem_map.1 i.2 with ⟨j, hj, he⟩
      simpa only [← he] using hm ⟨j, hj⟩
  -- Explicit pushforward composition for the law on the smaller tuple.
  unfold subsetEntropyVec
  rw [← hEq]
  congr 1
  exact (InfoTheory.Bridge.map_comp_eq P f (fun v (i : S) => v i.1)).symm

theorem extendVector_almostEntropic {m n : ℕ} (e : Fin m ↪ Fin n) {h : Vector m}
    (hh : InAlmostEntropicCone m h) : InAlmostEntropicCone n (extendVector e h) := by
  classical
  intro ε hε
  obtain ⟨g, ⟨k, P, hP⟩, hclose⟩ := hh ε hε
  refine ⟨extendVector e g, ?_, fun S => hclose (S.preimage e e.injective.injOn)⟩
  let E := Fintype.equivFin (Option (Fin k))
  let f (a : Fin m → Fin k) (i : Fin n) : Fin (Fintype.card (Option (Fin k))) :=
    E (if hi : ∃ j, e j = i then some (a (Classical.choose hi)) else none)
  convert entropic_of_rows P f using 1
  ext S
  unfold extendVector
  rw [hP]
  unfold subsetEntropyVec
  symm
  apply MapEntropy.entropy_map_eq_of_ker
  intro a b
  simp only [funext_iff]
  constructor
  · intro hab i
    dsimp only [f]
    split_ifs with hi
    · apply congrArg (fun j => E (some j))
      exact hab ⟨Classical.choose hi, Finset.mem_preimage.mpr
        ((Classical.choose_spec hi).symm ▸ i.2)⟩
    · rfl
  · intro hab j
    have hj : ∃ i : Fin m, e i = e j.1 := ⟨j.1, rfl⟩
    have he := hab ⟨e j.1, Finset.mem_preimage.mp j.2⟩
    dsimp only [f] at he
    rw [dite_eq_left hj, dite_eq_left hj] at he
    have hc : Classical.choose hj = j.1 := e.injective (Classical.choose_spec hj)
    simpa [hc] using he

theorem restrictVector_polymatroid {m n : ℕ} (e : Fin m ↪ Fin n) {h : Vector n}
    (hh : IsPolymatroid n h) : IsPolymatroid m (restrictVector e h) := by
  classical
  refine ⟨by simpa [restrictVector] using hh.1, ?_, ?_⟩
  · intro S T hST
    exact hh.2.1 _ _ (Finset.map_subset_map.mpr hST)
  · intro S T
    simpa [restrictVector, Finset.map_union, Finset.map_inter] using hh.2.2 (S.map e) (T.map e)

/-- Coefficients of an inequality supported on the given block. -/
noncomputable def embedCoeffs {m n : ℕ} (e : Fin m ↪ Fin n) (c : Vector m) : Vector n :=
  fun S => ∑ T : Finset (Fin m), if T.map e = S then c T else 0

theorem pairing_embedCoeffs {m n : ℕ} (e : Fin m ↪ Fin n) (c : Vector m) (h : Vector n) :
    pairing (embedCoeffs e c) h = pairing c (restrictVector e h) := by
  classical
  simp only [pairing, embedCoeffs, Finset.sum_mul, restrictVector]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_eq_single (T.map e)]
  · simp
  · intro S _ hne
    simp [Ne.symm hne]
  · simp

section Blocks

variable {ι : Type*}
variable {N : ℕ} {sizes : ι → ℕ}

/-- Embedding of one block of a finite partition. -/
def block (e : Fin N ≃ Σ i, Fin (sizes i)) (i : ι) : Fin (sizes i) ↪ Fin N :=
  (Function.Embedding.sigmaMk i).trans e.symm.toEmbedding

variable [Fintype ι]

/-- Sum of inequalities placed on the disjoint blocks of a partition. -/
noncomputable def disjointCoeffs (e : Fin N ≃ Σ i, Fin (sizes i))
    (c : ∀ i, Vector (sizes i)) : Vector N :=
  fun S => ∑ i, embedCoeffs (block e i) (c i) S

theorem pairing_disjointCoeffs (e : Fin N ≃ Σ i, Fin (sizes i))
    (c : ∀ i, Vector (sizes i)) (h : Vector N) :
    pairing (disjointCoeffs e c) h = ∑ i, pairing (c i) (restrictVector (block e i) h) := by
  simp only [pairing, disjointCoeffs, Finset.sum_mul, restrictVector]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact pairing_embedCoeffs (block e i) (c i) h

theorem disjointCoeffs_shannon (e : Fin N ≃ Σ i, Fin (sizes i))
    (c : ∀ i, Vector (sizes i)) (hc : ∀ i, c i ∈ shannonDual (sizes i)) :
    disjointCoeffs e c ∈ shannonDual N := by
  intro h hh
  rw [pairing_disjointCoeffs]
  exact Finset.sum_nonneg fun i _ => hc i _ (restrictVector_polymatroid (block e i) hh)

omit [Fintype ι] in
private theorem restrict_extend_same (e : Fin N ≃ Σ i, Fin (sizes i)) (i : ι)
    (h : Vector (sizes i)) : restrictVector (block e i) (extendVector (block e i) h) = h := by
  funext S
  simp [restrictVector, extendVector, Finset.preimage_map]

omit [Fintype ι] in
private theorem restrict_extend_other (e : Fin N ≃ Σ i, Fin (sizes i)) {i j : ι}
    (hne : i ≠ j) (h : Vector (sizes j)) (h0 : h ∅ = 0) :
    restrictVector (block e i) (extendVector (block e j) h) = 0 := by
  funext S
  simp only [restrictVector, extendVector, Pi.zero_apply]
  have he : (S.map (block e i)).preimage (block e j) (block e j).injective.injOn = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨y, _, hy⟩ := mem_map.mp (Finset.mem_preimage.mp hx)
    exact hne (congrArg Sigma.fst (e.symm.injective hy))
  rw [he, h0]

private theorem blocks_cover (e : Fin N ≃ Σ i, Fin (sizes i)) :
    (Finset.univ : Finset ι).biUnion (fun i => Finset.univ.map (block e i)) = Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro j
  refine mem_biUnion.mpr ⟨(e j).1, mem_univ _, mem_map.mpr ⟨(e j).2, mem_univ _, ?_⟩⟩
  exact e.symm_apply_apply j

private theorem polymatroid_biUnion_le {α : Type*} (s : Finset α)
    (blocks : α → Finset (Fin N)) {h : Vector N} (hh : IsPolymatroid N h) :
    h (s.biUnion blocks) ≤ ∑ i ∈ s, h (blocks i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hh.1]
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (polymatroid_union_le hh _ _).trans (add_le_add_right ih _)

private theorem support_mul_top_le {n : ℕ} (hn : 0 < n) {c h : Vector n}
    (hh : InAlmostEntropicCone n h) : support c * h Finset.univ ≤ pairing c h := by
  have hp := almostEntropic_isPolymatroid hh
  rcases (polymatroid_nonneg hp Finset.univ).eq_or_lt with ht | ht
  · simp [polymatroid_zero_of_top_zero hp ht.symm]
  · have hs : (h Finset.univ)⁻¹ • h ∈ slice n :=
      ⟨almostEntropic_smul hh (inv_nonneg.mpr ht.le), inv_mul_cancel₀ ht.ne'⟩
    have hl := support_le hn hs (c := c)
    rw [pairing_smul_right, ← div_eq_inv_mul, le_div_iff₀ ht] at hl
    exact hl

variable [Nonempty ι]

/-- Exact disjoint-sum identity for finitely many valid inequalities (Claim 2(a)). -/
theorem support_disjointCoeffs (hN : 0 < N) (hsize : ∀ i, 0 < sizes i)
    (e : Fin N ≃ Σ i, Fin (sizes i)) (c : ∀ i, Vector (sizes i))
    (hc : ∀ i, c i ∈ dual (sizes i)) :
    support (disjointCoeffs e c) = ⨅ i, support (c i) := by
  classical
  have hb : BddBelow (Set.range fun i => support (c i)) :=
    (Set.finite_range _).bddBelow
  have hInf : ∃ j, (⨅ i, support (c i)) = support (c j) := by
    have hfin := Set.finite_range (fun i => support (c i))
    obtain ⟨j, hj⟩ := hfin.isClosed.csInf_mem (Set.range_nonempty _) hb
    exact ⟨j, hj.symm⟩
  have hmin (i : ι) : (⨅ j, support (c j)) ≤ support (c i) := ciInf_le hb i
  obtain ⟨j, hj⟩ := hInf
  apply le_antisymm
  · obtain ⟨g, hg, he, _⟩ := exists_support_eq (hsize j) (c j)
    have hExt : extendVector (block e j) g ∈ slice N :=
      ⟨extendVector_almostEntropic (block e j) hg.1, by
        simp [extendVector, Finset.preimage_univ, hg.2]⟩
    refine (support_le hN hExt).trans_eq ?_
    rw [pairing_disjointCoeffs, Finset.sum_eq_single j]
    · rw [restrict_extend_same, ← he, hj]
    · intro i _ hij
      rw [restrict_extend_other e hij g (almostEntropic_isPolymatroid hg.1).1, pairing_zero_right]
    · simp
  · apply (le_support_iff hN).mpr
    intro h hh
    have hnonneg : 0 ≤ ⨅ i, support (c i) := by
      rw [hj]
      exact (mem_dual_iff_support_nonneg (hsize j)).mp (hc j)
    have hsum : 1 ≤ ∑ i, h (Finset.univ.map (block e i)) := by
      have hpoly := almostEntropic_isPolymatroid hh.1
      simpa [blocks_cover, hh.2] using
        (polymatroid_biUnion_le Finset.univ (fun i => Finset.univ.map (block e i)) hpoly)
    rw [pairing_disjointCoeffs]
    calc
      (⨅ i, support (c i)) ≤ (⨅ i, support (c i)) *
          ∑ i, h (Finset.univ.map (block e i)) := by
        exact le_mul_of_one_le_right hnonneg hsum
      _ ≤ ∑ i, support (c i) * h (Finset.univ.map (block e i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hmin i) (slice_coord_bounds hh _).1
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        support_mul_top_le (hsize i) (restrictVector_almostEntropic (block e i) hh.1)

theorem interior_disjointCoeffs (hN : 0 < N) (hsize : ∀ i, 0 < sizes i)
    (e : Fin N ≃ Σ i, Fin (sizes i)) (c : ∀ i, Vector (sizes i))
    (hc : ∀ i, c i ∈ dual (sizes i)) :
    disjointCoeffs e c ∈ interior (dual N) ↔
      ∀ i, c i ∈ interior (dual (sizes i)) := by
  rw [interior_iff_support_pos hN, support_disjointCoeffs hN hsize e c hc]
  rw [forall_congr' fun i => interior_iff_support_pos (hsize i)]
  have hb : BddBelow (Set.range fun i => support (c i)) :=
    (Set.finite_range _).bddBelow
  refine ⟨fun hi i => hi.trans_le (ciInf_le hb i), fun hi => ?_⟩
  obtain ⟨j, hj⟩ : (⨅ i, support (c i)) ∈ Set.range (fun i => support (c i)) :=
    (Set.finite_range _).isClosed.csInf_mem (Set.range_nonempty _) hb
  exact hj ▸ hi j

end Blocks

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.StrictLinearIipUndecidability.disjointCoeffs_shannon,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.support_disjointCoeffs,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.interior_disjointCoeffs] do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on nonstandard axiom {dep}"
