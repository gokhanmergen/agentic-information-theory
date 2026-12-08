import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Cone
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The integer matroid-face functional and its dimension-free stability estimate. -/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open InfoTheory.Known

variable {n : ℕ}

/-- The rank function of a finite matroid, in the Core entropy coordinates. -/
noncomputable def matroidRank (M : Matroid (Fin n)) : Vector n :=
  fun S => ((M.eRk (S : Set (Fin n))).toNat : ℝ)

/-- Circuit characterization of connectivity on the full ground set. -/
def CircuitConnected (M : Matroid (Fin n)) : Prop :=
  ∀ x y : Fin n, x ≠ y → ∃ C, M.IsCircuit C ∧ x ∈ C ∧ y ∈ C

private theorem matroidERk_ne_top (M : Matroid (Fin n)) (S : Set (Fin n)) :
    M.eRk S ≠ ⊤ :=
  (M.isRkFinite_of_finite S.toFinite).eRk_lt_top.ne

theorem matroidRank_polymatroid (M : Matroid (Fin n)) : IsPolymatroid n (matroidRank M) := by
  constructor
  · simp [matroidRank, M.eRk_empty]
  constructor
  · intro S T hST
    unfold matroidRank
    exact_mod_cast ENat.toNat_le_toNat (M.eRk_mono (show (S : Set (Fin n)) ⊆ T from hST))
      (matroidERk_ne_top M T)
  · intro S T
    have hh := ENat.toNat_le_toNat (M.eRk_inter_add_eRk_union_le (S : Set (Fin n)) T)
      (by simp)
    rw [ENat.toNat_add (matroidERk_ne_top M _) (matroidERk_ne_top M _),
      ENat.toNat_add (matroidERk_ne_top M _) (matroidERk_ne_top M _)] at hh
    unfold matroidRank
    exact_mod_cast (show (M.eRk (↑(S ∪ T) : Set (Fin n))).toNat +
          (M.eRk (↑(S ∩ T) : Set (Fin n))).toNat ≤ _ by
      simpa [Finset.coe_union, Finset.coe_inter, add_comm] using hh)

private theorem indep_rank_eq_card (M : Matroid (Fin n)) {I : Finset (Fin n)}
    (hI : M.Indep (I : Set (Fin n))) : matroidRank M I = I.card := by
  simp [matroidRank, hI.eRk_eq_encard]

private theorem basis_rank_eq_card (M : Matroid (Fin n)) {I S : Finset (Fin n)}
    (hI : M.IsBasis (I : Set (Fin n)) (S : Set (Fin n))) : matroidRank M S = I.card := by
  simp [matroidRank, hI.eRk_eq_encard]

private theorem base_isBasis_univ (M : Matroid (Fin n)) (hG : M.E = Set.univ)
    {I : Finset (Fin n)} (hI : M.IsBase (I : Set (Fin n))) :
    M.IsBasis (I : Set (Fin n)) (Finset.univ : Finset (Fin n)) := by
  simpa [hG] using hI.isBasis_ground

private theorem exists_finset_basis (M : Matroid (Fin n)) (hG : M.E = Set.univ)
    (S : Finset (Fin n)) : ∃ I : Finset (Fin n), M.IsBasis (I : Set (Fin n)) (S : Set (Fin n)) := by
  obtain ⟨I, hI⟩ := M.exists_isBasis (S : Set (Fin n)) (by simp [hG])
  refine ⟨I.toFinite.toFinset, ?_⟩
  simpa using hI

private theorem exists_finset_base (M : Matroid (Fin n)) {I : Finset (Fin n)}
    (hI : M.Indep (I : Set (Fin n))) :
    ∃ B : Finset (Fin n), M.IsBase (B : Set (Fin n)) ∧ I ⊆ B := by
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  refine ⟨B.toFinite.toFinset, ?_, ?_⟩
  · simpa using hB
  · intro x hx
    simpa using hIB hx

/-- All bases of the matroid, as finite subsets. -/
noncomputable def matroidBases (M : Matroid (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact univ.filter fun B => M.IsBase (B : Set (Fin n))

/-- The dependent flats whose ranks are positive and smaller than the full rank. -/
noncomputable def matroidFlats (M : Matroid (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact univ.filter fun F =>
    M.IsFlat (F : Set (Fin n)) ∧ 0 < matroidRank M F ∧ matroidRank M F < matroidRank M univ ∧
      matroidRank M F < F.card

/-- A flat-basis selector. The stability proof applies to every selector, including lexicographic
selection, which can be done on an explicit finite rank table. -/
def IsFlatBasisSelector (M : Matroid (Fin n)) (select : Finset (Fin n) → Finset (Fin n)) : Prop :=
  ∀ F ∈ matroidFlats M, M.IsBasis (select F : Set (Fin n)) (F : Set (Fin n))

theorem exists_flatBasisSelector (M : Matroid (Fin n)) (hG : M.E = Set.univ) :
    ∃ select, IsFlatBasisSelector M select := by
  classical
  choose select hs using exists_finset_basis M hG
  exact ⟨select, fun F _ => hs F⟩

/-- Coefficients of the face functional from finite basis and flat tables. -/
def integerMatroidPenalty (bases flats : Finset (Finset (Fin n)))
    (select : Finset (Fin n) → Finset (Fin n)) (S : Finset (Fin n)) : ℤ :=
  let δ (T : Finset (Fin n)) : ℤ := if T = S then 1 else 0
  (∑ B ∈ bases, ((δ univ - δ B) + ((∑ x ∈ B, δ {x}) - δ B))) +
    ∑ F ∈ flats, (δ F - δ (select F))

/-- The Shannon-type matroid-face functional from Claim 1. -/
noncomputable def matroidPenalty (M : Matroid (Fin n))
    (select : Finset (Fin n) → Finset (Fin n)) : Vector n :=
  fun S => (integerMatroidPenalty (matroidBases M) (matroidFlats M) select S : ℝ)

private noncomputable def basisSlack (h : Vector n) (B : Finset (Fin n)) : ℝ :=
  (h univ - h B) + ((∑ x ∈ B, h {x}) - h B)

private noncomputable def flatSlack (select : Finset (Fin n) → Finset (Fin n))
    (h : Vector n) (F : Finset (Fin n)) : ℝ := h F - h (select F)

private theorem pairing_sum {α : Type*} (s : Finset α) (f : α → Vector n) (h : Vector n) :
    pairing (∑ i ∈ s, f i) h = ∑ i ∈ s, pairing (f i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairing]
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

private def pointCoord (T : Finset (Fin n)) : Vector n := fun S => if T = S then 1 else 0

@[simp] private theorem pairing_pointCoord (T : Finset (Fin n)) (h : Vector n) :
    pairing (pointCoord T) h = h T := by
  simp [pairing, pointCoord]

/-- The finite integer coefficient construction evaluates to its basis and flat slacks. -/
theorem pairing_integerMatroidPenalty (bases flats : Finset (Finset (Fin n)))
    (select : Finset (Fin n) → Finset (Fin n)) (h : Vector n) :
    pairing (fun S => (integerMatroidPenalty bases flats select S : ℝ)) h =
      (∑ B ∈ bases, ((h univ - h B) + ((∑ x ∈ B, h {x}) - h B))) +
        ∑ F ∈ flats, (h F - h (select F)) := by
  classical
  have he : (fun S => (integerMatroidPenalty bases flats select S : ℝ)) =
      (∑ B ∈ bases, ((pointCoord univ - pointCoord B) +
          ((∑ x ∈ B, pointCoord {x}) - pointCoord B))) +
        ∑ F ∈ flats, (pointCoord F - pointCoord (select F)) := by
    ext S
    simp [integerMatroidPenalty, pointCoord, Finset.sum_apply]
  rw [he]
  simp [pairing_sum]

theorem pairing_matroidPenalty (M : Matroid (Fin n))
    (select : Finset (Fin n) → Finset (Fin n)) (h : Vector n) :
    pairing (matroidPenalty M select) h =
      (∑ B ∈ matroidBases M, basisSlack h B) +
        ∑ F ∈ matroidFlats M, flatSlack select h F :=
  pairing_integerMatroidPenalty _ _ _ _

private theorem basisSlack_nonneg {h : Vector n} (hh : IsPolymatroid n h) (B : Finset (Fin n)) :
    0 ≤ basisSlack h B :=
  add_nonneg (sub_nonneg.mpr (hh.2.1 _ _ (Finset.subset_univ _)))
    (sub_nonneg.mpr (polymatroid_le_sum_singletons hh B))

private theorem flatSlack_nonneg {M : Matroid (Fin n)} {select : Finset (Fin n) → Finset (Fin n)}
    (hsel : IsFlatBasisSelector M select) {h : Vector n} (hh : IsPolymatroid n h)
    {F : Finset (Fin n)} (hF : F ∈ matroidFlats M) : 0 ≤ flatSlack select h F :=
  sub_nonneg.mpr (hh.2.1 _ _ (hsel F hF).subset)

theorem matroidPenalty_shannon {M : Matroid (Fin n)}
    {select : Finset (Fin n) → Finset (Fin n)} (hsel : IsFlatBasisSelector M select) :
    matroidPenalty M select ∈ shannonDual n := by
  intro h hh
  rw [pairing_matroidPenalty]
  exact add_nonneg (Finset.sum_nonneg fun B _ => basisSlack_nonneg hh B)
    (Finset.sum_nonneg fun _ hF => flatSlack_nonneg hsel hh hF)

private theorem exists_pair_bases {M : Matroid (Fin n)} (hc : CircuitConnected M)
    {x y : Fin n} (hxy : x ≠ y) :
    ∃ B : Finset (Fin n), B ∈ matroidBases M ∧ y ∈ B ∧ x ∉ B ∧
      insert x (B.erase y) ∈ matroidBases M := by
  classical
  obtain ⟨C, hC, hxC, hyC⟩ := hc x y hxy
  let I := (C \ {x}).toFinite.toFinset
  have hI : M.Indep (I : Set (Fin n)) := by
    simpa only [I, Set.Finite.coe_toFinset] using hC.sdiff_singleton_indep hxC
  obtain ⟨B, hB, hIB⟩ := exists_finset_base M hI
  have hyI : y ∈ I := by simp [I, hyC, Ne.symm hxy]
  have hCsub : C ⊆ insert x (B : Set (Fin n)) := by
    intro z hz
    by_cases hzx : z = x
    · simp [hzx]
    · exact Set.mem_insert_of_mem x (hIB (by simp [I, hz, hzx]))
  have hxB : x ∉ B := by
    intro hxB
    exact hC.dep.not_indep (hB.indep.subset (by simpa [Set.insert_eq_of_mem hxB] using hCsub))
  have hcf := hC.eq_fundCircuit_of_subset hB.indep hCsub
  have hyB := hIB hyI
  have hxE := hC.subset_ground hxC
  have hcl : x ∈ M.closure B := by rwa [hB.closure_eq]
  have hi := (hB.indep.mem_fundCircuit_iff
    (x := y) hcl hxB).mp (hcf ▸ hyC)
  have hs := hB.exchange_isBase_of_indep' (e := y) (f := x) hyB hxB hi
  have he : (↑(insert x (B.erase y)) : Set (Fin n)) = insert x (B : Set (Fin n)) \ {y} := by
    ext z
    simp
    aesop
  exact ⟨B, by simp [matroidBases, hB], hyB, hxB, by simpa [matroidBases, he] using hs⟩

private theorem rank_singleton_eq_one {M : Matroid (Fin n)} (hn : 2 ≤ n)
    (hc : CircuitConnected M) (x : Fin n) : matroidRank M {x} = 1 := by
  classical
  have hother : ∃ y : Fin n, y ≠ x := by
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    by_cases ha : a = x
    · refine ⟨b, fun hb => ?_⟩
      have he := congrArg Fin.val (ha.trans hb.symm)
      simp [a, b] at he
    · exact ⟨a, ha⟩
  obtain ⟨y, hy⟩ := hother
  obtain ⟨B, hB, hxB, _, _⟩ := exists_pair_bases hc hy
  have hb : M.IsBase (B : Set (Fin n)) := by simpa [matroidBases] using hB
  have hi := hb.indep.subset (show (↑({x} : Finset (Fin n)) : Set (Fin n)) ⊆ B from by
    simpa using hxB)
  simpa using indep_rank_eq_card M hi

theorem pairing_matroidPenalty_rank {M : Matroid (Fin n)} (hG : M.E = Set.univ)
    (hn : 2 ≤ n) (hc : CircuitConnected M) {select : Finset (Fin n) → Finset (Fin n)}
    (hsel : IsFlatBasisSelector M select) :
    pairing (matroidPenalty M select) (matroidRank M) = 0 := by
  classical
  rw [pairing_matroidPenalty]
  have hB : ∀ B ∈ matroidBases M, basisSlack (matroidRank M) B = 0 := by
    intro B hb
    have hb' : M.IsBase (B : Set (Fin n)) := by simpa [matroidBases] using hb
    simp [basisSlack, basis_rank_eq_card M (base_isBasis_univ M hG hb'),
      indep_rank_eq_card M hb'.indep, rank_singleton_eq_one hn hc]
  have hF : ∀ F ∈ matroidFlats M, flatSlack select (matroidRank M) F = 0 := by
    intro F hf
    simp [flatSlack, basis_rank_eq_card M (hsel F hf), indep_rank_eq_card M (hsel F hf).indep]
  rw [Finset.sum_eq_zero hB, Finset.sum_eq_zero hF, add_zero]

/-- The rank vector normalized by the full rank. -/
noncomputable def normalizedRank (M : Matroid (Fin n)) : Vector n :=
  (matroidRank M univ)⁻¹ • matroidRank M

theorem one_le_matroidRank_top {M : Matroid (Fin n)} (hn : 2 ≤ n)
    (hc : CircuitConnected M) : 1 ≤ matroidRank M univ := by
  let x : Fin n := ⟨0, by omega⟩
  exact (rank_singleton_eq_one hn hc x) ▸
    (matroidRank_polymatroid M).2.1 {x} univ (Finset.subset_univ _)

private theorem basisSlack_le_penalty {M : Matroid (Fin n)}
    {select : Finset (Fin n) → Finset (Fin n)} (hsel : IsFlatBasisSelector M select)
    {h : Vector n} (hh : IsPolymatroid n h) {B : Finset (Fin n)} (hB : B ∈ matroidBases M) :
    basisSlack h B ≤ pairing (matroidPenalty M select) h := by
  rw [pairing_matroidPenalty]
  exact (Finset.single_le_sum (fun B _ => basisSlack_nonneg hh B) hB).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun F hF => flatSlack_nonneg hsel hh hF))

private theorem two_basisSlacks_le_penalty {M : Matroid (Fin n)}
    {select : Finset (Fin n) → Finset (Fin n)} (hsel : IsFlatBasisSelector M select)
    {h : Vector n} (hh : IsPolymatroid n h)
    {B D : Finset (Fin n)} (hB : B ∈ matroidBases M) (hD : D ∈ matroidBases M) (hne : D ≠ B) :
    basisSlack h D + basisSlack h B ≤ pairing (matroidPenalty M select) h := by
  classical
  rw [pairing_matroidPenalty]
  have hs := Finset.single_le_sum (s := (matroidBases M).erase B)
    (fun D _ => basisSlack_nonneg hh D) (Finset.mem_erase.mpr ⟨hne, hD⟩)
  exact ((add_le_add_left hs _).trans_eq (Finset.sum_erase_add _ _ hB)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun F hF => flatSlack_nonneg hsel hh hF))

private theorem flatSlack_le_penalty {M : Matroid (Fin n)}
    {select : Finset (Fin n) → Finset (Fin n)} (hsel : IsFlatBasisSelector M select)
    {h : Vector n} (hh : IsPolymatroid n h) {F : Finset (Fin n)} (hF : F ∈ matroidFlats M) :
    flatSlack select h F ≤ pairing (matroidPenalty M select) h := by
  rw [pairing_matroidPenalty]
  exact (Finset.single_le_sum (fun F hF => flatSlack_nonneg hsel hh hF) hF).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun B _ => basisSlack_nonneg hh B))

private theorem basis_bounds {M : Matroid (Fin n)}
    {select : Finset (Fin n) → Finset (Fin n)} (hsel : IsFlatBasisSelector M select)
    {h : Vector n} (hh : IsPolymatroid n h) (ht : h univ = 1) {B : Finset (Fin n)}
    (hB : B ∈ matroidBases M) :
    1 - pairing (matroidPenalty M select) h ≤ h B ∧
      |(∑ x ∈ B, h {x}) - 1| ≤ pairing (matroidPenalty M select) h := by
  have hlo := hh.2.1 B univ (Finset.subset_univ _)
  have hhi := polymatroid_le_sum_singletons hh B
  have hp := basisSlack_le_penalty hsel hh hB
  simp only [basisSlack, ht] at hlo hp
  exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem singleton_oscillation {M : Matroid (Fin n)} (hc : CircuitConnected M)
    {select : Finset (Fin n) → Finset (Fin n)} (hsel : IsFlatBasisSelector M select)
    {h : Vector n} (hh : IsPolymatroid n h) (x y : Fin n) :
    |h {x} - h {y}| ≤ pairing (matroidPenalty M select) h := by
  classical
  by_cases hxy : x = y
  · simp [hxy, matroidPenalty_shannon hsel h hh]
  obtain ⟨B, hB, hyB, hxB, hD⟩ := exists_pair_bases hc hxy
  let D := insert x (B.erase y)
  have hxD : x ∈ D := Finset.mem_insert_self _ _
  have hne : D ≠ B := fun he => hxB (he ▸ hxD)
  have hp := two_basisSlacks_le_penalty hsel hh hB hD hne
  have hsum : (∑ i ∈ D, h {i}) - (∑ i ∈ B, h {i}) = h {x} - h {y} := by
    unfold D
    rw [Finset.sum_insert (fun hi => hxB (Finset.mem_of_mem_erase hi))]
    linarith [Finset.sum_erase_add B (fun i => h {i}) hyB]
  have hb := hh.2.1 B univ (Finset.subset_univ _)
  have hd := hh.2.1 D univ (Finset.subset_univ _)
  have hb' := polymatroid_le_sum_singletons hh B
  have hd' := polymatroid_le_sum_singletons hh D
  simp only [basisSlack] at hp
  apply abs_le.mpr
  constructor <;> linarith

private theorem singleton_stability {M : Matroid (Fin n)} (hG : M.E = Set.univ)
    (hn : 2 ≤ n) (hc : CircuitConnected M)
    {select : Finset (Fin n) → Finset (Fin n)} (hsel : IsFlatBasisSelector M select)
    {h : Vector n} (hh : IsPolymatroid n h) (ht : h univ = 1) (x : Fin n) :
    |h {x} - 1 / matroidRank M univ| ≤ pairing (matroidPenalty M select) h := by
  classical
  let r := matroidRank M univ
  let ε := pairing (matroidPenalty M select) h
  have hr : 0 < r := zero_lt_one.trans_le (one_le_matroidRank_top hn hc)
  have hother : ∃ y : Fin n, y ≠ x := by
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    by_cases ha : a = x
    · refine ⟨b, fun hb => ?_⟩
      have he := congrArg Fin.val (ha.trans hb.symm)
      simp [a, b] at he
    · exact ⟨a, ha⟩
  obtain ⟨y, hy⟩ := hother
  obtain ⟨B, hB, hxB, _, _⟩ := exists_pair_bases hc hy
  have hb : M.IsBase (B : Set (Fin n)) := by simpa [matroidBases] using hB
  have hrB : r = B.card := basis_rank_eq_card M (base_isBasis_univ M hG hb)
  have hcard : (↑(B.erase x).card : ℝ) + 1 = r := by
    rw [hrB]
    exact_mod_cast Finset.card_erase_add_one hxB
  have hsum : r * h {x} - ∑ y ∈ B, h {y} = ∑ y ∈ B.erase x, (h {x} - h {y}) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hcard]
    linarith only [Finset.sum_erase_add B (fun i => h {i}) hxB,
      show (↑(B.erase x).card + 1 : ℝ) * h {x} =
          (↑(B.erase x).card : ℝ) * h {x} + h {x} by ring]
  have habs : |r * h {x} - 1| ≤ r * ε := by
    calc
      _ = |(∑ y ∈ B.erase x, (h {x} - h {y})) + ((∑ y ∈ B, h {y}) - 1)| := by
        rw [← hsum]
        congr 1
        ring
      _ ≤ |∑ y ∈ B.erase x, (h {x} - h {y})| + |(∑ y ∈ B, h {y}) - 1| := abs_add_le _ _
      _ ≤ (↑(B.erase x).card : ℝ) * ε + ε := by
        refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
          (basis_bounds hsel hh ht hB).2
        simpa [Finset.sum_const, nsmul_eq_mul] using
          (Finset.sum_le_sum (s := B.erase x) fun y _ => singleton_oscillation hc hsel hh x y)
      _ = r * ε := by rw [← hcard]; ring
  have hm : r * (h {x} - 1 / r) = r * h {x} - 1 := by
    rw [mul_sub, mul_one_div_cancel hr.ne']
  have hp := abs_mul r (h {x} - 1 / r)
  rw [abs_of_pos hr, hm] at hp
  exact (mul_le_mul_iff_of_pos_left hr).mp (hp ▸ habs)

/-- Claim 1(b): the distance to the normalized rank vector is at most rank times slack. -/
theorem matroid_stability {M : Matroid (Fin n)} (hG : M.E = Set.univ)
    (hn : 2 ≤ n) (hc : CircuitConnected M)
    {select : Finset (Fin n) → Finset (Fin n)} (hsel : IsFlatBasisSelector M select)
    {h : Vector n} (hh : IsPolymatroid n h) (ht : h univ = 1) :
    ‖h - normalizedRank M‖ ≤ matroidRank M univ * pairing (matroidPenalty M select) h := by
  classical
  let r := matroidRank M univ
  let ε := pairing (matroidPenalty M select) h
  have hr₁ : 1 ≤ r := one_le_matroidRank_top hn hc
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have he : 0 ≤ ε := matroidPenalty_shannon hsel h hh
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hr.le he)).mpr fun S => ?_
  change |h S - r⁻¹ * matroidRank M S| ≤ r * ε
  by_cases hS : S.Nonempty
  · have hk : 1 ≤ matroidRank M S := by
      obtain ⟨x, hx⟩ := hS
      exact (rank_singleton_eq_one hn hc x) ▸
        (matroidRank_polymatroid M).2.1 {x} S (Finset.singleton_subset_iff.mpr hx)
    have hkR : matroidRank M S ≤ r :=
      (matroidRank_polymatroid M).2.1 S univ (Finset.subset_univ _)
    have hsingle (x : Fin n) := abs_le.mp (singleton_stability hG hn hc hsel hh ht x)
    have hs_sum (T : Finset (Fin n)) :
        h T ≤ (T.card : ℝ) * (1 / r + ε) := by
      refine (polymatroid_le_sum_singletons hh T).trans ?_
      calc
        (∑ x ∈ T, h {x}) ≤ ∑ _ ∈ T, (1 / r + ε) := by
          apply Finset.sum_le_sum
          intro x _
          change h {x} ≤ 1 / matroidRank M univ + pairing (matroidPenalty M select) h
          linarith only [(hsingle x).2]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    obtain ⟨I, hI⟩ := exists_finset_basis M hG S
    obtain ⟨B, hB, hIB⟩ := exists_finset_base M hI.indep
    have hBmem : B ∈ matroidBases M := by simp [matroidBases, hB]
    have hIS : I ⊆ S := hI.subset
    have hki : matroidRank M S = I.card := basis_rank_eq_card M hI
    have hkr : r = B.card := basis_rank_eq_card M (base_isBasis_univ M hG hB)
    have hcDiff : (↑(B \ I).card : ℝ) = r - matroidRank M S := by
      rw [hki, hkr, Finset.card_sdiff_of_subset hIB, Nat.cast_sub (Finset.card_le_card hIB)]
    have hun : I ∪ (B \ I) = B := by
      ext j
      simp only [Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun hj => hj.elim (@hIB j) And.left,
        fun hj => or_iff_not_imp_left.mpr (fun h => ⟨hj, h⟩)⟩
    have hsub := polymatroid_union_le hh I (B \ I)
    rw [hun] at hsub
    have hlow : r⁻¹ * matroidRank M S - r * ε ≤ h S := by
      have hlB := (basis_bounds hsel hh ht hBmem).1
      have hUB := hs_sum (B \ I)
      rw [hcDiff] at hUB
      have hmono := hh.2.1 I S hIS
      have hcount : (r - matroidRank M S) * (1 / r + ε) + ε ≤
          1 - r⁻¹ * matroidRank M S + r * ε := by
        have htmp := mul_nonneg (sub_nonneg.mpr hk) he
        have hone : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
        rw [one_div]
        nlinarith only [htmp, hone]
      linarith only [hlB, hsub, hUB, hmono, hcount]
    have hupp : h S ≤ r⁻¹ * matroidRank M S + r * ε := by
      rcases hkR.eq_or_lt with heq | hlt
      · rw [heq, inv_mul_cancel₀ hr.ne']
        have hU := (hh.2.1 S univ (Finset.subset_univ _)).trans_eq ht
        linarith only [hU, mul_nonneg hr.le he]
      · let F := (M.closure (S : Set (Fin n))).toFinite.toFinset
        have hFS : matroidRank M F = matroidRank M S := by
          simp [F, matroidRank, Matroid.eRk_closure_eq]
        have hSF : S ⊆ F := by
          intro x hx
          have hX : (S : Set (Fin n)) ⊆ M.E := by simp [hG]
          simpa [F] using M.subset_closure (S : Set (Fin n)) hX hx
        have hFflat : M.IsFlat (F : Set (Fin n)) := by simp [F, Matroid.isFlat_closure]
        have hmono := hh.2.1 S F hSF
        by_cases hdep : matroidRank M F < F.card
        · have hFmem : F ∈ matroidFlats M := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFflat, ?_, ?_, hdep⟩
            · rw [hFS]
              exact zero_lt_one.trans_le hk
            · rw [hFS]
              exact hlt
          have hIF := basis_rank_eq_card M (hsel F hFmem)
          have hflat := flatSlack_le_penalty hsel hh hFmem
          simp only [flatSlack] at hflat
          have hbound := hs_sum (select F)
          rw [← hIF, hFS] at hbound
          have hltNat : (M.eRk (S : Set (Fin n))).toNat <
              (M.eRk (univ : Finset (Fin n))).toNat := by
            exact_mod_cast (show ((M.eRk (S : Set (Fin n))).toNat : ℝ) <
              ((M.eRk (univ : Finset (Fin n))).toNat : ℝ) from hlt)
          have hstep : matroidRank M S + 1 ≤ r := by
            change ((M.eRk (S : Set (Fin n))).toNat : ℝ) + 1 ≤
              ((M.eRk (univ : Finset (Fin n))).toNat : ℝ)
            exact_mod_cast Nat.succ_le_of_lt hltNat
          have hgap := mul_nonneg (sub_nonneg.mpr hstep) he
          rw [one_div] at hbound
          nlinarith only [hmono, hflat, hbound, hgap]
        · have hfc : (F.card : ℝ) ≤ matroidRank M S := by
            rw [← hFS]
            exact le_of_not_gt hdep
          have hbF := (hs_sum F).trans (mul_le_mul_of_nonneg_right hfc (by positivity))
          rw [one_div] at hbF
          nlinarith only [hmono, hbF, mul_nonneg (sub_nonneg.mpr hkR) he]
    exact abs_le.mpr ⟨by linarith only [hlow], by linarith only [hupp]⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, hh.1]
    simp [matroidRank, M.eRk_empty, mul_nonneg hr.le he]

theorem pairing_matroidPenalty_normalizedRank {M : Matroid (Fin n)} (hG : M.E = Set.univ)
    (hn : 2 ≤ n) (hc : CircuitConnected M)
    {select : Finset (Fin n) → Finset (Fin n)} (hsel : IsFlatBasisSelector M select) :
    pairing (matroidPenalty M select) (normalizedRank M) = 0 := by
  rw [normalizedRank, pairing_smul_right, pairing_matroidPenalty_rank hG hn hc hsel, mul_zero]

/-- The zero face of the penalty on the polymatroid cone is the normalized rank ray. -/
theorem matroidPenalty_zero_face {M : Matroid (Fin n)} (hG : M.E = Set.univ)
    (hn : 2 ≤ n) (hc : CircuitConnected M)
    {select : Finset (Fin n) → Finset (Fin n)} (hsel : IsFlatBasisSelector M select)
    {h : Vector n} (hh : IsPolymatroid n h) :
    pairing (matroidPenalty M select) h = 0 ↔
      ∃ t : ℝ, 0 ≤ t ∧ h = t • matroidRank M := by
  let r := matroidRank M univ
  have hr : 0 < r := zero_lt_one.trans_le (one_le_matroidRank_top hn hc)
  constructor
  · intro hzero
    rcases (polymatroid_nonneg hh univ).eq_or_lt with hz | ht
    · exact ⟨0, le_rfl, by simpa using polymatroid_zero_of_top_zero hh hz.symm⟩
    · let g := (h univ)⁻¹ • h
      have hcoef := inv_nonneg.mpr ht.le
      have hp : IsPolymatroid n g := by
        refine ⟨by simp [g, hh.1], fun S T hST => ?_, fun S T => ?_⟩
        · exact mul_le_mul_of_nonneg_left (hh.2.1 S T hST) hcoef
        · simp only [g, Pi.smul_apply, smul_eq_mul, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hh.2.2 S T) hcoef
      have htop : g univ = 1 := inv_mul_cancel₀ ht.ne'
      have hpair : pairing (matroidPenalty M select) g = 0 := by simp [g, hzero]
      have hnorm := matroid_stability hG hn hc hsel hp htop
      rw [hpair, mul_zero, norm_le_zero_iff, sub_eq_zero] at hnorm
      refine ⟨h univ / r, div_nonneg ht.le hr.le, ?_⟩
      have hback : h univ • g = h := by
        rw [show g = (h univ)⁻¹ • h from rfl, ← smul_assoc, smul_eq_mul,
          mul_inv_cancel₀ ht.ne', one_smul]
      calc
        h = h univ • g := hback.symm
        _ = h univ • normalizedRank M := congrArg _ hnorm
        _ = (h univ / r) • matroidRank M := by
          simp [normalizedRank, smul_smul, div_eq_mul_inv, r]
  · rintro ⟨t, _, rfl⟩
    simp [pairing_matroidPenalty_rank hG hn hc hsel]

/-- The two-sided comparison of the support minimum with the distance to the entropy slice. -/
theorem matroid_distance_bounds {M : Matroid (Fin n)} (hG : M.E = Set.univ)
    (hn : 2 ≤ n) (hc : CircuitConnected M)
    {select : Finset (Fin n) → Finset (Fin n)} (hsel : IsFlatBasisSelector M select) :
    support (matroidPenalty M select) / coeffL1 (matroidPenalty M select) ≤
        Metric.infDist (normalizedRank M) (slice n) ∧
      Metric.infDist (normalizedRank M) (slice n) ≤
        matroidRank M univ * support (matroidPenalty M select) := by
  have hn' : 0 < n := by omega
  let c := matroidPenalty M select
  constructor
  · by_cases hcz : coeffL1 c = 0
    · simpa [c, hcz] using (Metric.infDist_nonneg (x := normalizedRank M) (s := slice n))
    · have hp : 0 < coeffL1 c :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Ne.symm hcz)
      apply (Metric.le_infDist (slice_nonempty hn')).mpr
      intro h hh
      rw [div_le_iff₀ hp, dist_comm, dist_eq_norm]
      have he : pairing c (h - normalizedRank M) = pairing c h := by
        rw [pairing_sub_right, pairing_matroidPenalty_normalizedRank hG hn hc hsel, sub_zero]
      have hab := abs_pairing_le c (h - normalizedRank M)
      rw [he, mul_comm (coeffL1 c)] at hab
      exact (support_le hn' hh).trans ((le_abs_self _).trans hab)
  · obtain ⟨h, hh, hmin, _⟩ := exists_support_eq hn' c
    refine (Metric.infDist_le_dist_of_mem hh).trans ?_
    rw [dist_comm, dist_eq_norm, hmin]
    exact matroid_stability hG hn hc hsel (almostEntropic_isPolymatroid hh.1) hh.2

theorem matroidRank_almostEntropic_iff_support_zero {M : Matroid (Fin n)} (hG : M.E = Set.univ)
    (hn : 2 ≤ n) (hc : CircuitConnected M)
    {select : Finset (Fin n) → Finset (Fin n)} (hsel : IsFlatBasisSelector M select) :
    InAlmostEntropicCone n (matroidRank M) ↔ support (matroidPenalty M select) = 0 := by
  have hn' : 0 < n := by omega
  let c := matroidPenalty M select
  let r := matroidRank M univ
  have hr : 0 < r := zero_lt_one.trans_le (one_le_matroidRank_top hn hc)
  have hc₀ : 0 ≤ support c :=
    (mem_dual_iff_support_nonneg hn').mp (shannonDual_subset_dual n (matroidPenalty_shannon hsel))
  constructor
  · intro h
    have hm : normalizedRank M ∈ slice n :=
      ⟨almostEntropic_smul h (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne'⟩
    exact (support_le hn' hm).trans_eq (pairing_matroidPenalty_normalizedRank hG hn hc hsel)
      |>.antisymm hc₀
  · intro hμ
    obtain ⟨h, hh, hmin, _⟩ := exists_support_eq hn' c
    have hnrm := matroid_stability hG hn hc hsel (almostEntropic_isPolymatroid hh.1) hh.2
    have hz : h = normalizedRank M := by
      apply sub_eq_zero.mp
      apply norm_le_zero_iff.mp
      simpa [c, ← hmin, hμ] using hnrm
    rw [hz] at hh
    have he : r • normalizedRank M = matroidRank M := by
      rw [normalizedRank, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [← he]
    exact almostEntropic_smul hh.1 hr.le

theorem matroidRank_not_almostEntropic_iff_support_pos {M : Matroid (Fin n)} (hG : M.E = Set.univ)
    (hn : 2 ≤ n) (hc : CircuitConnected M)
    {select : Finset (Fin n) → Finset (Fin n)} (hsel : IsFlatBasisSelector M select) :
    (¬ InAlmostEntropicCone n (matroidRank M)) ↔ 0 < support (matroidPenalty M select) := by
  have hn' : 0 < n := by omega
  have hc₀ := (mem_dual_iff_support_nonneg hn').mp
    (shannonDual_subset_dual n (matroidPenalty_shannon hsel))
  rw [matroidRank_almostEntropic_iff_support_zero hG hn hc hsel]
  exact ⟨fun hh => lt_of_le_of_ne hc₀ (Ne.symm hh), ne_of_gt⟩

theorem matroidRank_not_almostEntropic_iff_interior {M : Matroid (Fin n)} (hG : M.E = Set.univ)
    (hn : 2 ≤ n) (hc : CircuitConnected M)
    {select : Finset (Fin n) → Finset (Fin n)} (hsel : IsFlatBasisSelector M select) :
    (¬ InAlmostEntropicCone n (matroidRank M)) ↔ matroidPenalty M select ∈ interior (dual n) :=
  (matroidRank_not_almostEntropic_iff_support_pos hG hn hc hsel).trans
    (interior_iff_support_pos (by omega)).symm

theorem matroidRank_not_almostEntropic_iff_penalty {M : Matroid (Fin n)} (hG : M.E = Set.univ)
    (hn : 2 ≤ n) (hc : CircuitConnected M)
    {select : Finset (Fin n) → Finset (Fin n)} (hsel : IsFlatBasisSelector M select) :
    (¬ InAlmostEntropicCone n (matroidRank M)) ↔
      ∃ k : ℕ, (k : ℝ) • matroidPenalty M select - topCoord n ∈ dual n :=
  (matroidRank_not_almostEntropic_iff_support_pos hG hn hc hsel).trans
    (support_pos_iff_penalty (by omega))

theorem matroid_penalty_valid_not_shannon {M : Matroid (Fin n)} (hG : M.E = Set.univ)
    (hn : 2 ≤ n) (hc : CircuitConnected M)
    {select : Finset (Fin n) → Finset (Fin n)} (hsel : IsFlatBasisSelector M select)
    (hμ : 0 < support (matroidPenalty M select)) {k : ℕ}
    (hk : 1 / support (matroidPenalty M select) ≤ k) :
    (k : ℝ) • matroidPenalty M select - topCoord n ∈ dual n ∧
      (k : ℝ) • matroidPenalty M select - topCoord n ∉ shannonDual n := by
  have hn' : 0 < n := by omega
  constructor
  · apply mem_dual_iff_slice.mpr
    intro h hh
    have hval := mul_le_mul_of_nonneg_left (support_le hn' hh (c := matroidPenalty M select))
      (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    have hμk := (div_le_iff₀ hμ).mp hk
    simp only [pairing_sub_left, pairing_smul_left, pairing_topCoord, hh.2]
    linarith only [hval, hμk]
  · intro h
    have h' := h _ (matroidRank_polymatroid M)
    simp only [pairing_sub_left, pairing_smul_left, pairing_matroidPenalty_rank hG hn hc hsel,
      mul_zero, pairing_topCoord, zero_sub] at h'
    linarith only [one_le_matroidRank_top hn hc, h']

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.StrictLinearIipUndecidability.matroidPenalty_shannon,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.pairing_matroidPenalty_rank,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.matroid_stability,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.matroid_distance_bounds,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.matroidRank_not_almostEntropic_iff_interior,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.matroidRank_not_almostEntropic_iff_penalty,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.matroid_penalty_valid_not_shannon] do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on nonstandard axiom {dep}"
