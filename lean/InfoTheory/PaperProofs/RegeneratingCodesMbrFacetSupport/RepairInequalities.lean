import InfoTheory.PaperProofs.RegeneratingCodesMbrFacetSupport.Symmetry
import InfoTheory.PaperProofs.RegeneratingCodesMbrFacetSupport.FiniteSums

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.RegeneratingCodesMbrFacet

private theorem image_swap_eq {ι : Type} [DecidableEq ι]
    (A : Finset ι) {i j : ι} (h : i ∈ A ↔ j ∈ A) : A.image (Equiv.swap i j) = A := by
  apply eq_of_subset_of_card_le _ (by simp [card_image_of_injective _ (Equiv.swap i j).injective])
  rintro _ hx
  obtain ⟨x, hxA, rfl⟩ := mem_image.mp hx
  by_cases hxi : x = i
  · simpa [hxi] using h.mp (hxi ▸ hxA)
  by_cases hxj : x = j
  · simpa [hxj] using h.mpr (hxj ▸ hxA)
  simpa [Equiv.swap_apply_of_ne_of_ne hxi hxj] using hxA

private theorem perm_with_source {ι : Type} [DecidableEq ι]
    (A B : Finset ι) (h : A.card = B.card) {i j : ι}
    (hi : i ∉ A) (hj : j ∉ B) :
    ∃ p : Equiv.Perm ι, A.image p = B ∧ p i = j := by
  classical
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_map_finset_eq A B h
  rw [map_eq_image] at hp
  change A.image p = B at hp
  have hpi : p i ∉ B := by
    rw [← hp]
    simpa [mem_image, p.injective.eq_iff] using hi
  refine ⟨p.trans (Equiv.swap (p i) j), ?_, by simp⟩
  change A.image (Equiv.swap (p i) j ∘ p) = B
  rw [← image_image, hp, image_swap_eq _ ⟨fun hx => (hpi hx).elim, fun hx => (hj hx).elim⟩]

private theorem perm_with_mark {ι : Type} [DecidableEq ι]
    (A B : Finset ι) (h : A.card = B.card) {i j x y : ι}
    (hi : i ∉ A) (hj : j ∉ B) (hx : x ∈ A) (hy : y ∈ B) :
    ∃ p : Equiv.Perm ι, A.image p = B ∧ p i = j ∧ p x = y := by
  obtain ⟨p, hp, hij⟩ := perm_with_source A B h hi hj
  have hpx : p x ∈ B := hp ▸ mem_image_of_mem p hx
  refine ⟨p.trans (Equiv.swap (p x) y), ?_, ?_, by simp⟩
  · change A.image (Equiv.swap (p x) y ∘ p) = B
    rw [← image_image, hp, image_swap_eq _ ⟨fun _ => hy, fun _ => hpx⟩]
  · simp [hij, Equiv.swap_apply_of_ne_of_ne (show j ≠ p x from ne_of_mem_of_not_mem hpx hj |>.symm)
        (ne_of_mem_of_not_mem hy hj).symm]

def initial (d m : ℕ) : Finset (Fin (d + 1)) := univ.filter (fun i => i.val < m)

def node (d i : ℕ) : Fin (d + 1) := ⟨i % (d + 1), Nat.mod_lt _ (by omega)⟩

@[simp] theorem node_val {d i : ℕ} (hi : i ≤ d) : (node d i).val = i :=
  Nat.mod_eq_of_lt (by omega)

@[simp] theorem mem_initial {d m : ℕ} {x : Fin (d + 1)} : x ∈ initial d m ↔ x.val < m := by
  simp [initial]

theorem initial_card {d m : ℕ} (hm : m ≤ d + 1) : (initial d m).card = m := by
  let f : Fin m → Fin (d + 1) := Fin.castLE hm
  have he : initial d m = univ.image f := by
    ext x
    simp only [mem_initial, mem_image, mem_univ, true_and]
    exact ⟨fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, by rintro ⟨y, rfl⟩; exact y.isLt⟩
  rw [he, card_image_of_injective _ (Fin.castLE_injective hm)]
  simp

theorem initial_succ {d m : ℕ} (hm : m ≤ d) :
    initial d (m + 1) = insert (node d m) (initial d m) := by
  ext i
  rw [mem_initial, mem_insert, mem_initial, ← Fin.val_inj, node_val hm]
  omega

theorem initial_mono {d m r : ℕ} (hmr : m ≤ r) : initial d m ⊆ initial d r :=
  fun _ hi => mem_initial.mpr (lt_of_lt_of_le (mem_initial.mp hi) hmr)

variable {d k : ℕ} {α β : ℝ}

noncomputable def prefixRank (R : RepairRank d k α β) (m : ℕ) : ℝ :=
  R.rank (storage (initial d m))

noncomputable def outgoingRank (R : RepairRank d k α β) (m : ℕ) : ℝ :=
  R.rank (fan (node d m) (initial d m))

noncomputable def overlapRank (R : RepairRank d k α β) (m : ℕ) : ℝ :=
  R.rank.cond {Sum.inr (node d m, node d 0)} (storage (initial d m))

@[simp] theorem prefixRank_zero (R : RepairRank d k α β) : prefixRank R 0 = 0 := by
  simpa [prefixRank, storage, initial] using R.rank.empty

@[simp] theorem outgoingRank_zero (R : RepairRank d k α β) : outgoingRank R 0 = 0 := by
  simpa [outgoingRank, fan, initial] using R.rank.empty

theorem prefixRank_full (R : RepairRank d k α β) (hkd : k ≤ d) :
    prefixRank R k = 1 := R.recover _ (initial_card (by omega))

@[simp] theorem initial_zero (d : ℕ) : initial d 0 = ∅ := by
  ext i
  simp

@[simp] theorem initial_one (d : ℕ) : initial d 1 = {node d 0} := by
  rw [initial_succ (Nat.zero_le d), initial_zero]
  rfl

theorem prefixRank_store_le (R : RepairRank d k α β) : prefixRank R 1 ≤ α := by
  simpa [prefixRank, storage] using R.store_le (node d 0)

theorem outgoingRank_help_le (R : RepairRank d k α β) (hd : 1 ≤ d) :
    outgoingRank R 1 ≤ β := by
  have hn : node d 1 ≠ node d 0 := by
    intro h
    have := congrArg Fin.val h
    simp [node_val hd] at this
  simpa [outgoingRank, fan] using
    R.help_le (node d 1) (node d 0) hn

theorem RepairRank.Symmetric.storage_eq {R : RepairRank d k α β} (hR : R.Symmetric)
    (A B : Finset (Fin (d + 1))) (h : A.card = B.card) :
    R.rank (storage A) = R.rank (storage B) := by
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_map_finset_eq A B h
  rw [map_eq_image] at hp
  change A.image p = B at hp
  rw [← hR p (storage A)]
  congr 1
  simp [storage, image_image, relabel, Function.comp_def, ← hp]

theorem RepairRank.Symmetric.fan_eq {R : RepairRank d k α β} (hR : R.Symmetric)
    (A B : Finset (Fin (d + 1))) (h : A.card = B.card) {i j : Fin (d + 1)}
    (hi : i ∉ A) (hj : j ∉ B) :
    R.rank (fan i A) = R.rank (fan j B) := by
  obtain ⟨p, hp, hij⟩ := perm_with_source A B h hi hj
  rw [← hR p (fan i A), fan_image, hp, hij]

theorem RepairRank.Symmetric.overlap_eq {R : RepairRank d k α β} (hR : R.Symmetric)
    (A B : Finset (Fin (d + 1))) (h : A.card = B.card) {i j x y : Fin (d + 1)}
    (hi : i ∉ A) (hj : j ∉ B) (hx : x ∈ A) (hy : y ∈ B) :
    R.rank.cond {Sum.inr (i, x)} (storage A) =
      R.rank.cond {Sum.inr (j, y)} (storage B) := by
  obtain ⟨p, hp, hij, hxy⟩ := perm_with_mark A B h hi hj hx hy
  have hs : (storage A).image (relabel p) = storage B := by
    simp [storage, image_image, relabel, Function.comp_def, ← hp]
  unfold Rank.cond
  rw [← hR p ({Sum.inr (i, x)} ∪ storage A), ← hR p (storage A),
    image_union, hs]
  simp [relabel, hij, hxy]

theorem RepairRank.help_of_mem (R : RepairRank d k α β) {A : Finset (Fin (d + 1))}
    {i j : Fin (d + 1)} (hi : i ∈ A) (hne : i ≠ j) :
    R.rank.Determines (storage A) {Sum.inr (i, j)} :=
  (R.help i j hne).mono_left (singleton_subset_iff.mpr (mem_image_of_mem Sum.inl hi))

theorem RepairRank.fan_determined (R : RepairRank d k α β)
    {A : Finset (Fin (d + 1))} {i : Fin (d + 1)} (hi : i ∉ A) :
    R.rank.Determines {Sum.inl i} (fan i A) := by
  apply Rank.determines_of_singletons
  intro v hv
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
  exact R.help i j (fun he => hi (he ▸ hj))

/-- (I1), the outgoing-overlap increment bound. -/
theorem outgoing_increment {R : RepairRank d k α β} (hR : R.Symmetric)
    {m : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) :
    prefixRank R (m + 1) - prefixRank R m ≤
      prefixRank R 1 - outgoingRank R m + m * overlapRank R m := by
  let i := node d m
  let A := initial d m
  let C := storage A
  let Z := fan i A
  let W : Finset (Label (Fin (d + 1))) := {Sum.inl i}
  have hi : i ∉ A := by simp [i, A, node_val hmd]
  have hz := R.fan_determined hi
  have hw : R.rank W = prefixRank R 1 := by
    have he : W = storage {i} := by simp [W, storage]
    rw [he]
    exact hR.storage_eq _ _ (by simp)
  have hnext : R.rank (C ∪ W) = prefixRank R (m + 1) := by
    simp [C, W, A, i, prefixRank, initial_succ hmd, storage]
  have hbound := (Rank.Determines.cond_le (A := C) hz)
  have he : ∀ j ∈ A, R.rank.cond {Sum.inr (i, j)} C = overlapRank R m := by
    intro j hj
    exact hR.overlap_eq A A rfl hi hi hj (by simp [A, Nat.lt_of_lt_of_le (by decide : 0 < 1) hm])
  have hfan : Z = A.biUnion (fun j => {Sum.inr (i, j)}) := by
    ext v
    simp [Z, fan]
    aesop
  have hc := R.rank.cond_biUnion_le A (fun j => {Sum.inr (i, j)}) C
  rw [← hfan, sum_congr rfl (g := fun _ => overlapRank R m) he] at hc
  simp [A, initial_card (by omega : m ≤ d + 1)] at hc
  change R.rank.cond C W ≤ R.rank.cond C Z at hbound
  unfold Rank.cond at hbound hc
  rw [hnext, hw, union_comm C Z] at hbound
  change R.rank (Z ∪ C) - prefixRank R m ≤ _ at hc
  change _ ≤ R.rank (Z ∪ C) - outgoingRank R m at hbound
  linarith

theorem RepairRank.Symmetric.message_eq {R : RepairRank d k α β} (hR : R.Symmetric)
    {i j : Fin (d + 1)} (hne : i ≠ j) (hd : 1 ≤ d) :
    R.rank {Sum.inr (i, j)} = outgoingRank R 1 := by
  have hi : i ∉ ({j} : Finset (Fin (d + 1))) := by simpa using hne
  have hn : node d 1 ∉ initial d 1 := fun h => by
    have hh := mem_initial.mp h
    rw [node_val hd] at hh
    omega
  simpa [fan, outgoingRank] using hR.fan_eq {j} (initial d 1) (by simp) hi hn

theorem overlapRank_zero_of_le (R : RepairRank d k α β) (hkd : k ≤ d)
    {m : ℕ} (hkm : k ≤ m) : overlapRank R m = 0 := by
  have hm : prefixRank R m = 1 := le_antisymm (R.file_upper _)
    ((prefixRank_full R hkd).ge.trans
      (R.rank.mono (image_subset_image (initial_mono hkm))))
  refine le_antisymm ?_ (R.rank.cond_nonneg _ _)
  have hu := R.file_upper ({Sum.inr (node d m, node d 0)} ∪ storage (initial d m))
  unfold overlapRank Rank.cond
  change R.rank _ - prefixRank R m ≤ 0
  linarith

private def band (d j m : ℕ) : Finset (Fin (d + 1)) :=
  (initial d m).filter (fun i => j < i.val)

private theorem band_succ {d j m : ℕ} (hjm : j < m) (hmd : m ≤ d) :
    band d j (m + 1) = insert (node d m) (band d j m) := by
  ext i
  simp only [band, initial_succ hmd, mem_filter, mem_insert]
  constructor
  · rintro ⟨rfl | hi, hj⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hi, hj⟩
  · rintro (rfl | ⟨hi, hj⟩)
    · exact ⟨Or.inl rfl, by simpa [node_val hmd] using hjm⟩
    · exact ⟨Or.inr hi, hj⟩

private theorem band_empty (d j : ℕ) : band d j (j + 1) = ∅ := by
  ext i
  simp only [band, mem_filter, mem_initial, notMem_empty, iff_false]
  omega

private theorem band_subset {d j m : ℕ} : band d j m ⊆ initial d m :=
  filter_subset _ _

private theorem band_card {d j : ℕ} (hjd : j ≤ d) :
    (band d j (d + 1)).card = d - j := by
  have he : band d j (d + 1) = univ \ initial d (j + 1) := by
    ext i
    have hi := i.isLt
    simp [band]
    omega
  rw [he, card_sdiff_of_subset (subset_univ _), initial_card (by omega), card_univ, Fintype.card_fin]
  omega

/-- The individual ordered-repair bound underlying both (I2a) and (I2b). -/
theorem ordered_increment {R : RepairRank d k α β} (hR : R.Symmetric)
    (hkd : k ≤ d) {j : ℕ} (hj : j < k) :
    prefixRank R (j + 1) - prefixRank R j +
      (∑ i ∈ Ico (j + 1) k, overlapRank R i) ≤ (d - (j : ℝ)) * outgoingRank R 1 := by
  let v := node d j
  let A := storage (initial d j)
  let W : Finset (Label (Fin (d + 1))) := {Sum.inl v}
  let U (m : ℕ) := incoming v (band d j m)
  have hjd : j ≤ d := by omega
  have hv : v.val = j := node_val hjd
  have hd : 1 ≤ d := by omega
  have hu (m : ℕ) : j < m → m ≤ d →
      U (m + 1) = {Sum.inr (node d m, v)} ∪ U m := by
    intro hm hmd
    simp [U, incoming, band_succ hm hmd]
  have ha : W ∪ A = storage (initial d (j + 1)) := by
    simp [A, W, v, storage, initial_succ hjd]
  have hrepair : R.rank.Determines (U (d + 1) ∪ A) W := by
    refine (Rank.determines_of_singletons (A := incoming v (univ.erase v)) ?_).trans (R.repair v)
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hn := (mem_erase.mp hi).1
    by_cases hij : i.val < j
    · exact (R.help_of_mem (mem_initial.mpr hij) hn).mono_left subset_union_right
    · apply R.rank.determines_of_subset
      apply singleton_subset_iff.mpr
      have hne : i.val ≠ j := fun he => hn (Fin.ext (he.trans hv.symm))
      exact mem_union_left _ (mem_image_of_mem _ (by simp [band]; omega))
  have hupper : R.rank.cond (U (d + 1)) A ≤ (d - (j : ℝ)) * outgoingRank R 1 := by
    have he : U (d + 1) = (band d j (d + 1)).biUnion (fun i => {Sum.inr (i, v)}) := by
      ext x
      simp [U, incoming]
      aesop
    rw [he]
    calc
      _ ≤ ∑ i ∈ band d j (d + 1), R.rank.cond {Sum.inr (i, v)} A :=
        R.rank.cond_biUnion_le _ _ _
      _ ≤ ∑ _i ∈ band d j (d + 1), outgoingRank R 1 := by
        refine sum_le_sum fun i hi => ?_
        have hlt := (mem_filter.mp hi).2
        have hn : i ≠ v := fun he => by simp [he, hv] at hlt
        have hmono := R.rank.cond_mono (A := {Sum.inr (i, v)}) (empty_subset A)
        simpa [Rank.cond, R.rank.empty, hR.message_eq hn hd] using hmono
      _ = _ := by simp [band_card hjd, Nat.cast_sub hjd]
  have hlower (m : ℕ) (hm : j + 1 ≤ m) (hmd : m ≤ d + 1) :
      (∑ i ∈ Ico (j + 1) m, overlapRank R i) ≤ R.rank.cond (U m) (W ∪ A) := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hstart : m = j
      · subst m
        simp [U, incoming, band_empty, Rank.cond]
      have hjm : j < m := by omega
      have hmd' : m ≤ d := by omega
      have hsub : R.rank.Determines (storage (initial d m)) (U m ∪ (W ∪ A)) := by
        apply Rank.Determines.union_right
        · apply Rank.determines_of_singletons
          intro x hx
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
          have hlt := (mem_filter.mp hi).2
          exact R.help_of_mem (band_subset hi) (fun he => by simp [he, hv] at hlt)
        · rw [ha]
          exact R.rank.determines_of_subset (image_subset_image (initial_mono (by omega)))
      have hstep := Rank.Determines.cond_le (A := {Sum.inr (node d m, v)}) hsub
      have hsym := hR.overlap_eq (initial d m) (initial d m) rfl
        (i := node d m) (j := node d m) (x := v) (y := node d 0)
        (by simp [node_val hmd']) (by simp [node_val hmd'])
        (mem_initial.mpr (by rw [hv]; omega)) (by simp [mem_initial]; omega)
      change R.rank.cond _ (storage (initial d m)) = overlapRank R m at hsym
      rw [hsym] at hstep
      rw [sum_Ico_succ_top (by omega : j + 1 ≤ m), hu _ hjm hmd']
      have hprev := ih (by omega) (by omega)
      simp only [Rank.cond, union_assoc] at hprev hstep ⊢
      linarith
  have hs : (∑ i ∈ Ico (j + 1) (d + 1), overlapRank R i) =
      ∑ i ∈ Ico (j + 1) k, overlapRank R i := by
    rw [← sum_Ico_consecutive _ (by omega : j + 1 ≤ k) (by omega : k ≤ d + 1)]
    rw [sum_eq_zero (fun i hi => overlapRank_zero_of_le R hkd (mem_Ico.mp hi).1), add_zero]
  have hl := hlower (d + 1) (by omega) le_rfl
  rw [hs] at hl
  have hEq : R.rank (U (d + 1) ∪ (W ∪ A)) = R.rank (U (d + 1) ∪ A) := by
    have he : U (d + 1) ∪ (W ∪ A) = W ∪ (U (d + 1) ∪ A) := union_left_comm ..
    rw [he]
    exact sub_eq_zero.mp hrepair
  unfold Rank.cond at hupper hl
  rw [hEq, ha] at hl
  change _ ≤ R.rank (U (d + 1) ∪ A) - prefixRank R (j + 1) at hl
  change R.rank (U (d + 1) ∪ A) - prefixRank R j ≤ _ at hupper
  linarith

private theorem sum_nodes_eq_sum_range (d : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin (d + 1), f i.val) = ∑ i ∈ range (d + 1), f i := by
  exact Fin.sum_univ_eq_sum_range f (d + 1)

/-- (I3), the lower-triangular collection of repair messages. -/
theorem triangular_repair {R : RepairRank d k α β} (hR : R.Symmetric)
    (hkd : k ≤ d) {m : ℕ} (hm : 1 ≤ m) (hmk : m < k) :
    prefixRank R k ≤ prefixRank R m + ((d - (k : ℝ)) + 1) * outgoingRank R (k - m) +
      ∑ r ∈ Ico 1 (k - m), outgoingRank R r := by
  let s := k - m
  have hs : s + m = k := by dsimp [s]; omega
  have hs0 : 0 < s := by dsimp [s]; omega
  let A := initial d k \ initial d s
  let cut (i : ℕ) := if i < s then i else if k ≤ i then s else 0
  let Z (i : Fin (d + 1)) := fan i (initial d (cut i.val))
  let V := univ.biUnion Z
  let C := V ∪ storage A
  have hA : A.card = m := by
    dsimp [A]
    rw [card_sdiff_of_subset (initial_mono (by omega)),
      initial_card (by omega), initial_card (by omega)]
    omega
  have hdet (j : ℕ) (hjs : j ≤ s) : R.rank.Determines C (storage (initial d j)) := by
    induction j with
    | zero => simp [storage, Rank.Determines, Rank.cond]
    | succ j ih =>
      have hjd : j ≤ d := by omega
      have hv : (node d j).val = j := node_val hjd
      have hj := ih (by omega)
      have hrepair : R.rank.Determines C {Sum.inl (node d j)} := by
        refine (Rank.determines_of_singletons (A := incoming (node d j) (univ.erase (node d j))) ?_).trans
          (R.repair _)
        intro x hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        have hne := (mem_erase.mp hi).1
        have hval : i.val ≠ j := fun he => hne (Fin.ext (he.trans hv.symm))
        by_cases hlt : i.val < j
        · exact hj.trans (R.help_of_mem (mem_initial.mpr hlt) hne)
        by_cases hA' : i ∈ A
        · exact (R.help_of_mem hA' hne).mono_left subset_union_right
        have hcut : j < cut i.val := by
          simp only [A, mem_sdiff, mem_initial] at hA'
          unfold cut
          split
          · omega
          · rw [ite_eq_left (by omega : k ≤ i.val)]
            omega
        apply R.rank.determines_of_subset
        apply singleton_subset_iff.mpr
        exact mem_union_left _ (mem_biUnion.mpr
          ⟨i, mem_univ _, mem_image_of_mem _ (mem_initial.mpr (by rwa [hv]))⟩)
      rw [initial_succ hjd]
      change R.rank.Determines C ((insert (node d j) (initial d j)).image Sum.inl)
      simpa [singleton_union, storage] using hrepair.union_right hj
  have hcover : initial d k ⊆ initial d s ∪ A := by
    intro i hi
    by_cases h : i ∈ initial d s
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi, h⟩)
  have hC : R.rank (storage (initial d k)) ≤ R.rank C := by
    have hknown := (R.rank.determines_of_subset (A := storage A) (C := C) subset_union_right)
    have hall := (hdet s le_rfl).union_right hknown
    have hsub : storage (initial d k) ⊆ storage (initial d s) ∪ storage A := by
      simpa only [storage, image_union] using image_subset_image (f := Sum.inl) hcover
    have he := sub_eq_zero.mp (hall.mono_right hsub)
    exact (R.rank.mono subset_union_left).trans_eq he
  have hout (i : Fin (d + 1)) : R.rank (Z i) = outgoingRank R (cut i.val) := by
    have hcut : cut i.val ≤ i.val := by
      unfold cut
      split
      · omega
      · split <;> omega
    have ht : cut i.val ≤ d := by have := i.isLt; omega
    exact hR.fan_eq _ _ rfl (fun hi => (Nat.not_lt_of_ge hcut) (mem_initial.mp hi))
      (fun hi => by have hh := mem_initial.mp hi; rw [node_val ht] at hh; omega)
  have hcost : (∑ i : Fin (d + 1), outgoingRank R (cut i.val)) =
      ((d - (k : ℝ)) + 1) * outgoingRank R s + ∑ r ∈ Ico 1 s, outgoingRank R r := by
    rw [sum_nodes_eq_sum_range d (fun r => outgoingRank R (cut r))]
    rw [← Nat.Ico_zero_eq_range, ← sum_Ico_consecutive _ (by omega : 0 ≤ s)
      (by omega : s ≤ d + 1), ← sum_Ico_consecutive _ (by omega : s ≤ k)
      (by omega : k ≤ d + 1)]
    have h1 : (∑ r ∈ Ico 0 s, outgoingRank R (cut r)) =
        ∑ r ∈ Ico 1 s, outgoingRank R r := by
      rw [sum_congr rfl (g := outgoingRank R) (fun r hr => by
        simp [cut, (mem_Ico.mp hr).2])]
      rw [← sum_Ico_consecutive _ (by decide : 0 ≤ 1) hs0]
      simp
    have h2 : (∑ r ∈ Ico s k, outgoingRank R (cut r)) = 0 := by
      refine sum_eq_zero fun r hr => ?_
      obtain ⟨hr₁, hr₂⟩ := mem_Ico.mp hr
      simp [cut, not_lt.mpr hr₁, not_le.mpr hr₂]
    have h3 : (∑ r ∈ Ico k (d + 1), outgoingRank R (cut r)) =
        ((d - (k : ℝ)) + 1) * outgoingRank R s := by
      rw [sum_congr rfl (g := fun _ => outgoingRank R s) (fun r hr => by
        have hrk := (mem_Ico.mp hr).1
        simp [cut, show ¬r < s by omega, hrk])]
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub (by omega : k ≤ d + 1)]
      push_cast
      ring
    rw [h1, h2, h3]
    ring
  have hsub := R.rank.cond_biUnion_le univ Z (storage A)
  have hstore : R.rank (storage A) = prefixRank R m :=
    hR.storage_eq _ _ (hA.trans (initial_card (by omega)).symm)
  have hsums : (∑ i : Fin (d + 1), R.rank.cond (Z i) (storage A)) ≤
      ∑ i : Fin (d + 1), outgoingRank R (cut i.val) := by
    refine sum_le_sum fun i _ => ?_
    simpa [Rank.cond, R.rank.empty, hout] using
      R.rank.cond_mono (A := Z i) (empty_subset (storage A))
  rw [hcost] at hsums
  change R.rank C - R.rank (storage A) ≤ _ at hsub
  rw [hstore] at hsub
  change prefixRank R k ≤ R.rank C at hC
  linarith

private theorem ordered_sum {R : RepairRank d k α β} (hR : R.Symmetric)
    (hkd : k ≤ d) {a b : ℕ} (hab : a ≤ b) (hbk : b ≤ k) :
    prefixRank R b - prefixRank R a +
      (∑ i ∈ Ico a k, ((min b i - a : ℕ) : ℝ) * overlapRank R i) ≤
        (((b : ℝ) - a) * (2 * d - a - b + 1) / 2) * outgoingRank R 1 := by
  have h := sum_le_sum (s := Ico a b) fun j hj =>
    ordered_increment hR hkd ((mem_Ico.mp hj).2.trans_le hbk)
  rw [sum_add_distrib, sum_Ico_diff _ hab, sum_Ico_Ico_flip _ a b k,
    ← sum_mul, sum_linear_Ico _ hab] at h
  simpa using h

/-- (I2a), the prefix ordered-repair sum. The coefficient of `e_i` is `min q i`. -/
theorem ordered_prefix {R : RepairRank d k α β} (hR : R.Symmetric)
    (hkd : k ≤ d) {q : ℕ} (hq : q ≤ k) :
    prefixRank R q + (∑ i ∈ Ico 1 k, (min q i : ℕ) * overlapRank R i) ≤
      (q * (2 * (d : ℝ) - q + 1) / 2) * outgoingRank R 1 := by
  have h := ordered_sum hR hkd (Nat.zero_le q) hq
  simp only [prefixRank_zero, sub_zero, Nat.sub_zero, Nat.cast_zero] at h
  by_cases hk : 1 ≤ k
  · rw [← sum_Ico_consecutive _ (by decide : 0 ≤ 1) hk] at h
    simpa using h
  · obtain rfl : k = 0 := by omega
    obtain rfl : q = 0 := by omega
    simp [Ico_eq_empty_of_le]

/-- (I2b), the suffix ordered-repair sum. -/
theorem ordered_suffix {R : RepairRank d k α β} (hR : R.Symmetric)
    (hkd : k ≤ d) {q : ℕ} (hq : q < k) :
    prefixRank R k - prefixRank R q +
      (∑ i ∈ Ico (q + 1) k, ((i - q : ℕ) : ℝ) * overlapRank R i) ≤
      (((k : ℝ) - q) * (2 * (d : ℝ) - q - k + 1) / 2) * outgoingRank R 1 := by
  have h := ordered_sum hR hkd hq.le le_rfl
  rw [sum_congr rfl (g := fun i => ((i - q : ℕ) : ℝ) * overlapRank R i)
    (fun i hi => by rw [min_eq_right (mem_Ico.mp hi).2.le]),
    ← sum_Ico_consecutive _ (Nat.le_succ q) (by omega : q + 1 ≤ k)] at h
  simpa using h

end InfoTheory.PaperProofs.RegeneratingCodesMbrFacet
