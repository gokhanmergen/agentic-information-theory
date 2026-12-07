import InfoTheory.PaperProofs.CodedCachingAnalyticT1Support.Symmetry
import InfoTheory.PaperProofs.CodedCachingAnalyticT1Support.Telescope

/-! Coordinates of a single distinct demand in a symmetric caching polymatroid. -/

open Finset
open InfoTheory.PaperProofs.RegeneratingCodesMbrFacet

namespace InfoTheory.PaperProofs.CodedCachingAnalyticT1

variable {N K : ℕ} {M R : ℝ}

private def initial (n k : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < k

@[simp] private theorem mem_initial {n k : ℕ} {i : Fin n} :
    i ∈ initial n k ↔ i.val < k := by simp [initial]

private theorem card_initial {n k : ℕ} (hk : k ≤ n) : (initial n k).card = k := by
  have h : initial n k = univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [mem_initial, mem_map, mem_univ, true_and]
    exact ⟨fun hi => ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
  simp [h]

@[simp] private theorem initial_zero (n : ℕ) : initial n 0 = ∅ := by ext; simp
@[simp] private theorem initial_full (n : ℕ) : initial n n = univ := by ext i; simp [i.isLt]

private theorem initial_succ {n k : ℕ} (h : k < n) :
    initial n (k+1) = insert ⟨k,h⟩ (initial n k) := by
  ext i
  simp only [mem_initial, mem_insert, Fin.ext_iff]
  omega

private def wSlice (N K m r : ℕ) : Finset (Fin N) :=
  univ.filter fun i => i.val < m ∨ K ≤ i.val ∧ i.val < K+r

@[simp] private theorem mem_slice {N K m r : ℕ} {i : Fin N} :
    i ∈ wSlice N K m r ↔ i.val < m ∨ K ≤ i.val ∧ i.val < K+r := by simp [wSlice]

private theorem slice_right {N K m r : ℕ} (h : K+r < N) :
    wSlice N K m (r+1) = insert ⟨K+r,h⟩ (wSlice N K m r) := by
  ext i
  simp only [mem_slice, mem_insert, Fin.ext_iff]
  omega

private theorem slice_requested {N K m r : ℕ} (h : m < N) :
    wSlice N K (m+1) r = insert ⟨m,h⟩ (wSlice N K m r) := by
  ext i
  simp only [mem_slice, mem_insert, Fin.ext_iff]
  omega

private theorem slice_card {N K m r : ℕ} (hm : m ≤ K) (hK : K ≤ N) (hr : r ≤ N-K) :
    (wSlice N K m r).card = m+r := by
  induction r with
  | zero =>
    have h : wSlice N K m 0 = initial N m := by ext i; simp
    simp [h, card_initial (n := N) (show m ≤ N by omega)]
  | succ r ih =>
    let i : Fin N := ⟨K+r, by omega⟩
    have hi : i ∉ wSlice N K m r := by
      simp [i, show ¬ K+r < m by omega]
    rw [slice_right i.isLt, card_insert_of_notMem hi, ih (by omega), Nat.add_assoc]

private def joint (A : Finset (Fin K)) (T : Finset (Fin N)) : Finset (Label N K) :=
  A.image cache ∪ T.image file

private def withBroadcast (d : Demand N K) (A : Finset (Fin K)) (T : Finset (Fin N)) :
    Finset (Label N K) := insert (broadcast d) (joint A T)

private theorem joint_cache (A : Finset (Fin K)) (T : Finset (Fin N)) (i : Fin K) :
    joint (insert i A) T = insert (cache i) (joint A T) := by simp [joint, insert_union]

private theorem joint_file (A : Finset (Fin K)) (T : Finset (Fin N)) (i : Fin N) :
    joint A (insert i T) = insert (file i) (joint A T) := by
  simp [joint, union_insert]

private theorem condition_pair (H : Rank (Label N K)) (S : Finset (Label N K)) (a b : Label N K) :
    H (insert a (insert b S)) + H S ≤ H (insert a S) + H (insert b S) := by
  have hs := H.submod (insert a S) (insert b S)
  have hm := H.mono (show S ⊆ insert a S ∩ insert b S from
    fun i hi => mem_inter.mpr ⟨mem_insert_of_mem hi, mem_insert_of_mem hi⟩)
  have eu : insert a S ∪ insert b S = insert a (insert b S) := by
    ext i
    simp only [mem_insert, mem_union]
    tauto
  rw [eu] at hs
  linarith

private theorem decoded (H : CachingRank N K M R) (d : Demand N K)
    (A : Finset (Fin K)) (T : Finset (Fin N)) {i : Fin K} (hi : i ∈ A) :
    H.rank (withBroadcast d A (insert (d i) T)) = H.rank (withBroadcast d A T) := by
  have h := (H.decode d i).mono_left (D := withBroadcast d A T) (by
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem cache hi))
    · exact mem_insert_self _ _)
  have he := sub_eq_zero.mp h
  rw [withBroadcast, joint_file, insert_comm]
  simpa [withBroadcast, insert_comm (broadcast d) (file (d i))] using he

private theorem same_card_perm {ι : Type} [DecidableEq ι] [Fintype ι]
    (A B : Finset ι) (h : A.card = B.card) :
    ∃ p : Equiv.Perm ι, A.image p = B := by
  classical
  let e : A ≃ B := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨e.extendSubtype, ?_⟩
  have hs : A.image e.extendSubtype ⊆ B := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact e.extendSubtype_mem j hj
  exact eq_of_subset_of_card_le hs (by rw [card_image_of_injective _ e.extendSubtype.injective, h])

private theorem joint_image (p : Relabel N K) (A : Finset (Fin K)) (T : Finset (Fin N)) :
    (joint A T).image (relabel p) = joint (A.image p.2) (T.image p.1) := by
  simp only [joint, image_union, image_image]
  rfl

private theorem with_image (p : Relabel N K) (d : Demand N K)
    (A : Finset (Fin K)) (T : Finset (Fin N)) :
    (withBroadcast d A T).image (relabel p) =
      withBroadcast (relabelDemand p d) (A.image p.2) (T.image p.1) := by
  simp [withBroadcast, joint_image]

private theorem joint_of_card (H : CachingRank N K M R) (hS : H.Symmetric)
    (A A' : Finset (Fin K)) (T T' : Finset (Fin N)) (hA : A.card = A'.card) (hT : T.card = T'.card) :
    H.rank (joint A T) = H.rank (joint A' T') := by
  obtain ⟨p, hp⟩ := same_card_perm A A' hA
  obtain ⟨q, hq⟩ := same_card_perm T T' hT
  simpa [joint_image, hp, hq] using (hS (q,p) (joint A T)).symm

def distinct (hKN : K ≤ N) : Demand N K := Fin.castLE hKN

private def pairedSwap (hKN : K ≤ N) (i j : Fin K) : Relabel N K :=
  (Equiv.swap (distinct hKN i) (distinct hKN j), Equiv.swap i j)

@[simp] private theorem relabel_pairedSwap (hKN : K ≤ N) (i j : Fin K) :
    relabelDemand (pairedSwap hKN i j) (distinct hKN) = distinct hKN := by
  funext k
  simp only [relabelDemand, pairedSwap, Equiv.symm_swap]
  have hcomm (a : Fin K) : Equiv.swap (distinct hKN i) (distinct hKN j) (distinct hKN a) =
      distinct hKN (Equiv.swap i j a) := by
    simp only [Equiv.swap_apply_def, distinct, Fin.ext_iff, Fin.val_castLE]
    split_ifs <;> rfl
  rw [hcomm]
  simp

private theorem image_swap_eq {ι : Type} [DecidableEq ι] (A : Finset ι) (i j : ι)
    (h : i ∈ A ↔ j ∈ A) : A.image (Equiv.swap i j) = A := by
  ext a
  have e : a ∈ A.image (Equiv.swap i j) ↔ Equiv.swap i j a ∈ A := by
    constructor
    · intro ha
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      simpa using hb
    · intro ha
      exact mem_image.mpr ⟨Equiv.swap i j a, ha, by simp⟩
  rw [e]
  by_cases hi : a = i
  · subst a
    simpa using h.symm
  by_cases hj : a = j
  · subst a
    simpa using h
  simp [Equiv.swap_apply_of_ne_of_ne hi hj]

private theorem swap_cache_eq (H : CachingRank N K M R) (hS : H.Symmetric)
    (hKN : K ≤ N) (A : Finset (Fin K)) (T : Finset (Fin N)) (i j : Fin K)
    (hA : i ∈ A ↔ j ∈ A) (hT : distinct hKN i ∈ T ↔ distinct hKN j ∈ T) :
    H.rank (withBroadcast (distinct hKN) (insert j A) T) =
      H.rank (withBroadcast (distinct hKN) (insert i A) T) := by
  have h := hS (pairedSwap hKN i j) (withBroadcast (distinct hKN) (insert i A) T)
  rw [with_image, relabel_pairedSwap] at h
  simpa [pairedSwap, image_swap_eq A i j hA, image_swap_eq T _ _ hT] using h

noncomputable def uncenteredX (H : CachingRank N K M R) (a f : ℕ) : ℝ :=
  H.rank (joint (initial K a) (initial N f))

noncomputable def uncenteredG (H : CachingRank N K M R) (hKN : K ≤ N) (a m r : ℕ) : ℝ :=
  H.rank (withBroadcast (distinct hKN) (initial K a) (wSlice N K m r))

private theorem joint_eq_x (H : CachingRank N K M R) (hS : H.Symmetric)
    (A : Finset (Fin K)) (T : Finset (Fin N)) (a f : ℕ)
    (ha : A.card = a) (hf : T.card = f) :
    H.rank (joint A T) = uncenteredX H a f := by
  have ha' := card_le_univ A
  have hf' := card_le_univ T
  rw [ha, Fintype.card_fin] at ha'
  rw [hf, Fintype.card_fin] at hf'
  exact joint_of_card H hS _ _ _ _ (ha.trans (card_initial ha').symm) (hf.trans (card_initial hf').symm)

private theorem slice_joint (H : CachingRank N K M R) (hS : H.Symmetric)
    {a m r : ℕ} (ha : a ≤ K) (hm : m ≤ K) (hKN : K ≤ N) (hr : r ≤ N-K) :
    H.rank (joint (initial K a) (wSlice N K m r)) = uncenteredX H a (m+r) :=
  joint_eq_x H hS _ _ _ _ (card_initial ha) (slice_card hm hKN hr)

noncomputable def manX (N K a f : ℕ) : ℝ := f + (a : ℝ) * ((N : ℝ)-f) / K
noncomputable def manG (N K a m r : ℕ) : ℝ :=
  (a : ℝ) * ((N : ℝ)-K-r) / K + r + ((K : ℝ)-1)/2 +
    (m : ℝ) * (2*(K : ℝ)-m+1)/(2*K)

private theorem gain_r (H : CachingRank N K M R) (hS : H.Symmetric)
    (hKN : K ≤ N) {a m r : ℕ} (ha : a ≤ m) (hm : m ≤ K) (hr : r < N-K) :
    uncenteredG H hKN a m (r+1) + uncenteredX H a (m+r) ≤
      uncenteredG H hKN a m r + uncenteredX H a (m+r+1) := by
  let i : Fin N := ⟨K+r, by omega⟩
  have h := condition_pair H.rank (joint (initial K a) (wSlice N K m r))
    (broadcast (distinct hKN)) (file i)
  rw [← joint_file, ← slice_right i.isLt, slice_joint H hS (by omega) hm hKN hr.le,
    slice_joint H hS (by omega) hm hKN (by omega)] at h
  simpa [uncenteredG, withBroadcast, Nat.add_assoc] using h

private theorem gain_d (H : CachingRank N K M R) (hS : H.Symmetric)
    (hKN : K ≤ N) {m r : ℕ} (hm : m < K) (hr : r ≤ N-K) :
    uncenteredG H hKN m (m+1) r + uncenteredX H m (m+r) ≤
      uncenteredG H hKN m m r + uncenteredX H m (m+r+1) := by
  let i : Fin N := ⟨m, by omega⟩
  have h := condition_pair H.rank (joint (initial K m) (wSlice N K m r))
    (broadcast (distinct hKN)) (file i)
  rw [← joint_file, ← slice_requested (show m < N by omega), slice_joint H hS hm.le hm.le hKN hr,
    slice_joint H hS hm.le (by omega) hKN hr] at h
  simpa [uncenteredG, withBroadcast, Nat.add_right_comm m 1 r] using h

private theorem gain_cache (H : CachingRank N K M R) (hS : H.Symmetric)
    (hKN : K ≤ N) {a m r : ℕ} (ha : a ≤ m) (hm : m < K) (hr : r ≤ N-K) :
    uncenteredG H hKN (a+1) (m+1) r + uncenteredX H a (m+r) ≤
      uncenteredG H hKN a m r + uncenteredX H (a+1) (m+r) := by
  let i : Fin K := ⟨m, hm⟩
  let j : Fin K := ⟨a, by omega⟩
  let A := initial K a
  let T := wSlice N K m r
  have h := condition_pair H.rank (joint A T) (broadcast (distinct hKN)) (cache i)
  rw [← joint_cache] at h
  have hc : H.rank (joint (insert i A) T) = uncenteredX H (a+1) (m+r) := by
    apply joint_eq_x H hS
    · rw [card_insert_of_notMem (by simp [A, i, show ¬ m < a by omega]), card_initial (show a ≤ K by omega)]
    · exact slice_card hm.le hKN hr
  rw [hc, slice_joint H hS (by omega) hm.le hKN hr] at h
  have hd := decoded H (distinct hKN) (insert i A) T (mem_insert_self i A)
  rw [show distinct hKN i = ⟨m, by omega⟩ by rfl, ← slice_requested] at hd
  have hs := swap_cache_eq H hS hKN A (wSlice N K (m+1) r) j i
    (by simp [A, i, j, show ¬ m < a by omega])
    (by simp [distinct, i, j, show a < m+1 by omega])
  rw [← initial_succ j.isLt] at hs
  change H.rank (withBroadcast (distinct hKN) (insert i A) T) + uncenteredX H a (m+r) ≤
    uncenteredG H hKN a m r + uncenteredX H (a+1) (m+r) at h
  simpa only [← hd, hs, uncenteredG] using h

private theorem old_caches (H : CachingRank N K M R) (hS : H.Symmetric)
    (hKN : K ≤ N) {a m r : ℕ} (ha : a+2 ≤ m) (hm : m ≤ K) :
    uncenteredG H hKN a m r + uncenteredG H hKN (a+2) m r ≤
      2 * uncenteredG H hKN (a+1) m r := by
  let i : Fin K := ⟨a, by omega⟩
  let j : Fin K := ⟨a+1, by omega⟩
  let A := initial K a
  let T := wSlice N K m r
  let d := distinct hKN
  have hs := swap_cache_eq H hS hKN A T i j (by simp [A, i, j])
    (by simp [T, distinct, i, j, show a < m by omega, show a+1 < m by omega])
  have hc (k : Fin K) (S : Finset (Fin K)) :
      insert (cache k) (withBroadcast d S T) = withBroadcast d (insert k S) T := by
    simp [withBroadcast, joint_cache, insert_comm (cache k) (broadcast d)]
  have h := condition_pair H.rank (withBroadcast d A T) (cache i) (cache j)
  simp only [hc] at h
  rw [hs] at h
  have hi : insert i A = initial K (a+1) := (initial_succ i.isLt).symm
  rw [insert_comm i j, hi, ← initial_succ j.isLt] at h
  simpa [uncenteredG, d, A, T, j, two_mul, @add_comm ℝ _, Nat.add_assoc] using h

private theorem new_cache (H : CachingRank N K M R) (hS : H.Symmetric)
    (hKN : K ≤ N) {a m r : ℕ} (ha : a+1 ≤ m) (hm : m < K) :
    uncenteredG H hKN a m r + uncenteredG H hKN (a+2) (m+1) r ≤
      uncenteredG H hKN (a+1) m r + uncenteredG H hKN (a+1) (m+1) r := by
  let i : Fin K := ⟨a, by omega⟩
  let j : Fin K := ⟨a+1, by omega⟩
  let k : Fin K := ⟨m, hm⟩
  let A := initial K a
  let T := wSlice N K m r
  let T' := wSlice N K (m+1) r
  let d := distinct hKN
  have hd : T' = insert (d k) T := slice_requested (show m < N by omega)
  have hi : insert i A = initial K (a+1) := (initial_succ i.isLt).symm
  have h2 : insert j (insert i A) = initial K (a+2) := by
    rw [hi, ← initial_succ j.isLt]
  have hc (l : Fin K) (S : Finset (Fin K)) :
      insert (cache l) (withBroadcast d S T) = withBroadcast d (insert l S) T := by
    simp [withBroadcast, joint_cache, insert_comm (cache l) (broadcast d)]
  have hs := swap_cache_eq H hS hKN A T' i k
    (by simp [A, i, k, show ¬ m < a by omega])
    (by simp [T', distinct, i, k, show a < m+1 by omega])
  have hs₂ := swap_cache_eq H hS hKN (insert i A) T' j k
    (by rw [hi]; simp [j, k, show ¬ m < a+1 by omega])
    (by simp [T', distinct, j, k, show a+1 < m+1 by omega])
  have he (S : Finset (Fin K)) (hk : k ∈ S) :
      H.rank (withBroadcast d S T) = H.rank (withBroadcast d S T') := by
    rw [hd, decoded H d S T hk]
  have h := condition_pair H.rank (withBroadcast d A T) (cache i) (cache k)
  simp only [hc] at h
  rw [insert_comm i k,
    he _ (mem_insert_self _ _), he (insert k A) (mem_insert_self _ _), hs, hs₂, h2, hi] at h
  simpa [uncenteredG, A, d, T, T', add_comm] using h

private theorem file_concave (H : CachingRank N K M R) (hS : H.Symmetric)
    {a f : ℕ} (ha : a ≤ K) (hf : f+2 ≤ N) :
    uncenteredX H a f + uncenteredX H a (f+2) ≤ 2 * uncenteredX H a (f+1) := by
  let i : Fin N := ⟨f, by omega⟩
  let j : Fin N := ⟨f+1, by omega⟩
  let A := initial K a
  let T := initial N f
  have h := condition_pair H.rank (joint A T) (file i) (file j)
  simp only [← joint_file] at h
  have hj : H.rank (joint A (insert j T)) = uncenteredX H a (f+1) := by
    apply joint_eq_x H hS A _ a _
    · exact card_initial ha
    · rw [card_insert_of_notMem (by simp [T, j]), card_initial (show f ≤ N by omega)]
  have hi : insert i T = initial N (f+1) := (initial_succ i.isLt).symm
  rw [hj, insert_comm i j, hi, ← initial_succ j.isLt] at h
  simpa [uncenteredX, A, T, j, two_mul, @add_comm ℝ _, Nat.add_assoc] using h

private theorem cache_concave (H : CachingRank N K M R) (hS : H.Symmetric)
    {a f : ℕ} (ha : a+2 ≤ K) (hf : f ≤ N) :
    uncenteredX H a f + uncenteredX H (a+2) f ≤ 2 * uncenteredX H (a+1) f := by
  let i : Fin K := ⟨a, by omega⟩
  let j : Fin K := ⟨a+1, by omega⟩
  let A := initial K a
  let T := initial N f
  have h := condition_pair H.rank (joint A T) (cache i) (cache j)
  simp only [← joint_cache] at h
  have hj : H.rank (joint (insert j A) T) = uncenteredX H (a+1) f := by
    apply joint_eq_x H hS _ T
    · rw [card_insert_of_notMem (by simp [A, j]), card_initial (show a ≤ K by omega)]
    · exact card_initial hf
  have hi : insert i A = initial K (a+1) := (initial_succ i.isLt).symm
  rw [hj, insert_comm i j, hi, ← initial_succ j.isLt] at h
  simpa [uncenteredX, A, T, j, two_mul, @add_comm ℝ _, Nat.add_assoc] using h

private theorem full_files (H : CachingRank N K M R) {A : Finset (Label N K)}
    (hA : (univ : Finset (Fin N)).image file ⊆ A) : H.rank A = N := by
  have h := H.rank.mono hA
  rw [H.files] at h
  exact le_antisymm (H.upper A) (by simpa using h)

/-- The five zero-slack families, file and cache concavity, and the terminal conditions
after subtracting the exact MAN affine and quadratic profiles. -/
noncomputable def centered (H : CachingRank N K M R) (hS : H.Symmetric)
    (hK : 0 < K) (hKN : K ≤ N) : Centered N K where
  x a f := uncenteredX H a f - manX N K a f
  g a m r := uncenteredG H hKN a m r - manG N K a m r
  xzero f hf := by
    simp [uncenteredX, joint, H.files, manX, card_initial hf]
  xfull a _ := by
    have hh : uncenteredX H a N = N := full_files H (by simp [joint])
    simp [manX, hh]
  xall f _ := by
    have hh := H.upper (joint (initial K K) (initial N f))
    change uncenteredX H K f ≤ N at hh
    unfold manX
    field_simp
    linarith
  gfull a _ := by
    have hslice : wSlice N K K (N-K) = univ := by
      ext i
      simp only [mem_slice, mem_univ, iff_true]
      have := i.isLt
      omega
    have hh : uncenteredG H hKN a K (N-K) = N := by
      apply full_files H
      intro l hl
      exact mem_insert_of_mem (mem_union_right _ (by simpa [hslice] using hl))
    rw [hh, manG, Nat.cast_sub hKN]
    have hKR : (K : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  iwxr a m r ha hm hr := by
    have h := gain_r H hS hKN ha hm hr
    simp only [manX, manG, Nat.cast_add, Nat.cast_one]
    have hKR : (K : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination (2*(K : ℝ))*h
  iwxd m r hm hr := by
    have h := gain_d H hS hKN hm hr
    simp only [manX, manG, Nat.cast_add, Nat.cast_one]
    have hKR : (K : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination (2*(K : ℝ))*h
  izx a m r ha hm hr := by
    have h := gain_cache H hS hKN ha hm hr
    simp only [manX, manG, Nat.cast_add, Nat.cast_one]
    have hKR : (K : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination (2*(K : ℝ))*h
  izzoo a m r ha hm _ := by
    have h := old_caches H hS hKN (r := r) ha hm
    simp only [manG, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have hKR : (K : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination (2*(K : ℝ))*h
  izzon a m r ha hm _ := by
    have h := new_cache H hS hKN (r := r) ha hm
    simp only [manG, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have hKR : (K : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination (2*(K : ℝ))*h
  xww a f ha hf := by
    have h := file_concave H hS ha hf
    simp only [manX, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have hKR : (K : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination (K : ℝ)*h
  xzz a f ha hf := by
    have h := cache_concave H hS ha hf
    simp only [manX, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have hKR : (K : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination (K : ℝ)*h

theorem centered_cache_le (H : CachingRank N K M R) (hS : H.Symmetric)
    (hK : 0 < K) (hKN : K ≤ N) :
    (centered H hS hK hKN).x 1 0 ≤ M - (N : ℝ)/K := by
  have h := H.cache_le ⟨0, hK⟩
  simpa [centered, uncenteredX, manX, initial_succ hK, joint] using sub_le_sub_right h ((N : ℝ)/K)

theorem centered_broadcast_le (H : CachingRank N K M R) (hS : H.Symmetric)
    (hK : 0 < K) (hKN : K ≤ N) :
    (centered H hS hK hKN).g 0 0 0 ≤ R - ((K : ℝ)-1)/2 := by
  have hs : wSlice N K 0 0 = ∅ := by ext i; simp
  simpa [centered, uncenteredG, manG, hs, withBroadcast, joint] using
    sub_le_sub_right (H.broadcast_le (distinct hKN)) (((K : ℝ)-1)/2)

end InfoTheory.PaperProofs.CodedCachingAnalyticT1
