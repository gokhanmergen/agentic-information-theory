import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.SharedBlocks
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.SelectionBounds
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Ring.Abs

/-! Exact integer filling of the final row and column. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

private theorem balanced_increments (Q C v : ℕ) (hQ : 1 ≤ Q) (hv : v ≤ Q + C + C) :
    ∃ d a b : ℕ, d ≤ Q ∧ a ≤ C ∧ b ≤ C ∧ d + a + b = v ∧
      (v : ℚ) ≤ (d + a : ℕ) + (d + b : ℕ) ∧
      (v : ℚ) ^ 2 / 4 ≤ ((d + a : ℕ) : ℚ) * (d + b : ℕ) := by
  let d := min v Q
  let a := (v - d) / 2
  let b := v - d - a
  have hd : d ≤ Q := min_le_right _ _
  have hvd : d ≤ v := min_le_left _ _
  have hab : a ≤ b ∧ b ≤ a + 1 := by dsimp [a, b]; omega
  have hv' : d + a + b = v := by dsimp [a, b]; omega
  have ha : a ≤ C := by dsimp [a, d]; omega
  have hb : b ≤ C := by dsimp [a, b, d]; omega
  refine ⟨d, a, b, hd, ha, hb, hv', ?_, ?_⟩
  · exact_mod_cast (show v ≤ (d + a) + (d + b) by omega)
  push_cast
  by_cases h : v ≤ Q
  · have hd' : d = v := min_eq_left h
    have ha' : a = 0 := by simp [a, hd']
    have hb' : b = 0 := by simp [b, hd', ha']
    simp [hd', ha', hb']
    nlinarith [sq_nonneg (v : ℚ)]
  · have hd' : d = Q := min_eq_right (by omega)
    have hdi : (1 : ℚ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have haq : (a : ℚ) ≤ b := by exact_mod_cast hab.1
    have hbq : (b : ℚ) ≤ (a : ℚ) + 1 := by exact_mod_cast hab.2
    have hdiff : ((a : ℚ) - b) ^ 2 ≤ 1 := by
      simpa using (sq_le_sq' (a := (a : ℚ) - b) (b := 1) (by linarith) (by linarith))
    have hsum : (d : ℚ) + a + b = v := by exact_mod_cast hv'
    have hcompare : (v : ℚ) + 1 ≤ 2 * (d : ℚ) + a + b := by linarith
    have hs : ((v : ℚ) + 1) ^ 2 ≤ (2 * (d : ℚ) + a + b) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcompare 2
    nlinarith [Nat.cast_nonneg (α := ℚ) v]

private theorem card_ends {b k : ℕ} (hk : 2 * b ≤ k)
    (A B : Finset (Word α b)) :
    (endBlocks (by omega : b ≤ k) (by omega : b ≤ k) A B).card =
      A.card * Fintype.card α ^ (k - 2 * b) * B.card := by
  unfold endBlocks
  exact card_joinEnds (show b + (k - 2 * b) + b = k by omega) A B

set_option maxHeartbeats 1200000 in
/-- When the desired count lies between two consecutive completed crosses, the
remaining words can be selected so that the next row/column product meets its bound. -/
theorem partialCross_selection {b k : ℕ} (hk : 2 * b ≤ k)
    (A B T : Finset (Word α b)) (z : Word α b) (r : ℕ)
    (hTA : T ⊆ A) (hTB : T ⊆ B) (hzA : z ∈ A) (hzB : z ∈ B) (hzT : z ∉ T)
    (hn : A.card = B.card)
    (hr₀ : (fullCross (by omega : b ≤ k) A B T).card ≤ r)
    (hr₁ : r ≤ (fullCross (by omega : b ≤ k) A B (insert z T)).card) :
    ∃ D : Finset (Word α k), fullCross (by omega : b ≤ k) A B T ⊆ D ∧
      D ⊆ endBlocks (by omega : b ≤ k) (by omega : b ≤ k) A B ∧ D.card = r ∧
      let v := r - (fullCross (by omega : b ≤ k) A B T).card
      let q := Fintype.card α ^ (k - 2 * b)
      ((T.card * q : ℕ) : ℚ) ^ 2 + (T.card * q : ℕ) * v + (v : ℚ) ^ 2 / 4 ≤
        (((row (by omega : b ≤ k) D z).card : ℚ) * (column (by omega : b ≤ k) D z).card) := by
  let hb : b ≤ k := by omega
  let U : Finset (Word α k) := endBlocks hb hb A B
  let F : Finset (Word α k) := fullCross hb A B T
  let Q := Fintype.card α ^ (k - 2 * b)
  let X := insert z T
  let M₀ : Finset (Word α k) := endBlocks hb hb {z} {z}
  let M₁ : Finset (Word α k) := endBlocks hb hb {z} (B \ X)
  let M₂ : Finset (Word α k) := endBlocks hb hb (A \ X) {z}
  let v := r - F.card
  let R := Q * (B.card - X.card)
  have hXA : X ⊆ A := insert_subset_iff.mpr ⟨hzA, hTA⟩
  have hXB : X ⊆ B := insert_subset_iff.mpr ⟨hzB, hTB⟩
  have hzX : z ∈ X := mem_insert_self _ _
  have hQ : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero)
  have hM₀ : M₀.card = Q := by
    change (endBlocks hb hb {z} {z}).card = _
    rw [card_ends hk, card_singleton, one_mul, mul_one]
  have hM₁ : M₁.card = R := by
    change (endBlocks hb hb {z} (B \ X)).card = _
    rw [card_ends hk, card_singleton, one_mul, card_sdiff_of_subset hXB]
  have hM₂ : M₂.card = R := by
    change (endBlocks hb hb (A \ X) {z}).card = _
    rw [card_ends hk, card_singleton, mul_one, card_sdiff_of_subset hXA, hn, mul_comm]
  have hsplit : fullCross hb A B X ⊆ F ∪ M₀ ∪ M₁ ∪ M₂ := by
    intro w hw
    obtain ⟨hwU, hX⟩ := mem_filter.mp hw
    obtain ⟨hA, hB⟩ := (mem_endBlocks ..).mp hwU
    by_cases hT' : front hb w ∈ T ∨ back hb w ∈ T
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hwU, hT'⟩)))
    have hT'' := not_or.mp hT'
    rcases hX with hf | hb'
    · rcases mem_insert.mp hf with hf | hf
      · by_cases hh : back hb w = z
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _
            ((mem_endBlocks ..).2 ⟨mem_singleton.mpr hf, mem_singleton.mpr hh⟩)))
        · exact mem_union_left _ (mem_union_right _
            ((mem_endBlocks ..).2 ⟨mem_singleton.mpr hf,
              mem_sdiff.mpr ⟨hB, fun hm => (mem_insert.mp hm).elim hh hT''.2⟩⟩))
      · exact False.elim (hT''.1 hf)
    · rcases mem_insert.mp hb' with hb' | hb'
      · by_cases hh : front hb w = z
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _
            ((mem_endBlocks ..).2 ⟨mem_singleton.mpr hh, mem_singleton.mpr hb'⟩)))
        · exact mem_union_right _ ((mem_endBlocks ..).2
            ⟨mem_sdiff.mpr ⟨hA, fun hm => (mem_insert.mp hm).elim hh hT''.1⟩, mem_singleton.mpr hb'⟩)
      · exact False.elim (hT''.2 hb')
  have hv : v ≤ Q + R + R := by
    have hle := card_le_card hsplit
    have h₁ := card_union_le (F ∪ M₀ ∪ M₁) M₂
    have h₂ := card_union_le (F ∪ M₀) M₁
    have h₃ := card_union_le F M₀
    rw [hM₀] at h₃
    rw [hM₁] at h₂
    rw [hM₂] at h₁
    change r ≤ (fullCross hb A B X).card at hr₁
    dsimp [v]
    omega
  obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hcs, hinc₁, hinc₂⟩ :=
    balanced_increments Q R v hQ hv
  obtain ⟨D₀, hD₀, h0⟩ := exists_subset_card_eq (show c₀ ≤ M₀.card by rwa [hM₀])
  obtain ⟨D₁, hD₁, h1⟩ := exists_subset_card_eq (show c₁ ≤ M₁.card by rwa [hM₁])
  obtain ⟨D₂, hD₂, h2⟩ := exists_subset_card_eq (show c₂ ≤ M₂.card by rwa [hM₂])
  let D := F ∪ D₀ ∪ D₁ ∪ D₂
  have hXM (w : Word α k) : w ∈ M₀ → front hb w = z ∧ back hb w = z := by
    simp [M₀]
  have hX₁ (w : Word α k) : w ∈ M₁ → front hb w = z ∧ back hb w ∈ B ∧ back hb w ∉ X := by
    simp [M₁]
  have hX₂ (w : Word α k) : w ∈ M₂ → (front hb w ∈ A ∧ front hb w ∉ X) ∧ back hb w = z := by
    simp [M₂]
  have hDis₀ : Disjoint F D₀ := by
    rw [disjoint_left]
    intro w hw hd
    obtain ⟨hf, hb'⟩ := hXM w (hD₀ hd)
    have hh := (mem_filter.mp hw).2
    rw [hf, hb'] at hh
    exact hh.elim hzT hzT
  have hDis₁ : Disjoint (F ∪ D₀) D₁ := by
    rw [disjoint_left]
    intro w hw hd
    obtain ⟨hf, _, hb'⟩ := hX₁ w (hD₁ hd)
    rcases mem_union.mp hw with hw | hw
    · exact ((mem_filter.mp hw).2).elim (fun h => hzT (hf ▸ h))
        (fun h => hb' (mem_insert_of_mem h))
    · exact hb' ((hXM w (hD₀ hw)).2.symm ▸ hzX)
  have hDis₂ : Disjoint (F ∪ D₀ ∪ D₁) D₂ := by
    rw [disjoint_left]
    intro w hw hd
    obtain ⟨⟨_, hf⟩, hb'⟩ := hX₂ w (hD₂ hd)
    rcases mem_union.mp hw with hw | hw
    · rcases mem_union.mp hw with hw | hw
      · exact ((mem_filter.mp hw).2).elim (fun h => hf (mem_insert_of_mem h))
          (fun h => hzT (hb' ▸ h))
      · exact hf ((hXM w (hD₀ hw)).1.symm ▸ hzX)
    · exact hf ((hX₁ w (hD₁ hw)).1.symm ▸ hzX)
  have hDU : D ⊆ U := by
    intro w hw
    rcases mem_union.mp hw with hw | hw
    · rcases mem_union.mp hw with hw | hw
      · rcases mem_union.mp hw with hw | hw
        · exact (mem_filter.mp hw).1
        · obtain ⟨hf, hb'⟩ := hXM w (hD₀ hw)
          exact (mem_endBlocks ..).mpr ⟨hf.symm ▸ hzA, hb'.symm ▸ hzB⟩
      · obtain ⟨hf, hb', _⟩ := hX₁ w (hD₁ hw)
        exact (mem_endBlocks ..).mpr ⟨hf.symm ▸ hzA, hb'⟩
    · obtain ⟨⟨hf, _⟩, hb'⟩ := hX₂ w (hD₂ hw)
      exact (mem_endBlocks ..).mpr ⟨hf, hb'.symm ▸ hzB⟩
  have hFD : F ⊆ D := subset_union_left.trans (subset_union_left.trans subset_union_left)
  refine ⟨D, hFD, hDU, ?_, ?_⟩
  · change (F ∪ D₀ ∪ D₁ ∪ D₂).card = r
    rw [card_union_of_disjoint hDis₂, card_union_of_disjoint hDis₁,
      card_union_of_disjoint hDis₀, h0, h1, h2]
    dsimp [v] at hcs
    change F.card ≤ r at hr₀
    omega
  let Y := T.card * Q
  have hrow : Y + c₀ + c₁ ≤ (row hb D z).card := by
    let J : Finset (Word α k) := endBlocks hb hb {z} T
    have hJ : J.card = Y := by
      change (endBlocks hb hb {z} T).card = _
      rw [card_ends hk, card_singleton, one_mul, Nat.mul_comm]
    have hJF : J ⊆ F := by
      intro w hw
      obtain ⟨hf, hb'⟩ := (mem_endBlocks ..).mp hw
      rw [mem_singleton] at hf
      exact mem_filter.mpr ⟨(mem_endBlocks ..).mpr ⟨hf.symm ▸ hzA, hTB hb'⟩, Or.inr hb'⟩
    have hl : J ∪ D₀ ∪ D₁ ⊆ row hb D z := by
      intro w hw
      apply mem_filter.mpr
      rcases mem_union.mp hw with hw | hw
      · rcases mem_union.mp hw with hw | hw
        · exact ⟨hFD (hJF hw), mem_singleton.mp ((mem_endBlocks ..).mp hw).1⟩
        · exact ⟨mem_union_left _ (mem_union_left _ (mem_union_right _ hw)), (hXM w (hD₀ hw)).1⟩
      · exact ⟨mem_union_left _ (mem_union_right _ hw), (hX₁ w (hD₁ hw)).1⟩
    have he := card_le_card hl
    rw [card_union_of_disjoint (hDis₁.mono_left (union_subset_union hJF Subset.rfl)),
      card_union_of_disjoint (hDis₀.mono_left hJF), hJ, h0, h1] at he
    exact he
  have hcol : Y + c₀ + c₂ ≤ (column hb D z).card := by
    let J : Finset (Word α k) := endBlocks hb hb T {z}
    have hJ : J.card = Y := by
      change (endBlocks hb hb T {z}).card = _
      rw [card_ends hk, card_singleton, mul_one]
    have hJF : J ⊆ F := by
      intro w hw
      obtain ⟨hf, hb'⟩ := (mem_endBlocks ..).mp hw
      rw [mem_singleton] at hb'
      exact mem_filter.mpr ⟨(mem_endBlocks ..).mpr ⟨hTA hf, hb'.symm ▸ hzB⟩, Or.inl hf⟩
    have hl : J ∪ D₀ ∪ D₂ ⊆ column hb D z := by
      intro w hw
      apply mem_filter.mpr
      rcases mem_union.mp hw with hw | hw
      · rcases mem_union.mp hw with hw | hw
        · exact ⟨hFD (hJF hw), mem_singleton.mp ((mem_endBlocks ..).mp hw).2⟩
        · exact ⟨mem_union_left _ (mem_union_left _ (mem_union_right _ hw)), (hXM w (hD₀ hw)).2⟩
      · exact ⟨mem_union_right _ hw, (hX₂ w (hD₂ hw)).2⟩
    have hle : J ∪ D₀ ⊆ F ∪ D₀ ∪ D₁ :=
      (union_subset_union hJF Subset.rfl).trans subset_union_left
    have he := card_le_card hl
    rw [card_union_of_disjoint (hDis₂.mono_left hle),
      card_union_of_disjoint (hDis₀.mono_left hJF), hJ, h0, h2] at he
    exact he
  change (Y : ℚ) ^ 2 + (Y : ℚ) * v + (v : ℚ) ^ 2 / 4 ≤ _
  have hrow' : (Y : ℚ) + c₀ + c₁ ≤ (row hb D z).card := by exact_mod_cast hrow
  have hcol' : (Y : ℚ) + c₀ + c₂ ≤ (column hb D z).card := by exact_mod_cast hcol
  have hprod := mul_le_mul hrow' hcol' (by positivity) (by positivity)
  push_cast at hinc₁ hinc₂
  have hinc := mul_le_mul_of_nonneg_left hinc₁ (Nat.cast_nonneg (α := ℚ) Y)
  nlinarith

/-- Normalized contribution of completed crosses and a new partially filled block. -/
theorem density_overlap_ge_partialCross {b k L : ℕ} (hk : 2 * b ≤ k) (hkL : k ≤ L)
    (hL : L + b = 2 * k) (A B T : Finset (Word α b)) (D : Finset (Word α k))
    (hTA : T ⊆ A) (hTB : T ⊆ B) (hD : fullCross (by omega : b ≤ k) A B T ⊆ D)
    (z : Word α b) (hz : z ∉ T) (v : ℕ)
    (hLast : ((T.card * Fintype.card α ^ (k - 2 * b) : ℕ) : ℚ) * v + (v : ℚ) ^ 2 / 4 ≤
      ((row (by omega : b ≤ k) D z).card : ℚ) * (column (by omega : b ≤ k) D z).card) :
    let y := (v : ℚ) / (Fintype.card α : ℚ) ^ k
    density T * density A * density B + density T * y +
      (Fintype.card α : ℚ) ^ b / 4 * y ^ 2 ≤ density (overlap hkL D) := by
  let q : ℚ := Fintype.card α
  let d := k - 2 * b
  let hb : b ≤ k := by omega
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let f := fun z : Word α b => ((row hb D z).card : ℚ) * (column hb D z).card
  have hT : (T.card : ℚ) * ((B.card : ℚ) * q ^ d * (A.card * q ^ d)) ≤
      ∑ i ∈ T, f i := by
    rw [show (T.card : ℚ) * ((B.card : ℚ) * q ^ d * (A.card * q ^ d)) =
      ∑ _i ∈ T, ((B.card : ℚ) * q ^ d * (A.card * q ^ d)) by simp [nsmul_eq_mul]]
    exact sum_le_sum fun i hi =>
      mul_le_mul (row_card_ge_fullCross hk A B T D hTA hD i hi)
        (column_card_ge_fullCross hk A B T D hTB hD i hi) (by positivity) (by positivity)
  have hz' : (T.card : ℚ) * q ^ d * v + (v : ℚ) ^ 2 / 4 ≤ f z := by
    push_cast at hLast
    exact hLast
  have hSum : (T.card : ℚ) * ((B.card : ℚ) * q ^ d * (A.card * q ^ d)) +
      ((T.card : ℚ) * q ^ d * v + (v : ℚ) ^ 2 / 4) ≤ ∑ i, f i := by
    calc _ ≤ ∑ i ∈ T, f i + f z := add_le_add hT hz'
         _ = ∑ i ∈ insert z T, f i := by rw [sum_insert hz, add_comm]
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have hQ : q ^ k = q ^ b * q ^ b * q ^ d := by
    rw [← pow_add, ← pow_add]
    congr 1
    dsimp [d]
    omega
  have hO : q ^ L = q ^ b * q ^ b * q ^ b * q ^ d * q ^ d := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    dsimp [d]
    omega
  rw [density_overlap hb hkL hL]
  have hmul := mul_le_mul_of_nonneg_left hSum (show 0 ≤ (q ^ L)⁻¹ by positivity)
  refine le_trans ?_ hmul
  change density T * density A * density B + density T * (v / q ^ k) +
    q ^ b / 4 * (v / q ^ k) ^ 2 ≤ _
  apply le_of_eq
  change (T.card / q ^ b) * (A.card / q ^ b) * (B.card / q ^ b) +
    (T.card / q ^ b) * (v / q ^ k) + q ^ b / 4 * (v / q ^ k) ^ 2 = _
  rw [hQ, hO]
  field_simp
  ring

/-- The exact two-layer extension in the shared-block range, in the nonsymmetric
branch where the scalar bound uses the positive old Kraft sum. -/
theorem extendsBy_sharedBlocks_nonsymmetric {C : List (List α)} {m b k L r s : ℕ}
    (hC : IsBifix C) (hCm : ∀ c ∈ C, c.length ≤ m) (hm : 1 ≤ m) (hmb : m ≤ b)
    (hk : 2 * b ≤ k) (hL : L + b = 2 * k)
    (hM : (4 : ℚ) ≤ (Fintype.card α : ℚ) ^ b)
    (hp : 1 / (Fintype.card α : ℚ) ^ b ≤ kraft C)
    (hK : kraft C + (r : ℚ) / (Fintype.card α : ℚ) ^ k +
      (s : ℚ) / (Fintype.card α : ℚ) ^ L ≤ 3 / 4) :
    ExtendsBy C k L r s := by
  have hgap : k + b ≤ L := by omega
  have hCb : ∀ c ∈ C, c.length ≤ b := fun w hw => (hCm w hw).trans hmb
  by_cases hhalf : 1 / 2 ≤ kraft C
  · exact extendsBy_of_half_le hC hCb (by omega) hk hgap hhalf hK
  let A := allowedLeft C b
  let B := allowedRight C b
  let u := 1 - kraft C
  let hb : b ≤ k := by omega
  let q : ℚ := Fintype.card α
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hA : density A = u := density_allowedLeft hC hCb
  have hB : density B = u := density_allowedRight hC hCb
  have hAB : A.card = B.card := by
    have hh : density A = density B := hA.trans hB.symm
    unfold density at hh
    have h := (div_left_inj₀ (show q ^ b ≠ 0 by positivity)).mp hh
    exact_mod_cast h
  by_cases hs : (fullCross hb A B (A ∩ B)).card ≤ r
  · exact extendsBy_sharedBlocks_of_saturation hC hCm hm hmb hk hL hs hK
  let S := ((A ∩ B).powerset).filter fun T => (fullCross hb A B T).card ≤ r
  have hS : S.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    have he : fullCross hb A B ∅ = ∅ := by
      ext w
      simp [fullCross]
    simp [he]
  obtain ⟨T, hT, hMax⟩ := exists_max_image S card hS
  obtain ⟨hTsub, hr₀⟩ := mem_filter.mp hT
  have hSub := mem_powerset.mp hTsub
  have hTA : T ⊆ A := hSub.trans inter_subset_left
  have hTB : T ⊆ B := hSub.trans inter_subset_right
  have hne : T ≠ A ∩ B := fun h => hs (h ▸ hr₀)
  have ht : T.card < (A ∩ B).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSub, hne⟩)
  obtain ⟨z, hz, hzT⟩ := exists_mem_notMem_of_card_lt_card ht
  have hzA := (mem_inter.mp hz).1
  have hzB := (mem_inter.mp hz).2
  have hr₁ : r ≤ (fullCross hb A B (insert z T)).card := by
    by_contra! h
    have hS' : insert z T ∈ S :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hz, hSub⟩), h.le⟩
    have hh := hMax _ hS'
    rw [card_insert_of_notMem hzT] at hh
    omega
  obtain ⟨D, hFD, hDU, hr, hProd⟩ :=
    partialCross_selection hk A B T z r hTA hTB hzA hzB hzT hAB hr₀ hr₁
  let F := fullCross hb A B T
  let v := r - F.card
  let e := 1 / 2 - kraft C
  let x := density T
  let y := (v : ℚ) / q ^ k
  have hLast : ((T.card * Fintype.card α ^ (k - 2 * b) : ℕ) : ℚ) * v + (v : ℚ) ^ 2 / 4 ≤
      ((row hb D z).card : ℚ) * (column hb D z).card := by
    change ((T.card * Fintype.card α ^ (k - 2 * b) : ℕ) : ℚ) ^ 2 +
      ((T.card * Fintype.card α ^ (k - 2 * b) : ℕ) : ℚ) * v + (v : ℚ) ^ 2 / 4 ≤ _ at hProd
    linarith only [hProd, sq_nonneg ((T.card * Fintype.card α ^ (k - 2 * b) : ℕ) : ℚ)]
  have hJ := density_overlap_ge_partialCross hk (show k ≤ L by omega) hL A B T D
    hTA hTB hFD z hzT v hLast
  rw [hA, hB] at hJ
  have hd : density D = 2 * u * x - x ^ 2 + y := by
    have hF := density_fullCross hk A B T hTA hTB
    rw [hA, hB] at hF
    have hadd : F.card + v = r := Nat.add_sub_of_le hr₀
    have hd₁ : density D = density F + y := by
      unfold density
      change (D.card : ℚ) / q ^ k = (F.card : ℚ) / q ^ k + (v : ℚ) / q ^ k
      rw [hr, ← add_div, ← Nat.cast_add, hadd]
    rw [hd₁]
    change density F = x * (u + u) - x ^ 2 at hF
    rw [hF]
    ring
  have he : 0 ≤ e := by dsimp [e]; linarith
  have hp0 : 0 ≤ kraft C := (by positivity : 0 ≤ 1 / q ^ b).trans hp
  have he1 : e ≤ 1 / 2 := by dsimp [e]; linarith
  have hp' : 1 / q ^ b ≤ 1 / 2 - e := by dsimp [e]; linarith
  have hbound := sharedBlock_scalar_bound he he1 hM hp' (density_nonneg T)
    (by positivity : 0 ≤ y)
  have heu : (1 / 2 : ℚ) + e = u := by dsimp [e, u]; ring
  rw [heu, ← hd] at hbound
  apply extendsBy_of_overlap hC hCb (by omega) (by omega) hgap hA hB D hDU hr ?_ hK
  change 2 * e * density D - e ^ 2 ≤ _
  nlinarith only [hJ, hbound]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.FixFreeKraftExtensions
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on disallowed axiom {axiomName}"

end InfoTheory.PaperProofs.FixFreeKraftExtensions
