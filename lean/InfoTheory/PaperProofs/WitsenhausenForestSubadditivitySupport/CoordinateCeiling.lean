import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Hyperforest
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.PentagonCeiling

open InfoTheory InfoTheory.Known
open scoped BigOperators

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {K s : ℕ} {ι : Type*} [DecidableEq ι]

/-- One block for each label attained by each partition, with the partition
retained in the index. -/
abbrev CoordinateBlock (b : Fin s → Fin K → ι) :=
  Σ j : Fin s, {i // i ∈ Finset.univ.image (b j)}

/-- The number of time coordinates belonging to a tagged block. -/
def coordinateBlockSize (b : Fin s → Fin K → ι) (B : CoordinateBlock b) : ℕ :=
  Fintype.card {k // b B.1 k = B.2.val}

private def blockAt (b : Fin s → Fin K → ι) (j : Fin s) (k : Fin K) :
    CoordinateBlock b :=
  ⟨j, ⟨b j k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩⟩

private theorem size_pos (b : Fin s → Fin K → ι) (B : CoordinateBlock b) :
    0 < coordinateBlockSize b B := by
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp B.2.2
  exact Fintype.card_pos_iff.mpr ⟨⟨k, hk⟩⟩

/-- Read the selected pentagon factor on its entire block. -/
noncomputable def coordinateBlockWord (b : Fin s → Fin K → ι)
    (w : Fin K → Fin s → Pentagon) (B : CoordinateBlock b) :
    Fin (coordinateBlockSize b B) → Pentagon :=
  restrictBlock b B.1 B.2.val (fun k => w k B.1)

private noncomputable def blockDecomposition (b : Fin s → Fin K → ι) :
    (Fin K → Fin s → Pentagon) ≃
    (∀ B : CoordinateBlock b, Fin (coordinateBlockSize b B) → Pentagon) where
  toFun := coordinateBlockWord b
  invFun f k j :=
    f (blockAt b j k) (Fintype.equivFin {l // b j l = b j k} ⟨k, rfl⟩)
  left_inv := by
    intro w
    funext k j
    change w ((Fintype.equivFin {t // b j t = b j k}).symm
      (Fintype.equivFin {t // b j t = b j k} ⟨k, rfl⟩)).val j = _
    rw [Equiv.symm_apply_apply]
  right_inv := by
    intro f
    funext B i
    let k := (Fintype.equivFin {k // b B.1 k = B.2.val}).symm i
    have hdep (A : CoordinateBlock b) (t : {k // b A.1 k = A.2.val}) :
        f (blockAt b A.1 t.val)
          (Fintype.equivFin {l // b A.1 l = b A.1 t.val} ⟨t.val, rfl⟩) =
        f A (Fintype.equivFin {l // b A.1 l = A.2.val} t) := by
      obtain ⟨j, ⟨a, ha⟩⟩ := A
      obtain ⟨l, hl⟩ := t
      change b j l = a at hl
      subst a
      rfl
    change f (blockAt b B.1 k.val)
      (Fintype.equivFin {l // b B.1 l = b B.1 k.val} ⟨k.val, rfl⟩) = f B i
    exact (hdep B k).trans (congrArg (f B) (Equiv.apply_symm_apply _ _))

/-- The coordinate-factorized set is the inverse image of the product of
the specified independent sets. -/
noncomputable def coordinateFactorized (b : Fin s → Fin K → ι)
    (I : ∀ B : CoordinateBlock b, Finset (Fin (coordinateBlockSize b B) → Pentagon)) :
    Finset (Fin K → Fin s → Pentagon) :=
  (Fintype.piFinset I).map (blockDecomposition b).symm.toEmbedding

theorem mem_coordinateFactorized (b : Fin s → Fin K → ι)
    (I : ∀ B : CoordinateBlock b, Finset (Fin (coordinateBlockSize b B) → Pentagon))
    (w : Fin K → Fin s → Pentagon) :
    w ∈ coordinateFactorized b I ↔ ∀ B, coordinateBlockWord b w B ∈ I B := by
  classical
  rw [coordinateFactorized, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h : blockDecomposition b ((blockDecomposition b).symm x) = x :=
      Equiv.apply_symm_apply _ _
    exact fun B => by
      change (blockDecomposition b (blockDecomposition b |>.symm x)) B ∈ I B
      rw [h]
      exact Fintype.mem_piFinset.mp hx B
  · intro h
    exact ⟨blockDecomposition b w, Fintype.mem_piFinset.mpr h, Equiv.symm_apply_apply _ _⟩

/-- Exact cardinality of the coordinate-factorized set. -/
theorem coordinateFactorized_card (b : Fin s → Fin K → ι)
    (I : ∀ B : CoordinateBlock b, Finset (Fin (coordinateBlockSize b B) → Pentagon)) :
    (coordinateFactorized b I).card = ∏ B, (I B).card := by
  rw [coordinateFactorized, Finset.card_map, Fintype.card_piFinset]

/-- OR product of a pentagon in every coordinate. -/
def orPentagons (s : ℕ) : SimpleGraph (Fin s → Pentagon) := orPower pentagon s

private theorem pentagon_zero_adj_one : pentagon.Adj 0 1 := by decide
private theorem pentagon_zero_not_adj_two : ¬ pentagon.Adj 0 2 := by decide

/-- Universal independence in the coordinate-factorized class forces
acyclicity, even though the available block sets are restricted to each
factor alphabet. -/
theorem coordinateFactorized_acyclic (b : Fin s → Fin K → ι)
    (h : ∀ I : ∀ B : CoordinateBlock b, Finset (Fin (coordinateBlockSize b B) → Pentagon),
      (∀ B, IsIndepSet (strongPower pentagon (coordinateBlockSize b B)) (I B)) →
      IsIndepSet (strongPower (orPentagons s) K) (coordinateFactorized b I)) :
    (incGraph b).IsAcyclic := by
  classical
  by_contra hcyc
  obtain ⟨C, p, ⟨k₀, hk₀⟩, hC⟩ := exists_orientation_of_not_isAcyclic b hcyc
  let u : Fin K → Fin s → Pentagon := fun _ _ => 0
  let v : Fin K → Fin s → Pentagon :=
    fun k j => if C k then if p k = j then 1 else 2 else 0
  let I (B : CoordinateBlock b) : Finset (Fin (coordinateBlockSize b B) → Pentagon) :=
    {coordinateBlockWord b u B, coordinateBlockWord b v B}
  have hsub (B : CoordinateBlock b) : ¬ (strongPower pentagon _).Adj
      (coordinateBlockWord b u B) (coordinateBlockWord b v B) := by
    rintro ⟨hne, hall⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    let k := (Fintype.equivFin {k // b B.1 k = B.2.val}).symm i
    have hk : C k.val := by
      by_contra hk
      apply hi
      simp [coordinateBlockWord, restrictBlock, k] at hk ⊢
      simp [u, v, hk]
    obtain ⟨k', hk'C, hk'B, hp⟩ := hC B.1 B.2.val k.val hk k.2
    let a := Fintype.equivFin {k // b B.1 k = B.2.val} ⟨k', hk'B⟩
    specialize hall a
    change (u ((Fintype.equivFin {k // b B.1 k = B.2.val}).symm a).val B.1 =
        v ((Fintype.equivFin {k // b B.1 k = B.2.val}).symm a).val B.1) ∨
      pentagon.Adj (u ((Fintype.equivFin {k // b B.1 k = B.2.val}).symm a).val B.1)
        (v ((Fintype.equivFin {k // b B.1 k = B.2.val}).symm a).val B.1) at hall
    simp only [a, Equiv.symm_apply_apply, u, v, hk'C, ite_true,
      hp, ite_false] at hall
    exact hall.elim (by decide : (0 : Pentagon) ≠ 2) pentagon_zero_not_adj_two
  have hI (B : CoordinateBlock b) : IsIndepSet (strongPower pentagon _) (I B) := by
    intro a ha c hc
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at ha hc
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
    · exact fun he => he.1 rfl
    · exact hsub B
    · exact fun he => hsub B he.symm
    · exact fun he => he.1 rfl
  have hu : u ∈ coordinateFactorized b I :=
    (mem_coordinateFactorized b I u).mpr fun B => by simp [I]
  have hv : v ∈ coordinateFactorized b I :=
    (mem_coordinateFactorized b I v).mpr fun B => by simp [I]
  refine h I hI u hu v hv ⟨?_, fun k => ?_⟩
  · intro he
    have he' := congrFun (congrFun he k₀) (p k₀)
    exact (by decide : (0 : Pentagon) ≠ 1) (by simpa only [u, v, hk₀, ite_true] using he')
  · by_cases hk : C k
    · exact Or.inr ⟨p k, by simpa only [u, v, hk, ite_true] using pentagon_zero_adj_one⟩
    · exact Or.inl (by funext j; simp [u, v, hk])

private def positionInPartition (b : Fin s → Fin K → ι) (j : Fin s) :
    (Fin K) ≃ (Σ i : {i // i ∈ Finset.univ.image (b j)}, {k // b j k = i.val}) where
  toFun k := ⟨(blockAt b j k).2, ⟨k, rfl⟩⟩
  invFun x := x.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨i, hi⟩, ⟨k, hki⟩⟩
    dsimp at hki
    subst i
    rfl

private theorem sum_blockSize (b : Fin s → Fin K → ι) :
    (∑ B, coordinateBlockSize b B) = s * K := by
  classical
  have hpart (j : Fin s) :
      (∑ i : {i // i ∈ Finset.univ.image (b j)}, coordinateBlockSize b ⟨j,i⟩) = K := by
    have h := Fintype.card_congr (positionInPartition b j)
    simpa only [Fintype.card_fin, Fintype.card_sigma, coordinateBlockSize] using h.symm
  rw [Fintype.sum_sigma]
  change (∑ j : Fin s, ∑ i : {i // i ∈ Finset.univ.image (b j)},
    coordinateBlockSize b ⟨j,i⟩) = s * K
  simp only [hpart, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

private theorem card_coordinateBlocks (b : Fin s → Fin K → ι) :
    Fintype.card (CoordinateBlock b) = ∑ j, (Finset.univ.image (b j)).card := by
  simp [CoordinateBlock, Fintype.card_sigma]

private theorem sum_blockSize_sub_one_le (b : Fin s → Fin K → ι)
    (hb : (incGraph b).IsAcyclic) (hK : 0 < K) :
    (∑ B, (coordinateBlockSize b B - 1)) ≤ K - 1 := by
  classical
  have he := euler_budget b hb hK
  rw [← card_coordinateBlocks b] at he
  have hsum :
      (∑ B, (coordinateBlockSize b B - 1)) + Fintype.card (CoordinateBlock b) = s * K := by
    calc
      _ = ∑ B, (coordinateBlockSize b B - 1 + 1) := by
        simp [Finset.sum_add_distrib]
      _ = s * K := by
        simp only [Nat.sub_add_cancel (Nat.succ_le_of_lt (size_pos b _))]
        exact sum_blockSize b
  omega

private theorem ceiling_power_identity {s K : ℕ} (hs : 2 ≤ s) (hK : 0 < K) :
    (2 : ℝ) ^ (s * K) * (5 / 4 : ℝ) ^ (K - 1) =
      (4 / 5 : ℝ) * (5 * 2 ^ (s - 2)) ^ K := by
  have hsplit : s * K = 2 * K + (s - 2) * K := by
    calc
      s * K = (2 + (s - 2)) * K := congrArg (· * K) (by omega)
      _ = _ := Nat.add_mul _ _ _
  have h₁ : (2 : ℝ) ^ (2 * K) = 4 ^ K := by rw [pow_mul]; norm_num
  have h₂ : (4 : ℝ) ^ K * (5 / 4 : ℝ) ^ (K - 1) = (4 / 5 : ℝ) * 5 ^ K := by
    rw [show (4 : ℝ) ^ K = 4 ^ (K - 1) * 4 by rw [← pow_succ, Nat.sub_add_cancel hK],
      show (5 : ℝ) ^ K = 5 ^ (K - 1) * 5 by rw [← pow_succ, Nat.sub_add_cancel hK]]
    calc
      _ = 4 * (4 ^ (K - 1) * (5 / 4 : ℝ) ^ (K - 1)) := by ring
      _ = 4 * 5 ^ (K - 1) := by rw [← mul_pow]; norm_num
      _ = _ := by ring
  rw [hsplit, pow_add, h₁, mul_right_comm, h₂, mul_pow, ← pow_mul]
  ring

/-- The pointwise ceiling in Theorem 6(a), with the Euler budget used on
the nonempty tagged blocks. -/
theorem coordinateFactorized_card_le (b : Fin s → Fin K → ι)
    (hs : 2 ≤ s) (hK : 0 < K) (hb : (incGraph b).IsAcyclic)
    (I : ∀ B : CoordinateBlock b, Finset (Fin (coordinateBlockSize b B) → Pentagon))
    (hI : ∀ B, IsIndepSet (strongPower pentagon (coordinateBlockSize b B)) (I B)) :
    ((coordinateFactorized b I).card : ℝ) ≤ (4 / 5 : ℝ) * (5 * 2 ^ (s - 2)) ^ K := by
  classical
  rw [coordinateFactorized_card, Nat.cast_prod]
  calc
    _ ≤ ∏ B, (2 : ℝ) ^ coordinateBlockSize b B *
        (5 / 4 : ℝ) ^ (coordinateBlockSize b B - 1) := by
      refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun B _ => ?_
      exact (show ((I B).card : ℝ) ≤ (indepNumber (strongPower pentagon
        (coordinateBlockSize b B)) : ℝ) by exact_mod_cast card_le_indepNumber (hI B)).trans
          (pentagon_block_bound _ (size_pos b B))
    _ = (2 : ℝ) ^ (s * K) * (5 / 4 : ℝ) ^ (∑ B, (coordinateBlockSize b B - 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, sum_blockSize]
    _ ≤ (2 : ℝ) ^ (s * K) * (5 / 4 : ℝ) ^ (K - 1) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (sum_blockSize_sub_one_le b hb hK)) (by positivity)
    _ = _ := ceiling_power_identity hs hK

/-- Universal coordinate-factorized independence forces the forest
condition and yields the exact product cardinality and the pointwise bound
of Theorem 6(a). -/
theorem theorem6a_card (b : Fin s → Fin K → ι) (hs : 2 ≤ s) (hK : 0 < K)
    (h : ∀ I : ∀ B : CoordinateBlock b, Finset (Fin (coordinateBlockSize b B) → Pentagon),
      (∀ B, IsIndepSet (strongPower pentagon (coordinateBlockSize b B)) (I B)) →
      IsIndepSet (strongPower (orPentagons s) K) (coordinateFactorized b I))
    (I : ∀ B : CoordinateBlock b, Finset (Fin (coordinateBlockSize b B) → Pentagon))
    (hI : ∀ B, IsIndepSet (strongPower pentagon (coordinateBlockSize b B)) (I B)) :
    (incGraph b).IsAcyclic ∧
      (coordinateFactorized b I).card = ∏ B, (I B).card ∧
      ((coordinateFactorized b I).card : ℝ) ≤ (4 / 5 : ℝ) * (5 * 2 ^ (s - 2)) ^ K := by
  have hb := coordinateFactorized_acyclic b h
  exact ⟨hb, coordinateFactorized_card b I, coordinateFactorized_card_le b hs hK hb I hI⟩

/-- Every fractional cover supported on coordinate-factorized sets has
the weight lower bound in Theorem 6(a). -/
theorem coordinateFactorized_cover_lower (hs : 2 ≤ s) (hK : 0 < K)
    {n : ℕ} (C : FractionalCover (strongPower (orPentagons s) K) n)
    (hC : ∀ j, 0 < C.weight j → ∃ (b : Fin s → Fin K → Fin K)
      (I : ∀ B : CoordinateBlock b, Finset (Fin (coordinateBlockSize b B) → Pentagon)),
      (incGraph b).IsAcyclic ∧ (∀ B, IsIndepSet (strongPower pentagon (coordinateBlockSize b B)) (I B)) ∧
        C.sets j = coordinateFactorized b I) :
    (5 / 4 : ℝ) * (5 ^ (s - 1) / 2 ^ (s - 2)) ^ K ≤ ∑ j, C.weight j := by
  classical
  letI : DecidableEq (Fin K → Fin s → Pentagon) := Classical.decEq _
  let D := (4 / 5 : ℝ) * (5 * 2 ^ (s - 2)) ^ K
  have hD : 0 < D := by dsimp [D]; positivity
  have hweighted (j : Fin n) : (C.sets j).card * C.weight j ≤ D * C.weight j := by
    by_cases hj : C.weight j = 0
    · simp [hj]
    have hc := C.nonneg j
    obtain ⟨b, I, hb, hI, heq⟩ := hC j (lt_of_le_of_ne hc (Ne.symm hj))
    rw [heq]
    exact mul_le_mul_of_nonneg_right (coordinateFactorized_card_le b hs hK hb I hI) hc
  have hsum : (Fintype.card (Fin K → Fin s → Pentagon) : ℝ) ≤ D * ∑ j, C.weight j := calc
    _ = ∑ _ : Fin K → Fin s → Pentagon, (1 : ℝ) := by simp
    _ ≤ ∑ w : Fin K → Fin s → Pentagon, ∑ j with w ∈ C.sets j, C.weight j :=
      Finset.sum_le_sum fun w _ => C.covers w
    _ = ∑ j, (C.sets j).card * C.weight j := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul]
    _ ≤ _ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hweighted j
  have hcard : (Fintype.card (Fin K → Fin s → Pentagon) : ℝ) = (5 ^ s : ℝ) ^ K := by
    simp [Pentagon]
  rw [hcard] at hsum
  apply (mul_le_mul_iff_right₀ hD).mp
  convert hsum using 1
  dsimp [D]
  have h5 : (5 : ℝ) ^ s = 5 ^ (s - 1) * 5 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [h5, mul_pow, div_pow, mul_pow]
  field_simp

/-- Every positive-length rate from the coordinate-factorized construction
is bounded by the base in the ceiling formula. -/
theorem coordinateFactorized_rpow_le (b : Fin s → Fin K → ι) (hs : 2 ≤ s) (hK : 0 < K)
    (hb : (incGraph b).IsAcyclic)
    (I : ∀ B : CoordinateBlock b, Finset (Fin (coordinateBlockSize b B) → Pentagon))
    (hI : ∀ B, IsIndepSet (strongPower pentagon (coordinateBlockSize b B)) (I B)) :
    ((coordinateFactorized b I).card : ℝ) ^ (1 / (K : ℝ)) ≤ 5 * 2 ^ (s - 2) := by
  have hbase : 0 ≤ (5 * 2 ^ (s - 2) : ℝ) := by positivity
  have hcard := (coordinateFactorized_card_le b hs hK hb I hI).trans
    (mul_le_of_le_one_left (pow_nonneg hbase K) (by norm_num))
  calc
    _ ≤ ((5 * 2 ^ (s - 2) : ℝ) ^ K) ^ (1 / (K : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by positivity)
    _ = _ := by rw [one_div, Real.pow_rpow_inv_natCast hbase hK.ne']

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
