import InfoTheory.Solutions.PolarCodeScalingExponentSupport.ReliabilityGarbling

/-! A monotone coupling of finite ordered laws, constructed from interval overlaps. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

private theorem sum_fin_differences {n : ℕ} (f : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0 := by
  induction n with
  | zero =>
    simp [show Fin.last 0 = 0 by rfl]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h := ih (fun i => f i.succ)
    change (∑ i : Fin n, (f i.succ.succ - f i.castSucc.succ)) =
      f (Fin.last n).succ - f (Fin.succ 0) at h
    simp only [Fin.succ_castSucc, Fin.succ_last] at h
    rw [h]
    rw [show (0 : Fin (n + 1)).castSucc = 0 by rfl]
    ring

/-- A distribution on a finite ordered alphabet, in cumulative coordinates. -/
structure FiniteCdf (n : ℕ) where
  point : Fin (n + 1) → ℝ
  mono : Monotone point
  first : point 0 = 0
  last : point (Fin.last n) = 1

namespace FiniteCdf

variable {n m : ℕ}

theorem mem_Icc (F : FiniteCdf n) (i : Fin (n + 1)) : F.point i ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · rw [← F.first]; exact F.mono (Fin.zero_le i)
  · rw [← F.last]; exact F.mono (Fin.le_last i)

/-- The law of the atom whose interval contains a uniform draw. -/
def law (F : FiniteCdf n) : ProbDist (Fin n) where
  pmf := fun i => F.point i.succ - F.point i.castSucc
  nonneg := fun i => sub_nonneg.mpr (F.mono (by exact Nat.le_succ _))
  sum_one := by rw [sum_fin_differences, F.last, F.first, sub_zero]

private def cut (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val < k

/-- Cumulative coordinates of a law on an ordered finite type. -/
def ofLaw (P : ProbDist (Fin n)) : FiniteCdf n where
  point := fun i => ∑ j ∈ cut n i.val, P.pmf j
  mono := fun i j hij => Finset.sum_le_sum_of_subset_of_nonneg
    (by intro k hk; simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hk.trans_le hij)
    (fun k _ _ => P.nonneg k)
  first := by simp [cut]
  last := by
    have h : cut n n = Finset.univ := by ext j; simp [cut, j.isLt]
    change (∑ j ∈ cut n n, P.pmf j) = 1
    rw [h, P.sum_one]

theorem ofLaw_pmf (P : ProbDist (Fin n)) (i : Fin n) : (ofLaw P).law.pmf i = P.pmf i := by
  have h : cut n (i.val + 1) = insert i (cut n i.val) := by
    ext j
    simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hi : i ∉ cut n i.val := by simp [cut]
  change (∑ j ∈ cut n (i.val + 1), P.pmf j) - (∑ j ∈ cut n i.val, P.pmf j) = _
  rw [h, Finset.sum_insert hi]
  ring

theorem ofLaw_law (P : ProbDist (Fin n)) : (ofLaw P).law = P := by
  have h : (ofLaw P).law.pmf = P.pmf := funext (ofLaw_pmf P)
  generalize (ofLaw P).law = Q at h ⊢
  cases P
  cases Q
  cases h
  rfl

/-- Equal-length intervals for the uniform law. -/
noncomputable def equalCells (n : ℕ) (hn : 0 < n) : FiniteCdf n where
  point := fun i => (i.val : ℝ) / (n : ℝ)
  mono := fun _ _ hij => div_le_div_of_nonneg_right (by exact_mod_cast hij)
    (Nat.cast_nonneg _)
  first := by simp
  last := by simp only [Fin.val_last]; exact div_self (by exact_mod_cast hn.ne')

theorem equalCells_pmf (hn : 0 < n) (i : Fin n) :
    (equalCells n hn).law.pmf i = 1 / (n : ℝ) := by
  change ((i.val + 1 : ℕ) : ℝ) / n - (i.val : ℝ) / n = _
  rw [← sub_div]
  push_cast
  ring

/-- Intersect the cumulative intervals of two atoms. This is their joint
mass under a common uniform quantile. -/
noncomputable def overlap (F : FiniteCdf n) (G : FiniteCdf m) (i : Fin n) (j : Fin m) : ℝ :=
  max 0 (min (F.point i.succ) (G.point j.succ) -
    max (F.point i.castSucc) (G.point j.castSucc))

theorem overlap_nonneg (F : FiniteCdf n) (G : FiniteCdf m) (i : Fin n) (j : Fin m) :
    0 ≤ F.overlap G i j := le_max_left _ _

theorem overlap_comm (F : FiniteCdf n) (G : FiniteCdf m) (i : Fin n) (j : Fin m) :
    F.overlap G i j = G.overlap F j i := by
  unfold overlap
  rw [min_comm, max_comm (F.point i.castSucc)]

private def clip (a b x : ℝ) := max a (min b x)

private theorem overlap_identity {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    max 0 (min b d - max a c) = clip a b d - clip a b c := by
  unfold clip
  by_cases hda : d ≤ a
  · rw [max_eq_left ((min_le_right b d).trans hda),
      max_eq_left ((min_le_right b c).trans (hcd.trans hda)), sub_self]
    exact max_eq_left (sub_nonpos.mpr ((min_le_right b d).trans (hda.trans (le_max_left a c))))
  · by_cases hbc : b ≤ c
    · rw [min_eq_left (hbc.trans hcd), min_eq_left hbc, sub_self]
      exact max_eq_left (sub_nonpos.mpr (hbc.trans (le_max_right a c)))
    · have ha : a ≤ min b d := le_min hab (le_of_not_ge hda)
      have hc : c ≤ min b d := le_min (le_of_not_ge hbc) hcd
      rw [max_eq_right ha, min_eq_right (le_of_not_ge hbc),
        max_eq_right (sub_nonneg.mpr (max_le ha hc))]

theorem overlap_sum (F : FiniteCdf n) (G : FiniteCdf m) (i : Fin n) :
    (∑ j, F.overlap G i j) = F.law.pmf i := by
  have hi : F.point i.castSucc ≤ F.point i.succ := F.mono (by exact Nat.le_succ i.val)
  have hj (j : Fin m) : G.point j.castSucc ≤ G.point j.succ := G.mono (by exact Nat.le_succ j.val)
  have h (j : Fin m) : F.overlap G i j = clip (F.point i.castSucc) (F.point i.succ) (G.point j.succ) -
      clip (F.point i.castSucc) (F.point i.succ) (G.point j.castSucc) :=
    overlap_identity hi (hj j)
  simp_rw [h]
  rw [sum_fin_differences (fun j => clip (F.point i.castSucc) (F.point i.succ) (G.point j)), G.last, G.first]
  rw [clip, clip, min_eq_left (F.mem_Icc i.succ).2, max_eq_right hi,
    min_eq_right (F.mem_Icc i.succ).1, max_eq_left (F.mem_Icc i.castSucc).1]
  rfl

/-- Strictly ordered destination cells can intersect source cells only
in the same order. Zero-length intersections are ignored. -/
theorem overlap_support_mono (F : FiniteCdf n) (G : FiniteCdf m)
    {i i' : Fin n} {j j' : Fin m} (h : j < j')
    (hp : 0 < F.overlap G i j) (hp' : 0 < F.overlap G i' j') : i ≤ i' := by
  have hcut : j.succ ≤ j'.castSucc := Nat.succ_le_of_lt h
  by_contra! hn
  have hsource : i'.succ ≤ i.castSucc := Nat.succ_le_of_lt hn
  have h₀ : F.point i.castSucc < G.point j.succ := by
    unfold overlap at hp
    have ht : max (F.point i.castSucc) (G.point j.castSucc) <
        min (F.point i.succ) (G.point j.succ) := lt_of_not_ge fun hh =>
      (not_lt_of_ge (max_le le_rfl (sub_nonpos.mpr hh))) hp
    exact ((le_max_left _ _).trans_lt ht).trans_le (min_le_right _ _)
  have h₁ : G.point j'.castSucc < F.point i'.succ := by
    unfold overlap at hp'
    have ht : max (F.point i'.castSucc) (G.point j'.castSucc) <
        min (F.point i'.succ) (G.point j'.succ) := lt_of_not_ge fun hh =>
      (not_lt_of_ge (max_le le_rfl (sub_nonpos.mpr hh))) hp'
    exact ((le_max_right _ _).trans_lt ht).trans_le (min_le_left _ _)
  exact (not_lt_of_ge (F.mono hsource)) ((h₀.trans_le (G.mono hcut)).trans h₁)

private theorem order_of_overlap_pos (F G : FiniteCdf n)
    (h : ∀ i, G.point i ≤ F.point i) {i j : Fin n} (hpos : 0 < F.overlap G i j) :
    i ≤ j := by
  by_contra! hj
  have hcut : j.succ ≤ i.castSucc := by exact Nat.succ_le_of_lt hj
  have hg : G.point j.succ ≤ F.point i.castSucc := (G.mono hcut).trans (h _)
  have hc : min (F.point i.succ) (G.point j.succ) ≤
      max (F.point i.castSucc) (G.point j.castSucc) :=
    (min_le_right _ _).trans (hg.trans (le_max_left _ _))
  unfold overlap at hpos
  rw [max_eq_left (sub_nonpos.mpr hc)] at hpos
  exact (lt_irrefl 0) hpos

/-- The two cumulative partitions give a label kernel with the intersection
lengths as joint masses, even when the alphabets have different sizes. -/
theorem exists_overlap_kernel (F : FiniteCdf n) (G : FiniteCdf m) :
    ∃ K : DMC (Fin n) (Fin m),
      (∀ j, ∑ i, F.law.pmf i * K.trans i j = G.law.pmf j) ∧
      ∀ i j, F.law.pmf i * K.trans i j = F.overlap G i j := by
  classical
  let k (i : Fin n) (j : Fin m) :=
    if F.law.pmf i = 0 then G.law.pmf j else F.overlap G i j / F.law.pmf i
  have hk (i : Fin n) (j : Fin m) : 0 ≤ k i j := by
    unfold k
    split_ifs
    · exact G.law.nonneg j
    · exact div_nonneg (le_max_left _ _) (F.law.nonneg i)
  let K : DMC (Fin n) (Fin m) :=
    { trans := k
      nonneg := hk
      sum_one := fun i => by
        unfold k
        by_cases hi : F.law.pmf i = 0
        · simpa only [ite_eq_left hi] using G.law.sum_one
        · simp_rw [ite_eq_right hi, ← Finset.sum_div, overlap_sum, div_self hi] }
  have hmass (i : Fin n) (j : Fin m) : F.law.pmf i * K.trans i j = F.overlap G i j := by
    change F.law.pmf i * k i j = _
    unfold k
    by_cases hi : F.law.pmf i = 0
    · have hle := Finset.single_le_sum
        (f := fun j => F.overlap G i j) (fun j _ => le_max_left _ _) (Finset.mem_univ j)
      rw [overlap_sum, hi] at hle
      have hz : F.overlap G i j = 0 := le_antisymm hle (le_max_left _ _)
      simp [hi, hz]
    · rw [ite_eq_right hi, mul_div_cancel₀ _ hi]
  refine ⟨K, fun j => ?_, hmass⟩
  simp_rw [hmass, overlap_comm F G, overlap_sum]

/-- Cumulative order provides a conditional label kernel supported on
ordered pairs of atoms. Empty source atoms can be assigned the target law. -/
theorem exists_ordered_kernel (F G : FiniteCdf n) (h : ∀ i, G.point i ≤ F.point i) :
    ∃ K : DMC (Fin n) (Fin n),
      (∀ j, ∑ i, F.law.pmf i * K.trans i j = G.law.pmf j) ∧
      ∀ i j, 0 < F.law.pmf i * K.trans i j → i ≤ j := by
  obtain ⟨K, hmarg, hmass⟩ := exists_overlap_kernel F G
  exact ⟨K, hmarg, fun i j hij => order_of_overlap_pos F G h ((hmass i j) ▸ hij)⟩

/-- Cumulative order on an increasing crossover grid gives physical
order of the corresponding reliability-label channels. -/
theorem degradesTo_of_order (F G : FiniteCdf n) (h : ∀ i, G.point i ≤ F.point i)
    (p : Fin n → ℝ) (hp : Monotone p) (h₀ : ∀ i, 0 ≤ p i) (h₁ : ∀ i, p i ≤ 1 / 2) :
    let R : ReliabilityLabels (Fin n) := ⟨F.law, p, h₀, h₁⟩
    let S : ReliabilityLabels (Fin n) := ⟨G.law, p, h₀, h₁⟩
    R.channel.DegradesTo S.channel := by
  obtain ⟨K, hmarg, horder⟩ := exists_ordered_kernel F G h
  exact ReliabilityLabels.degradesTo_of_label_kernel _ _ K hmarg
    (fun i j h => hp (horder i j h))

end FiniteCdf

run_cmd do
  for decl in [``FiniteCdf.exists_overlap_kernel, ``FiniteCdf.exists_ordered_kernel,
      ``FiniteCdf.degradesTo_of_order] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
