import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Averaging
import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Merging
import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Sampling

/-! # Comparable-mass groups -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

/-- The weighted merge Jensen gap for one column. -/
noncomputable def weightedColumnGap {ι : Type*} [Fintype ι] (p x : ι → ℝ) : ℝ :=
  entropyMergeGap p x (∑ i, p i) ((∑ i, p i * x i) / ∑ i, p i)

private theorem weightedColumnGap_le_cost {ι : Type*} [Fintype ι] [Nonempty ι]
    (p x : ι → ℝ) (hp : ∀ i, 0 < p i) (hx : ∀ i, 0 ≤ x i) {b : ℝ} (hb : 0 < b) :
    weightedColumnGap p x ≤ ∑ i, p i * klKernel (x i) b := by
  have hP : 0 < ∑ i, p i := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  exact entropyMergeGap_le_kl_cost p x hx
    (div_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hp i).le (hx i))) hP.le)
    hb rfl (by field_simp) hP.le

private theorem weightedColumnGap_eq_cost {ι : Type*} [Fintype ι] [Nonempty ι]
    (p x : ι → ℝ) (hp : ∀ i, 0 < p i) (hx : ∀ i, 0 ≤ x i) :
    weightedColumnGap p x = ∑ i, p i * klKernel (x i) ((∑ j, p j * x j) / ∑ j, p j) := by
  let P := ∑ i, p i
  let μ := (∑ i, p i * x i) / P
  have hP : 0 < P := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  have hsum : (∑ i, p i * x i) = P * μ := by dsimp [μ]; field_simp
  have hμ : 0 ≤ μ := div_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hp i).le (hx i))) hP.le
  change entropyMergeGap p x P μ = ∑ i, p i * klKernel (x i) μ
  rcases eq_or_lt_of_le hμ with h | h
  · have hz : ∀ i, x i = 0 := by
      intro i
      have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => mul_nonneg (hp j).le (hx j))
        (Finset.mem_univ i)
      rw [hsum, ← h, mul_zero] at hi
      exact le_antisymm (nonpos_of_mul_nonpos_right hi (hp i)) (hx i)
    simp [entropyMergeGap, hz, ← h, klKernel]
  · rw [← weighted_kl_centroid p x hx h.le h rfl hsum]
    simp [klKernel, div_self h.ne']

theorem weightedColumnGap_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (p x : ι → ℝ) (hp : ∀ i, 0 < p i) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ weightedColumnGap p x := by
  let P := ∑ i, p i
  let μ := (∑ i, p i * x i) / P
  have hP : 0 < P := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  have hsum : (∑ i, p i * x i) = P * μ := by dsimp [μ]; field_simp
  have hμ : 0 ≤ μ := div_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hp i).le (hx i))) hP.le
  rw [weightedColumnGap_eq_cost p x hp hx]
  change 0 ≤ ∑ i, p i * klKernel (x i) μ
  rcases eq_or_lt_of_le hμ with h | h
  · have hz : ∀ i, x i = 0 := by
      intro i
      have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => mul_nonneg (hp j).le (hx j))
        (Finset.mem_univ i)
      rw [hsum, ← h, mul_zero] at hi
      exact le_antisymm (nonpos_of_mul_nonpos_right hi (hp i)) (hx i)
    simp [hz, ← h, klKernel]
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (klKernel_nonnegative (hx i) h)

theorem weightedColumnGap_le_uniform {ι : Type*} [Fintype ι] [Nonempty ι]
    (p x : ι → ℝ) (hp : ∀ i, 0 < p i) (hx : ∀ i, 0 ≤ x i)
    {pmax : ℝ} (hmax : ∀ i, p i ≤ pmax) :
    weightedColumnGap p x ≤ pmax * weightedColumnGap (fun _ => 1) x := by
  let m := (∑ i, x i) / (Fintype.card ι : ℝ)
  have hm : 0 ≤ m := div_nonneg (Finset.sum_nonneg (fun i _ => hx i)) (by positivity)
  rcases eq_or_lt_of_le hm with h | h
  · have hs : ∑ i, x i = 0 := by
      have h' : (∑ i, x i) / (Fintype.card ι : ℝ) = 0 := h.symm
      exact (div_eq_zero_iff.mp h').resolve_right (by positivity)
    have hz : ∀ i, x i = 0 := by
      intro i
      have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hx j) (Finset.mem_univ i)
      exact le_antisymm (hi.trans hs.le) (hx i)
    simp [weightedColumnGap, entropyMergeGap, hz]
  · calc
      weightedColumnGap p x ≤ ∑ i, p i * klKernel (x i) m :=
        weightedColumnGap_le_cost p x hp hx h
      _ ≤ ∑ i, pmax * klKernel (x i) m := by
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hmax i) (klKernel_nonnegative (hx i) h)
      _ = pmax * weightedColumnGap (fun _ => 1) x := by
        rw [weightedColumnGap_eq_cost _ x (fun _ => one_pos) hx, Finset.mul_sum]
        simp [m]

/-- Loss of the merge of an ordered group of rows, in nats. -/
noncomputable def groupMergeLoss {ι κ : Type*} [Fintype κ] {k : ℕ}
    (p : ι → ℝ) (q : ι → κ → ℝ) (s : Fin k → ι) : ℝ :=
  ∑ c, weightedColumnGap (fun j => p (s j)) (fun j => q (s j) c)

/-- Comparable-mass averaging for a group of rows. Columns identically zero
in the group can be omitted before applying the bound. -/
theorem comparable_mass_bound {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (p : ι → ℝ) (q : ι → κ → ℝ) (b : κ → ℝ) {pmin pmax : ℝ}
    (hpmin : 0 < pmin) (hp : ∀ i, pmin ≤ p i ∧ p i ≤ pmax)
    (hq : ∀ i c, 0 ≤ q i c) (hb : ∀ c, 0 < b c)
    (hmu : ∀ c, 0 < ∑ i, q i c) {r : ℕ} (hr : 1 ≤ r)
    (hdistinct : 0 < iidInjectiveMass (r + 1) (fun _ : ι => (Fintype.card ι : ℝ)⁻¹)) :
    ∃ s : Fin (r + 1) → ι, Function.Injective s ∧ groupMergeLoss p q s ≤
      cConst r * pmax / (pmin * (Fintype.card ι : ℝ) *
        iidInjectiveMass (r + 1) (fun _ : ι => (Fintype.card ι : ℝ)⁻¹)) *
        ∑ i, p i * ∑ c, klKernel (q i c) (b c) := by
  classical
  let n := (Fintype.card ι : ℝ)
  let k := r + 1
  let w := fun _ : ι => n⁻¹
  let m := fun c => (∑ i, q i c) / n
  let L₀ := fun s : Fin k → ι => groupMergeLoss (fun _ => 1) q s
  let P := iidInjectiveMass k w
  have hn : 0 < n := by dsimp [n]; positivity
  have hP : 0 < P := hdistinct
  have hk : 0 < (k : ℝ) := by dsimp [k]; positivity
  have hpos : ∀ i, 0 < p i := fun i => hpmin.trans_le (hp i).1
  have hpmax : 0 < pmax := (hpos (Classical.choice inferInstance)).trans_le
    (hp (Classical.choice inferInstance)).2
  have hm (c : κ) : 0 < m c := div_pos (hmu c) hn
  have hw₁ : ∑ i, w i = 1 := by simp [w, n, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  have hmean (c : κ) : ∑ i, w i * q i c = m c := by
    dsimp [m, w]
    rw [← Finset.mul_sum]
    ring
  have hmass (c : κ) : ∑ i, (1 : ℝ) * q i c = n * m c := by
    dsimp [m]
    simp only [one_mul]
    field_simp
  have hzero (s : Fin k → ι) : 0 ≤ L₀ s := by
    exact Finset.sum_nonneg fun c _ =>
      weightedColumnGap_nonneg _ _ (fun _ => one_pos) (fun j => hq (s j) c)
  have hcmp (s : Fin k → ι) : groupMergeLoss p q s ≤ pmax * L₀ s := by
    unfold L₀ groupMergeLoss
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ =>
      weightedColumnGap_le_uniform _ _ (fun j => hpos (s j)) (fun j => hq (s j) c)
        (fun j => (hp (s j)).2)
  obtain ⟨s, hs, hsel⟩ := exists_injective_le_of_iid_average w L₀
    (fun _ => inv_nonneg.mpr hn.le) hzero hP
  refine ⟨s, hs, (hcmp s).trans ?_⟩
  have hsum (c : κ) : (∑ t : Fin k → ι, iidWeight w t *
      weightedColumnGap (fun _ => 1) (fun j => q (t j) c)) ≤
        cConst r * (n⁻¹ * ∑ i, klKernel (q i c) (m c)) := by
    have h := iid_klJensen_gap_le w (fun i => q i c)
      (fun _ => inv_nonneg.mpr hn.le) hw₁ (fun i => hq i c) (hm c) (hmean c) hr
    calc
      _ ≤ cConst r * ∑ i, w i * klKernel (q i c) (m c) := by
        refine le_trans (le_of_eq ?_) h
        apply Finset.sum_congr rfl
        intro t _
        congr 1
        let A := ∑ j : Fin k, q (t j) c
        have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => hq (t j) c
        have hie : A = (k : ℝ) * (A / (k : ℝ)) := by field_simp
        have hi : ∑ j : Fin k, (1 : ℝ) * q (t j) c = (k : ℝ) * (A / (k : ℝ)) := by
          simp only [one_mul]
          exact hie
        unfold weightedColumnGap
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          one_mul]
        have hh := weighted_kl_centroid (fun _ : Fin k => 1) (fun j => q (t j) c)
          (fun j => hq (t j) c) (div_nonneg hA hk.le) (hm c)
          (by simp [nsmul_eq_mul]) hi
        simp only [one_mul] at hh
        rw [← hh]
        congr 1
        change (k : ℝ) * klKernel (A / (k : ℝ)) (m c) = klKernel A ((k : ℝ) * m c)
        conv_rhs => rw [hie, klKernel_scale _ _ hk]
      _ = _ := by simp [w, Finset.mul_sum]
  have href (c : κ) : ∑ i, klKernel (q i c) (m c) ≤ ∑ i, klKernel (q i c) (b c) := by
    have hh := weighted_kl_centroid (fun _ : ι => 1) (fun i => q i c) (fun i => hq i c)
      (hm c).le (hb c) (by simp [n, nsmul_eq_mul]) (hmass c)
    have hh' := weighted_kl_centroid (fun _ : ι => 1) (fun i => q i c) (fun i => hq i c)
      (hm c).le (hm c) (by simp [n, nsmul_eq_mul]) (hmass c)
    have hdiag : klKernel (m c) (m c) = 0 := by simp [klKernel, div_self (hm c).ne']
    simp only [one_mul, hdiag, mul_zero, sub_zero] at hh'
    simp only [one_mul] at hh
    rw [← hh'] at hh
    rw [← hh]
    exact sub_le_self _ (mul_nonneg hn.le (klKernel_nonnegative (hm c).le (hb c)))
  have hcc : 0 ≤ cConst r := (show (0 : ℝ) ≤ r by positivity).trans (lt_cConst hr).le
  have htot : (∑ t : Fin k → ι, iidWeight w t * L₀ t) ≤
      cConst r * (n⁻¹ * ∑ i, ∑ c, klKernel (q i c) (b c)) := by
    unfold L₀ groupMergeLoss
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    calc
      _ ≤ ∑ c, cConst r * (n⁻¹ * ∑ i, klKernel (q i c) (b c)) := by
        exact Finset.sum_le_sum fun c _ => (hsum c).trans
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (href c) (inv_nonneg.mpr hn.le)) hcc)
      _ = _ := by simp only [Finset.mul_sum]
  have hweighted : pmin * ∑ i, ∑ c, klKernel (q i c) (b c) ≤
      ∑ i, p i * ∑ c, klKernel (q i c) (b c) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp i).1
      (Finset.sum_nonneg fun c _ => klKernel_nonnegative (hq i c) (hb c))
  change pmax * L₀ s ≤ _ / (pmin * n * P) * _
  have hscaled : n * P * L₀ s ≤ cConst r * ∑ i, ∑ c, klKernel (q i c) (b c) := by
    calc
      n * P * L₀ s = n * (L₀ s * P) := by ring
      _ ≤ n * (cConst r * (n⁻¹ * ∑ i, ∑ c, klKernel (q i c) (b c))) :=
        mul_le_mul_of_nonneg_left (((le_div_iff₀ hP).mp hsel).trans htot) hn.le
      _ = _ := by field_simp
  have hlow := mul_le_mul_of_nonneg_left hscaled (mul_nonneg hpmin.le hpmax.le)
  have hupp := mul_le_mul_of_nonneg_left hweighted (mul_nonneg hcc hpmax.le)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (show 0 < pmin * n * P by positivity)).mpr
  nlinarith only [hlow, hupp]

/-- The comparable-mass bound on any finite target support. Columns which
vanish throughout the group contribute no loss and can be omitted. -/
theorem comparable_mass_bound_of_supported {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (p : ι → ℝ) (q : ι → κ → ℝ) (b : κ → ℝ) {pmin pmax : ℝ}
    (hpmin : 0 < pmin) (hp : ∀ i, pmin ≤ p i ∧ p i ≤ pmax)
    (hq : ∀ i c, 0 ≤ q i c) (hb : ∀ c, 0 ≤ b c)
    (hsupport : ∀ c, b c = 0 → ∀ i, q i c = 0) {r : ℕ} (hr : 1 ≤ r)
    (hdistinct : 0 < iidInjectiveMass (r + 1) (fun _ : ι => (Fintype.card ι : ℝ)⁻¹)) :
    ∃ s : Fin (r + 1) → ι, Function.Injective s ∧ groupMergeLoss p q s ≤
      cConst r * pmax / (pmin * (Fintype.card ι : ℝ) *
        iidInjectiveMass (r + 1) (fun _ : ι => (Fintype.card ι : ℝ)⁻¹)) *
        ∑ i, p i * ∑ c, klKernel (q i c) (b c) := by
  classical
  let S := (Finset.univ : Finset κ).filter fun c => 0 < ∑ i, q i c
  let q' : ι → S → ℝ := fun i c => q i c.val
  let b' : S → ℝ := fun c => b c.val
  let i₀ : ι := Classical.choice inferInstance
  have hpmax : 0 ≤ pmax := hpmin.le.trans ((hp i₀).1.trans (hp i₀).2)
  have hq' (c : S) : 0 < ∑ i, q' i c := (Finset.mem_filter.mp c.property).2
  have hb' (c : S) : 0 < b' c := by
    by_contra! h
    have hz : b c.val = 0 := le_antisymm h (hb _)
    have hh := hq' c
    simp only [q', hsupport _ hz, Finset.sum_const_zero] at hh
    exact (lt_irrefl _ hh)
  have hdead (c : κ) (hc : c ∉ S) (i : ι) : q i c = 0 := by
    have h₁ : ¬ 0 < ∑ i, q i c := fun h => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact le_antisymm ((Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hq j c)
      (Finset.mem_univ i)).trans (le_of_not_gt h₁)) (hq i c)
  obtain ⟨s, hs, hl⟩ := comparable_mass_bound p q' b' hpmin hp
    (fun i c => hq i c.val) hb' hq' hr hdistinct
  refine ⟨s, hs, ?_⟩
  have hL : groupMergeLoss p q s = groupMergeLoss p q' s := by
    unfold groupMergeLoss
    change _ = ∑ c : S, weightedColumnGap (fun j => p (s j)) (fun j => q (s j) c.val)
    rw [Finset.sum_coe_sort S (fun c =>
      weightedColumnGap (fun j => p (s j)) (fun j => q (s j) c))]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro c _ hc
    simp [weightedColumnGap, entropyMergeGap, hdead c hc]
  have hsum (i : ι) : (∑ c : S, klKernel (q' i c) (b' c)) ≤ ∑ c, klKernel (q i c) (b c) := by
    change (∑ c : S, klKernel (q i c.val) (b c.val)) ≤ _
    rw [Finset.sum_coe_sort S (fun c => klKernel (q i c) (b c))]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
    intro c _ _
    rcases eq_or_lt_of_le (hb c) with hz | hz
    · simp [← hz, hsupport _ hz.symm, klKernel]
    · exact klKernel_nonnegative (hq i c) hz
  rw [hL]
  apply hl.trans
  apply mul_le_mul_of_nonneg_left
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hsum i) (hpmin.le.trans (hp i).1)
  · exact div_nonneg (mul_nonneg ((Nat.cast_nonneg r).trans (lt_cConst hr).le) hpmax)
      (mul_nonneg (mul_nonneg hpmin.le (Nat.cast_nonneg _)) hdistinct.le)

end InfoTheory.PaperProofs.EssentialMIFixedReduction
