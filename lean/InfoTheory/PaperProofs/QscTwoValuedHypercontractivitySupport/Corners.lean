import InfoTheory.PaperProofs.QscTwoValuedHypercontractivitySupport.TwoPoint
import InfoTheory.PaperProofs.QscTwoValuedHypercontractivitySupport.OpNorm

/-!
# Single-partition sufficiency (Theorem 1, bullets 2–3, and Theorem 5)

Operator-level statements: the lower corner from the paper's Lemmas 3–5 (finite form of
Lemma 4), the upper corner by order-reversing Hölder duality, and the positive-correlation
quadrant from Theorem 2 and Lemma 5(b).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.HypercontractivityRibbonDiscrete
open InfoTheory.Solutions.HypercontractivityRibbonDiscrete
open InfoTheory.HypercontractivityRibbonDiscreteSupport (root_le_iff)

namespace InfoTheory.PaperProofs.QscTwoValuedHypercontractivity

noncomputable section

/-- **Lemma 4 (finite form).** `K_m` is compact, `F` attains its maximum on `K_m`, and every
maximizer with value `> 1` is a two-point law `w* δ_{y₁} + (1 - w*) δ_{b*}` with
`0 ≤ y₁ < 1 < b* < m`, mean one, and `0 < w* ≤ (m-1)/m`. -/
theorem lemma4_twoPoint {m : ℕ} (hm : 3 ≤ m) {μ p q : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / ((m : ℝ) - 1))
    (hp : 1 < p) (hp_lt : p < 1 + μ) (hq2 : 2 < q)
    (i : Fin m) (htest : TestTop m (-μ) p q i) :
    IsCompact (Km m) ∧ (∃ z ∈ Km m, IsMaxOn (mixF m μ p q) (Km m) z) ∧
    ∀ z ∈ Km m, IsMaxOn (mixF m μ p q) (Km m) z → 1 < mixF m μ p q z →
      ∃ y₁ wstar : ℝ, 0 ≤ y₁ ∧ y₁ < 1 ∧ 1 < z.1 ∧ z.1 < (m : ℝ) ∧
        0 < wstar ∧ wstar ≤ ((m : ℝ) - 1) / (m : ℝ) ∧
        wstar * y₁ + (1 - wstar) * z.1 = 1 ∧
        mixB m μ q z = wstar * (1 + μ - μ * y₁) ^ q + (1 - wstar) * (1 + μ - μ * z.1) ^ q ∧
        mixC m p z = wstar * y₁ ^ p + (1 - wstar) * z.1 ^ p ∧
        (∀ j : Fin 3, 0 < z.2.2 j → z.2.1 j = y₁ ∨ z.2.1 j = z.1) ∧
        wstar = ((m : ℝ) - 1) / (m : ℝ) *
          ∑ j ∈ (Finset.univ : Finset (Fin 3)).filter (fun j => z.2.1 j = y₁), z.2.2 j :=
  ⟨isCompact_Km, exists_max_mixF hm hμ0 hμ1 hp (by linarith),
    fun z hz hmax hgt => twoPoint_of_max hm hμ0 hμ1 hp hp_lt hq2 i htest z hz hmax hgt⟩

/-- **Lower corner.** For `λ = -μ`, `1 < p < 1 + μ`, `q > 2`, the single partition
`k = m - 1` decides `‖T_{-μ}‖_{p → q} ≤ 1`. -/
theorem lowerCorner_opBound {m : ℕ} (hm : 3 ≤ m) {μ p q : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / ((m : ℝ) - 1))
    (hp : 1 < p) (hp_lt : p < 1 + μ) (hq2 : 2 < q)
    (i : Fin m) (htest : TestTop m (-μ) p q i) :
    OpBound m (-μ) p q := by
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hq : 1 < q := by linarith
  have hμ_half : μ ≤ 1 / 2 := le_trans hμ1 (by rw [div_le_div_iff₀ hm1pos (by norm_num)]; linarith)
  have hpq : p < q := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hspec : (q - 1) * (-μ) ^ 2 ≤ p - 1 :=
    lemma3_spectral hm2 (by linarith) (by linarith) hp hpq.le i htest
  have hmμ : (m : ℝ) * μ ≤ 1 + μ := by
    have := mul_le_mul_of_nonneg_right hμ1 (le_of_lt hm1pos)
    rw [one_div_mul_cancel (ne_of_gt hm1pos)] at this; linarith
  obtain ⟨zstar, hmem, hmax⟩ := exists_max_mixF hm hμ0 hμ1 hp hq
  have hM_le1 : mixF m μ p q zstar ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨hC_ge1, hB_ge1⟩ := one_le_mixC_and_mixB hm hμ0 hμ1 hp hq hmem
    obtain ⟨y₁, w, hy0, hy1, hb1, hbm, hw0, hwle, hmean, hB, hC, -, -⟩ :=
      twoPoint_of_max hm hμ0 hμ1 hp hp_lt hq2 i htest zstar hmem hmax hgt
    have hbu : 0 ≤ 1 - -μ + -μ * zstar.1 := by nlinarith
    have hwt := lemma5_moment hm (lam := -μ) (by linarith) (by linarith) hp hpq hspec
      (Or.inl ⟨by linarith, by linarith, hq2⟩) i htest hy0 hy1 hb1 hbu hw0 hwle hmean
    have e1 : -μ * y₁ + (1 - -μ) = 1 + μ - μ * y₁ := by ring
    have e2 : -μ * zstar.1 + (1 - -μ) = 1 + μ - μ * zstar.1 := by ring
    rw [e1, e2, ← hB, ← hC] at hwt
    have hB_pos : 0 < mixB m μ q zstar := by linarith
    have hC_pos : 0 < mixC m p zstar := by linarith
    have hpow := Real.rpow_le_rpow (le_of_lt hB_pos) hwt (by positivity : 0 ≤ 1 / q)
    rw [← Real.rpow_mul (le_of_lt hC_pos)] at hpow
    have hexp : q / p * (1 / q) = 1 / p := by
      field_simp [show p ≠ 0 by linarith, show q ≠ 0 by linarith]
    rw [hexp] at hpow
    have hF_le1 : mixF m μ p q zstar ≤ 1 := by
      unfold mixF
      exact (div_le_one (Real.rpow_pos_of_pos hC_pos _)).mpr hpow
    linarith
  obtain ⟨fstar, hfstar_mem, hfstar_max⟩ := exists_max_Phi hm0 (-μ) hp hq
  obtain ⟨z, hz_mem, hz_le⟩ := embed_simplex_le_Km hm hμ0 hμ1 hp hq hfstar_mem
  have hfstar_le1 : Phi (-μ) p q fstar ≤ 1 := le_trans hz_le (le_trans (hmax hz_mem) hM_le1)
  exact opnorm_le_one_of_max_le_one hm2 (by linarith) (by linarith) hp hq hfstar_max hfstar_le1

/-- Order-reversing duality: for `λ < 0`, the `k = 1` test at `(p, q)` implies the `k = m - 1`
test at the conjugate pair `(q', p')`. -/
theorem testTop_dual_of_testBot {m : ℕ} (hm : 2 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hneg : lam < 0) (hp : 1 < p) (hq : 1 < q)
    (i : Fin m) (htest : TestBot m lam p q i) :
    TestTop m lam (conjExp q) (conjExp p) i := by
  have hm0 : 0 < m := by omega
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hhi : lam ≤ 1 := by linarith
  have hp' : 1 < conjExp p := conjExp_gt_one hp
  have hq' : 1 < conjExp q := conjExp_gt_one hq
  intro s hs0 hs1
  have hg_nn : ∀ j, 0 ≤ topOne i s j := single_nonneg zero_le_one hs0
  rw [← one_mul (normR (conjExp q) (topOne i s))]
  apply bound_of_dual_at hm hlo hhi (M := 1) hq' hp' zero_le_one hg_nn
  rw [conjExp_conjExp hq, conjExp_conjExp hp, one_mul]
  -- `(T g)^{p'-1}` is a `k = 1` vector
  set av := avg (topOne i s)
  have hT : Tlam lam (topOne i s) = single i (lam * 1 + (1 - lam) * av) (lam * s + (1 - lam) * av) := by
    unfold topOne; rw [Tlam_single]; rfl
  set A := lam * 1 + (1 - lam) * av
  set B := lam * s + (1 - lam) * av
  have hAB : A ≤ B := by
    have : lam * 1 ≤ lam * s := mul_le_mul_of_nonpos_left hs1 hneg.le
    linarith
  have hA0 : 0 ≤ A := by
    have h := Tlam_nonneg hm hlo hhi hg_nn i
    rw [hT] at h; simpa [single] using h
  have hpow : (fun y => (Tlam lam (topOne i s) y) ^ (conjExp p - 1)) =
      single i (A ^ (conjExp p - 1)) (B ^ (conjExp p - 1)) := by
    funext y; rw [hT]; unfold single; split_ifs <;> rfl
  rw [hpow]
  exact bound_single_of_testBot hm hlo hhi (by linarith) (by linarith) htest
    (Real.rpow_nonneg hA0 _) (Real.rpow_le_rpow hA0 hAB (by linarith))

/-- **Upper corner.** For `λ = -μ`, `1 + μ ≤ p < 2`, `q > 1 + 1/μ`, the single partition
`k = 1` decides `‖T_{-μ}‖_{p → q} ≤ 1`. -/
theorem upperCorner_opBound {m : ℕ} (hm : 3 ≤ m) {μ p q : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / ((m : ℝ) - 1))
    (hp_ge : 1 + μ ≤ p) (hp2 : p < 2) (hq_gt : 1 + 1 / μ < q)
    (i : Fin m) (htest : TestBot m (-μ) p q i) :
    OpBound m (-μ) p q := by
  have hm2 : 2 ≤ m := by omega
  have hp : 1 < p := by linarith
  have hq : 1 < q := by
    have : 0 < 1 / μ := by positivity
    linarith
  have hq'_gt1 : 1 < conjExp q := conjExp_gt_one hq
  have hq'_lt : conjExp q < 1 + μ := by
    unfold conjExp
    have hq1 : 0 < q - 1 := by linarith
    have hrew : q / (q - 1) = 1 + 1 / (q - 1) := by field_simp [ne_of_gt hq1]; ring
    rw [hrew]
    have hinv : 1 / (q - 1) < μ := by
      rw [div_lt_iff₀ hq1]
      have : 1 / μ < q - 1 := by linarith
      have := (div_lt_iff₀ hμ0).mp this
      linarith
    linarith
  have hp'_gt2 : 2 < conjExp p := by
    unfold conjExp
    rw [lt_div_iff₀ (by linarith : 0 < p - 1)]
    linarith
  have hpq : p ≤ q := by
    have : 2 ≤ 1 / μ := by
      have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
      have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have hμ_half : μ ≤ 1 / 2 := le_trans hμ1 (by rw [div_le_div_iff₀ hm1 (by norm_num)]; linarith)
      rw [le_div_iff₀ hμ0]; linarith
    linarith
  have hdual_test := testTop_dual_of_testBot hm2 (lam := -μ) (by linarith) (by linarith) hp hq i htest
  have hdual := lowerCorner_opBound hm hμ0 hμ1 hq'_gt1 hq'_lt hp'_gt2 i hdual_test
  exact primal_of_dual hm2 (by linarith) (by linarith) hp hpq hdual

/-- Decomposition of a nonconstant two-valued vector. -/
lemma twoValued_split {m : ℕ} {f : Fin m → ℝ} (h2 : IsTwoValued f) (hnc : ∃ i j, f i ≠ f j) :
    ∃ (S : Finset (Fin m)) (lo hi : ℝ), lo < hi ∧ f = vecOn S lo hi ∧ 1 ≤ S.card ∧ S.card < m := by
  classical
  obtain ⟨i₀, j₀, hij₀⟩ := hnc
  obtain ⟨i, j, hlohi⟩ : ∃ i j, f i < f j := by
    rcases lt_or_gt_of_ne hij₀ with h | h
    · exact ⟨i₀, j₀, h⟩
    · exact ⟨j₀, i₀, h⟩
  have hij : f i ≠ f j := ne_of_lt hlohi
  obtain ⟨a, b, hab⟩ := h2
  have hvals : ∀ k, f k = f i ∨ f k = f j := by
    intro k
    rcases hab k with hk | hk <;> rcases hab i with hi' | hi' <;> rcases hab j with hj' | hj'
    all_goals first
      | exact Or.inl (hk.trans hi'.symm)
      | exact Or.inr (hk.trans hj'.symm)
      | exact absurd (hi'.trans hj'.symm) hij
  let S : Finset (Fin m) := Finset.univ.filter (fun k => f k = f i)
  refine ⟨S, f i, f j, hlohi, ?_, Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩, ?_⟩
  · funext k
    unfold vecOn
    by_cases hk : f k = f i
    · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      rw [if_pos hkS, hk]
    · have hkS : k ∉ S := fun h => hk (Finset.mem_filter.mp h).2
      rw [if_neg hkS]
      exact (hvals k).resolve_left hk
  · have hk : j ∉ S := fun h => hij ((Finset.mem_filter.mp h).2).symm
    have hss : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ S, fun h => hk (h ▸ Finset.mem_univ j)⟩
    have := Finset.card_lt_card hss
    rwa [Finset.card_univ, Fintype.card_fin] at this

/-- **Theorem 5 (operator form).** For `λ = qscLam m α ∈ (0, 1)` and `1 < p ≤ 2 ≤ q`, the
single partition `k = m - 1` decides `‖T_λ‖_{p → q} ≤ 1`. -/
theorem posSingle_opBound {m : ℕ} (hm : 3 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (hlam0 : 0 < qscLam m α) (hlam1 : qscLam m α < 1)
    {p q : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hq2 : 2 ≤ q)
    (i : Fin m) (htest : TestTop m (qscLam m α) p q i) :
    OpBound m (qscLam m α) p q := by
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  set lam := qscLam m α with hlam
  obtain ⟨hlo, hhi⟩ := qscLam_bounds hm2 h0 h1
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le (hp2.trans hq2) with hpq_eq | hpq_lt
  · intro f hf
    have hq_eq : q = p := by linarith
    rw [hq_eq]
    exact opnorm_p_eq_q hm2 α h0 h1 hp f hf
  have hq : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hspec := lemma3_spectral hm2 hlo hhi hp hpq_lt.le i htest
  obtain ⟨f, hfmem, hfmax⟩ := exists_max_Phi hm0 lam hp hq
  have hf2 := maximizer_twoValued_pos hm hlam0 hlam1 hp hpq_lt hfmem hfmax
  have hfpos := (positivity_of_maximizer hm hlo hlam1 (ne_of_gt hlam0) hp hpq_lt hfmem hfmax).1
  have hle1 : Phi lam p q f ≤ 1 := by
    by_cases hnc : ∃ i j, f i ≠ f j
    · obtain ⟨S, lo, hi, hlohi, hfS, hS1, hSm⟩ := twoValued_split hf2 hnc
      obtain ⟨j0, hj0⟩ : ∃ j, j ∈ S := Finset.card_pos.mp (by omega)
      have hlo0 : 0 < lo := by
        have := hfpos j0; rw [hfS] at this; simpa [vecOn, hj0] using this
      set w := (S.card : ℝ) / (m : ℝ) with hw
      have hw0 : 0 < w := by positivity
      have hwle : w ≤ ((m : ℝ) - 1) / (m : ℝ) := by
        rw [hw]; apply div_le_div_of_nonneg_right _ hmpos.le
        have : (S.card : ℝ) ≤ (m : ℝ) - 1 := by
          have h' : S.card + 1 ≤ m := hSm
          have : ((S.card + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h'
          push_cast at this; linarith
        exact this
      have hmean : w * lo + (1 - w) * hi = 1 := by
        have := hfmem.2; rw [hfS, avg_vecOn hm0] at this; exact this
      have hw1 : w < 1 := by
        have : ((m : ℝ) - 1) / (m : ℝ) < 1 := (div_lt_one hmpos).mpr (by linarith)
        linarith
      have hlo1 : lo < 1 := by nlinarith
      have hhi1 : 1 < hi := by nlinarith
      have hbu : 0 ≤ 1 - lam + lam * hi := by nlinarith
      have hwt := lemma5_moment hm hlo hlam1 hp hpq_lt hspec (Or.inr ⟨hlam0, hp2, hq2⟩) i htest
        hlo0.le hlo1 hhi1 hbu hw0 hwle hmean
      have hmp : meanPow p f = w * lo ^ p + (1 - w) * hi ^ p := by
        rw [hfS, meanPow_vecOn hm0]
      have hmq : meanPow q (Tlam lam f) =
          w * (lam * lo + (1 - lam)) ^ q + (1 - w) * (lam * hi + (1 - lam)) ^ q := by
        have hav : avg (vecOn S lo hi) = 1 := by rw [← hfS]; exact hfmem.2
        rw [hfS, Tlam_vecOn, hav, meanPow_vecOn hm0, mul_one]
      rw [← hmp, ← hmq] at hwt
      have hTnn := Tlam_nonneg hm2 hlo hhi hfmem.1
      have hb : normR q (Tlam lam f) ≤ normR p f := by
        unfold normR
        exact (root_le_iff (meanPow_nonneg hfmem.1) (meanPow_nonneg hTnn) hp0 hq0).mpr hwt
      exact (bound_iff_Phi_le_one hm0 hp.le hfmem.1 (by rw [hfmem.2]; exact one_pos)).mp hb
    · push Not at hnc
      have hc : f = fun _ => f ⟨0, hm0⟩ := funext fun j => hnc j ⟨0, hm0⟩
      rw [hc, Phi_const hm0 lam hp0 hq0 (hfpos _)]
  exact opnorm_le_one_of_max_le_one hm2 hlo hhi hp hq hfmax hle1

end

end InfoTheory.PaperProofs.QscTwoValuedHypercontractivity
