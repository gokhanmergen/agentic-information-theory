import InfoTheory.PaperProofs.MrsGerberCyclicGroupsSupport.CoreBound

/-!
# The lower bound of Theorem 2 (eq. (gen-limsup)) via compactness

For every finite abelian group `G`, `d ≥ 2` and `η > 0` there is `δ > 0` such that for all
`ε ∈ (0, δ)` and all independent `X, Y` with `H(X), H(Y) ≥ log₂ d - ε`:
`H(X + Y) ≥ log₂ d - (c(d) + η) ε²`.

Proof as in the paper: a counterexample sequence has a convergent subsequence (compactness of
the simplex); its limit satisfies `H(X*+Y*) = H(X*) = H(Y*) = log₂ d`, so by Lemma 6 it is a pair of
uniform laws on cosets of a subgroup `K` of order `d`; after translating, every hypothesis of
`core_bound` holds eventually with `ρ` so small that `C_ρ < c(d) + η`, a contradiction.
-/

open scoped BigOperators Topology
open Filter InfoTheory InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.PaperProofs.MrsGerberCyclicGroups

noncomputable section

attribute [local instance] Classical.propDecidable

lemma tendsto_entropy {α ι : Type*} [Fintype α] {l : Filter ι} (P : ι → ProbDist α) (f : α → ℝ)
    (h : ∀ x, Tendsto (fun n => (P n).pmf x) l (𝓝 (f x))) :
    Tendsto (fun n => shannonEntropy (P n)) l (𝓝 (∑ x, negPLogP (f x))) := by
  unfold shannonEntropy
  exact tendsto_finsetSum _ fun x _ => (continuous_negPLogP'.tendsto (f x)).comp (h x)

lemma cConst_pos (d : ℕ) : 0 < cConst d := by
  unfold cConst; have := Real.log_pos one_lt_two; split_ifs <;> linarith

lemma exists_rho (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ρ0 ≤ 1 / 2 ∧ coreConst d ρ0 < cConst d + η := by
  have ht := (continuousAt_coreConst d).tendsto
  rw [coreConst_zero] at ht
  have hev := ht.eventually (gt_mem_nhds (show cConst d < cConst d + η by linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min (δ / 2) (1 / 2), by positivity, min_le_right _ _, hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

lemma log2_natCast_inj {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : log2 (a : ℝ) = log2 (b : ℝ)) :
    a = b := by
  unfold log2 at h
  have hL : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [div_left_inj' hL] at h
  have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by exact_mod_cast ha))
    (Set.mem_Ioi.mpr (by exact_mod_cast hb)) h
  exact_mod_cast this

variable {G : Type*} [AddCommGroup G] [Fintype G]

set_option maxHeartbeats 2000000 in
/-- **Theorem 2, lower bound (eq. (gen-limsup)).** -/
theorem lower_bound_eventually {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ → ∀ P Q : ProbDist G,
      log2 (d : ℝ) - ε ≤ shannonEntropy P → log2 (d : ℝ) - ε ≤ shannonEntropy Q →
      log2 (d : ℝ) - (cConst d + η) * ε ^ 2 ≤ shannonEntropy (sumDist P Q) := by
  by_contra hcon
  push_neg at hcon
  have hseq : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / ((n : ℝ) + 1) ∧ ∃ P Q : ProbDist G,
      log2 (d : ℝ) - ε ≤ shannonEntropy P ∧ log2 (d : ℝ) - ε ≤ shannonEntropy Q ∧
      shannonEntropy (sumDist P Q) < log2 (d : ℝ) - (cConst d + η) * ε ^ 2 :=
    fun n => hcon _ (by positivity)
  choose ε hε0 hε1 P Q hP hQ hPQ using hseq
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hc := cConst_pos d
  -- compactness
  have hS : IsCompact (stdSimplex ℝ G ×ˢ stdSimplex ℝ G) :=
    (isCompact_stdSimplex (𝕜 := ℝ) (ι := G)).prod (isCompact_stdSimplex (𝕜 := ℝ) (ι := G))
  have hmem : ∀ n, ((P n).pmf, (Q n).pmf) ∈ stdSimplex ℝ G ×ˢ stdSimplex ℝ G := fun n =>
    ⟨⟨(P n).nonneg, (P n).sum_one⟩, ⟨(Q n).nonneg, (Q n).sum_one⟩⟩
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hS.tendsto_subseq hmem
  let Ps : ProbDist G := ⟨a.1, ha.1.1, ha.1.2⟩
  let Qs : ProbDist G := ⟨a.2, ha.2.1, ha.2.2⟩
  have hPx : ∀ x, Tendsto (fun n => (P (φ n)).pmf x) atTop (𝓝 (Ps.pmf x)) := fun x =>
    ((continuous_apply x).tendsto a.1).comp ((continuous_fst.tendsto a).comp hlim)
  have hQx : ∀ x, Tendsto (fun n => (Q (φ n)).pmf x) atTop (𝓝 (Qs.pmf x)) := fun x =>
    ((continuous_apply x).tendsto a.2).comp ((continuous_snd.tendsto a).comp hlim)
  have hεφ : Tendsto (fun n => ε (φ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    exact squeeze_zero (fun n => (hε0 _).le) (fun n => (hε1 _).le) h1
  -- the limit pair
  have hHP := tendsto_entropy _ _ hPx
  have hHQ := tendsto_entropy _ _ hQx
  have hconvx : ∀ z, Tendsto (fun n => (sumDist (P (φ n)) (Q (φ n))).pmf z) atTop
      (𝓝 ((sumDist Ps Qs).pmf z)) := by
    intro z
    simp_rw [sumDist_pmf]
    exact tendsto_finsetSum _ fun x _ => (hPx x).mul (hQx (z - x))
  have hHPQ := tendsto_entropy _ _ hconvx
  have hlogε : Tendsto (fun n => log2 (d : ℝ) - ε (φ n)) atTop (𝓝 (log2 (d : ℝ))) := by
    simpa using (tendsto_const_nhds (x := log2 (d : ℝ))).sub hεφ
  have hPs : log2 (d : ℝ) ≤ shannonEntropy Ps :=
    le_of_tendsto_of_tendsto' hlogε hHP (fun n => hP (φ n))
  have hQs : log2 (d : ℝ) ≤ shannonEntropy Qs :=
    le_of_tendsto_of_tendsto' hlogε hHQ (fun n => hQ (φ n))
  have hPQs : shannonEntropy (sumDist Ps Qs) ≤ log2 (d : ℝ) :=
    le_of_tendsto_of_tendsto' hHPQ tendsto_const_nhds (fun n => by
      have := hPQ (φ n)
      have : 0 ≤ (cConst d + η) * ε (φ n) ^ 2 := by positivity
      linarith)
  have h1 : shannonEntropy (sumDist Ps Qs) = shannonEntropy Ps :=
    le_antisymm (by linarith) (entropy_le_sumDist_left _ _)
  have h2 : shannonEntropy (sumDist Ps Qs) = shannonEntropy Qs :=
    le_antisymm (by linarith) (entropy_le_sumDist_right _ _)
  obtain ⟨K, x0, y0, hPu, hQu, hHK, -⟩ := lemma6_equality_case Ps Qs h1 h2
  have hK : Nat.card K = d := by
    refine log2_natCast_inj Nat.card_pos (by omega) ?_
    rw [← hHK]; linarith
  have hKf : (Fintype.card K : ℝ) = d := by rw [← Nat.card_eq_fintype_card, hK]
  -- translated sequences converge to `U_K`
  let P' : ℕ → ProbDist G := fun n => shiftDist (P (φ n)) x0
  let Q' : ℕ → ProbDist G := fun n => shiftDist (Q (φ n)) y0
  let u : G → ℝ := fun w => if w ∈ K then 1 / (d : ℝ) else 0
  have hP'x : ∀ w, Tendsto (fun n => (P' n).pmf w) atTop (𝓝 (u w)) := by
    intro w
    have := hPx (w + x0)
    rw [hPu (w + x0), add_sub_cancel_right, hK] at this
    exact this
  have hQ'x : ∀ w, Tendsto (fun n => (Q' n).pmf w) atTop (𝓝 (u w)) := by
    intro w
    have := hQx (w + y0)
    rw [hQu (w + y0), add_sub_cancel_right, hK] at this
    exact this
  have huK : ∀ k : K, u k = 1 / d := fun k => by simp [u, k.2]
  have hsumu : ∑ x, (if x ∈ K then u x else 0) = 1 := by
    rw [← sum_subgroup K u]
    simp_rw [huK]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hKf]
    field_simp
  have hin : ∀ R : ℕ → ProbDist G, (∀ w, Tendsto (fun n => (R n).pmf w) atTop (𝓝 (u w))) →
      Tendsto (fun n => inMass K (R n)) atTop (𝓝 1) := by
    intro R hR
    rw [← hsumu]; unfold inMass
    exact tendsto_finsetSum _ fun x _ => by
      by_cases hx : x ∈ K
      · simp only [hx, if_true]; exact hR x
      · simp only [hx, if_false]; exact tendsto_const_nhds
  have hinP := hin P' hP'x
  have hinQ := hin Q' hQ'x
  -- closeness on `K`
  have hclP : ∀ k : K, Tendsto (fun n => (d : ℝ) * ((P' n).pmf k / inMass K (P' n)) - 1) atTop
      (𝓝 0) := by
    intro k
    have := (((hP'x k).div hinP one_ne_zero).const_mul (d : ℝ)).sub_const 1
    rwa [huK k, div_one, mul_one_div_cancel hdpos.ne', sub_self] at this
  have hclQ : ∀ k : K, Tendsto (fun n => (d : ℝ) * ((Q' n).pmf k / inMass K (Q' n)) - 1) atTop
      (𝓝 0) := by
    intro k
    have := (((hQ'x k).div hinQ one_ne_zero).const_mul (d : ℝ)).sub_const 1
    rwa [huK k, div_one, mul_one_div_cancel hdpos.ne', sub_self] at this
  have hclPQ : ∀ k : K, Tendsto (fun n => (d : ℝ) * (∑ j : K, (P' n).pmf j / inMass K (P' n) *
      ((Q' n).pmf ((k - j : K) : G) / inMass K (Q' n))) - 1) atTop (𝓝 0) := by
    intro k
    have hs := tendsto_finsetSum (Finset.univ : Finset K) fun j _ =>
      ((hP'x j).div hinP one_ne_zero).mul ((hQ'x ((k - j : K) : G)).div hinQ one_ne_zero)
    have := (hs.const_mul (d : ℝ)).sub_const 1
    simp only [huK, div_one] at this
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hKf,
      show (d : ℝ) * ((d : ℝ) * (1 / (d : ℝ) * (1 / (d : ℝ)))) - 1 = 0 by field_simp; ring]
      at this
  -- the quotient entropies tend to `0`
  have hquot : ∀ R : ℕ → ProbDist G, (∀ w, Tendsto (fun n => (R n).pmf w) atTop (𝓝 (u w))) →
      Tendsto (fun n => shannonEntropy ((R n).map (QuotientAddGroup.mk : G → G ⧸ K))) atTop
        (𝓝 0) := by
    intro R hR
    have hx : ∀ a : G ⧸ K, Tendsto (fun n => ((R n).map (QuotientAddGroup.mk : G → G ⧸ K)).pmf a)
        atTop (𝓝 (∑ x : G, if (QuotientAddGroup.mk x : G ⧸ K) = a then u x else 0)) := by
      intro a
      simp_rw [pmf_map]
      exact tendsto_finsetSum _ fun x _ => by
        by_cases hxa : (QuotientAddGroup.mk x : G ⧸ K) = a
        · simp only [hxa, if_true]; exact hR x
        · simp only [hxa, if_false]; exact tendsto_const_nhds
    have h := tendsto_entropy _ _ hx
    have hval : ∀ a : G ⧸ K, (∑ x : G, if (QuotientAddGroup.mk x : G ⧸ K) = a then u x else 0) = if a = 0 then 1 else 0 := by
      intro a
      split_ifs with ha0
      · subst ha0; rw [← hsumu]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [QuotientAddGroup.eq_zero_iff]
      · refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with hxa
        · simp only [u]
          rw [if_neg]
          intro hxK; apply ha0; rw [← hxa]; exact (QuotientAddGroup.eq_zero_iff x).mpr hxK
        · rfl
    simp_rw [hval] at h
    have h0 : ∑ a : G ⧸ K, negPLogP (if a = 0 then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs
      · simp [negPLogP, log2]
      · exact negPLogP_zero
    rwa [h0] at h
  have hm : Tendsto (fun n => max (shannonEntropy ((P' n).map (QuotientAddGroup.mk : G → G ⧸ K)))
      (shannonEntropy ((Q' n).map (QuotientAddGroup.mk : G → G ⧸ K)))) atTop (𝓝 0) := by
    simpa using (hquot P' hP'x).max (hquot Q' hQ'x)
  -- choose `ρ0`
  obtain ⟨ρ0, hρ0, hρ0le, hC⟩ := exists_rho d hη
  have hev_all : ∀ᶠ n in atTop,
      1 - inMass K (P' n) ≤ ((d : ℝ))⁻¹ ^ 4 ∧ 1 - inMass K (Q' n) ≤ ((d : ℝ))⁻¹ ^ 4 ∧
      (∀ k : K, |(d : ℝ) * ((P' n).pmf k / inMass K (P' n)) - 1| ≤ ρ0) ∧
      (∀ k : K, |(d : ℝ) * ((Q' n).pmf k / inMass K (Q' n)) - 1| ≤ ρ0) ∧
      (∀ k : K, |(d : ℝ) * (∑ j : K, (P' n).pmf j / inMass K (P' n) *
        ((Q' n).pmf ((k - j : K) : G) / inMass K (Q' n))) - 1| ≤ ρ0) ∧
      coreConst d ρ0 * (2 * ε (φ n) + max (shannonEntropy ((P' n).map (QuotientAddGroup.mk : G → G ⧸ K)))
        (shannonEntropy ((Q' n).map (QuotientAddGroup.mk : G → G ⧸ K)))) ≤ 1 / 2 := by
    have hpos4 : (0 : ℝ) < ((d : ℝ))⁻¹ ^ 4 := by positivity
    have e1 := hinP.eventually (lt_mem_nhds (show 1 - ((d : ℝ))⁻¹ ^ 4 < 1 by linarith))
    have e2 := hinQ.eventually (lt_mem_nhds (show 1 - ((d : ℝ))⁻¹ ^ 4 < 1 by linarith))
    have hsmall : ∀ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) → ∀ᶠ n in atTop, |f n| ≤ ρ0 := fun f hf =>
      (Metric.tendsto_nhds.mp hf ρ0 hρ0).mono fun n hn => by
        rw [Real.dist_eq, sub_zero] at hn; exact hn.le
    have e3 := eventually_all.mpr fun k => hsmall _ (hclP k)
    have e4 := eventually_all.mpr fun k => hsmall _ (hclQ k)
    have e5 := eventually_all.mpr fun k => hsmall _ (hclPQ k)
    have hlast : Tendsto (fun n => coreConst d ρ0 * (2 * ε (φ n) +
        max (shannonEntropy ((P' n).map (QuotientAddGroup.mk : G → G ⧸ K)))
          (shannonEntropy ((Q' n).map (QuotientAddGroup.mk : G → G ⧸ K))))) atTop (𝓝 0) := by
      simpa using ((hεφ.const_mul 2).add hm).const_mul (coreConst d ρ0)
    have e6 := hlast.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [e1, e2, e3, e4, e5, e6] with n h1 h2 h3 h4 h5 h6
    exact ⟨by linarith, by linarith, h3, h4, h5, h6.le⟩
  obtain ⟨n, hn1, hn2, hn3, hn4, hn5, hn6⟩ := hev_all.exists
  -- apply the core bound
  have hcore := core_bound K (P' n) (Q' n) (ε := ε (φ n)) (ρ := ρ0) (by rw [hK]; exact hd)
    (by rw [hK, shannonEntropy_shiftDist]; exact hP (φ n))
    (by rw [hK, shannonEntropy_shiftDist]; exact hQ (φ n))
    (by rw [hK]; exact hn1) (by rw [hK]; exact hn2) hρ0.le hρ0le
    (fun hPK hQK k => by
      rw [hK]
      refine ⟨hn3 k, hn4 k, ?_⟩
      rw [sumDist_pmf]
      exact hn5 k)
    (by rw [hK]; exact hn6)
  rw [hK, sumDist_shiftDist, shannonEntropy_shiftDist] at hcore
  have := hPQ (φ n)
  have hε2 : 0 ≤ ε (φ n) ^ 2 := sq_nonneg _
  nlinarith

end

end InfoTheory.PaperProofs.MrsGerberCyclicGroups
