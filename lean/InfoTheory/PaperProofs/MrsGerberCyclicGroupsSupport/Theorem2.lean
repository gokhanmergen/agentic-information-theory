import InfoTheory.PaperProofs.MrsGerberCyclicGroupsSupport.LowerBound
import InfoTheory.PaperProofs.MrsGerberCyclicGroupsSupport.Upper
import InfoTheory.PaperProofs.MrsGerberCyclicGroupsSupport.Z6

/-!
# Theorem 2 and Corollary 1

* `theorem2`: for every finite abelian `G` and every divisor `d ∣ |G|`, `d ≥ 2`,
  `(log₂ d - f_G(log₂ d - ε, log₂ d - ε)) / ε² → c(d)` and the same for `f̃_G`, as `ε → 0⁺`,
  with `c(d) = ln 2` (odd `d`) and `2 ln 2` (even `d`) (`cConst`).
* `corollary1`: if `d₁, d₂ ∣ |G|`, `2 ≤ d₁ < d₂` and `d₂/d₁ < e` (`d₂` odd) or `< √e` (`d₂` even),
  then for all sufficiently small `ε > 0` neither `u ↦ f_G(u, log₂ d₂ - ε)` nor
  `u ↦ f̃_G(u, log₂ d₂ - ε)` is convex on `[0, log₂ |G|]`.
* `corollary1_examples`: this applies to every finite abelian group whose order is a multiple of
  `6, 10, 12, 15, 21` or `35`.
-/

open scoped BigOperators Topology
open Filter InfoTheory InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.PaperProofs.MrsGerberCyclicGroups

noncomputable section

attribute [local instance] Classical.propDecidable

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma sumDist_map_val (K : AddSubgroup G) (R S : ProbDist K) :
    sumDist (R.map Subtype.val) (S.map Subtype.val) = (sumDist R S).map Subtype.val := by
  unfold sumDist
  rw [prod_map_map, map_comp_eq, map_comp_eq]
  rfl

/-- The constructions transported into `G`: `f̃_G(v, v) ≤ log₂ d - (c(d) - η) ε²`. -/
theorem fEq_upper (K : AddSubgroup G) (hd : 2 ≤ Nat.card K) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
      fEq G (log2 (Nat.card K) - ε) (log2 (Nat.card K) - ε) ≤
        log2 (Nat.card K) - (cConst (Nat.card K) - η) * ε ^ 2 := by
  have hcard : Fintype.card K = Nat.card K := Nat.card_eq_fintype_card.symm
  obtain ⟨δ, hδ, h⟩ := construction (K := K) (by rw [hcard]; exact hd) hη
  refine ⟨δ, hδ, fun ε h0 h1 => ?_⟩
  obtain ⟨p, hp, hpp⟩ := h ε h0 h1
  rw [hcard] at hp hpp
  have hH : shannonEntropy (p.map Subtype.val) = log2 (Nat.card K) - ε := by
    rw [shannonEntropy_map_injective _ Subtype.val_injective, hp]
  calc fEq G _ _ ≤ shannonEntropy (sumDist (p.map Subtype.val) (p.map Subtype.val)) :=
        fEq_le_of_mem hH hH
    _ = shannonEntropy (sumDist p p) := by
        rw [sumDist_map_val, shannonEntropy_map_injective _ Subtype.val_injective]
    _ ≤ _ := hpp

lemma natCard_eq_fintypeCard_real : ((Nat.card G : ℕ) : ℝ) = (Fintype.card G : ℝ) := by
  rw [Nat.card_eq_fintype_card]

/-- Two-sided bounds at a subgroup threshold, for small `ε`. -/
lemma theorem2_bounds {d : ℕ} (hdvd : d ∣ Nat.card G) (hd : 2 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
      log2 (d : ℝ) - (cConst d + η) * ε ^ 2 ≤ fGe G (log2 d - ε) (log2 d - ε) ∧
      fGe G (log2 d - ε) (log2 d - ε) ≤ fEq G (log2 d - ε) (log2 d - ε) ∧
      fEq G (log2 d - ε) (log2 d - ε) ≤ log2 (d : ℝ) - (cConst d - η) * ε ^ 2 := by
  obtain ⟨K, hK⟩ := exists_addSubgroup_card_eq hdvd
  obtain ⟨δ1, hδ1, hlow⟩ := lower_bound_eventually (G := G) hd hη
  obtain ⟨δ2, hδ2, hup⟩ := fEq_upper K (by rw [hK]; exact hd) hη
  have hlogd : 0 < log2 (d : ℝ) := log2_natCast_pos hd
  have hdG : log2 (d : ℝ) ≤ log2 (Fintype.card G : ℝ) := by
    rw [← natCard_eq_fintypeCard_real]; exact log2_natCast_le_of_dvd Nat.card_pos hdvd (by omega)
  refine ⟨min (min δ1 δ2) (log2 (d : ℝ)), by positivity, fun ε h0 h1 => ?_⟩
  have e1 : ε < δ1 := lt_of_lt_of_le h1 ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : ε < δ2 := lt_of_lt_of_le h1 ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : ε < log2 (d : ℝ) := lt_of_lt_of_le h1 (min_le_right _ _)
  have : Nonempty G := ⟨0⟩
  have hU : shannonEntropy (ProbDist.uniform : ProbDist G) = log2 (Fintype.card G) :=
    shannonEntropy_uniform
  obtain ⟨R, hR⟩ := exists_entropy_eq (G := G) (h := log2 (d : ℝ) - ε) (by linarith) (by linarith)
  refine ⟨le_fGe ⟨ProbDist.uniform, ProbDist.uniform, by linarith, by linarith⟩
      (fun P Q hP hQ => hlow ε h0 e1 P Q hP hQ), fGe_le_fEq ⟨R, R, hR, hR⟩, ?_⟩
  have := hup ε h0 e2
  rwa [hK] at this

/-- **Theorem 2 (exact subgroup-threshold asymptotics).** Let `G` be a finite abelian group and
`d ∣ |G|` with `d ≥ 2`. Then, as `ε → 0⁺`,
`(log₂ d - f_G(log₂ d - ε, log₂ d - ε)) / ε² → c(d)` and
`(log₂ d - f̃_G(log₂ d - ε, log₂ d - ε)) / ε² → c(d)`, where
`c(d) = cConst d = ln 2` for odd `d` and `2 ln 2` for even `d`. -/
theorem theorem2 {d : ℕ} (hdvd : d ∣ Nat.card G) (hd : 2 ≤ d) :
    Tendsto (fun ε => (log2 (d : ℝ) - fGe G (log2 d - ε) (log2 d - ε)) / ε ^ 2)
        (𝓝[>] 0) (𝓝 (cConst d)) ∧
      Tendsto (fun ε => (log2 (d : ℝ) - fEq G (log2 d - ε) (log2 d - ε)) / ε ^ 2)
        (𝓝[>] 0) (𝓝 (cConst d)) := by
  have key : ∀ η > 0, ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
      |(log2 (d : ℝ) - fGe G (log2 d - ε) (log2 d - ε)) / ε ^ 2 - cConst d| < η ∧
      |(log2 (d : ℝ) - fEq G (log2 d - ε) (log2 d - ε)) / ε ^ 2 - cConst d| < η := by
    intro η hη
    obtain ⟨δ, hδ, h⟩ := theorem2_bounds (G := G) hdvd hd (half_pos hη)
    refine ⟨δ, hδ, fun ε h0 h1 => ?_⟩
    obtain ⟨a, b, c⟩ := h ε h0 h1
    have hε2 : 0 < ε ^ 2 := by positivity
    have u1 : (log2 (d : ℝ) - fGe G (log2 d - ε) (log2 d - ε)) / ε ^ 2 ≤ cConst d + η / 2 := by
      rw [div_le_iff₀ hε2]; linarith
    have u2 : cConst d - η / 2 ≤ (log2 (d : ℝ) - fEq G (log2 d - ε) (log2 d - ε)) / ε ^ 2 := by
      rw [le_div_iff₀ hε2]; linarith
    have u3 : (log2 (d : ℝ) - fEq G (log2 d - ε) (log2 d - ε)) / ε ^ 2 ≤
        (log2 (d : ℝ) - fGe G (log2 d - ε) (log2 d - ε)) / ε ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) hε2.le
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  constructor
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    obtain ⟨δ, hδ, h⟩ := key η hη
    refine ⟨δ, hδ, fun {ε} hε hdist => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hdist
    rw [Real.dist_eq]; exact (h ε hε hdist).1
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    obtain ⟨δ, hδ, h⟩ := key η hη
    refine ⟨δ, hδ, fun {ε} hε hdist => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hdist
    rw [Real.dist_eq]; exact (h ε hε hdist).2

/-- The ratio condition (eq. (ratio-cond)) is equivalent to `c(d₂) < 1 / log₂(d₂/d₁)`. -/
lemma ratio_cond_iff {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₁₂ : d₁ < d₂) :
    ((Odd d₂ → (d₂ : ℝ) / d₁ < Real.exp 1) ∧ (Even d₂ → (d₂ : ℝ) / d₁ < Real.sqrt (Real.exp 1))) ↔
      cConst d₂ < 1 / log2 ((d₂ : ℝ) / d₁) := by
  have h1 : (0 : ℝ) < d₁ := by exact_mod_cast (by omega : 0 < d₁)
  have hr : 1 < (d₂ : ℝ) / d₁ := by rw [one_lt_div h1]; exact_mod_cast hd₁₂
  have hrpos : 0 < (d₂ : ℝ) / d₁ := by linarith
  have hlr : 0 < Real.log ((d₂ : ℝ) / d₁) := Real.log_pos hr
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hinv : 1 / log2 ((d₂ : ℝ) / d₁) = Real.log 2 / Real.log ((d₂ : ℝ) / d₁) := by
    unfold log2; rw [one_div_div]
  rw [hinv, ← Real.exp_half]
  unfold cConst
  rcases Nat.even_or_odd d₂ with hev | hodd
  · have hno : ¬ Odd d₂ := Nat.not_odd_iff_even.mpr hev
    simp only [hno, if_false, false_imp_iff, true_and, hev, true_imp_iff]
    rw [← Real.log_lt_iff_lt_exp hrpos, lt_div_iff₀ hlr]
    constructor <;> intro h <;> nlinarith
  · have hne : ¬ Even d₂ := Nat.not_even_iff_odd.mpr hodd
    simp only [hodd, if_true, true_imp_iff, hne, false_imp_iff, and_true]
    rw [← Real.log_lt_iff_lt_exp hrpos, lt_div_iff₀ hlr]
    constructor <;> intro h <;> nlinarith

lemma not_convex_of_lt {f : ℝ → ℝ} {a x y lam : ℝ} (hx : x ∈ Set.Icc 0 a) (hy : y ∈ Set.Icc 0 a)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (h : lam * f x + (1 - lam) * f y < f (lam * x + (1 - lam) * y)) :
    ¬ ConvexOn ℝ (Set.Icc 0 a) f := by
  intro hc
  have := hc.2 hx hy hl0 (by linarith : 0 ≤ 1 - lam) (by ring)
  simp only [smul_eq_mul] at this
  linarith

/-- **Corollary 1 (infinite family of non-convex finite abelian groups).** -/
theorem corollary1 {d₁ d₂ : ℕ} (h₁ : d₁ ∣ Nat.card G) (h₂ : d₂ ∣ Nat.card G) (hd₁ : 2 ≤ d₁)
    (hd₁₂ : d₁ < d₂)
    (hratio : (Odd d₂ → (d₂ : ℝ) / d₁ < Real.exp 1) ∧
      (Even d₂ → (d₂ : ℝ) / d₁ < Real.sqrt (Real.exp 1))) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ¬ ConvexOn ℝ (Set.Icc 0 (log2 (Nat.card G : ℝ))) (fun u => fGe G u (log2 (d₂ : ℝ) - ε)) ∧
      ¬ ConvexOn ℝ (Set.Icc 0 (log2 (Nat.card G : ℝ))) (fun u => fEq G u (log2 (d₂ : ℝ) - ε)) := by
  have hc := (ratio_cond_iff (by omega) hd₁₂).mp hratio
  set L := log2 ((d₂ : ℝ) / d₁)
  have h1 : (0 : ℝ) < d₁ := by exact_mod_cast (by omega : 0 < d₁)
  have hL : 0 < L := by
    simp only [L]; unfold log2
    exact div_pos (Real.log_pos (by rw [one_lt_div h1]; exact_mod_cast hd₁₂))
      (Real.log_pos one_lt_two)
  set η := (1 / L - cConst d₂) / 2
  have hη : 0 < η := by simp only [η]; linarith
  obtain ⟨δ, hδ, hb⟩ := theorem2_bounds (G := G) h₂ (by omega) hη
  refine ⟨min δ L, lt_min hδ hL, fun ε h0 hε => ?_⟩
  have hεδ : ε < δ := lt_of_lt_of_le hε (min_le_left _ _)
  have hεL : ε < L := lt_of_lt_of_le hε (min_le_right _ _)
  obtain ⟨hlo, hge, -⟩ := hb ε h0 hεδ
  obtain ⟨hl0, hl1, hlin, hsec1, hsec2⟩ := proposition1_secant (G := G) h₁ h₂ hd₁ hd₁₂ h0 hεL
  set lam := ε / L
  have hε2 : 0 < ε ^ 2 := by positivity
  have hstrict : log2 (d₂ : ℝ) - ε ^ 2 / L < log2 (d₂ : ℝ) - (cConst d₂ + η) * ε ^ 2 := by
    have : cConst d₂ + η < 1 / L := by simp only [η]; linarith
    have : (cConst d₂ + η) * ε ^ 2 < 1 / L * ε ^ 2 := mul_lt_mul_of_pos_right this hε2
    rw [one_div_mul_eq_div] at this
    linarith
  have hG : 0 < Nat.card G := Nat.card_pos
  have hx : log2 (d₁ : ℝ) ∈ Set.Icc 0 (log2 (Nat.card G : ℝ)) :=
    ⟨(log2_natCast_pos hd₁).le, log2_natCast_le_of_dvd hG h₁ (by omega)⟩
  have hy : log2 (d₂ : ℝ) ∈ Set.Icc 0 (log2 (Nat.card G : ℝ)) :=
    ⟨(log2_natCast_pos (by omega : 2 ≤ d₂)).le, log2_natCast_le_of_dvd hG h₂ (by omega)⟩
  refine ⟨not_convex_of_lt hx hy hl0.le hl1.le ?_, not_convex_of_lt hx hy hl0.le hl1.le ?_⟩
  · rw [hlin]; linarith
  · rw [hlin]; linarith

/-- The ratio condition holds for `(d₁, d₂) = (2,3), (2,5), (3,4), (3,5), (3,7), (5,7)`. -/
lemma ratio_examples (d₁ d₂ : ℕ)
    (h : (d₁, d₂) = (2, 3) ∨ (d₁, d₂) = (2, 5) ∨ (d₁, d₂) = (3, 4) ∨ (d₁, d₂) = (3, 5) ∨
      (d₁, d₂) = (3, 7) ∨ (d₁, d₂) = (5, 7)) :
    (Odd d₂ → (d₂ : ℝ) / d₁ < Real.exp 1) ∧ (Even d₂ → (d₂ : ℝ) / d₁ < Real.sqrt (Real.exp 1)) := by
  have he := Real.exp_one_gt_d9
  have hs : (3 : ℝ) / 2 ≤ Real.sqrt (Real.exp 1) := by
    rw [← Real.exp_half]
    have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
  rcases h with h | h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact ⟨fun _ => by push_cast; linarith, fun hev => absurd hev (by decide)⟩
  · exact ⟨fun _ => by push_cast; linarith, fun hev => absurd hev (by decide)⟩
  · exact ⟨fun hodd => absurd hodd (by decide), fun _ => by push_cast; linarith⟩
  · exact ⟨fun _ => by push_cast; linarith, fun hev => absurd hev (by decide)⟩
  · exact ⟨fun _ => by push_cast; linarith, fun hev => absurd hev (by decide)⟩
  · exact ⟨fun _ => by push_cast; linarith, fun hev => absurd hev (by decide)⟩

/-- **Corollary 1, examples.** Every finite abelian group whose order is a multiple of
`6, 10, 12, 15, 21` or `35` has a divisor `d₂` such that, for all sufficiently small `ε > 0`,
neither `u ↦ f_G(u, log₂ d₂ - ε)` nor `u ↦ f̃_G(u, log₂ d₂ - ε)` is convex on `[0, log₂ |G|]`. -/
theorem corollary1_examples
    (h : 6 ∣ Nat.card G ∨ 10 ∣ Nat.card G ∨ 12 ∣ Nat.card G ∨ 15 ∣ Nat.card G ∨
      21 ∣ Nat.card G ∨ 35 ∣ Nat.card G) :
    ∃ d₂ : ℕ, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ¬ ConvexOn ℝ (Set.Icc 0 (log2 (Nat.card G : ℝ))) (fun u => fGe G u (log2 (d₂ : ℝ) - ε)) ∧
      ¬ ConvexOn ℝ (Set.Icc 0 (log2 (Nat.card G : ℝ))) (fun u => fEq G u (log2 (d₂ : ℝ) - ε)) := by
  rcases h with h | h | h | h | h | h
  · exact ⟨3, corollary1 (d₁ := 2) (Nat.dvd_trans (by norm_num) h) (Nat.dvd_trans (by norm_num) h)
      le_rfl (by norm_num) (ratio_examples 2 3 (by simp))⟩
  · exact ⟨5, corollary1 (d₁ := 2) (Nat.dvd_trans (by norm_num) h) (Nat.dvd_trans (by norm_num) h)
      le_rfl (by norm_num) (ratio_examples 2 5 (by simp))⟩
  · exact ⟨4, corollary1 (d₁ := 3) (Nat.dvd_trans (by norm_num) h) (Nat.dvd_trans (by norm_num) h)
      (by norm_num) (by norm_num) (ratio_examples 3 4 (by simp))⟩
  · exact ⟨5, corollary1 (d₁ := 3) (Nat.dvd_trans (by norm_num) h) (Nat.dvd_trans (by norm_num) h)
      (by norm_num) (by norm_num) (ratio_examples 3 5 (by simp))⟩
  · exact ⟨7, corollary1 (d₁ := 3) (Nat.dvd_trans (by norm_num) h) (Nat.dvd_trans (by norm_num) h)
      (by norm_num) (by norm_num) (ratio_examples 3 7 (by simp))⟩
  · exact ⟨7, corollary1 (d₁ := 5) (Nat.dvd_trans (by norm_num) h) (Nat.dvd_trans (by norm_num) h)
      (by norm_num) (by norm_num) (ratio_examples 5 7 (by simp))⟩

end

end InfoTheory.PaperProofs.MrsGerberCyclicGroups
