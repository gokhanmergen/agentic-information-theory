import InfoTheory.Solutions.GraphEntropySubadditivitySupport.PentagonOrCubeRank
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.TransitiveFractional
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.OrPower
import InfoTheory.Known.Certificates.ZeroErrorSourceCodingSideInfo

/-! # A counterexample to union subadditivity

On the uniform alphabet `(ZMod 5)^3`, use adjacency in the first coordinate
for one graph, and adjacency in either remaining coordinate for the other.
Their union is the pentagon OR cube. Its rank-eleven fitting matrix yields
a strict lower bound on its complementary graph entropy.
-/

open InfoTheory InfoTheory.Known
open InfoTheory.Problems.GraphEntropySubadditivity
open InfoTheory.Known.Certificates.GraphEntropySubadditivity
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
open InfoTheory.Solutions.GraphEntropySubadditivitySupport
open scoped BigOperators

namespace InfoTheory.Solutions.GraphEntropySubadditivity

private theorem block_le_repeated_coloring {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (P : ProbDist V) {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (c : (Fin k → V) → Fin m) (hc : ∀ x y, (strongPower G k).Adj x y → c x ≠ c y)
    {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : 0 < t) :
    coEntropyBlock G P ε t ≤ log2 (m : ℝ) / k + ((k : ℝ) * log2 (Fintype.card V : ℝ)) / t := by
  let q := t / k
  let r := t % k
  let E : ((Fin q × Fin k) ⊕ Fin r) ≃ Fin t :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans <|
      finSumFinEquiv.trans (finCongr (by simpa [q, r, Nat.mul_comm] using Nat.div_add_mod t k))
  let C := (Fin q → Fin m) × (Fin r → V)
  let a (x : Fin t → V) (i : Fin q) (j : Fin k) := x (E (.inl (i,j)))
  let col (x : Fin t → V) : C :=
    (fun i => c (a x i), fun j => x (E (.inr j)))
  have hpos : 0 < Fintype.card C := Fintype.card_pos_iff.mpr
    ⟨(fun _ => ⟨0, hm⟩, fun _ => Classical.choice inferInstance)⟩
  have h := block_le G P Finset.univ ((Fintype.equivFin C) ∘ col)
    (by rw [iidProb_univ]; linarith) hpos (by
      intro x _ y _ hadj hcol
      have he := (Fintype.equivFin C).injective hcol
      have hb (i : Fin q) : a x i = a y i := by
        by_contra hn
        exact hc _ _ ⟨hn, fun j => hadj.2 (E (.inl (i,j)))⟩
          (congrFun (congrArg Prod.fst he) i)
      apply hadj.1
      funext i
      obtain ⟨i, rfl⟩ := E.surjective i
      rcases i with ⟨i,j⟩ | j
      · exact congrFun (hb i) j
      · exact congrFun (congrArg Prod.snd he) j)
  refine h.trans ?_
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hq : (q : ℝ) ≤ (t : ℝ) / k := by
    rw [le_div_iff₀ hkR]
    exact_mod_cast Nat.div_mul_le_self t k
  have hr : (r : ℝ) ≤ k := by exact_mod_cast (Nat.mod_lt t hk).le
  have hlog (n : ℝ) (hn : 0 < n) (j : ℕ) : log2 (n ^ j) = j * log2 n := by
    unfold log2
    rw [Real.log_pow]
    ring
  simp only [C, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  rw [log₂_mul (pow_pos hmR _) (pow_pos hnR _), hlog _ hmR, hlog _ hnR]
  apply (div_le_iff₀ htR).mpr
  calc
    _ ≤ ((t : ℝ) / k) * log2 m + (k : ℝ) * log2 (Fintype.card V : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_right hq (log2_nat_nonneg' hm))
        (mul_le_mul_of_nonneg_right hr (log2_nat_nonneg' Fintype.card_pos))
    _ = _ := by field_simp

/-- A full-block coloring upper-bounds the typical-set rate after repetition. -/
theorem coEntropy_le_rate {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (P : ProbDist V) :
    complementaryGraphEntropy G P ≤ witsenhausenRate G := by
  unfold witsenhausenRate
  refine le_csInf ⟨_, 1, Fintype.card (Fin 1 → V), Fintype.equivFin _, one_pos,
    Fintype.card_pos, fun _ _ h => (Fintype.equivFin _).injective.ne h.1, rfl⟩ ?_
  rintro _ ⟨k, m, c, hk, hm, hc, rfl⟩
  unfold complementaryGraphEntropy
  refine csSup_le ⟨_, 1/2, by norm_num, by norm_num, rfl⟩ ?_
  rintro _ ⟨ε, hε, -, rfl⟩
  let a := (k : ℝ) * log2 (Fintype.card V : ℝ)
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) (log2_nat_nonneg' Fintype.card_pos)
  let L := log2 (m : ℝ) / (k : ℝ)
  have h (t : ℕ) (ht : 0 < t) : coEntropyLimsup G P ε ≤ L + a / t := by
    change tailLimsup (coEntropyBlock G P ε) ≤ _
    refine (tailLimsup_le_tailSup (fun j _ => block_nonneg G P ε j)
      (block_le_log2_card G P hε) t).trans ?_
    refine csSup_le (tail_nonempty _ t) ?_
    rintro _ ⟨j, htj, hj, rfl⟩
    refine (block_le_repeated_coloring G P hk hm c hc hε hj).trans (add_le_add_right ?_ _)
    exact div_le_div_of_nonneg_left ha (by exact_mod_cast ht) (by exact_mod_cast htj)
  have hlim : -L ≤ -coEntropyLimsup G P ε :=
    le_of_forall_add_div_le (N := 0) (a := -a) (fun t _ ht => by
      rw [neg_div]
      linarith [h t ht]) (neg_nonpos.mpr ha)
  exact neg_le_neg_iff.mp hlim

/-- A uniform power bound on independent sets gives a co-entropy lower bound. -/
theorem uniform_lower_of_indep_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {b : ℝ} (hb : 0 < b)
    (hind : ∀ t, 0 < t → (indepNumber (strongPower G t) : ℝ) ≤ b ^ t) :
    log2 ((Fintype.card V : ℝ) / b) ≤ complementaryGraphEntropy G ProbDist.uniform := by
  classical
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hB (t : ℕ) (ht : 0 < t) :
      log2 ((Fintype.card V : ℝ) / b) + log2 (1 / 2) / t ≤
        coEntropyBlock G ProbDist.uniform (1 / 2) t := by
    have htR : (0 : ℝ) < t := by exact_mod_cast ht
    refine le_powBlock (strongPower G) ProbDist.uniform (by norm_num) ?_
    intro U m c hU hm hc
    let S (i : Fin m) := U.filter fun x => c x = i
    have hpartition : (∑ i : Fin m, (S i).card) = U.card := by
      simp_rw [S, Finset.card_filter]
      rw [Finset.sum_comm]
      simp
    have hcard (i : Fin m) : ((S i).card : ℝ) ≤ b ^ t := by
      refine (Nat.cast_le.mpr (card_le_indepNumber (G := strongPower G t) (S := S i) ?_)).trans
        (hind t ht)
      intro x hx y hy hxy
      obtain ⟨hx, hxi⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, hyi⟩ := Finset.mem_filter.mp hy
      exact hc x hx y hy hxy (hxi.trans hyi.symm)
    have hcardU : (U.card : ℝ) ≤ m * (b : ℝ) ^ t := by
      have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hcard i)
      simpa only [← Nat.cast_sum, hpartition, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] using hsum
    have hprob : iidProb (ProbDist.uniform : ProbDist V) t U =
        U.card * ((Fintype.card V : ℝ) ^ t)⁻¹ := by
      simp [iidProb, ProbDist.uniform, Finset.sum_const, Finset.prod_const]
    rw [hprob, lt_mul_inv_iff₀ (by positivity)] at hU
    have hsize : (1/2 : ℝ) * ((Fintype.card V : ℝ) / b) ^ t < m := by
      rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hb t)]
      linarith
    have hlog := log₂_le_log₂ (show (0 : ℝ) < (1/2) * ((Fintype.card V : ℝ) / b)^t by positivity) hsize.le
    rw [log₂_mul (by norm_num) (by positivity)] at hlog
    have hp : log2 (((Fintype.card V : ℝ) / b) ^ t) = t * log2 ((Fintype.card V : ℝ) / b) := by
      unfold log2
      rw [Real.log_pow]
      ring
    rw [hp] at hlog
    rw [le_div_iff₀ htR, add_mul, div_mul_cancel₀ _ htR.ne']
    linarith
  have hε0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hε1 : (1 : ℝ) / 2 < 1 := by norm_num
  have hlim : log2 ((Fintype.card V : ℝ) / b) ≤ coEntropyLimsup G ProbDist.uniform (1 / 2) := by
    unfold coEntropyLimsup
    refine le_csInf ⟨_, 0, rfl⟩ ?_
    rintro _ ⟨N, rfl⟩
    refine le_of_forall_add_div_le (a := log2 (1 / 2)) (N := N) (fun t hNt ht => ?_) ?_
    · exact (hB t ht).trans (le_tailSup (block_le_log2_card G _ hε0) hNt ht)
    · unfold log2
      exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by norm_num) (by norm_num))
        (Real.log_pos one_lt_two).le
  refine hlim.trans (le_csSup ⟨log2 (Fintype.card V : ℝ), ?_⟩ ⟨1/2, hε0, hε1, rfl⟩)
  rintro _ ⟨ε, hε, -, rfl⟩
  exact limsup_le (block_le_log2_card G _ hε)

private theorem pentagon_transitive : VertexTransitive pentagon := by
  intro x y
  let e : pentagon ≃g pentagon :=
    ⟨Equiv.addRight (y-x), by
      intro a b
      change pentagon.Adj (a + (y-x)) (b + (y-x)) ↔ pentagon.Adj a b
      simp [cycleGraph]⟩
  exact ⟨e, by change x + (y-x) = y; ring⟩

/-- The OR square of the pentagon has Witsenhausen rate log₂ 5. -/
theorem twoPentagons_rate : witsenhausenRate twoPentagons = log2 5 := by
  have ht := orProd_vertexTransitive pentagon_transitive pentagon_transitive
  have h := transitiveRateIdentity_proved twoPentagons ht
  change (2 : ℝ) ^ witsenhausenRate twoPentagons * shannonCapacity twoPentagons =
    Fintype.card (Pentagon × Pentagon) at h
  rw [theorem4_shannonCapacity] at h
  have hcard : Fintype.card (Pentagon × Pentagon) = 25 := by decide
  norm_num [hcard] at h
  have hpow : (2 : ℝ) ^ witsenhausenRate twoPentagons = 5 := by linarith
  have hl := congrArg Real.log hpow
  rw [Real.log_rpow (by norm_num)] at hl
  unfold log2
  rw [eq_div_iff (Real.log_pos one_lt_two).ne']
  exact hl

/-- The frozen union subadditivity statement fails on 125 vertices. -/
theorem disproof : ¬ Statement := by
  intro h
  have hcard : Fintype.card Alphabet = 125 := by norm_num [Alphabet, ZMod.card]
  let E : Fin 125 ≃ Alphabet := (Fintype.equivFinOfCardEq hcard).symm
  let F := pentagon.comap (Prod.fst ∘ E)
  let G := twoPentagons.comap (Prod.snd ∘ E)
  let U := graphUnion F G
  let P : ProbDist (Fin 125) := ProbDist.uniform
  let homF : F →g pentagon := ⟨_, fun ha => ha⟩
  let homG : G →g twoPentagons := ⟨_, fun ha => ha⟩
  have hF := (coEntropy_le_rate F P).trans (witsenhausenRate_mono_hom homF)
  have hG := (coEntropy_le_rate G P).trans (witsenhausenRate_mono_hom homG)
  rw [InfoTheory.Known.Certificates.ZeroErrorSourceCodingSideInfo.witsenhausenRate_cycle5] at hF
  rw [twoPentagons_rate] at hG
  have hU (t : ℕ) : indepNumber (strongPower U t) ≤ 11 ^ t := by
    let e (x : Fin t → Fin 125) (i : Fin t) := E (x i)
    refine (indepNumber_le_of_injective (G := strongPower U t) (H := strongPower cube t)
      e ?_ ?_).trans (cube_independent_bound t)
    · intro x y he
      funext i
      exact E.injective (congrFun he i)
    · intro x y hxy
      refine ⟨fun he => hxy.1 (congrArg e he), fun i => ?_⟩
      rcases hxy.2 i with he | ha
      · exact Or.inl (E.injective he)
      · exact Or.inr ha
  have hL := uniform_lower_of_indep_bound U (b := 11) (by norm_num)
    (fun t _ => by exact_mod_cast hU t)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hL
  have hs : 0 < Real.sqrt (5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hlt : Real.sqrt (5 : ℝ) < 25 / 11 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hgap : Real.sqrt 5 * (5 : ℝ) < 125 / 11 := by linarith only [hlt]
  have hstrict : log2 (Real.sqrt 5) + log2 5 < log2 (125 / 11) := by
    rw [← log₂_mul hs (by norm_num)]
    unfold log2
    apply div_lt_div_of_pos_right _ (Real.log_pos one_lt_two)
    exact Real.log_lt_log (mul_pos hs (by norm_num)) hgap
  have hupper : complementaryGraphEntropy U P ≤ log2 (Real.sqrt 5) + log2 5 :=
    (h 125 F G P).trans (add_le_add hF hG)
  exact (not_lt_of_ge (hL.trans hupper)) hstrict

end InfoTheory.Solutions.GraphEntropySubadditivity
