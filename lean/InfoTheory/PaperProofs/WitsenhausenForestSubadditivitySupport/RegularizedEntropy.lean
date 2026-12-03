import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.GroupedEntropy
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.PackingEntropy
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.FractionalRate

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.GraphEntropySubadditivity
open scoped BigOperators

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

private theorem log2_inv_two_mul (n : ℕ) (hn : 0 < n) :
    -log2 (1 / (2 * (n : ℝ))) = 1 + log2 n := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  unfold log2
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub, neg_div, neg_neg,
    Real.log_mul two_ne_zero hp.ne', add_div, div_self (Real.log_pos one_lt_two).ne']

/-- A coloring of a retained set bounds graph entropy by its bit count plus a
binary selector and a singleton description for vertices outside the set. -/
theorem kornerGraphEntropy_le_retained_coloring
    (packing : CKLMSPacking V) (G : SimpleGraph V) (P : ProbDist V)
    (U : Finset V) {m : ℕ} (hm : 0 < m) (c : V → Fin m)
    (hc : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → c x ≠ c y) :
    kornerGraphEntropy G P ≤ log2 m + 1 +
      (1 - ∑ x ∈ U, P.pmf x) * log2 (Fintype.card V) := by
  classical
  let weight : Fin m ⊕ V → ℝ :=
    Sum.elim (fun _ => 1 / (2 * (m : ℝ))) (fun _ => 1 / (2 * (Fintype.card V : ℝ)))
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hvR : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos (α := V))
  let law : ProbDist (Fin m ⊕ V) :=
    { pmf := weight
      nonneg := fun x => by cases x <;> dsimp [weight] <;> positivity
      sum_one := by
        simp only [weight, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp <;> norm_num }
  let pieces : Fin m ⊕ V → {s : Finset V // IsIndepSet G s} :=
    Sum.elim
      (fun i => ⟨U.filter (fun x => c x = i), by
        intro x hx y hy hxy
        exact hc x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
          ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)⟩)
      (fun x => ⟨{x}, by
        intro a ha b hb
        simp only [Finset.mem_singleton] at ha hb
        simp [ha, hb]⟩)
  let Q := law.map pieces
  have weight_le (x : V) (j : Fin m ⊕ V) (hj : x ∈ (pieces j).val) :
      weight j ≤ packingWeight Q x := by
    have h := InfoTheory.Known.MarkovSource.sum_map_mul pieces law
      (fun s => if x ∈ s.val then 1 else 0)
    have heq : packingWeight Q x = ∑ i with x ∈ (pieces i).val, weight i := by
      simpa only [packingWeight, Q, Finset.sum_filter, mul_ite, mul_one, mul_zero] using h
    rw [heq]
    exact Finset.single_le_sum (fun i _ => law.nonneg i) (by simp [hj])
  have hsingle (x : V) : 1 / (2 * (Fintype.card V : ℝ)) ≤ packingWeight Q x :=
    weight_le x (.inr x) (by simp [pieces])
  have hpositive (x : V) : 0 < packingWeight Q x :=
    lt_of_lt_of_le (by positivity) (hsingle x)
  have hval (x : V) : -log2 (packingWeight Q x) ≤
      (log2 (m : ℝ) + 1) + if x ∈ U then 0 else log2 (Fintype.card V) := by
    have hmLog : 0 ≤ log2 (m : ℝ) := by
      unfold log2
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (Real.log_pos one_lt_two).le
    by_cases hx : x ∈ U
    · have hw : 1 / (2 * (m : ℝ)) ≤ packingWeight Q x :=
        weight_le x (.inl (c x)) (by simp [pieces, hx])
      have h := log₂_le_log₂ (by positivity : 0 < 1 / (2 * (m : ℝ))) hw
      rw [ite_eq_left hx, add_zero]
      linarith [log2_inv_two_mul m hm]
    · have h := log₂_le_log₂
        (by positivity : 0 < 1 / (2 * (Fintype.card V : ℝ))) (hsingle x)
      rw [ite_eq_right hx]
      linarith [log2_inv_two_mul (Fintype.card V) (Fintype.card_pos (α := V))]
  refine ((packing G P).2 ⟨Q, fun x _ => hpositive x, rfl⟩).trans ?_
  unfold packingCost
  calc
    _ ≤ ∑ x : V, P.pmf x *
        ((log2 (m : ℝ) + 1) + if x ∈ U then 0 else log2 (Fintype.card V)) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hval x) (P.nonneg x)
    _ = _ := by
      have hmass : (∑ x ∈ Uᶜ, P.pmf x) = 1 - ∑ x ∈ U, P.pmf x := by
        linarith [Finset.sum_add_sum_compl U P.pmf, P.sum_one]
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_one, one_mul]
      congr 1
      have hfilter : Uᶜ = Finset.univ.filter (fun x => x ∉ U) := by
        ext x
        simp
      rw [← hmass, Finset.sum_mul, hfilter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ U <;> simp [hx]

/-- A block of strong-power colors gives a packing objective with additive
overhead at most one bit and the discarded mass times the alphabet log-size. -/
theorem kornerBlockRate_le_powBlock_add
    (G : SimpleGraph V) (P : ProbDist V) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n)
    (packing : CKLMSPacking (Fin n → V)) :
    kornerGraphEntropy (strongPower G n) (iidDist P n) / (n : ℝ) ≤
      powBlock (strongPower G) P ε n + 1 / (n : ℝ) + ε * log2 (Fintype.card V) := by
  classical
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let H := kornerGraphEntropy (strongPower G n) (iidDist P n) / (n : ℝ)
  let L := log2 (Fintype.card V : ℝ)
  have hL : 0 ≤ L := by
    unfold L log2
    exact div_nonneg (Real.log_nonneg (by
      exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := V)))) (Real.log_pos one_lt_two).le
  have h : H - 1 / (n : ℝ) - ε * L ≤ powBlock (strongPower G) P ε n := by
    apply le_powBlock _ _ hε
    intro U m c hU hm hc
    have hcost := kornerGraphEntropy_le_retained_coloring packing (strongPower G n)
      (iidDist P n) U hm c hc
    change kornerGraphEntropy (strongPower G n) (iidDist P n) ≤ log2 m + 1 +
      (1 - iidProb P n U) * log2 (Fintype.card (Fin n → V)) at hcost
    have hsize : log2 (Fintype.card (Fin n → V)) = (n : ℝ) * L := by
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log2, L, Real.log_pow, mul_div_assoc]
    rw [hsize] at hcost
    have hcost' := hcost.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (show 1 - iidProb P n U ≤ ε by linarith)
        (mul_nonneg hnR.le hL)))
    have hscaled := div_le_div_of_nonneg_right hcost' hnR.le
    rw [add_div, add_div,
      show ε * ((n : ℝ) * L) / (n : ℝ) = ε * L by field_simp] at hscaled
    change H ≤ _ at hscaled
    linarith
  change H ≤ _
  linarith

/-- Infimum of the normalized single-letter entropies of the strong block powers. -/
noncomputable def kornerStrongRateInf (G : SimpleGraph V) (P : ProbDist V) : ℝ :=
  sInf {r : ℝ | ∃ n : ℕ, 0 < n ∧
    r = kornerGraphEntropy (strongPower G n) (iidDist P n) / (n : ℝ)}

omit [Nonempty V] in
private theorem kornerGraphEntropy_nonneg_of_packing
    (packing : CKLMSPacking V) (G : SimpleGraph V) (P : ProbDist V) :
    0 ≤ kornerGraphEntropy G P := by
  classical
  obtain ⟨Q, hQpos, hQ⟩ := (packing G P).1
  rw [hQ]
  unfold packingCost
  refine Finset.sum_nonneg fun v _ => ?_
  by_cases hv : P.pmf v = 0
  · simp [hv]
  apply mul_nonneg (P.nonneg v)
  have hw0 := hQpos v (lt_of_le_of_ne (P.nonneg v) (Ne.symm hv))
  have hw1 : packingWeight Q v ≤ 1 := by
    rw [← Q.sum_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => Q.nonneg x
  exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hw0.le hw1)
    (Real.log_pos one_lt_two).le)

private theorem kornerStrongRateInf_le (G : SimpleGraph V) (P : ProbDist V)
    (packing : ∀ n : ℕ, CKLMSPacking (Fin n → V)) {n : ℕ} (hn : 0 < n) :
    kornerStrongRateInf G P ≤
      kornerGraphEntropy (strongPower G n) (iidDist P n) / (n : ℝ) := by
  unfold kornerStrongRateInf
  refine csInf_le ?_ ⟨n, hn, rfl⟩
  exact ⟨0, by
    rintro _ ⟨t, _, rfl⟩
    exact div_nonneg (kornerGraphEntropy_nonneg_of_packing (packing t) _ _) (Nat.cast_nonneg _)⟩

/-- The converse in Lemma 1, derived from retained colorings and singleton
fallback sets using the CKLMS variational formula. -/
theorem kornerStrongRateInf_le_complementary (G : SimpleGraph V) (P : ProbDist V)
    (packing : ∀ n : ℕ, CKLMSPacking (Fin n → V)) :
    kornerStrongRateInf G P ≤ complementaryGraphEntropy G P := by
  classical
  rw [complementaryGraphEntropy_eq_powEntropy]
  let L := log2 (Fintype.card V : ℝ)
  have hL : 0 ≤ L := by
    unfold L log2
    exact div_nonneg (Real.log_nonneg (by
      exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := V)))) (Real.log_pos one_lt_two).le
  have hε (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
      kornerStrongRateInf G P ≤ powEntropy (strongPower G) P + ε * L := by
    suffices h : kornerStrongRateInf G P - ε * L ≤ powLimsup (strongPower G) P ε by
      linarith [powLimsup_le_powEntropy (strongPower G) P hε₀ hε₁]
    refine le_csInf ⟨_, 0, rfl⟩ ?_
    rintro _ ⟨N, rfl⟩
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
    let n := max N (M + 1)
    have hn : 0 < n := (Nat.succ_pos M).trans_le (le_max_right _ _)
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hMn : (M : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.le_succ M).trans (le_max_right N (M + 1))
    have hloss : 1 / (n : ℝ) ≤ δ := by
      apply (div_le_iff₀ hnR).mpr
      have := (div_lt_iff₀ hδ).mp (hM.trans_le hMn)
      linarith only [this, mul_comm (n : ℝ) δ]
    have htail := le_tailSup (a := powBlock (strongPower G) P ε)
      (fun _ ht => powBlock_le_log2_card _ _ hε₀ ht) (le_max_left N (M + 1)) hn
    linarith only [kornerStrongRateInf_le G P packing hn,
      kornerBlockRate_le_powBlock_add G P hε₀ hn (packing n), htail, hloss]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let ε := min (1 / 2) (δ / (L + 1))
  have he0 : 0 < ε := lt_min (by norm_num) (div_pos hδ (by linarith))
  have he1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsmall : ε * L ≤ δ := by
    have he : ε ≤ δ / (L + 1) := min_le_right _ _
    have h := (le_div_iff₀ (show 0 < L + 1 by linarith)).mp he
    linarith only [h, he0, mul_add ε L 1, mul_one ε]
  linarith only [hε ε he0 he1, hsmall]

/-- Two successive blocks yield subadditivity for the unnormalized
strong-power graph entropies. -/
theorem kornerStrongEntropy_add_le (G : SimpleGraph V) (P : ProbDist V)
    (packing : ∀ n : ℕ, CKLMSPacking (Fin n → V)) (m k : ℕ) :
    kornerGraphEntropy (strongPower G (m + k)) (iidDist P (m + k)) ≤
      kornerGraphEntropy (strongPower G m) (iidDist P m) +
        kornerGraphEntropy (strongPower G k) (iidDist P k) := by
  classical
  let len (b : Bool) := if b then m else k
  let X (b : Bool) := Fin (len b) → V
  letI (b : Bool) : Fintype (X b) := inferInstanceAs (Fintype (Fin (len b) → V))
  letI (b : Bool) : DecidableEq (X b) := inferInstanceAs (DecidableEq (Fin (len b) → V))
  let e (b : Bool) : Fin (len b) ↪ Fin (m + k) := by
    cases b
    · exact ⟨Fin.natAdd m, Fin.natAdd_injective k m⟩
    · exact ⟨Fin.castAdd k, Fin.castAdd_injective m k⟩
  have hh := kornerGraphEntropy_le_sum_of_block_maps (X := X) (packing (m + k))
    (fun b => packing (len b)) (strongPower G (m + k)) (iidDist P (m + k))
    (fun b => strongPower G (len b)) (fun b => iidDist P (len b))
    (fun b x i => x (e b i)) (fun b => iidDist_map_restriction P (e b)) (by
      intro x y hxy
      by_cases hleft : (fun i : Fin m => x (i.castAdd k)) = fun i => y (i.castAdd k)
      · refine ⟨false, ?_, fun i => hxy.2 (Fin.natAdd m i)⟩
        intro hright
        apply hxy.1
        funext i
        exact Fin.addCases (congrFun hleft) (congrFun hright) i
      · exact ⟨true, hleft, fun i => hxy.2 (i.castAdd k)⟩)
  simpa [Fintype.sum_bool, len] using hh

/-- Regularization of graph entropy over strong powers, including the limit
along all integer lengths. The two explicit literature premises are exactly
the Körner coding theorem and the CKLMS finite vertex-packing formula. -/
theorem complementaryGraphEntropy_eq_kornerStrongRateInf (G : SimpleGraph V) (P : ProbDist V)
    (coding : ∀ n : ℕ, KornerCoding (Fin n → V))
    (packing : ∀ n : ℕ, CKLMSPacking (Fin n → V)) :
    complementaryGraphEntropy G P = kornerStrongRateInf G P ∧
      Filter.Tendsto (fun n : ℕ => kornerGraphEntropy (strongPower G n) (iidDist P n) / (n : ℝ))
        Filter.atTop (nhds (complementaryGraphEntropy G P)) := by
  have heq : complementaryGraphEntropy G P = kornerStrongRateInf G P := by
    apply le_antisymm _ (kornerStrongRateInf_le_complementary G P packing)
    refine le_csInf ⟨_, 1, Nat.one_pos, rfl⟩ ?_
    rintro _ ⟨n, hn, rfl⟩
    exact coEntropy_le_grouped_korner G P hn (coding n)
  refine ⟨heq, ?_⟩
  rw [heq]
  exact InfoTheory.Bridge.fekete_subadditive_tendsto
    (fun m k _ _ => kornerStrongEntropy_add_le G P packing m k)
    ⟨0, fun n _ => by
      simpa using kornerGraphEntropy_nonneg_of_packing (packing n) (strongPower G n) (iidDist P n)⟩

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
