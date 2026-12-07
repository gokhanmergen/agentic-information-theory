import InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport.FiniteEntropy

open scoped BigOperators

namespace InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport

open Bridge Known.Operational

set_option maxHeartbeats 800000

variable {A B : Type*} [Fintype A] [Fintype B]

noncomputable def probTrue (P : ProbDist A) (f : A → Bool) : ℝ := (P.map f).pmf true

theorem probTrue_eq (P : ProbDist A) (f : A → Bool) :
    probTrue P f = ∑ a, P.pmf a * (if f a then 1 else 0) := by
  classical
  simp only [probTrue, ProbDist.map]
  exact Finset.sum_congr rfl fun a _ => by cases f a <;> simp

theorem pmf_le_one (P : ProbDist A) (a : A) : P.pmf a ≤ 1 := by
  rw [← P.sum_one]
  exact Finset.single_le_sum (fun b _ => P.nonneg b) (Finset.mem_univ a)

theorem bool_false (P : ProbDist Bool) : P.pmf false = 1 - P.pmf true := by
  have h := P.sum_one
  rw [Fintype.sum_bool] at h
  linarith

theorem entropy_bool (P : ProbDist Bool) : shannonEntropy P = binaryEntropy (P.pmf true) := by
  rw [show P = ProbDist.bernoulli (P.pmf true) (P.nonneg _) (pmf_le_one P _) from
    Known.Operational.probDist_eq_of_pmf (fun b => by cases b <;> simp [ProbDist.bernoulli, bool_false])]
  exact Known.shannonEntropy_bernoulli _ _ _

private theorem kl_fair (P : ProbDist Bool) : klDivergence P fair = 1 - shannonEntropy P := by
  unfold klDivergence shannonEntropy
  have ht (b : Bool) :
      (if P.pmf b ≤ 0 then 0 else P.pmf b * log2 (P.pmf b / fair.pmf b)) =
        P.pmf b - negPLogP (P.pmf b) := by
    by_cases h : P.pmf b ≤ 0
    · simp [le_antisymm h (P.nonneg b), negPLogP]
    · rw [ite_eq_right h, negPLogP, ite_eq_right h, log2_div_pos (lt_of_not_ge h) (by simp)]
      have hf : log2 (fair.pmf b) = -1 := by
        rw [fair_pmf, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, log2, Real.log_inv]
        field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      rw [hf]; ring
  simp_rw [ht, Finset.sum_sub_distrib, P.sum_one]

private theorem tv_fair (P : ProbDist Bool) : tvDistance P fair = |P.pmf true - 1 / 2| := by
  unfold tvDistance
  rw [Fintype.sum_bool]
  simp only [fair_pmf]
  rw [bool_false, show 1 - P.pmf true - 1 / 2 = -(P.pmf true - 1 / 2) by ring, abs_neg]
  ring

private theorem local_cost (P : ProbDist Bool) (t : ℝ) (ht : 0 < t) :
    probTrue (maxCoupling P fair) (fun z => decide (z.1 ≠ z.2)) ≤
      t / 2 + Real.log 2 / (4 * t) * (1 - shannonEntropy P) := by
  have he : probTrue (maxCoupling P fair) (fun z => decide (z.1 ≠ z.2)) =
      estErrorProb (maxCoupling P fair) id := by
    rw [probTrue_eq, estErrorProb]
    exact Finset.sum_congr rfl fun z _ => by
      by_cases h : z.1 = z.2
      · simp [h]
      · simp [h, Ne.symm h]
  rw [he, maxCoupling_estErrorProb, tv_fair]
  have h := pinsker_bool P fair (fun b hb => by simp at hb)
  rw [kl_fair, fair_pmf, ← sq_abs] at h
  have hmul : 4 * t *
      (t / 2 + Real.log 2 / (4 * t) * (1 - shannonEntropy P)) =
      2 * t ^ 2 + Real.log 2 * (1 - shannonEntropy P) := by
    field_simp
    ring
  apply le_of_mul_le_mul_left (a := 4 * t) _ (by positivity)
  rw [hmul]
  nlinarith [sq_nonneg (|P.pmf true - 1 / 2| - t)]

abbrev MaskPair (A : Type*) (n : ℕ) := (A × Mask n) × Mask n

private noncomputable def cost {n : ℕ} (P : ProbDist (MaskPair A n)) : ℝ :=
  ∑ i : Fin n, probTrue P (fun s => decide (s.1.2 i ≠ s.2 i))

private def attach {n : ℕ} (p : MaskPair A n × (Bool × Bool)) : MaskPair A (n + 1) :=
  ((p.1.1.1, Fin.snoc p.1.1.2 p.2.1), Fin.snoc p.1.2 p.2.2)

private def leftSplit (n : ℕ) : (A × Mask (n + 1)) ≃ (A × Mask n) × Bool where
  toFun x := ((x.1, Fin.init x.2), x.2 (Fin.last n))
  invFun x := (x.1.1, Fin.snoc x.1.2 x.2)
  left_inv x := by simp
  right_inv x := by simp

private theorem Hc_last {n : ℕ} (P : ProbDist (A × Mask (n + 1))) :
    Hc P Prod.snd Prod.fst =
      Hc (P.map (leftSplit n)) (fun p => p.1.2) (fun p => p.1.1) +
        ∑ s, (P.map (leftSplit n)).fst.pmf s *
          shannonEntropy (row (P.map (leftSplit n)) s) := by
  let L := P.map (leftSplit n)
  have hh : H P (fun p => (p.2, p.1)) = shannonEntropy L := by
    calc
      _ = H P (leftSplit n) :=
        H_eq_of_fun P _ _ (fun p => (Fin.snoc p.1.2 p.2, p.1.1))
          (fun p => leftSplit n (p.2, p.1)) (fun p _ => by simp [leftSplit]) (fun _ _ => rfl)
      _ = shannonEntropy L := rfl
  have hleft : L.fst = P.map (fun p => (p.1, Fin.init p.2)) := by
    rw [← map_fst_eq_fst, map_comp_eq]; rfl
  have hswap : H P (fun p => (Fin.init p.2, p.1)) = shannonEntropy L.fst := by
    rw [hleft]
    exact H_swap P _ _
  have hr := extend_entropy L.fst (row L)
  rw [extend_row] at hr
  rw [Hc_eq, hh, Hc_push, Hc_eq]
  change shannonEntropy L - H P Prod.fst =
    H P (fun p => (Fin.init p.2, p.1)) - H P Prod.fst + _
  rw [hswap, hr]
  ring

/-- Sequential maximal coupling, with a linear bound for every positive parameter.
The parameter can be optimized after constructing the coupling. -/
private theorem marton_linear (n : ℕ) (P : ProbDist (A × Mask n)) :
    ∃ K : ProbDist (MaskPair A n),
      K.fst = P ∧
      K.map (fun s => (s.1.1, s.2)) = P.fst.prod (fairMask n) ∧
      ∀ t : ℝ, 0 < t → cost K ≤ (n : ℝ) * t / 2 +
        Real.log 2 / (4 * t) * ((n : ℝ) - Hc P Prod.snd Prod.fst) := by
  induction n with
  | zero =>
    let K := P.prod (fairMask 0)
    have he : Hc P Prod.snd Prod.fst = 0 := by
      have h := Hc_card P Prod.snd Prod.fst
      have hcard : Fintype.card (Mask 0) = 1 := by simp
      rw [hcard] at h
      exact le_antisymm (by simpa [log2] using h) (Hc_nonneg _ _ _)
    refine ⟨K, prod_fst' _ _, ?_, ?_⟩
    · change K.map (fun s => (Prod.fst s.1, id s.2)) = _
      rw [map_prod', map_id', map_fst_eq_fst]
    · simp [cost, he]
  | succ n ih =>
    let L := P.map (leftSplit n)
    obtain ⟨base, hleft, hright, hcost⟩ := ih L.fst
    let kernel (s : MaskPair A n) := maxCoupling (row L s.1) fair
    let K := (extend base kernel).map attach
    have hfirst : (extend base kernel).map (fun s => (s.1.1, s.2.1)) = L := by
      rw [map_extend base kernel Prod.fst (fun _ => Prod.fst) (row L) (fun s => by
        rw [map_fst_eq_fst, maxCoupling_fst]), map_fst_eq_fst, hleft, extend_row]
    have hsecond : (extend base kernel).map (fun s => ((s.1.1.1, s.1.2), s.2.2)) =
        (L.fst.fst.prod (fairMask n)).prod fair := by
      rw [map_extend base kernel (fun s => (s.1.1, s.2)) (fun _ => Prod.snd)
        (fun _ => fair) (fun s => by rw [map_snd_eq_snd, maxCoupling_snd]), hright]
      rfl
    have hLfst : L.fst.fst = P.fst := by
      rw [← map_fst_eq_fst L.fst, ← map_fst_eq_fst L, map_comp_eq]
      change L.map (Prod.fst ∘ Prod.fst) = _
      rw [show L = P.map (leftSplit n) from rfl, map_comp_eq]
      exact map_fst_eq_fst P
    refine ⟨K, ?_, ?_, ?_⟩
    · rw [← map_fst_eq_fst K]
      dsimp only [K]
      rw [map_comp_eq]
      change (extend base kernel).map ((leftSplit n).symm ∘ fun s => (s.1.1, s.2.1)) = P
      rw [← map_comp_eq, hfirst]
      dsimp only [L]
      rw [map_comp_eq]
      simp only [Function.comp_def, Equiv.symm_apply_apply]
      exact map_id' P
    · let e := Equiv.prodCongr (Equiv.refl A) (splitLast (A := Bool) n)
      have hh : (P.fst.prod (fairMask (n+1))).map e =
          P.fst.prod ((fairMask (n+1)).map (splitLast n)) := by
        change (P.fst.prod (fairMask (n+1))).map (fun s => (id s.1, splitLast n s.2)) = _
        rw [map_prod', map_id']
      suffices h : (K.map (fun s => (s.1.1, s.2))).map e =
          (P.fst.prod (fairMask (n+1))).map e by
        have h' := congrArg (ProbDist.map e.symm) h
        simpa only [map_comp_eq, Function.comp_def, Equiv.symm_apply_apply, map_identity] using h'
      rw [hh, fairMask_split]
      dsimp only [K]
      rw [map_comp_eq, map_comp_eq]
      let assoc : ((A × Mask n) × Bool) ≃ A × (Mask n × Bool) := Equiv.prodAssoc _ _ _
      have hprod : ((P.fst.prod (fairMask n)).prod fair).map assoc =
          P.fst.prod ((fairMask n).prod fair) := by
        apply Known.Operational.probDist_eq_of_pmf
        rintro ⟨a,b,c⟩
        rw [map_equiv_pmf]
        change (P.fst.pmf a * (fairMask n).pmf b) * fair.pmf c =
          P.fst.pmf a * ((fairMask n).pmf b * fair.pmf c)
        ring
      rw [← hprod, ← hLfst, ← hsecond, map_comp_eq]
      congr 1
      funext s
      simp [e, assoc, attach, splitLast, Function.comp_def]
    · intro t ht
      have hcoord (i : Fin n) :
          probTrue K (fun s => decide (s.1.2 i.castSucc ≠ s.2 i.castSucc)) =
            probTrue base (fun s => decide (s.1.2 i ≠ s.2 i)) := by
        simp only [probTrue, K, map_comp_eq, Function.comp_def, attach, Fin.snoc_castSucc]
        change ((extend base kernel).map ((fun s : MaskPair A n => decide (s.1.2 i ≠ s.2 i)) ∘
          Prod.fst)).pmf true = _
        rw [← map_comp_eq, map_fst_eq_fst, extend_fst]
      have hlast : probTrue K (fun s => decide (s.1.2 (Fin.last n) ≠ s.2 (Fin.last n))) =
          ∑ s, base.pmf s * probTrue (kernel s) (fun z => decide (z.1 ≠ z.2)) := by
        simp only [K, probTrue, map_comp_eq, Function.comp_def, attach, Fin.snoc_last]
        change probTrue (extend base kernel) (fun s => decide (s.2.1 ≠ s.2.2)) =
          ∑ s, base.pmf s * probTrue (kernel s) (fun z => decide (z.1 ≠ z.2))
        simp only [probTrue_eq]
        exact sum_extend base kernel (fun _ (z : Bool × Bool) =>
          if decide (z.1 ≠ z.2) then 1 else 0)
      have hsum : ∑ s, base.pmf s * (t / 2 + Real.log 2 / (4 * t) *
            (1 - shannonEntropy (row L s.1))) =
          t / 2 + Real.log 2 / (4 * t) *
            (1 - ∑ s, L.fst.pmf s * shannonEntropy (row L s)) := by
        rw [← sum_map base Prod.fst (fun s => t / 2 + Real.log 2 / (4 * t) *
          (1 - shannonEntropy (row L s))), map_fst_eq_fst, hleft]
        simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_one]
        have hS := L.fst.sum_one
        generalize L.fst = D at *
        simp_rw [mul_left_comm (D.pmf _) (Real.log 2 / (4 * t)), ← Finset.mul_sum,
          ← Finset.sum_mul, hS, one_mul]
      have hstep := Finset.sum_le_sum (s := (Finset.univ : Finset (MaskPair A n))) (fun s _ =>
        mul_le_mul_of_nonneg_left (local_cost (row L s.1) t ht) (base.nonneg s))
      change _ ≤ _ at hstep
      rw [hsum] at hstep
      unfold cost at *
      rw [Fin.sum_univ_castSucc, hlast]
      simp_rw [hcoord]
      have hH := Hc_last P
      have hprevH : Hc L.fst Prod.snd Prod.fst = Hc L (fun p => p.1.2) (fun p => p.1.1) := by
        rw [← map_fst_eq_fst L, Hc_push]; rfl
      rw [hprevH] at hcost
      -- Apply the previous block bound and the last-coordinate bound.
      have hprevious := hcost t ht
      change (∑ i : Fin n, probTrue base (fun s => decide (s.1.2 i ≠ s.2 i))) ≤
        (n : ℝ) * t / 2 + Real.log 2 / (4 * t) *
          ((n : ℝ) - Hc L (fun p => p.1.2) (fun p => p.1.1)) at hprevious
      change Hc P Prod.snd Prod.fst =
        Hc L (fun p => p.1.2) (fun p => p.1.1) +
          ∑ s, L.fst.pmf s * shannonEntropy (row L s) at hH
      rw [hH, Nat.cast_succ]
      calc
        _ ≤ _ := add_le_add hprevious hstep
        _ = _ := by ring

/-- Marton's fair-product coupling bound, in unnormalized Hamming distance. -/
theorem marton_fair {n : ℕ} (P : ProbDist (A × Mask n)) (hP : P.snd = fairMask n) :
    ∃ K : ProbDist (MaskPair A n),
      K.fst = P ∧ K.map (fun s => (s.1.1, s.2)) = P.fst.prod (fairMask n) ∧
      (∑ i : Fin n, probTrue K (fun s => decide (s.1.2 i ≠ s.2 i))) ≤
        Real.sqrt ((n : ℝ) * Real.log 2 / 2 * mutualInfo P) := by
  obtain ⟨K, hleft, hright, hb⟩ := marton_linear n P
  refine ⟨K, hleft, hright, ?_⟩
  change cost K ≤ _
  have hmi : (n : ℝ) - Hc P Prod.snd Prod.fst = mutualInfo P := by
    have he := I_eq P Prod.snd Prod.fst
    rw [I_symm] at he
    simpa [I, H, map_id', map_snd_eq_snd, hP, fairMask_entropy, show
      (fun s : A × Mask n => (s.1,s.2)) = id from by funext s; cases s; rfl] using he.symm
  have hnn : 0 ≤ mutualInfo P := by
    rw [mutualInfo_eq_klDivergence]
    exact klDivergence_nonneg _ _ (absCont_prod_marginals P)
  by_cases hn : n = 0
  · subst n
    simp [cost]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  by_cases hi : mutualInfo P = 0
  · simp only [hi, mul_zero, Real.sqrt_zero]
    by_contra! hp
    have hh := hb (cost K / n) (div_pos hp hn')
    rw [hmi, hi, mul_zero, add_zero, mul_div_cancel₀ _ hn'.ne'] at hh
    linarith
  let t := Real.sqrt (Real.log 2 * mutualInfo P / (2 * n))
  have ht0 : 0 < Real.log 2 * mutualInfo P / (2 * n) := by
    exact div_pos (mul_pos (Real.log_pos (by norm_num)) (lt_of_le_of_ne hnn (Ne.symm hi)))
      (by positivity)
  have ht : 0 < t := Real.sqrt_pos.2 ht0
  have ht2 : t ^ 2 = Real.log 2 * mutualInfo P / (2 * n) := Real.sq_sqrt ht0.le
  have he : Real.log 2 / (4 * t) * mutualInfo P = (n : ℝ) * t / 2 := by
    have hh := (eq_div_iff (show (2 * (n : ℝ)) ≠ 0 by positivity)).mp ht2
    field_simp
    nlinarith [hh]
  have hs : Real.sqrt ((n : ℝ) * Real.log 2 / 2 * mutualInfo P) = (n : ℝ) * t := by
    rw [← Real.sqrt_sq (show 0 ≤ (n : ℝ) * t by positivity)]
    congr 1
    rw [mul_pow, ht2]
    field_simp
  rw [hs]
  have hh := hb t ht
  rw [hmi, he] at hh
  linarith

end InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport
