import InfoTheory.PaperProofs.GraphEntropySubadditivityDisproofSupport.Rates

/-! # Amplification by lexicographic powers -/

open InfoTheory InfoTheory.Known
open InfoTheory.Problems.GraphEntropySubadditivity
open InfoTheory.Known.Certificates.ZeroErrorSourceCodingSideInfo
open InfoTheory.Solutions.GraphEntropySubadditivity
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity (log₂_mul)
open InfoTheory.Solutions.GraphEntropySubadditivitySupport
open Filter
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.GraphEntropySubadditivityDisproof

/-- Adjacency is decided by the first differing coordinate. -/
def lexPower {V : Type*} (J : SimpleGraph V) (k : ℕ) : SimpleGraph (Fin k → V) where
  Adj x y := ∃ i, (∀ j < i, x j = y j) ∧ J.Adj (x i) (y i)
  symm := ⟨fun _ _ ⟨i, h, ha⟩ => ⟨i, fun j hj => (h j hj).symm, ha.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, ha⟩ => J.irrefl ha⟩

theorem lexPower_union {V : Type*} (A B : SimpleGraph V) (k : ℕ) :
    lexPower (graphUnion A B) k = graphUnion (lexPower A k) (lexPower B k) := by
  ext x y
  change (∃ i, (∀ j < i, x j = y j) ∧ (A.Adj (x i) (y i) ∨ B.Adj (x i) (y i))) ↔
    (∃ i, (∀ j < i, x j = y j) ∧ A.Adj (x i) (y i)) ∨
    (∃ i, (∀ j < i, x j = y j) ∧ B.Adj (x i) (y i))
  constructor
  · rintro ⟨i, h, ha | hb⟩
    · exact Or.inl ⟨i, h, ha⟩
    · exact Or.inr ⟨i, h, hb⟩
  · rintro (⟨i, h, ha⟩ | ⟨i, h, hb⟩)
    · exact ⟨i, h, Or.inl ha⟩
    · exact ⟨i, h, Or.inr hb⟩

private theorem exists_first_difference {V : Type*} {k : ℕ} {x y : Fin k → V}
    (hne : x ≠ y) : ∃ i, (∀ j < i, x j = y j) ∧ x i ≠ y i := by
  classical
  let s := Finset.univ.filter fun i => x i ≠ y i
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := not_forall.mp (fun h => hne (funext h))
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i := s.min' hs
  refine ⟨i, fun j hj => not_not.mp fun hn => ?_, (Finset.mem_filter.mp (s.min'_mem hs)).2⟩
  exact hj.not_ge (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))

private theorem lex_adj_at_first {V : Type*} {J : SimpleGraph V} {k : ℕ}
    {x y : Fin k → V} {i : Fin k} (hprefix : ∀ j < i, x j = y j)
    (hne : x i ≠ y i) (h : (lexPower J k).Adj x y) : J.Adj (x i) (y i) := by
  obtain ⟨j, hbefore, hadj⟩ := h
  have hji : j = i := le_antisymm
    (le_of_not_gt (fun hj => hne (hbefore _ hj)))
    (le_of_not_gt (fun hj => hadj.ne (hprefix _ hj)))
  simpa only [hji] using hadj

private theorem lex_coloring {V : Type*} (J : SimpleGraph V) (k : ℕ) {t m : ℕ}
    (c : (Fin t → V) → Fin m) (hc : ∀ x y, (strongPower J t).Adj x y → c x ≠ c y)
    {x y : Fin t → Fin k → V} (h : (strongPower (lexPower J k) t).Adj x y) :
    (fun i => c (fun j => x j i)) ≠ (fun i => c (fun j => y j i)) := by
  have hne : (fun i j => x j i) ≠ (fun i j => y j i) :=
    fun he => h.1 (funext fun j => funext fun i => congrFun (congrFun he i) j)
  obtain ⟨i, hbefore, hdiff⟩ := exists_first_difference hne
  have hcol : (strongPower J t).Adj (fun j => x j i) (fun j => y j i) := by
    refine ⟨hdiff, fun j => ?_⟩
    by_cases he : x j i = y j i
    · exact Or.inl he
    · rcases h.2 j with hrow | ha
      · exact (he (congrFun hrow i)).elim
      · exact Or.inr (lex_adj_at_first
          (fun l hl => congrFun (hbefore l hl) j) he ha)
  exact fun he => hc _ _ hcol (congrFun he i)

/-- Coloring each column gives a rate upper bound for lexicographic powers. -/
theorem lexPower_rate_le {V : Type*} [Fintype V] [Nonempty V]
    (J : SimpleGraph V) (k : ℕ) :
    witsenhausenRate (lexPower J k) ≤ k * witsenhausenRate J := by
  by_cases hk : k = 0
  · subst k
    simpa [log2] using InfoTheory.Known.Certificates.ZeroErrorSourceCodingSideInfo.witsenhausenRate_le_log2_of_coloring (lexPower J 0) one_pos
      (fun _ => (0 : Fin 1)) (fun x y h => (h.ne (Subsingleton.elim x y)).elim)
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  rw [mul_comm (k : ℝ), ← div_le_iff₀ hk']
  conv_rhs => unfold witsenhausenRate
  refine le_csInf ⟨_, 1, Fintype.card (Fin 1 → V), Fintype.equivFin _, one_pos,
    Fintype.card_pos, fun _ _ h => (Fintype.equivFin _).injective.ne h.1, rfl⟩ ?_
  rintro _ ⟨t, m, c, ht, hm, hc, rfl⟩
  refine (div_le_iff₀ hk').2 ?_
  have hcard : Fintype.card (Fin k → Fin m) = m ^ k := by simp
  have hpos : 0 < Fintype.card (Fin k → Fin m) := by rw [hcard]; positivity
  let d (x : Fin t → Fin k → V) := Fintype.equivFin (Fin k → Fin m) (fun i => c (fun j => x j i))
  have h := witsenhausenRate_le_of_power_coloring (lexPower J k) ht hpos d
    (fun _ _ ha => (Fintype.equivFin _).injective.ne (lex_coloring J k c hc ha))
  rw [hcard, Nat.cast_pow] at h
  convert h using 1
  unfold log2
  rw [Real.log_pow]
  ring

/-- The strong power on the flattened coordinates is a spanning subgraph of the
strong power of the lexicographic graph. -/
theorem lexPower_indep_le {V : Type*} [Fintype V] (J : SimpleGraph V) (k t : ℕ) :
    indepNumber (strongPower (lexPower J k) t) ≤ indepNumber (strongPower J (t * k)) := by
  let flatten (x : Fin t → Fin k → V) (i : Fin (t * k)) :=
    x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  have hflat (x : Fin t → Fin k → V) (i : Fin t) (j : Fin k) :
      flatten x (finProdFinEquiv (i,j)) = x i j := by
    unfold flatten
    rw [Equiv.symm_apply_apply]
  apply indepNumber_le_of_injective flatten
  · intro x y h
    funext i j
    simpa only [hflat] using congrFun h (finProdFinEquiv (i,j))
  · intro x y h
    refine ⟨fun he => h.1 (congrArg flatten he), fun i => ?_⟩
    by_cases hi : x i = y i
    · exact Or.inl hi
    · obtain ⟨j, hbefore, hdiff⟩ := exists_first_difference hi
      have hj := h.2 (finProdFinEquiv (i,j))
      simp only [hflat] at hj
      exact Or.inr ⟨j, hbefore, hj.resolve_left hdiff⟩

private theorem iid_uniform {V : Type*} [Fintype V] [Nonempty V] (k : ℕ) :
    InfoTheory.Bridge.iidDist (ProbDist.uniform : ProbDist V) k = ProbDist.uniform := by
  have extDist (A B : ProbDist (Fin k → V)) (h : A.pmf = B.pmf) : A = B := by
    cases A
    cases B
    cases h
    rfl
  apply extDist
  funext x
  simp [InfoTheory.Bridge.iidDist, ProbDist.uniform, Finset.prod_const]

private theorem log2_pow (r : ℝ) (k : ℕ) : log2 (r ^ k) = k * log2 r := by
  unfold log2
  rw [Real.log_pow]
  ring

theorem lex_union_coEntropy_lower (k : ℕ) :
    k * log2 (125 / 11) ≤ complementaryGraphEntropy (lexPower (graphUnion F G) k)
      (InfoTheory.Bridge.iidDist P k) := by
  rw [iid_uniform, union_eq_cube]
  have hb : 0 < (11 : ℝ) ^ k := by positivity
  have h := uniform_lower_of_indep_bound (lexPower cube k) hb (fun t _ => by
    rw [← pow_mul, mul_comm k t]
    exact_mod_cast (lexPower_indep_le cube k t).trans (cube_independent_bound (t * k)))
  simpa only [Fintype.card_fun, Fintype.card_fin, card_alphabet, Nat.cast_pow,
    Nat.cast_ofNat, ← div_pow, log2_pow] using h

/-- The certified gap, in bits per original letter. -/
noncomputable def gap : ℝ := (1 / 2) * log2 (125 / 121)

theorem gap_pos : 0 < gap := by
  unfold gap log2
  exact mul_pos (by norm_num) (div_pos (Real.log_pos (by norm_num)) (Real.log_pos one_lt_two))

private theorem gap_eq : gap = log2 (125 / 11) - (log2 (Real.sqrt 5) + log2 5) := by
  have hs : 0 < Real.sqrt 5 := by positivity
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hx : ((125 / 11 : ℝ) / (Real.sqrt 5 * 5)) ^ 2 = 125 / 121 := by
    rw [div_pow, mul_pow, h]
    norm_num
  rw [gap, ← hx, log2_pow, ← log₂_mul hs (by norm_num)]
  unfold log2
  rw [Real.log_div (by norm_num) (by positivity)]
  push_cast
  ring

theorem lex_coEntropy_gap (k : ℕ) :
    k * gap ≤
      complementaryGraphEntropy (lexPower (graphUnion F G) k) (InfoTheory.Bridge.iidDist P k) -
      complementaryGraphEntropy (lexPower F k) (InfoTheory.Bridge.iidDist P k) -
      complementaryGraphEntropy (lexPower G k) (InfoTheory.Bridge.iidDist P k) := by
  have hF := (coEntropy_le_rate (lexPower F k) (InfoTheory.Bridge.iidDist P k)).trans (lexPower_rate_le F k)
  have hG := (coEntropy_le_rate (lexPower G k) (InfoTheory.Bridge.iidDist P k)).trans (lexPower_rate_le G k)
  rw [factor_F_values.2] at hF
  rw [factor_G_values.2] at hG
  rw [gap_eq, mul_sub, mul_add]
  linarith [lex_union_coEntropy_lower k]

theorem lex_witsenhausen_gap (k : ℕ) :
    k * gap ≤ witsenhausenRate (lexPower (graphUnion F G) k) -
      witsenhausenRate (lexPower F k) - witsenhausenRate (lexPower G k) := by
  have hU := (lex_union_coEntropy_lower k).trans (coEntropy_le_rate _ _)
  have hF := lexPower_rate_le F k
  have hG := lexPower_rate_le G k
  rw [factor_F_values.2] at hF
  rw [factor_G_values.2] at hG
  rw [gap_eq, mul_sub, mul_add]
  linarith

theorem lex_coEntropy_gap_tendsto :
    Tendsto (fun k : ℕ =>
      complementaryGraphEntropy (lexPower (graphUnion F G) k) (InfoTheory.Bridge.iidDist P k) -
      complementaryGraphEntropy (lexPower F k) (InfoTheory.Bridge.iidDist P k) -
      complementaryGraphEntropy (lexPower G k) (InfoTheory.Bridge.iidDist P k)) atTop atTop :=
  tendsto_atTop_mono lex_coEntropy_gap (tendsto_natCast_atTop_atTop.atTop_mul_const gap_pos)

theorem lex_witsenhausen_gap_tendsto :
    Tendsto (fun k : ℕ => witsenhausenRate (lexPower (graphUnion F G) k) -
      witsenhausenRate (lexPower F k) - witsenhausenRate (lexPower G k)) atTop atTop :=
  tendsto_atTop_mono lex_witsenhausen_gap (tendsto_natCast_atTop_atTop.atTop_mul_const gap_pos)

end InfoTheory.PaperProofs.GraphEntropySubadditivityDisproof
