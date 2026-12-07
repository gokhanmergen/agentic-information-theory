import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.GraphFamily
import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.ScalarWaterFilling
import InfoTheory.Bridge.MethodOfTypes

/-! Quantitative union and product bounds for finite nonempty graph families. -/

namespace InfoTheory.PaperProofs.ShannonUnionProductAntiflag

open InfoTheory.Known InfoTheory.Bridge Filter
open scoped Topology

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  {V : I → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

noncomputable section

private abbrev count {n : ℕ} (t : Fin n → I) (i : I) :=
  Fintype.card {j : Fin n // t j = i}

omit [Nonempty I] in
private theorem sum_count {n : ℕ} (t : Fin n → I) : ∑ i, count t i = n := by
  simpa using Fintype.card_congr (Equiv.sigmaFiberEquiv t)

omit [Fintype I] [Nonempty I] in
private theorem count_eq_typeCount {n : ℕ} (t : Fin n → I) (i : I) :
    count t i = typeCount t i := by
  classical
  change Fintype.card {j : Fin n // t j = i} = _
  rw [Fintype.card_subtype]
  unfold typeCount
  congr

omit [Nonempty I] in
private theorem prod_pow_count {n : ℕ} (t : Fin n → I) (f : I → ℝ) :
    (∏ i, f i ^ count t i) = ∏ j, f (t j) := by
  let e := Equiv.sigmaFiberEquiv t
  calc
    _ = ∏ x : Σ i, {j : Fin n // t j = i}, f x.1 := by rw [Fintype.prod_sigma]; simp
    _ = _ := Fintype.prod_equiv e _ _ fun x => congrArg f x.2.property.symm

variable (G : ∀ i, SimpleGraph (V i))

local notation "a" => (fun i => shannonCapacity (G i))
local notation "P" => (shannonCapacity (familyProduct G))
local notation "U" => (shannonCapacity (familyUnion G))
local notation "R" => (P / ∏ i, a i)

omit [Fintype I] [DecidableEq I] [Nonempty I] in
private theorem component_pos (i : I) : 0 < a i :=
  zero_lt_one.trans_le (one_le_shannonCapacity _)

omit [Nonempty I] in
private theorem ratio_ge_one : 1 ≤ R :=
  (one_le_div (Finset.prod_pos fun i _ => component_pos G i)).2 (product_capacity_ge_prod G)

omit [Nonempty I] in
private theorem tag_indep_upper {n : ℕ} (t : Fin n → I) (m : ℕ)
    (hm : ∀ i, count t i ≤ m) :
    (indepNumber (familyProduct (fun j => G (t j))) : ℝ) ≤
      R ^ m * ∏ i, a i ^ count t i := by
  let F₁ := familyProduct (fun i => strongPower (G i) (count t i))
  let F₂ := familyProduct (fun i => strongPower (G i) (m - count t i))
  have he : (fun i => count t i + (m - count t i)) = fun _ => m :=
    funext fun i => Nat.add_sub_of_le (hm i)
  let hIso : familyProduct (fun i => strongPower (G i) m) ≃g strongProd F₁ F₂ :=
    cast (congrArg (fun d : I → ℕ => familyProduct (fun i => strongPower (G i) (d i)) ≃g
      strongProd F₁ F₂) he) (mixedPowerIso G (count t) (fun i => m - count t i))
  have hpad : shannonCapacity F₁ * (∏ i, a i ^ (m - count t i)) ≤ P ^ m := by
    have hprod : (∏ i, a i ^ (m - count t i)) ≤ shannonCapacity F₂ := by
      simpa only [F₂, capacity_strongPower] using
        product_capacity_ge_prod (fun i => strongPower (G i) (m - count t i))
    calc
      _ ≤ shannonCapacity F₁ * shannonCapacity F₂ :=
        mul_le_mul_of_nonneg_left hprod (shannonCapacity_nonneg _)
      _ ≤ shannonCapacity (strongProd F₁ F₂) := strongProd_capacity_ge _ _
      _ = P ^ m := by rw [← capacity_relabel hIso, capacity_relabel (familyPowerIso G m), capacity_strongPower]
  rw [← family_indep_relabel (tagSlotsIso G t)]
  apply (le_shannonCapacity F₁).trans
  have hp : 0 < ∏ i, a i ^ (m - count t i) :=
    Finset.prod_pos fun i _ => pow_pos (component_pos G i) _
  have hpad := (le_div_iff₀ hp).2 hpad
  refine hpad.trans_eq ?_
  have hmul : (∏ i, a i ^ count t i) * (∏ i, a i ^ (m - count t i)) = (∏ i, a i) ^ m := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_add, Nat.add_sub_of_le (hm i)]
  rw [div_pow, ← hmul]
  have hq : (∏ i, a i ^ count t i) ≠ 0 :=
    (Finset.prod_pos fun i _ => pow_pos (component_pos G i) _).ne'
  field_simp

/-- Padding each tag word up to its highest multiplicity gives the linear upper bound
from the (m)-factor water-filling comparison. -/
theorem union_capacity_le_sum_add_max (M : ℝ) (hM : ∀ i, a i ≤ M) :
    U ≤ (∑ i, a i) + M * (R - 1) := by
  classical
  let B := (∑ i, a i) + M * (R - 1)
  let : Nonempty (Σ i, V i) := ⟨⟨Classical.choice ‹Nonempty I›, Classical.choice (by infer_instance)⟩⟩
  have hR := ratio_ge_one G
  have hM₀ : 0 ≤ M := (component_pos G (Classical.choice ‹Nonempty I›)).le.trans (hM _)
  have hB : 0 < B := add_pos_of_pos_of_nonneg
    (Finset.sum_pos (fun i _ => component_pos G i) Finset.univ_nonempty) (by positivity)
  let b (r i : I) : ℝ := if i = r then a i * R else a i
  have hb₀ (r i : I) : 0 ≤ b r i := by
    unfold b
    split
    · exact mul_nonneg (component_pos G i).le (zero_le_one.trans hR)
    · exact (component_pos G i).le
  have hb (r : I) : (∑ i, b r i) ≤ B := by
    have he (i : I) : b r i = a i + if i = r then a r * (R - 1) else 0 := by
      by_cases h : i = r
      · subst i
        simp only [b, ite_true]
        ring
      · simp [b, h]
    simp_rw [he, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (hM r) (sub_nonneg.mpr hR)) _
  have hpow (n : ℕ) : (indepNumber (strongPower (familyUnion G) n) : ℝ) ≤ Fintype.card I * B ^ n := by
    rw [indep_union_power_eq_sum, Nat.cast_sum]
    calc
      _ ≤ ∑ t : Fin n → I, ∑ r : I, ∏ j, b r (t j) := by
        apply Finset.sum_le_sum
        intro t _
        obtain ⟨r, hr, he⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
          Finset.univ_nonempty (count t)
        have hmax (i : I) : count t i ≤ count t r := he ▸ Finset.le_sup' (count t) (Finset.mem_univ i)
        refine (tag_indep_upper G t _ hmax).trans ?_
        have heq (j : I) : b r j ^ count t j = ((if j = r then R ^ count t r else 1) * a j ^ count t j) := by
          by_cases h : j = r
          · subst j
            simp [b, mul_pow, mul_comm]
          · simp [b, h]
        simp_rw [← prod_pow_count t]
        apply le_trans _ (Finset.single_le_sum (f := fun r => ∏ j, b r j ^ count t j)
          (fun r _ => Finset.prod_nonneg fun i _ => pow_nonneg (hb₀ r i) _) hr)
        simp_rw [heq, Finset.prod_mul_distrib]
        simp
      _ = ∑ r : I, (∑ i, b r i) ^ n := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        simpa using (Fintype.prod_sum (fun (_ : Fin n) (i : I) => b r i)).symm
      _ ≤ _ := by
        simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s := Finset.univ) fun r _ =>
          pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hb₀ r i) (hb r) n)
  -- Apply the power bound to arbitrarily long strong powers of the union.
  have hle : U ≤ B := by
    have hlimit := log_indep_root_tendsto (familyUnion G)
    have hvanish : Tendsto (fun n : ℕ => Real.log (Fintype.card I : ℝ) / (n : ℝ))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlog : Real.log U ≤ Real.log B := by
      apply le_of_tendsto_of_tendsto hlimit (by simpa using hvanish.add_const (Real.log B))
      filter_upwards [eventually_gt_atTop 0] with j hj
      have hc : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hi : 0 < (indepNumber (strongPower (familyUnion G) j) : ℝ) := by
        exact_mod_cast Nat.zero_lt_one.trans_le (one_le_indepNumber _)
      rw [div_le_iff₀ (Nat.cast_pos.mpr hj), add_mul, div_mul_cancel₀ _ (by positivity : (j : ℝ) ≠ 0)]
      simpa [Real.log_mul hc.ne' (pow_pos hB j).ne', Real.log_pow, mul_comm] using
        Real.log_le_log hi (hpow j)
    exact (Real.log_le_log_iff (zero_lt_one.trans_le (one_le_shannonCapacity _)) hB).mp hlog
  exact hle

/-- Inverting the linear union upper bound gives a second lower bound on the strong product.
Taking (M=max_i Theta(G_i)) recovers the sharp scalar comparison. -/
theorem product_capacity_ge_union_bound (M : ℝ) (hM : ∀ i, a i ≤ M) :
    (∏ i, a i) * (1 + (U - ∑ i, a i) / M) ≤ P := by
  have hM₀ : 0 < M := (component_pos G (Classical.choice ‹Nonempty I›)).trans_le (hM _)
  have hp : 0 < ∏ i, a i := Finset.prod_pos fun i _ => component_pos G i
  have hu := union_capacity_le_sum_add_max G M hM
  rw [mul_comm, ← le_div_iff₀ hp]
  have h := (div_le_iff₀ hM₀).2 (show U - (∑ i, a i) ≤ (R - 1) * M by linarith)
  linarith

private theorem log_indep_lower_with_loss {X : Type*} [Fintype X] [Nonempty X]
    (H : SimpleGraph X) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ j : ℕ,
      (j : ℝ) * (Real.log (shannonCapacity H) - ε) - c ≤
        Real.log (indepNumber (strongPower H j) : ℝ) := by
  have hcap := Real.log_nonneg (one_le_shannonCapacity H)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((log_indep_root_tendsto H).eventually (lt_mem_nhds (sub_lt_self _ hε)))
  refine ⟨(N : ℝ) * Real.log (shannonCapacity H), by positivity, fun j => ?_⟩
  rcases le_or_gt N j with hj | hj
  · by_cases hzero : j = 0
    · subst j
      simpa [indepNumber_strongPower_zero] using mul_nonneg (Nat.cast_nonneg N) hcap
    · have h := mul_le_mul_of_nonneg_right (hN j hj).le (Nat.cast_nonneg j)
      rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hzero)] at h
      linarith [mul_nonneg (Nat.cast_nonneg N) hcap]
  · have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hcap
    have hlog : 0 ≤ Real.log (indepNumber (strongPower H j) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast one_le_indepNumber (strongPower H j))
    linarith [mul_nonneg (Nat.cast_nonneg j) hε.le]

private theorem tag_indep_lower_log {n : ℕ} (t : Fin n → I) (m : ℕ)
    (hm : ∀ i, m ≤ count t i) (ε c : ℝ) (hc : ∀ i (j : ℕ),
      (j : ℝ) * (Real.log (a i) - ε) - c ≤
        Real.log (indepNumber (strongPower (G i) j) : ℝ))
    (hP : ∀ j : ℕ, (j : ℝ) * (Real.log P - ε) - c ≤
      Real.log (indepNumber (strongPower (familyProduct G) j) : ℝ)) (hε : 0 ≤ ε) :
    (m : ℝ) * Real.log R + (∑ i, (count t i : ℝ) * Real.log (a i)) -
        n * ε - (1 + Fintype.card I) * c ≤
      Real.log (indepNumber (familyProduct (fun j => G (t j))) : ℝ) := by
  let d (i : I) := count t i - m
  let H := familyProduct fun i => strongPower (G i) (d i)
  have he : (fun i => m + d i) = count t := funext fun i => Nat.add_sub_of_le (hm i)
  let hIso : familyProduct (fun i => strongPower (G i) (count t i)) ≃g
      strongProd (familyProduct (fun i => strongPower (G i) m)) H :=
    he ▸ (mixedPowerIso G (fun _ => m) d)
  have hcode : indepNumber (strongPower (familyProduct G) m) *
      (∏ i, indepNumber (strongPower (G i) (d i))) ≤
        indepNumber (familyProduct fun j => G (t j)) := by
    rw [← family_indep_relabel (tagSlotsIso G t), family_indep_relabel hIso,
      ← family_indep_relabel (familyPowerIso G m)]
    exact (Nat.mul_le_mul_left _ (product_indep_ge_prod _)).trans (strongProd_indep_ge _ _)
  have hpos : (0 : ℝ) < indepNumber (strongPower (familyProduct G) m) := by
    exact_mod_cast Nat.zero_lt_one.trans_le (one_le_indepNumber _)
  have hposit (i : I) : (0 : ℝ) < indepNumber (strongPower (G i) (d i)) := by
    exact_mod_cast Nat.zero_lt_one.trans_le (one_le_indepNumber _)
  have hlog := Real.log_le_log (mul_pos hpos (Finset.prod_pos fun i _ => hposit i))
    (show (indepNumber (strongPower (familyProduct G) m) : ℝ) *
      (∏ i, (indepNumber (strongPower (G i) (d i)) : ℝ)) ≤
        (indepNumber (familyProduct fun j => G (t j)) : ℝ) by exact_mod_cast hcode)
  rw [Real.log_mul hpos.ne' (Finset.prod_pos fun i _ => hposit i).ne',
    Real.log_prod (fun i _ => (hposit i).ne')] at hlog
  apply le_trans _ (le_trans (add_le_add (hP m) (Finset.sum_le_sum fun i _ => hc i (d i))) hlog)
  have hmSum : m + ∑ i, d i ≤ n := by
    have h : (∑ i, (m + d i)) = ∑ i, count t i := congrArg (fun f : I → ℕ => ∑ i, f i) he
    rw [Finset.sum_add_distrib, sum_count, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    have hr : m ≤ Fintype.card I * m := by
      simpa using Nat.mul_le_mul_right m (Fintype.card_pos (α := I))
    exact (Nat.add_le_add_right hr _).trans_eq h
  have hcost := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmSum : ((m + ∑ i, d i : ℕ) : ℝ) ≤ n) hε
  have hd (i : I) : (d i : ℝ) = (count t i : ℝ) - m := Nat.cast_sub (hm i)
  rw [Real.log_div (zero_lt_one.trans_le (one_le_shannonCapacity _)).ne'
      (Finset.prod_pos fun i _ => component_pos G i).ne',
    Real.log_prod (fun i _ => (component_pos G i).ne')]
  push_cast at hcost
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum : (∑ i, (d i : ℝ) * Real.log (a i)) =
      (∑ i, (count t i : ℝ) * Real.log (a i)) - (m : ℝ) * ∑ i, Real.log (a i) := by
    simp_rw [hd, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum]
  nlinarith

private theorem type_lower_log {n : ℕ} (hn : 0 < n) {T : ProbDist I} (hT : T ∈ typesSet I hn)
    (m : ℕ) (hm : ∀ i, (m : ℝ) / n ≤ T.pmf i)
    (ε c : ℝ) (hc : ∀ i (j : ℕ), (j : ℝ) * (Real.log (a i) - ε) - c ≤
      Real.log (indepNumber (strongPower (G i) j) : ℝ))
    (hP : ∀ j : ℕ, (j : ℝ) * (Real.log P - ε) - c ≤
      Real.log (indepNumber (strongPower (familyProduct G) j) : ℝ)) (hε : 0 ≤ ε) :
    Real.log 2 * shannonEntropy T + ((m : ℝ) / n) * Real.log R +
      (∑ i, T.pmf i * Real.log (a i)) - ε -
      ((1 + Fintype.card I) * c + Fintype.card I * Real.log (n + 1 : ℝ)) / n ≤ Real.log U := by
  classical
  let C := typeClass hn T
  let Y := (m : ℝ) * Real.log R + (∑ i, (n : ℝ) * T.pmf i * Real.log (a i)) -
      n * ε - (1 + Fintype.card I) * c
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC : ((n + 1 : ℝ) ^ Fintype.card I)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy T)
      ≤ (C.card : ℝ) := typeClass_card_ge hn hT
  have hpiece (t : Fin n → I) (ht : t ∈ C) :
      Real.exp Y ≤ indepNumber (familyProduct fun j => G (t j)) := by
    have he : empiricalType hn t = T := (Finset.mem_filter.mp ht).2
    have hcount (i : I) : (count t i : ℝ) = (n : ℝ) * T.pmf i := by
      rw [← he, count_eq_typeCount]
      change (typeCount t i : ℝ) = (n : ℝ) * ((typeCount t i : ℝ) / (n : ℝ))
      field_simp
    have hm' (i : I) : m ≤ count t i := by
      have hh := (div_le_iff₀ hn₀).1 (hm i)
      rw [mul_comm, ← hcount] at hh
      exact_mod_cast hh
    have h := tag_indep_lower_log G t m hm' ε c hc hP hε
    simp_rw [hcount] at h
    have hp : (0 : ℝ) < indepNumber (familyProduct fun j => G (t j)) := by
      exact_mod_cast Nat.zero_lt_one.trans_le (one_le_indepNumber _)
    exact (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log hp)
  have hsum : (C.card : ℝ) * Real.exp Y ≤ U ^ n := by
    calc
      _ = ∑ t ∈ C, Real.exp Y := by simp [nsmul_eq_mul]
      _ ≤ ∑ t ∈ C, (indepNumber (familyProduct fun j => G (t j)) : ℝ) :=
        Finset.sum_le_sum hpiece
      _ ≤ ∑ t : Fin n → I, (indepNumber (familyProduct fun j => G (t j)) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ U ^ n := by rw [← Nat.cast_sum, ← indep_union_power_eq_sum]; exact indep_power_le_capacity_pow _ _
  have hlog := Real.log_le_log
    (show 0 < ((n + 1 : ℝ) ^ Fintype.card I)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy T) *
      Real.exp Y by positivity)
    ((mul_le_mul_of_nonneg_right hC (Real.exp_nonneg Y)).trans hsum)
  rw [Real.log_mul (by positivity : ((n + 1 : ℝ) ^ Fintype.card I)⁻¹ *
      (2 : ℝ) ^ ((n : ℝ) * shannonEntropy T) ≠ 0) (Real.exp_ne_zero Y),
    Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_inv,
    Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_pow] at hlog
  dsimp only [Y] at hlog
  simp_rw [mul_assoc, ← Finset.mul_sum] at hlog
  refine le_trans (le_of_eq ?_) ((div_le_iff₀ hn₀).2 (by simpa only [mul_comm (n : ℝ) (Real.log U)] using hlog))
  field_simp
  ring

omit [DecidableEq I] [Nonempty I] in
private theorem empirical_approx_sequence (Q : ProbDist I) :
    ∃ (len : ℕ → ℕ) (hpos : ∀ j, 0 < len j) (word : ∀ j, Fin (len j) → I),
      Tendsto len atTop atTop ∧
      ∀ i, Tendsto (fun j => (empiricalType (hpos j) (word j)).pmf i) atTop (𝓝 (Q.pmf i)) := by
  classical
  have happ (j : ℕ) : ∃ (n : ℕ) (hn : 0 < n) (w : Fin n → I),
      j < n ∧ ∀ i, |(empiricalType hn w).pmf i - Q.pmf i| < 1 / ((j : ℝ) + 1) := by
    obtain ⟨N, hN⟩ := exists_empiricalType_approx Q (show 0 < 1 / ((j : ℝ) + 1) by positivity)
    let n := max N (j + 1)
    have hn : 0 < n := (Nat.succ_pos j).trans_le (le_max_right _ _)
    obtain ⟨T, ht, _, hclose⟩ := hN n hn (le_max_left _ _)
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (show T ∈ Finset.univ.image (empiricalType hn) from ht)
    exact ⟨n, hn, w, (Nat.lt_succ_self j).trans_le (le_max_right _ _), hclose⟩
  choose len hpos word hlen hclose using happ
  refine ⟨len, hpos, word, ?_, fun i => ?_⟩
  · exact tendsto_atTop.mpr fun b => (eventually_ge_atTop b).mono fun j hj => hj.trans (hlen j).le
  · have hδ : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    apply tendsto_iff_dist_tendsto_zero.2
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun j => by rw [Real.dist_eq]; exact (hclose j i).le) hδ

private theorem type_min_le {n : ℕ} (hn : 0 < n) (w : Fin n → I) :
    ∃ m : ℕ, (m : ℝ) / n =
      Finset.univ.inf' Finset.univ_nonempty (empiricalType hn w).pmf := by
  classical
  let m := Finset.univ.inf' Finset.univ_nonempty (count w)
  have h (i : I) : (empiricalType hn w).pmf i = (count w i : ℝ) / n := by
    rw [count_eq_typeCount]
    rfl
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨m, le_antisymm (Finset.le_inf' _ _ fun i hi => ?_) ?_⟩
  · rw [h]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.inf'_le (count w) hi)) hn₀.le
  · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty (count w)
    rw [show m = count w i from he, ← h]
    exact Finset.inf'_le _ hi

omit [DecidableEq I] [Nonempty I] in
private theorem entropy_log_eq (T : ProbDist I) :
    Real.log 2 * shannonEntropy T = -(∑ i, T.pmf i * Real.log (T.pmf i)) := by
  rw [shannonEntropy, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : T.pmf i = 0
  · simp [h, negPLogP]
  · simp only [negPLogP, not_le.mpr (lt_of_le_of_ne (T.nonneg i) (Ne.symm h)), ite_false, log2]
    field_simp [Real.log_ne_zero_of_pos_of_ne_one (by norm_num : 0 < (2 : ℝ)) (by norm_num)]

private theorem union_capacity_ge_log_type (Q : ProbDist I) (ell : ℝ) (hell : ∀ i, ell ≤ Q.pmf i) :
    Real.log 2 * shannonEntropy Q + ell * Real.log R +
        (∑ i, Q.pmf i * Real.log (a i)) ≤ Real.log U := by
  classical
  have hR := Real.log_nonneg (ratio_ge_one G)
  obtain ⟨len, hpos, word, hlen, hQ⟩ := empirical_approx_sequence Q
  let T (j : ℕ) := empiricalType (hpos j) (word j)
  choose m hm using fun j => type_min_le (hpos j) (word j)
  let L := Finset.univ.inf' Finset.univ_nonempty Q.pmf
  have hmin : Tendsto (fun j => (m j : ℝ) / (len j : ℝ)) atTop (𝓝 L) := by
    simp_rw [hm]
    exact Tendsto.finset_inf'_nhds_apply Finset.univ_nonempty (fun i _ => hQ i)
  have hent : Tendsto (fun j => Real.log 2 * shannonEntropy (T j)) atTop
      (𝓝 (Real.log 2 * shannonEntropy Q)) := by
    simp_rw [entropy_log_eq]
    exact (tendsto_finsetSum _ fun i _ => (Real.continuous_mul_log.tendsto _).comp (hQ i)).neg
  have hsum : Tendsto (fun j => ∑ i, (T j).pmf i * Real.log (a i)) atTop
      (𝓝 (∑ i, Q.pmf i * Real.log (a i))) :=
    tendsto_finsetSum _ fun i _ => (hQ i).mul_const _
  have hlen' : Tendsto (fun j => (len j : ℝ)) atTop atTop :=
    (show Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop from tendsto_natCast_atTop_atTop).comp hlen
  have hvanish : Tendsto (fun j => Real.log ((len j : ℝ) + 1) / (len j : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, add_assoc] using (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 hlen')
  have hlim (ε : ℝ) (hε : 0 < ε) :
      Real.log 2 * shannonEntropy Q + L * Real.log R +
        (∑ i, Q.pmf i * Real.log (a i)) - ε ≤ Real.log U := by
    choose cs hcs hb using fun i => log_indep_lower_with_loss (G i) ε hε
    obtain ⟨cp, hcp, hpb⟩ := log_indep_lower_with_loss (familyProduct G) ε hε
    let c := cp + ∑ i, cs i
    have hc (i : I) : cs i ≤ c := by
      have hs := Finset.single_le_sum (f := cs) (fun j _ => hcs j) (Finset.mem_univ i)
      linarith
    have hcp' : cp ≤ c := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hcs j)
    have hv : Tendsto (fun j => ((1 + Fintype.card I) * c +
        Fintype.card I * Real.log (len j + 1 : ℝ)) / (len j : ℝ)) atTop (𝓝 0) := by
      have hconst : Tendsto (fun j => (1 + Fintype.card I) * c / (len j : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlen'
      simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using
        hconst.add (hvanish.const_mul (Fintype.card I : ℝ))
    refine le_of_tendsto' (by simpa using
      (((hent.add (hmin.mul_const (Real.log R))).add hsum).sub_const ε).sub hv) fun j => ?_
    have ht : T j ∈ typesSet I (hpos j) :=
      Finset.mem_image.mpr ⟨word j, Finset.mem_univ _, rfl⟩
    have hj (i : I) : (m j : ℝ) / (len j : ℝ) ≤ (T j).pmf i :=
      (hm j).trans_le (Finset.inf'_le _ (Finset.mem_univ i))
    exact type_lower_log G (hpos j) ht (m j) hj ε c
      (fun i n => (sub_le_sub_left (hc i) _).trans (hb i n))
      (fun n => (sub_le_sub_left hcp' _).trans (hpb n)) hε.le
  have hL : ell ≤ L := Finset.le_inf' _ _ fun i _ => hell i
  by_contra! h
  have hGap : 0 < (Real.log 2 * shannonEntropy Q + L * Real.log R +
      (∑ i, Q.pmf i * Real.log (a i)) - Real.log U) / 2 := by
    linarith [mul_le_mul_of_nonneg_right hL hR]
  have := hlim _ hGap
  linarith

/-- The water-filled sum is a lower bound on union capacity for any common cutoff
whose filled product equals the strong-product capacity. -/
theorem water_filling_union_lower (t : ℝ) (hp : (∏ i, max (a i) t) = P) :
    (∑ i, max (a i) t) ≤ U := by
  classical
  let : Nonempty (Σ i, V i) := ⟨⟨Classical.choice ‹Nonempty I›, Classical.choice (by infer_instance)⟩⟩
  let b (i : I) := max (a i) t
  let W := ∑ i, b i
  have hb (i : I) : 0 < b i := (component_pos G i).trans_le (le_max_left _ _)
  have hW : 0 < W := Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  let Q : ProbDist I :=
    ⟨fun i => b i / W, fun i => div_nonneg (hb i).le hW.le, by
      rw [← Finset.sum_div, div_self hW.ne']⟩
  have hQ (i : I) : 0 < Q.pmf i := div_pos (hb i) hW
  have hlogQ (i : I) : Real.log (Q.pmf i) = Real.log (b i) - Real.log W :=
    Real.log_div (hb i).ne' hW.ne'
  have h := union_capacity_ge_log_type G Q (t / W)
    (fun i => div_le_div_of_nonneg_right (le_max_right _ _) hW.le)
  have hR : Real.log R = ∑ i, (Real.log (b i) - Real.log (a i)) := by
    rw [Real.log_div (zero_lt_one.trans_le (one_le_shannonCapacity _)).ne'
      (Finset.prod_pos fun i _ => component_pos G i).ne', ← hp,
      Real.log_prod (fun i _ => (hb i).ne'), Real.log_prod (fun i _ => (component_pos G i).ne'),
      Finset.sum_sub_distrib]
  have hweight (i : I) : (t / W) * (Real.log (b i) - Real.log (a i)) =
      Q.pmf i * (Real.log (b i) - Real.log (a i)) := by
    rcases le_or_gt t (a i) with hi | hi
    · simp [show b i = a i from max_eq_left hi]
    · rw [show Q.pmf i = t / W from congrArg (· / W) (max_eq_right hi.le)]
  have hiden : Real.log 2 * shannonEntropy Q + (t / W) * Real.log R +
      (∑ i, Q.pmf i * Real.log (a i)) = Real.log W := by
    rw [entropy_log_eq, hR, Finset.mul_sum]
    simp_rw [hweight, hlogQ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Q.sum_one, one_mul]
    ring
  rw [hiden] at h
  exact (Real.log_le_log_iff hW (zero_lt_one.trans_le (one_le_shannonCapacity _))).mp h

/-- Every nonempty finite graph family admits a water level, giving the lower union bound,
together with the linear upper union bound for any upper bound on the component capacities. -/
theorem union_product_water_filling (M : ℝ) (hM : ∀ i, a i ≤ M) :
    ∃ t : ℝ, 1 ≤ t ∧ (∏ i, max (a i) t) = P ∧
      (∑ i, max (a i) t) ≤ U ∧ U ≤ (∑ i, a i) + M * (R - 1) := by
  obtain ⟨t, ht, hp⟩ := exists_water_level a (fun _ => one_le_shannonCapacity _) (product_capacity_ge_prod G)
  exact ⟨t, ht, hp, water_filling_union_lower G t hp, union_capacity_le_sum_add_max G M hM⟩

end

end InfoTheory.PaperProofs.ShannonUnionProductAntiflag
