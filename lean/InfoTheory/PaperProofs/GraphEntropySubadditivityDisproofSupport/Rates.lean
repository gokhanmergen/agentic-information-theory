import InfoTheory.Solutions.GraphEntropySubadditivity

/-! # Rates and Shannon capacity for the pentagon witness -/

open InfoTheory InfoTheory.Known
open InfoTheory.Problems.GraphEntropySubadditivity
open InfoTheory.Known.Certificates.ZeroErrorSourceCodingSideInfo
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
open InfoTheory.Solutions.GraphEntropySubadditivity
open InfoTheory.Solutions.GraphEntropySubadditivitySupport

namespace InfoTheory.PaperProofs.GraphEntropySubadditivityDisproof

/-- Adjacency in the first coordinate. -/
abbrev F : SimpleGraph Alphabet := pentagon.comap Prod.fst

/-- Adjacency in either of the last two coordinates. -/
abbrev G : SimpleGraph Alphabet := twoPentagons.comap Prod.snd

noncomputable abbrev P : ProbDist Alphabet := ProbDist.uniform

@[simp] theorem union_eq_cube : graphUnion F G = cube := rfl

@[simp] theorem card_alphabet : Fintype.card Alphabet = 125 := by
  norm_num [Alphabet, ZMod.card]

/-- The bound on Shannon capacity is equivalent to a bound on each positive power. -/
theorem capacity_le_iff_power_bound {V : Type*} [Fintype V] (J : SimpleGraph V)
    {b : ℝ} (hb : 0 ≤ b) :
    shannonCapacity J ≤ b ↔
      ∀ t : ℕ, 0 < t → (indepNumber (strongPower J t) : ℝ) ≤ b ^ t := by
  rw [shannonCapacity_le_iff]
  constructor
  · intro h t ht
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    have hpow := Real.rpow_le_rpow (by positivity) (h t ht) ht'.le
    rwa [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel ht'.ne',
      Real.rpow_one, Real.rpow_natCast] at hpow
  · intro h t ht
    calc
      _ ≤ (b ^ t) ^ (1 / (t : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (h t ht) (by positivity)
      _ = b := by rw [one_div, Real.pow_rpow_inv_natCast hb ht.ne']

theorem cube_capacity_le : shannonCapacity cube ≤ 11 :=
  (capacity_le_iff_power_bound cube (by norm_num)).2 fun t _ => by
    exact_mod_cast cube_independent_bound t

private theorem cube_capacity_lower_block (t : ℕ) :
    2 ^ t * indepNumber (strongPower twoPentagons t) ≤
      indepNumber (strongPower cube t) := by
  classical
  obtain ⟨S, hS, hSc⟩ := exists_indepSet_card_eq_indepNumber (strongPower twoPentagons t)
  let a : Fin 2 → Pentagon := ![0, 2]
  have ha : Function.Injective a := by decide +revert
  have hna : ∀ i j, ¬ pentagon.Adj (a i) (a j) := by decide +revert
  let pack (p : (Fin t → Fin 2) × (Fin t → Pentagon × Pentagon)) (i : Fin t) :
      Alphabet := (a (p.1 i), p.2 i)
  have hp : Function.Injective pack := by
    intro x y h
    exact Prod.ext (funext fun i => ha (congrArg Prod.fst (congrFun h i)))
      (funext fun i => congrArg Prod.snd (congrFun h i))
  refine le_indepNumber_iff.2 ⟨(Finset.univ ×ˢ S).image pack, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨x, hxmem, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hymem, rfl⟩ := Finset.mem_image.mp hy
    have hs (i : Fin t) : x.2 i = y.2 i ∨ twoPentagons.Adj (x.2 i) (y.2 i) := by
      rcases hxy.2 i with h | h | h
      · exact Or.inl (congrArg Prod.snd h)
      · exact (hna _ _ h).elim
      · exact Or.inr h
    have he : x.2 = y.2 := by
      by_contra hn
      exact hS _ (Finset.mem_product.mp hxmem).2 _ (Finset.mem_product.mp hymem).2 ⟨hn, hs⟩
    apply hxy.1
    funext i
    rcases hxy.2 i with h | h | h
    · exact h
    · exact (hna _ _ h).elim
    · exact (h.ne (congrFun he i)).elim
  · rw [Finset.card_image_of_injective _ hp, Finset.card_product, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hSc]

theorem cube_capacity_ge : 10 ≤ shannonCapacity cube := by
  have hcap := one_le_shannonCapacity cube
  have hb := (capacity_le_iff_power_bound cube
    (zero_le_one.trans hcap)).1 le_rfl
  have hpow (t : ℕ) (ht : 0 < t) :
      (4 / 5 : ℝ) * 10 ^ t ≤ shannonCapacity cube ^ t := by
    have hh := cube_capacity_lower_block t
    rw [theorem4_indepNumber t ht] at hh
    have hcast : (2 : ℝ) ^ t * (4 * 5 ^ (t - 1)) ≤
        (indepNumber (strongPower cube t) : ℝ) := by exact_mod_cast hh
    refine le_trans ?_ (hcast.trans (hb t ht))
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    simp only [Nat.succ_sub_one, pow_succ _ n]
    rw [show (10 : ℝ) = 2 * 5 by norm_num, mul_pow]
    ring_nf
    exact le_rfl
  by_contra! hn
  have hlt : shannonCapacity cube / 10 < 1 := (div_lt_one (by norm_num)).2 hn
  have hge (t : ℕ) (ht : 0 < t) : (4 / 5 : ℝ) ≤ (shannonCapacity cube / 10) ^ t := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact hpow t ht
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (zero_le_one.trans hcap) (by norm_num)) hlt
  have : (4 / 5 : ℝ) ≤ 0 := ge_of_tendsto hlim <|
    Filter.eventually_atTop.2 ⟨1, fun t ht => hge t (zero_lt_one.trans_le ht)⟩
  norm_num at this

private theorem projection_transitive : VertexTransitive F ∧ VertexTransitive G := by
  have translate (d a b : Pentagon) :
      pentagon.Adj (a + d) (b + d) ↔ pentagon.Adj a b := by simp [cycleGraph]
  constructor
  · intro x y
    let e : F ≃g F := ⟨Equiv.addRight (y - x), by
      intro a b
      exact translate (y.1 - x.1) a.1 b.1⟩
    exact ⟨e, by change x + (y - x) = y; abel⟩
  · intro x y
    let e : G ≃g G := ⟨Equiv.addRight (y - x), by
      intro a b
      exact or_congr (translate (y.2.1 - x.2.1) a.2.1 b.2.1)
        (translate (y.2.2 - x.2.2) a.2.2 b.2.2)⟩
    exact ⟨e, by change x + (y - x) = y; abel⟩

/-- For a uniform law on a nonempty vertex-transitive graph, every asymptotic
coloring rate is determined by the Shannon capacity. -/
theorem coEntropy_uniform_eq_rate_of_transitive {V : Type*} [Fintype V] [Nonempty V]
    (J : SimpleGraph V) (hJ : VertexTransitive J) :
    complementaryGraphEntropy J ProbDist.uniform = witsenhausenRate J := by
  have hpos : 0 < shannonCapacity J := zero_lt_one.trans_le (one_le_shannonCapacity J)
  have h := uniform_lower_of_indep_bound J hpos <|
    (capacity_le_iff_power_bound J hpos.le).1 le_rfl
  have hR := transitiveRateIdentity_proved J hJ
  change (2 : ℝ) ^ witsenhausenRate J * shannonCapacity J = Fintype.card V at hR
  have hp := (eq_div_iff hpos.ne').2 hR
  rw [← hp] at h
  unfold log2 at h
  rw [Real.log_rpow (by norm_num), mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne'] at h
  exact (coEntropy_le_rate _ _).antisymm h

theorem factor_F_values :
    complementaryGraphEntropy F P = witsenhausenRate F ∧
    witsenhausenRate F = log2 (Real.sqrt 5) := by
  refine ⟨coEntropy_uniform_eq_rate_of_transitive F projection_transitive.1, ?_⟩
  let proj : F →g pentagon := ⟨Prod.fst, id⟩
  let sect : pentagon →g F := ⟨fun x => (x, 0, 0), id⟩
  rw [le_antisymm (witsenhausenRate_mono_hom proj) (witsenhausenRate_mono_hom sect)]
  exact witsenhausenRate_cycle5

theorem factor_G_values :
    complementaryGraphEntropy G P = witsenhausenRate G ∧
    witsenhausenRate G = log2 5 := by
  refine ⟨coEntropy_uniform_eq_rate_of_transitive G projection_transitive.2, ?_⟩
  let proj : G →g twoPentagons := ⟨Prod.snd, id⟩
  let sect : twoPentagons →g G := ⟨fun x => (0, x), id⟩
  rw [le_antisymm (witsenhausenRate_mono_hom proj) (witsenhausenRate_mono_hom sect)]
  exact twoPentagons_rate

theorem union_coEntropy_lower :
    log2 (125 / 11) ≤ complementaryGraphEntropy (graphUnion F G) P := by
  simpa using uniform_lower_of_indep_bound cube (b := 11) (by norm_num)
    ((capacity_le_iff_power_bound cube (by norm_num)).1 cube_capacity_le)

theorem eleven_lt_pentagon_product : (11 : ℝ) < 5 * Real.sqrt 5 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  nlinarith [Real.sqrt_nonneg 5]

theorem witsenhausen_rate_violation :
    log2 (125 / 11) ≤ witsenhausenRate (graphUnion F G) ∧
    log2 (5 * Real.sqrt 5) < log2 (125 / 11) ∧
    witsenhausenRate F + witsenhausenRate G = log2 (5 * Real.sqrt 5) := by
  refine ⟨union_coEntropy_lower.trans (coEntropy_le_rate _ _), ?_, ?_⟩
  · unfold log2
    apply div_lt_div_of_pos_right _ (Real.log_pos one_lt_two)
    apply Real.log_lt_log (by positivity)
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have hs : 0 < Real.sqrt 5 := by positivity
    nlinarith [eleven_lt_pentagon_product, mul_pos
      (sub_pos.mpr eleven_lt_pentagon_product) (show 0 < 5 * Real.sqrt 5 by positivity)]
  · rw [factor_F_values.2, factor_G_values.2, log₂_mul (by norm_num) (by positivity), add_comm]

end InfoTheory.PaperProofs.GraphEntropySubadditivityDisproof
