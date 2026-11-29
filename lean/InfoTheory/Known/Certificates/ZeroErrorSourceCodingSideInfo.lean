import InfoTheory.Problems.ZeroErrorSourceCodingSideInfo
import InfoTheory.Known.ZeroError

/-!
# Certificate for `InfoTheory.Problems.ZeroErrorSourceCodingSideInfo`

The frozen statement asks whether a register machine can approximate Witsenhausen's
zero-error side-information rate `witsenhausenRate (graphOfCode n code)` to within `1/m`.

## Certified (about exactly these objects)
* `witsenhausenRate_nonneg` — `R₀(G) ≥ 0`.
* `witsenhausenRate_le_log2_of_coloring` — `R₀(G) ≤ log₂ m` for every proper `m`-coloring
  (so `R₀(G) ≤ log₂ χ(G)`), and `witsenhausenRate_le_log2_card` — `R₀(G) ≤ log₂ |V|`
  (Witsenhausen 1976).
* `log2_clique_le_witsenhausenRate` — the clique lower bound `log₂ ω(G) ≤ R₀(G)`
  (Witsenhausen 1976).
* `witsenhausenRate_top`, `witsenhausenRate_bot` — exact values `log₂ |V|` for complete
  graphs and `0` for edgeless graphs (perfect-graph cases `R₀ = log₂ ω`).
* `graphOfCode_zero`, `witsenhausenRate_graphOfCode_zero`, `witsenhausenRate_graphOfCode_mem`
  — for the exact graphs of `Statement`: every target lies in `[0, log₂ n]`, and the
  bitmask `0` gives target `0`; the targets are genuine reals, not junk.

* `log2_card_div_capacity_le_witsenhausenRate`, `log2_card_div_theta_le_witsenhausenRate` —
  the lower bounds `log₂(|V| / Θ(G)) ≤ R₀(G)` and `log₂(|V| / ϑ(G)) ≤ R₀(G)` for each
  nonempty vertex set.
* `cycle5EvenColor_proper`, `cycle5EvenColor_optimal`, `witsenhausenRate_cycle5` —
  the exact even-block palette size `5^k` for `2k` symbols and the rate `log₂ √5`.

## Not certified

* Upper semicomputability of `R₀` (it is an infimum of computable quantities): requires
  formalizing register-machine programs for chromatic numbers of strong powers.
-/

open scoped BigOperators InfoTheory.Known

namespace InfoTheory.Known.Certificates.ZeroErrorSourceCodingSideInfo

open InfoTheory InfoTheory.Problems.ZeroErrorSourceCodingSideInfo

private abbrev rateSet {V : Type*} (G : SimpleGraph V) : Set ℝ :=
  { r | ∃ (k m : ℕ) (c : (Fin k → V) → Fin m), 0 < k ∧ 0 < m ∧
    (∀ x y, (strongPower G k).Adj x y → c x ≠ c y) ∧ r = log2 (m : ℝ) / (k : ℝ) }

private theorem rateSet_bddBelow {V : Type*} (G : SimpleGraph V) : BddBelow (rateSet G) := by
  refine ⟨0, ?_⟩
  rintro r ⟨k, m, _, _, hm, _, rfl⟩
  unfold log2
  exact div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hm))
    (Real.log_pos one_lt_two).le) (Nat.cast_nonneg k)

private theorem rateSet_nonempty {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (rateSet G).Nonempty := by
  refine ⟨_, 1, Fintype.card V, fun x => Fintype.equivFin V (x 0),
    one_pos, Fintype.card_pos, fun x y h he => h.1 ?_, rfl⟩
  funext i
  rw [Fin.fin_one_eq_zero i]
  exact (Fintype.equivFin V).injective he

/-- Every coloring of a strong power gives an upper bound on the asymptotic rate. -/
theorem witsenhausenRate_le_of_power_coloring {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (c : (Fin k → V) → Fin m)
    (hc : ∀ x y, (strongPower G k).Adj x y → c x ≠ c y) :
    witsenhausenRate G ≤ log2 (m : ℝ) / (k : ℝ) :=
  csInf_le (rateSet_bddBelow G) ⟨k, m, c, hk, hm, hc, rfl⟩

/-- Each color class is an independent set, so the palette size times the independence
number bounds the size of the vertex set. -/
theorem card_pow_le_colors_mul_indepNumber {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k m : ℕ} (c : (Fin k → V) → Fin m)
    (hc : ∀ x y, (strongPower G k).Adj x y → c x ≠ c y) :
    Fintype.card V ^ k ≤ m * indepNumber (strongPower G k) := by
  let fiber (a : Fin m) := Finset.univ.filter (fun x => c x = a)
  have hindep (a : Fin m) : IsIndepSet (strongPower G k) (fiber a) := by
    intro x hx y hy hxy
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact hc x y hxy (hx.trans hy.symm)
  calc
    Fintype.card V ^ k = (Finset.univ : Finset (Fin k → V)).card := by simp
    _ = ∑ a : Fin m, (fiber a).card :=
      Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (c x))
    _ ≤ ∑ _a : Fin m, indepNumber (strongPower G k) :=
      Finset.sum_le_sum fun a _ => card_le_indepNumber (hindep a)
    _ = m * indepNumber (strongPower G k) := by simp

private theorem indepNumber_le_capacity_pow {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 0 < k) :
    (indepNumber (strongPower G k) : ℝ) ≤ shannonCapacity G ^ k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := indepNumber_strongPower_rpow_le_shannonCapacity G hk
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) h hk'.le
  rwa [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hk'.ne',
    Real.rpow_one, Real.rpow_natCast] at hp

private theorem card_pow_le_colors_mul_capacity_pow {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k m : ℕ} (hk : 0 < k) (c : (Fin k → V) → Fin m)
    (hc : ∀ x y, (strongPower G k).Adj x y → c x ≠ c y) :
    (Fintype.card V : ℝ) ^ k ≤ (m : ℝ) * shannonCapacity G ^ k := by
  have h1 : (Fintype.card V : ℝ) ^ k ≤ (m : ℝ) * indepNumber (strongPower G k) := by
    exact_mod_cast card_pow_le_colors_mul_indepNumber G c hc
  exact h1.trans (mul_le_mul_of_nonneg_left (indepNumber_le_capacity_pow G hk) (Nat.cast_nonneg m))

/-- For every nonempty finite graph, log₂(|V| / Θ(G)) is a lower bound on the rate. -/
theorem log2_card_div_capacity_le_witsenhausenRate
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    log2 ((Fintype.card V : ℝ) / shannonCapacity G) ≤ witsenhausenRate G := by
  refine le_csInf (rateSet_nonempty G) ?_
  rintro r ⟨k, m, c, hk, hm, hc, rfl⟩
  have hTheta : 0 < shannonCapacity G := zero_lt_one.trans_le (one_le_shannonCapacity G)
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hpow : ((Fintype.card V : ℝ) / shannonCapacity G) ^ k ≤ m := by
    rw [div_pow, div_le_iff₀ (pow_pos hTheta _)]
    exact card_pow_le_colors_mul_capacity_pow G hk c hc
  have hlog := Real.log_le_log (pow_pos (div_pos hcard hTheta) _) hpow
  rw [Real.log_pow] at hlog
  rw [le_div_iff₀ hk']
  unfold log2
  rw [mul_comm _ (k : ℝ), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le

/-- The Lovász theta function also bounds the rate via the same color-class argument. -/
theorem log2_card_div_theta_le_witsenhausenRate
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    log2 ((Fintype.card V : ℝ) / lovaszTheta G) ≤ witsenhausenRate G := by
  have hcap : 0 < shannonCapacity G := zero_lt_one.trans_le (one_le_shannonCapacity G)
  have htheta := shannonCapacity_le_lovaszTheta G
  have hnum : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  refine le_trans ?_ (log2_card_div_capacity_le_witsenhausenRate G)
  unfold log2
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos hnum (hcap.trans_le htheta))
      (div_le_div_of_nonneg_left hnum.le hcap htheta)) (Real.log_pos one_lt_two).le

/-- A five-coloring of the square of the pentagon, by the residue x₀ + 2 x₁. -/
def cycle5Color (x : Fin 2 → ZMod 5) : Fin 5 :=
  ⟨(x 0 + 2 * x 1).val, ZMod.val_lt _⟩

theorem cycle5Color_proper :
    ∀ x y, (strongPower (cycleGraph 5) 2).Adj x y → cycle5Color x ≠ cycle5Color y := by
  decide +kernel

private theorem log2_sqrt5 : log2 (Real.sqrt 5) = log2 5 / 2 := by
  rw [Real.sqrt_eq_rpow, log2, log2, Real.log_rpow (by norm_num : (0 : ℝ) < 5)]
  ring

theorem witsenhausenRate_cycle5 : witsenhausenRate (cycleGraph 5) = log2 (Real.sqrt 5) := by
  refine le_antisymm ?_ ?_
  · rw [log2_sqrt5]
    exact witsenhausenRate_le_of_power_coloring (cycleGraph 5)
      (by decide : 0 < 2) (by decide : 0 < 5) cycle5Color cycle5Color_proper
  · have h := log2_card_div_capacity_le_witsenhausenRate (cycleGraph 5)
    rw [shannonCapacity_cycle5, ZMod.card] at h
    have hsqrt : (5 : ℝ) / Real.sqrt 5 = Real.sqrt 5 := by
      rw [div_eq_iff (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)).ne']
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    simpa only [Nat.cast_ofNat, hsqrt] using h

private def pairBlock {k : ℕ} (x : Fin (k * 2) → ZMod 5) (i : Fin k) (j : Fin 2) : ZMod 5 :=
  x (finProdFinEquiv (i, j))

/-- Pair the coordinates and apply the square coloring to each pair. -/
noncomputable def cycle5EvenColor (k : ℕ) (x : Fin (k * 2) → ZMod 5) : Fin (5 ^ k) :=
  Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin k → Fin 5) = 5 ^ k)
    (fun i => cycle5Color (pairBlock x i))

theorem cycle5EvenColor_proper (k : ℕ) :
    ∀ x y, (strongPower (cycleGraph 5) (k * 2)).Adj x y →
      cycle5EvenColor k x ≠ cycle5EvenColor k y := by
  intro x y hxy hcolor
  have hpals : (fun i => cycle5Color (pairBlock x i)) =
      (fun i => cycle5Color (pairBlock y i)) := (Fintype.equivFinOfCardEq
        (by simp : Fintype.card (Fin k → Fin 5) = 5 ^ k)).injective hcolor
  apply hxy.1
  funext t
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
  have hpair : pairBlock x i = pairBlock y i := by
    by_contra hne
    exact cycle5Color_proper _ _ ⟨hne, fun j => hxy.2 (finProdFinEquiv (i, j))⟩ (congrFun hpals i)
  exact congrFun hpair j

/-- Every palette for 2k pentagon symbols has at least 5^k colors. -/
theorem cycle5EvenColor_optimal {k m : ℕ} (c : (Fin (k * 2) → ZMod 5) → Fin m)
    (hc : ∀ x y, (strongPower (cycleGraph 5) (k * 2)).Adj x y → c x ≠ c y) : 5 ^ k ≤ m := by
  cases k with
  | zero =>
    exact Nat.succ_le_of_lt (Nat.zero_lt_of_lt (c (fun _ => 0)).isLt)
  | succ k =>
    have hk : 0 < (k + 1) * 2 := Nat.mul_pos (Nat.succ_pos _) (by decide)
    have h := card_pow_le_colors_mul_capacity_pow (cycleGraph 5) hk c hc
    rw [shannonCapacity_cycle5, ZMod.card] at h
    push_cast at h
    have hcapacity : (Real.sqrt 5) ^ ((k + 1) * 2) = (5 : ℝ) ^ (k + 1) := by
      rw [Nat.mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    rw [hcapacity, pow_mul, pow_two] at h
    have hp : (0 : ℝ) < (5 : ℝ) ^ (k + 1) := by positivity
    exact_mod_cast (le_of_mul_le_mul_right h hp)

section Witsenhausen

variable {V : Type*} [Fintype V]

/-- `R₀(G) ≥ 0`: every element `log₂ m / k` of the defining set is nonnegative. -/
theorem witsenhausenRate_nonneg (G : SimpleGraph V) : 0 ≤ witsenhausenRate G := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨k, m, c, hk, hm, -, rfl⟩
  refine div_nonneg ?_ (Nat.cast_nonneg k)
  unfold log2
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (Real.log_pos one_lt_two).le

/-- **Coloring upper bound** `R₀(G) ≤ log₂ m` for any proper `m`-coloring of `G`
    (Witsenhausen 1976; in particular `R₀(G) ≤ log₂ χ(G)`). -/
theorem witsenhausenRate_le_log2_of_coloring (G : SimpleGraph V) {m : ℕ} (hm : 0 < m)
    (c : V → Fin m) (hc : ∀ x y, G.Adj x y → c x ≠ c y) : witsenhausenRate G ≤ log2 m := by
  have hmem : log2 (m : ℝ) / ((1 : ℕ) : ℝ) ∈ { r : ℝ | ∃ (k : ℕ) (m : ℕ) (c : (Fin k → V) → Fin m),
      0 < k ∧ 0 < m ∧ (∀ x y, (strongPower G k).Adj x y → c x ≠ c y) ∧
      r = log2 (m : ℝ) / (k : ℝ) } := by
    refine ⟨1, m, fun x => c (x 0), one_pos, hm, ?_, rfl⟩
    rintro x y ⟨hne, h⟩
    have h0 : x 0 ≠ y 0 := fun h0 => hne (funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h0)
    rcases h 0 with h' | h'
    · exact absurd h' h0
    · exact hc _ _ h'
  have := csInf_le ⟨0, by
    rintro r ⟨k, m, c, hk, hm, -, rfl⟩
    refine div_nonneg ?_ (Nat.cast_nonneg k)
    unfold log2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (Real.log_pos one_lt_two).le⟩ hmem
  rw [Nat.cast_one, div_one] at this
  exact this

/-- `R₀(G) ≤ log₂ |V|` (color every vertex differently). -/
theorem witsenhausenRate_le_log2_card [Nonempty V] (G : SimpleGraph V) :
    witsenhausenRate G ≤ log2 (Fintype.card V) :=
  witsenhausenRate_le_log2_of_coloring G Fintype.card_pos (Fintype.equivFin V)
    fun x y h => (Fintype.equivFin V).injective.ne (G.ne_of_adj h)

/-- **Clique lower bound** `log₂ ω(G) ≤ R₀(G)` (Witsenhausen 1976): for any clique `S`, every
    zero-error code for `G^{⊠k}` must separate all `|S|^k` tuples from `S^k`. -/
theorem log2_clique_le_witsenhausenRate [Nonempty V] (G : SimpleGraph V) (S : Finset V)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) : log2 (S.card : ℝ) ≤ witsenhausenRate G := by
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, log2, Real.log_zero, zero_div]
    exact witsenhausenRate_nonneg G
  refine le_csInf ⟨_, 1, Fintype.card V, fun x => Fintype.equivFin V (x 0), one_pos,
    Fintype.card_pos, fun x y ⟨hne, _⟩ => ?_, rfl⟩ ?_
  · intro h
    exact hne (funext fun i => by
      rw [Fin.fin_one_eq_zero i]; exact (Fintype.equivFin V).injective h)
  rintro r ⟨k, m, c, hk, hm, hc, rfl⟩
  -- the code is injective on `S^k`
  let f : (Fin k → S) → Fin m := fun s => c (fun i => (s i).1)
  have hf : Function.Injective f := by
    intro s t hst
    by_contra hne
    have hne' : (fun i => (s i).1) ≠ (fun i => (t i).1) := fun h =>
      hne (funext fun i => Subtype.ext (congrFun h i))
    refine hc _ _ ⟨hne', fun i => ?_⟩ hst
    by_cases hi : (s i).1 = (t i).1
    · exact Or.inl hi
    · exact Or.inr (hS _ (s i).2 _ (t i).2 hi)
  have hcard : S.card ^ k ≤ m := by
    have := Fintype.card_le_of_injective f hf
    simpa [Fintype.card_fun, Fintype.card_coe] using this
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hk']
  have h1 : log2 ((S.card : ℝ) ^ k) ≤ log2 (m : ℝ) := by
    unfold log2
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_)
      (Real.log_pos one_lt_two).le
    exact_mod_cast hcard
  have h2 : log2 ((S.card : ℝ) ^ k) = k * log2 (S.card : ℝ) := by
    unfold log2; rw [Real.log_pow]; ring
  linarith

/-- For the complete graph, `R₀(K_V) = log₂ |V|`. -/
theorem witsenhausenRate_top [Nonempty V] [DecidableEq V] :
    witsenhausenRate (⊤ : SimpleGraph V) = log2 (Fintype.card V) := by
  refine le_antisymm (witsenhausenRate_le_log2_card _) ?_
  have := log2_clique_le_witsenhausenRate (⊤ : SimpleGraph V) Finset.univ
    (fun x _ y _ h => h)
  simpa using this

/-- For the edgeless graph, `R₀ = 0`. -/
theorem witsenhausenRate_bot : witsenhausenRate (⊥ : SimpleGraph V) = 0 := by
  refine le_antisymm ?_ (witsenhausenRate_nonneg _)
  have := witsenhausenRate_le_log2_of_coloring (⊥ : SimpleGraph V) one_pos (fun _ => 0)
    (fun x y h => h.elim)
  simpa [log2] using this

end Witsenhausen

/-! ### The graphs of `Statement` -/

/-- The bitmask `0` encodes the edgeless graph, whose rate is `0`; so the target values of
    `Statement` include genuine (non-junk) reals. -/
theorem graphOfCode_zero (n : ℕ) : graphOfCode n 0 = ⊥ := by
  ext i j
  simp [graphOfCode]

theorem witsenhausenRate_graphOfCode_zero (n : ℕ) : witsenhausenRate (graphOfCode n 0) = 0 := by
  rw [graphOfCode_zero]; exact witsenhausenRate_bot

/-- Every target value of `Statement` lies in `[0, log₂ n]`. -/
theorem witsenhausenRate_graphOfCode_mem (n code : ℕ) (hn : 0 < n) :
    0 ≤ witsenhausenRate (graphOfCode n code) ∧
      witsenhausenRate (graphOfCode n code) ≤ log2 n := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨witsenhausenRate_nonneg _, ?_⟩
  simpa using witsenhausenRate_le_log2_card (graphOfCode n code)

end InfoTheory.Known.Certificates.ZeroErrorSourceCodingSideInfo
