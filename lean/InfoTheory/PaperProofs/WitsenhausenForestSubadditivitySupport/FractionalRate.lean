import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.FractionalColoring
import InfoTheory.Bridge.FeketeAndCopyLemma
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open InfoTheory Filter
open scoped Classical BigOperators Topology

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

section Products

variable {V B : Type*} [Fintype V] [Fintype B]
variable {X : B → Type*} [∀ b, Fintype (X b)]

theorem fractionalChromatic_nonneg (G : SimpleGraph V) : 0 ≤ fractionalChromatic G :=
  le_fractionalChromatic_of_forall_cost fun _ C => Finset.sum_nonneg fun i _ => C.nonneg i

/-- Product weights cover the source graph if each edge maps to an edge in
at least one of the block graphs. -/
theorem productCover_bound {G : SimpleGraph V} (H : ∀ b, SimpleGraph (X b))
    (f : ∀ b, V → X b) (hedge : ∀ x y, G.Adj x y → ∃ b, (H b).Adj (f b x) (f b y))
    {n : B → ℕ} (C : ∀ b, FractionalCover (H b) (n b)) :
    fractionalChromatic G ≤ ∏ b, (C b).cost := by
  classical
  let S (I : ∀ b, Fin (n b)) : Finset V := Finset.univ.filter (fun v =>
    ∀ b, f b v ∈ (C b).sets (I b))
  let w (I : ∀ b, Fin (n b)) : ℝ := ∏ b, (C b).weight (I b)
  have hs (I : ∀ b, Fin (n b)) : IsIndepSet G (S I) := by
    intro x hx y hy hadj
    obtain ⟨b, hb⟩ := hedge x y hadj
    exact (C b).indep (I b) _ ((Finset.mem_filter.mp hx).2 b) _
      ((Finset.mem_filter.mp hy).2 b) hb
  have hw (I : ∀ b, Fin (n b)) : 0 ≤ w I :=
    Finset.prod_nonneg fun b _ => (C b).nonneg (I b)
  have hcov (v : V) : 1 ≤ ∑ I with v ∈ S I, w I := by
    let T (b : B) := Finset.univ.filter (fun j => f b v ∈ (C b).sets j)
    have hT : (Finset.univ.filter fun I => v ∈ S I) = Fintype.piFinset T := by
      ext I
      simp [S, T]
    rw [hT]
    change 1 ≤ ∑ I ∈ Fintype.piFinset T, ∏ b, (C b).weight (I b)
    rw [← Finset.prod_univ_sum]
    exact Finset.one_le_prod₀ fun b _ => (C b).covers (f b v)
  let D := FractionalCover.ofIndexed S hs w hw hcov
  have hd := fractionalChromatic_le_cost D
  rw [show D.cost = ∑ I, w I from FractionalCover.cost_ofIndexed S hs w hw hcov] at hd
  simpa only [w, FractionalCover.cost, Fintype.prod_sum] using hd

/-- Fractional chromatic product bound for an edge-separating system of
block restrictions. Approximating the infima avoids an attainment assumption. -/
theorem fractionalChromatic_le_product {G : SimpleGraph V} (H : ∀ b, SimpleGraph (X b))
    (f : ∀ b, V → X b) (hedge : ∀ x y, G.Adj x y → ∃ b, (H b).Adj (f b x) (f b y)) :
    fractionalChromatic G ≤ ∏ b, fractionalChromatic (H b) := by
  have hε (t : ℝ) (ht : 0 < t) :
      fractionalChromatic G ≤ ∏ b, (fractionalChromatic (H b) + t) := by
    choose n C hC using fun b => exists_fractionalCover_cost_lt
      (G := H b) (lt_add_of_pos_right (fractionalChromatic (H b)) ht)
    exact (productCover_bound H f hedge C).trans <|
      Finset.prod_le_prod₀ (fun b _ => Finset.sum_nonneg fun i _ => (C b).nonneg i)
        (fun b _ => (hC b).le)
  have hc : Continuous (fun t : ℝ => ∏ b, (fractionalChromatic (H b) + t)) := by fun_prop
  have hh := hc.continuousAt.tendsto.mono_left
    (show 𝓝[Set.Ioi (0 : ℝ)] 0 ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have h0 := ge_of_tendsto hh (show ∀ᶠ t : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
    fractionalChromatic G ≤ ∏ b, (fractionalChromatic (H b) + t) from
    Filter.Eventually.mono self_mem_nhdsWithin fun t ht => hε t ht)
  simpa using h0

/-- Separate the first and last blocks of a strong power. -/
theorem fractionalChromatic_strongPower_add_le (G : SimpleGraph V) (m k : ℕ) :
    fractionalChromatic (strongPower G (m + k)) ≤
      fractionalChromatic (strongPower G m) * fractionalChromatic (strongPower G k) := by
  let Bsize : Bool → ℕ := fun b => if b then m else k
  let H (b : Bool) := strongPower G (Bsize b)
  let f : (b : Bool) → (Fin (m+k) → V) → Fin (Bsize b) → V
    | false, x, i => x (Fin.natAdd m i)
    | true, x, i => x (Fin.castAdd k i)
  have hedge (x y : Fin (m+k) → V) (hxy : (strongPower G (m+k)).Adj x y) :
      ∃ b, (H b).Adj (f b x) (f b y) := by
    by_contra! h
    have hl : f true x = f true y := by
      by_contra hne
      exact h true ⟨hne, fun i => hxy.2 (Fin.castAdd k i)⟩
    have hr : f false x = f false y := by
      by_contra hne
      exact h false ⟨hne, fun i => hxy.2 (Fin.natAdd m i)⟩
    exact hxy.1 (funext fun i => Fin.addCases (fun a => congrFun hl a) (fun b => congrFun hr b) i)
  have h := fractionalChromatic_le_product H f hedge
  rw [Fintype.prod_bool] at h
  simpa [H, Bsize, mul_comm] using h

end Products

section Rate

variable {V : Type*} [Fintype V] [Nonempty V]

/-- The paper's m-block fractional rate in bits per letter. -/
noncomputable def fractionalBlockRate (G : SimpleGraph V) (m : ℕ) : ℝ :=
  log2 (fractionalChromatic (strongPower G m)) / (m : ℝ)

private noncomputable def fractionalRateInf (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∃ k : ℕ, 0 < k ∧ r = fractionalBlockRate G k}

theorem log₂_le_log₂ {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    log2 a ≤ log2 b :=
  div_le_div_of_nonneg_right (Real.log_le_log ha hab) (Real.log_pos (by norm_num)).le

theorem log₂_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log2 (a * b) = log2 a + log2 b := by
  unfold log2
  rw [Real.log_mul ha.ne' hb.ne', add_div]

theorem fractionalBlockRate_tendsto_inf (G : SimpleGraph V) :
    Tendsto (fractionalBlockRate G) atTop (𝓝 (fractionalRateInf G)) := by
  apply InfoTheory.Bridge.fekete_subadditive_tendsto
  · intro m k _ _
    have hp (j : ℕ) : 0 < fractionalChromatic (strongPower G j) :=
      zero_lt_one.trans_le (one_le_fractionalChromatic _)
    exact (log₂_le_log₂ (hp (m+k)) (fractionalChromatic_strongPower_add_le G m k)).trans_eq
      (log₂_mul (hp m) (hp k))
  · refine ⟨0, fun n _ => ?_⟩
    rw [zero_mul, log2]
    exact div_nonneg (Real.log_nonneg (one_le_fractionalChromatic _))
      (Real.log_pos (by norm_num)).le

omit [Nonempty V] in
private theorem witsenhausenRate_of_coloring
    (G : SimpleGraph V) {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (c : (Fin k → V) → Fin m) (hc : ∀ x y, (strongPower G k).Adj x y → c x ≠ c y) :
    witsenhausenRate G ≤ log2 (m : ℝ) / (k : ℝ) := by
  unfold witsenhausenRate
  refine csInf_le ⟨0, ?_⟩ ⟨k, m, c, hk, hm, hc, rfl⟩
  rintro _ ⟨i, j, _, _, hj, _, rfl⟩
  exact div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt hj)))
    (Real.log_pos (by norm_num)).le) (by positivity)

private theorem fractionalRateInf_le (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) :
    fractionalRateInf G ≤ fractionalBlockRate G k := by
  refine csInf_le ⟨0, ?_⟩ ⟨k, hk, rfl⟩
  rintro _ ⟨i, _, rfl⟩
  exact div_nonneg (div_nonneg (Real.log_nonneg (one_le_fractionalChromatic _))
    (Real.log_pos (by norm_num)).le) (by positivity)

private theorem fractionalRateInf_le_witsenhausenRate (G : SimpleGraph V) :
    fractionalRateInf G ≤ witsenhausenRate G := by
  unfold witsenhausenRate
  have hnonempty : {r : ℝ | ∃ (k m : ℕ) (c : (Fin k → V) → Fin m),
      0 < k ∧ 0 < m ∧ (∀ x y, (strongPower G k).Adj x y → c x ≠ c y) ∧
      r = log2 (m : ℝ) / (k : ℝ)}.Nonempty := by
    let c := Fintype.equivFin (Fin 1 → V)
    exact ⟨_, 1, Fintype.card (Fin 1 → V), c, one_pos, Fintype.card_pos,
      fun x y h he => h.1 (c.injective he), rfl⟩
  refine le_csInf hnonempty ?_
  rintro _ ⟨k, m, c, hk, _, hc, rfl⟩
  have ⟨hcost, hcostPos⟩ : fractionalChromatic (strongPower G k) ≤ (m : ℝ) ∧
      0 < fractionalChromatic (strongPower G k) := by
    refine ⟨?_, zero_lt_one.trans_le (one_le_fractionalChromatic _)⟩
    simpa [FractionalCover.cost, FractionalCover.ofColoring] using
      fractionalChromatic_le_cost (FractionalCover.ofColoring c hc)
  exact (fractionalRateInf_le G hk).trans <|
    div_le_div_of_nonneg_right (log₂_le_log₂ hcostPos hcost) (by positivity)

private theorem witsenhausenRate_le_fractional_plus_error (G : SimpleGraph V)
    {k : ℕ} (hk : 0 < k) :
    witsenhausenRate G ≤ fractionalBlockRate G k +
      log2 ((3 + 2 * Real.log (Fintype.card V : ℝ)) * (k : ℝ)) / (k : ℝ) := by
  let N : ℝ := Fintype.card V
  let K := strongPower G k
  let F := fractionalChromatic K
  have hF : 1 ≤ F := one_le_fractionalChromatic K
  have hFp : 0 < F := zero_lt_one.trans_le hF
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (Fintype.card V : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card V))
  have hL : 0 ≤ Real.log N := Real.log_nonneg hN
  have hkp : 0 < (k : ℝ) := by positivity
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
  obtain ⟨n, C, hC⟩ := exists_fractionalCover_cost_lt (G := K) (lt_add_one F)
  obtain ⟨hm, c, hc⟩ := C.exists_coloring
  let m := ⌈C.cost * (1 + Real.log (Fintype.card (Fin k → V) : ℝ))⌉₊
  have hmBound : (m : ℝ) ≤ F * ((3 + 2 * Real.log N) * (k : ℝ)) := by
    have hNcard : (Fintype.card (Fin k → V) : ℝ) = N^k := by simp [N]
    have hv : 0 ≤ C.cost * (1 + Real.log (Fintype.card (Fin k → V) : ℝ)) := by
      rw [hNcard, Real.log_pow]
      exact mul_nonneg (Finset.sum_nonneg fun i _ => C.nonneg i) (by positivity)
    have hround : (m : ℝ) ≤
        C.cost * (1 + Real.log (Fintype.card (Fin k → V) : ℝ)) + 1 :=
      (Nat.ceil_lt_add_one hv).le
    rw [hNcard, Real.log_pow] at hround
    refine hround.trans ?_
    have ha : C.cost ≤ 2 * F := by linarith
    have hs : 1 ≤ F * (k : ℝ) := by simpa using mul_le_mul hF hk₁ zero_le_one hFp.le
    have hf := mul_le_mul_of_nonneg_right ha (by positivity :
      0 ≤ 1 + (k : ℝ) * Real.log N)
    nlinarith [mul_le_mul_of_nonneg_left hk₁ (show 0 ≤ 2 * F by positivity)]
  have hRight : 0 < (3 + 2 * Real.log N) * (k : ℝ) := by positivity
  have hmono := log₂_le_log₂ (show 0 < (m : ℝ) by exact_mod_cast hm) hmBound
  rw [log₂_mul hFp hRight] at hmono
  exact (witsenhausenRate_of_coloring G hk hm c hc).trans <| by
    rw [fractionalBlockRate, ← add_div]
    exact div_le_div_of_nonneg_right hmono hkp.le

private theorem log₂_linear_div_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ => log2 (c * (k : ℝ)) / (k : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun k : ℕ => Real.log (k : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hh := (hconst.const_mul (log2 c)).add (hlog.div_const (Real.log 2))
  rw [mul_zero, zero_div, zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  rw [log₂_mul hc (by positivity), add_div]
  unfold log2
  ring

/-- Eq. (r0-frac), with the same fixed-reference block lengths and bit normalization. -/
theorem witsenhausenRate_eq_fractionalInf (G : SimpleGraph V) :
    witsenhausenRate G = sInf {r : ℝ | ∃ k : ℕ, 0 < k ∧ r = fractionalBlockRate G k} := by
  change witsenhausenRate G = fractionalRateInf G
  refine le_antisymm ?_ (fractionalRateInf_le_witsenhausenRate G)
  have hC : 0 < 3 + 2 * Real.log (Fintype.card V : ℝ) :=
    by linarith [Real.log_nonneg (show 1 ≤ (Fintype.card V : ℝ) by exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card V)))]
  have h := (fractionalBlockRate_tendsto_inf G).add (log₂_linear_div_tendsto_zero hC)
  rw [add_zero] at h
  exact ge_of_tendsto h <| (eventually_gt_atTop (0 : ℕ)).mono fun _ hk =>
    witsenhausenRate_le_fractional_plus_error G hk

theorem fractionalBlockRate_tendsto_witsenhausenRate (G : SimpleGraph V) :
    Tendsto (fractionalBlockRate G) atTop (𝓝 (witsenhausenRate G)) := by
  rw [witsenhausenRate_eq_fractionalInf]
  exact fractionalBlockRate_tendsto_inf G

theorem witsenhausenRate_le_fractionalBlockRate (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) :
    witsenhausenRate G ≤ fractionalBlockRate G k :=
  (witsenhausenRate_eq_fractionalInf G).trans_le (fractionalRateInf_le G hk)

end Rate

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
