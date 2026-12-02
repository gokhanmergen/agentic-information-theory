import InfoTheory.Solutions.RelayChannelSupport.ChongMotaniDefs
import InfoTheory.Solutions.RelayChannelSupport.ChongMotaniInequalities

/-!
# Channel `K`: Multi-Letter Converse, Strict Cut-Set Gap, and Chong–Motani Remark 6

For the masked binary-adder DM relay channel `channelK` with source input `(B, M) ∈ Bool × Bool`,
relay input `R ∈ Bool`, destination output `(B + R, M ⊕ N) ∈ Fin 3 × Bool`, and relay observation
`(B, N) ∈ Bool × Bool` (`N ~ Bern(1/2)` independent):

1. **Multi-letter converse matching Chong–Motani Theorem 2** (`relayCapacity_channelK_le_chongMotaniRate`):
   every blocklength-`n` relay code satisfies `I(M; Y^n) / n ≤ min(H(B + R), H(B | S) + H(R | S))`
   with `B ⊥ R | S`, whence `relayCapacity channelK ≤ chongMotaniRate channelK`.
2. **Strict cut-set gap** (`relayCapacity_channelK_lt_cutsetBound`):
   via the elementary linear-in-`p(1-p)` upper bound
   `h(p) ≤ 2 - (9/8) log₂ 3 + (2 log₂ 3) p(1 - p)`,
   we prove `relayCapacity channelK ≤ max(h(9/25) + 16/25, 4 - (153/100) log₂ 3) < log₂ 3 = relayCutsetBound channelK`.
3. **Resolution of Chong–Motani (2011) Remark 6** (`chongMotani_remark6_resolution`):
   at the explicit rational witness `p = 19/80` (with `|S| = 2`, `U = B`, `V = Y_r`),
   `15817 / 10000 < chongMotaniRate channelK`, while Cover–El Gamal Theorem 7 satisfies
   `coverElGamalTheorem7Rate channelK ≤ 3 / 2`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.RelayChannel
open InfoTheory.Solutions.RelayChannelSupport.ChongMotani

namespace InfoTheory.Solutions.RelayChannelSupport.ChongMotani

/-! ### 2. Channel `K` Definition and Connection to `LTSDisproof` -/

/-- Integer sum of two Booleans in `Fin 3` (`false ↦ 0`, `true ↦ 1`). -/
def boolSum (b r : Bool) : Fin 3 :=
  ⟨(if b then 1 else 0) + (if r then 1 else 0), by cases b <;> cases r <;> decide⟩

lemma boolSum_inj_right (b : Bool) : Function.Injective (boolSum b) := by
  intro r₁ r₂ h
  cases b <;> cases r₁ <;> cases r₂ <;> simp [boolSum] at h ⊢

lemma boolSum_inj_left (r : Bool) : Function.Injective (fun b => boolSum b r) := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂ <;> cases r <;> simp [boolSum] at h ⊢

private lemma xor_inj_right (a b₁ b₂ : Bool) (h : xor a b₁ = xor a b₂) : b₁ = b₂ := by
  cases a <;> cases b₁ <;> cases b₂ <;> simp_all

private lemma xor_inj_left (a₁ a₂ b : Bool) (h : xor a₁ b = xor a₂ b) : a₁ = a₂ := by
  cases a₁ <;> cases a₂ <;> cases b <;> simp_all

private lemma shannonEntropy_uniform_bool :
    shannonEntropy (ProbDist.uniform (α := Bool)) = 1 := by
  rw [(shannonEntropy_eq_log2_card_iff _).mpr rfl]
  simp [log2, (Real.log_pos one_lt_two).ne']

private lemma shannonEntropy_prod_map_fst {Ω₁ Ω₂ α : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype α]
    (P₁ : ProbDist Ω₁) (P₂ : ProbDist Ω₂) (f : Ω₁ → α) :
    shannonEntropy ((P₁.prod P₂).map fun ω => f ω.1) = shannonEntropy (P₁.map f) := by
  classical
  have heq : ((P₁.prod P₂).map fun ω => f ω.1) = P₁.map f := by
    refine probDist_ext fun a => ?_
    simp only [ProbDist.map, ProbDist.prod]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : f t = a
    · simp only [ht, ↓reduceIte, ← Finset.mul_sum, P₂.sum_one, mul_one]
    · simp [ht]
  rw [heq]

private lemma shannonEntropy_prod_xor_uniform {Ω α : Type*}
    [Fintype Ω] [Fintype α]
    (P : ProbDist Ω) (f : Ω → α) (g : Ω → Bool) :
    shannonEntropy ((P.prod (ProbDist.uniform (α := Bool))).map fun ω => (f ω.1, xor (g ω.1) ω.2)) =
      shannonEntropy (P.map f) + 1 := by
  classical
  have heq : ((P.prod (ProbDist.uniform (α := Bool))).map fun ω => (f ω.1, xor (g ω.1) ω.2)) =
      (P.map f).prod ProbDist.uniform := by
    refine probDist_ext fun ⟨a, z⟩ => ?_
    simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.card_bool, Nat.cast_ofNat]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : f t = a
    · rw [ite_eq_left ht, Fintype.sum_bool]
      simp only [Prod.mk.injEq, ht, true_and]
      cases g t <;> cases z <;> simp
    · simp [ht]
  rw [heq, shannonEntropy_prod, shannonEntropy_uniform_bool]

private lemma shannonEntropy_prod_two_bit_fn {Ω α : Type*}
    [Fintype Ω] [Fintype α]
    (P : ProbDist Ω) (f : Ω → α) (g : Bool × Bool → Bool)
    (hg : ∀ b : Bool, ∑ mn : Bool × Bool, (if g mn = b then (1 / 4 : ℝ) else 0) = 1 / 2) :
    shannonEntropy ((P.prod (ProbDist.uniform (α := Bool × Bool))).map fun ω => (f ω.1, g ω.2)) =
      shannonEntropy (P.map f) + 1 := by
  classical
  let P_MN : ProbDist (Bool × Bool) := ProbDist.uniform
  have heq : ((P.prod P_MN).map fun ω => (f ω.1, g ω.2)) = (P.map f).prod ProbDist.uniform := by
    refine probDist_ext fun ⟨a, b⟩ => ?_
    simp only [ProbDist.map, ProbDist.prod]
    rw [Fintype.sum_prod_type]
    trans (∑ t : Ω, if f t = a then P.pmf t else 0) *
        (∑ mn : Bool × Bool, if g mn = b then P_MN.pmf mn else 0)
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : f t = a
      · rw [ite_eq_left ht, Finset.mul_sum]
        refine Finset.sum_congr rfl fun mn _ => ?_
        by_cases hmn : g mn = b <;> simp [ht, hmn]
      · rw [ite_eq_right ht, zero_mul]
        refine Finset.sum_eq_zero fun mn _ => by simp [ht]
    · congr 1
      have hP : ∀ mn : Bool × Bool, P_MN.pmf mn = (1 / 4 : ℝ) := fun _ => by
        simp [P_MN, ProbDist.uniform]
      simp_rw [hP]
      rw [hg b]
      simp [ProbDist.uniform]
  rw [heq, shannonEntropy_prod, shannonEntropy_uniform_bool]

private lemma shannonEntropy_prod_two_bits {Ω α : Type*}
    [Fintype Ω] [Fintype α]
    (P : ProbDist Ω) (f : Ω → α) :
    shannonEntropy ((P.prod (ProbDist.uniform (α := Bool × Bool))).map fun ω => (f ω.1, ω.2)) =
      shannonEntropy (P.map f) + 2 := by
  classical
  let P_MN : ProbDist (Bool × Bool) := ProbDist.uniform
  have heq : ((P.prod P_MN).map fun ω => (f ω.1, ω.2)) = (P.map f).prod P_MN := by
    refine probDist_ext fun ⟨a, mn⟩ => ?_
    simp only [ProbDist.map, ProbDist.prod]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single mn]
    · by_cases ht : f t = a <;> simp [ht]
    · intro mn' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hH_MN : shannonEntropy P_MN = 2 := by
    rw [(shannonEntropy_eq_log2_card_iff _).mpr rfl]
    simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    unfold log2
    rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.log_pow,
      mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
    norm_num
  rw [heq, shannonEntropy_prod, hH_MN]

/-- The masked binary-adder DM relay channel `K`:
    * source input `X = (B, M) ∈ Bool × Bool`,
    * relay input `R ∈ Bool`,
    * destination output `Y = (B + R, M ⊕ N) ∈ Fin 3 × Bool`,
    * relay observation `Y_r = (B, N) ∈ Bool × Bool`,
    with `N ~ Bern(1/2)` independent of `(B, M, R)`. -/
noncomputable def channelK : RelayChannel (Bool × Bool) Bool (Fin 3 × Bool) (Bool × Bool) where
  trans x y :=
    if y.1.1 = boolSum x.1.1 x.2 ∧ y.1.2 = xor x.1.2 y.2.2 ∧ y.2.1 = x.1.1
    then (1 / 2 : ℝ) else 0
  nonneg _ _ := by split_ifs <;> norm_num
  sum_one x := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rcases x with ⟨⟨b, m⟩, r⟩
    cases b <;> cases m <;> cases r <;>
      simp [Fin.sum_univ_three, boolSum] <;> norm_num

/-- Cover–El Gamal Theorem 7 rate of `channelK` is at most `3 / 2` (self-contained proof via
    `indep_bernoulli_sum_entropy_le`). -/
theorem coverElGamalTheorem7Rate_channelK_le :
    coverElGamalTheorem7Rate channelK ≤ 3 / 2 := by
  classical
  unfold coverElGamalTheorem7Rate
  refine Real.sSup_le ?_ (by norm_num)
  rintro r ⟨kQ, kW, kU, kV, pQ, pW, pU, pX, pXr, pV, rfl⟩
  set J := thm7Joint channelK pQ pW pU pX pXr pV
  -- Bound the third constraint `c₃`:
  -- `c₃ = I(X; V, Y | U, R, Q) + I(U; Yr | W, R, Q) + I(R; Y | W, Q) - I(Yr; V | U, R, Y, Q)`
  -- `≤ H(B + R | W, Q) ≤ 3 / 2`.
  unfold thm7MinRate
  dsimp only
  refine le_trans ((min_le_right _ _).trans (min_le_right _ _)) ?_
  -- Step 1: Markov `V ⊥ (X, Y) | (U, R, Yr, Q)` rewrites `I(X; V, Y | U, R, Q) - I(Yr; V | U, R, Y, Q)`
  -- to `I(X; Y | U, R, Q) - I(Yr; V | U, X, R, Y, Q) ≤ I(X; Y | U, R, Q)`.
  have hM_V : condMutualInfo (J.map fun t =>
      (t.2.2.2.2.2.2.2, (t.2.2.2.1, t.2.2.2.2.2.1),
        (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) = 0 := by
    refine condMutualInfo_eq_zero_of_factor _
      (fun v c => pV.trans c v)
      (fun xy c => ∑ w : Fin kW, pQ.pmf c.2.2.2 * pW.trans c.2.2.2 w * pU.trans (w, c.2.2.2) c.1 *
        pX.trans (c.1, c.2.2.2) xy.1 * pXr.trans (w, c.2.2.2) c.2.1 *
        channelK.trans (xy.1, c.2.1) (xy.2, c.2.2.1))
      (fun v c => pV.nonneg c v)
      (fun xy c => Finset.sum_nonneg fun w _ => by
        have := pQ.nonneg c.2.2.2; have := pW.nonneg c.2.2.2 w
        have := pU.nonneg (w, c.2.2.2) c.1; have := pX.nonneg (c.1, c.2.2.2) xy.1
        have := pXr.nonneg (w, c.2.2.2) c.2.1; have := channelK.nonneg (xy.1, c.2.1) (xy.2, c.2.2.1)
        positivity) ?_
    intro v ⟨x, y⟩ ⟨u, xr, yr, q⟩
    simp only [ProbDist.map]
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image fun w : Fin kW => (q, w, u, x, xr, y, yr, v)))]
    · rw [Finset.sum_image (fun w₁ _ w₂ _ h => by simpa using h)]
      simp only [↓reduceIte, J, thm7Joint]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by ring
    · intro t _ ht
      rw [ite_eq_right]; intro heq
      apply ht
      refine Finset.mem_image.mpr ⟨t.2.1, Finset.mem_univ _, ?_⟩
      rcases t with ⟨q', w', u', x', xr', y', yr', v'⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩; rfl
  have hc3_dropV :
      cMI J (fun t => t.2.2.2.1) (fun t => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))
        (fun t => (t.2.2.1, t.2.2.2.2.1, t.1)) -
      cMI J (fun t => t.2.2.2.2.2.2.1) (fun t => t.2.2.2.2.2.2.2)
        (fun t => (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1)) ≤
      cMI J (fun t => t.2.2.2.1) (fun t => t.2.2.2.2.2.1)
        (fun t => (t.2.2.1, t.2.2.2.2.1, t.1)) := by
    have hpen := cMI_nonneg J (fun t => t.2.2.2.2.2.2.1) (fun t => t.2.2.2.2.2.2.2)
      (fun t => (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))
    rw [cMI_eq_cEnt_sub, cMI_eq_cEnt_sub, cMI_eq_cEnt_sub] at *
    have hch1 : cEnt J (fun t => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))
        (fun t => (t.2.2.1, t.2.2.2.2.1, t.1)) =
        cEnt J (fun t => t.2.2.2.2.2.1) (fun t => (t.2.2.1, t.2.2.2.2.1, t.1)) +
        cEnt J (fun t => t.2.2.2.2.2.2.2) (fun t => (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1)) := by
      rw [cEnt_congr_left J _ (fun t => (t.2.2.2.2.2.1, t.2.2.2.2.2.2.2)) _
        (fun _ _ => by simp only [Prod.mk.injEq]; tauto), cEnt_chain]
      congr 1
      exact cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have hch2 : cEnt J (fun t => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))
        (fun t => (t.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) =
        cEnt J (fun t => t.2.2.2.2.2.1) (fun t => (t.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.1))) +
        cEnt J (fun t => t.2.2.2.2.2.2.2) (fun t => (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1)) := by
      rw [cEnt_congr_left J _ (fun t => (t.2.2.2.2.2.1, t.2.2.2.2.2.2.2)) _
        (fun _ _ => by simp only [Prod.mk.injEq]; tauto), cEnt_chain]
      congr 1
      exact cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have hV_eq : cEnt J (fun t => t.2.2.2.2.2.2.2)
        (fun t => (t.2.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) =
        cEnt J (fun t => t.2.2.2.2.2.2.2)
        (fun t => (t.2.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) := by
      have h0 : cMI J (fun t => t.2.2.2.2.2.2.2) (fun t => (t.2.2.2.1, t.2.2.2.2.2.1))
          (fun t => (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1)) = 0 := hM_V
      rw [cMI_eq_cEnt_sub_left] at h0
      have hle1 : cEnt J (fun t => t.2.2.2.2.2.2.2)
          (fun t => ((t.2.2.2.1, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) ≤
          cEnt J (fun t => t.2.2.2.2.2.2.2)
          (fun t => (t.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) := by
        have hd := cEnt_le_cEnt_drop J (fun t => t.2.2.2.2.2.2.2) (fun t => t.2.2.2.1)
          (fun t => (t.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1)))
        have hr : cEnt J (fun t => t.2.2.2.2.2.2.2)
            (fun t => (t.2.2.2.1, (t.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1)))) =
            cEnt J (fun t => t.2.2.2.2.2.2.2)
            (fun t => ((t.2.2.2.1, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) :=
          cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
        linarith
      have hle2 := cEnt_le_cEnt_drop J (fun t => t.2.2.2.2.2.2.2) (fun t => t.2.2.2.2.2.1)
        (fun t => (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))
      have hr1 : cEnt J (fun t => t.2.2.2.2.2.2.2)
          (fun t => (t.2.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) =
          cEnt J (fun t => t.2.2.2.2.2.2.2)
          (fun t => (t.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) :=
        cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
      have hr2 : cEnt J (fun t => t.2.2.2.2.2.2.2)
          (fun t => (t.2.2.2.2.2.2.1, (t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1))) =
          cEnt J (fun t => t.2.2.2.2.2.2.2)
          (fun t => ((t.2.2.2.1, t.2.2.2.2.2.1), (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.1))) :=
        cEnt_congr_cond J _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
      linarith
    linarith
  -- Step 2: Realize the `(q, w, u, x, r, y, yr)` marginal of `J` via `baseLaw × Unif(Bool)` for `N`!
  let base : ProbDist (Fin kQ × Fin kW × Fin kU × (Bool × Bool) × Bool) :=
    { pmf := fun t => pQ.pmf t.1 * pW.trans t.1 t.2.1 * pU.trans (t.2.1, t.1) t.2.2.1 *
        pX.trans (t.2.2.1, t.1) t.2.2.2.1 * pXr.trans (t.2.1, t.1) t.2.2.2.2
      nonneg := fun t => by
        have := pQ.nonneg t.1; have := pW.nonneg t.1 t.2.1; have := pU.nonneg (t.2.1, t.1) t.2.2.1
        have := pX.nonneg (t.2.2.1, t.1) t.2.2.2.1; have := pXr.nonneg (t.2.1, t.1) t.2.2.2.2
        positivity
      sum_one := by
        simp only [Fintype.sum_prod_type, ← Finset.mul_sum, pXr.sum_one, mul_one, pX.sum_one,
          pU.sum_one, pW.sum_one]
        exact pQ.sum_one }
  let P_BN : ProbDist ((Fin kQ × Fin kW × Fin kU × (Bool × Bool) × Bool) × Bool) :=
    base.prod ProbDist.uniform
  let proj : (Fin kQ × Fin kW × Fin kU × (Bool × Bool) × Bool) × Bool →
      Fin kQ × Fin kW × Fin kU × (Bool × Bool) × Bool × (Fin 3 × Bool) × (Bool × Bool) :=
    fun ω => (ω.1.1, ω.1.2.1, ω.1.2.2.1, ω.1.2.2.2.1, ω.1.2.2.2.2,
      (boolSum ω.1.2.2.2.1.1 ω.1.2.2.2.2, xor ω.1.2.2.2.1.2 ω.2), (ω.1.2.2.2.1.1, ω.2))
  have hJ_marg : (J.map fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1,
      t.2.2.2.2.2.1, t.2.2.2.2.2.2.1)) = P_BN.map proj := by
    refine probDist_ext fun ⟨q, w, u, ⟨b, m⟩, r, ⟨y1, y2⟩, ⟨yr1, n⟩⟩ => ?_
    have hlhs : (J.map fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1,
          t.2.2.2.2.2.1, t.2.2.2.2.2.2.1)).pmf (q, w, u, (b, m), r, (y1, y2), (yr1, n)) =
        base.pmf (q, w, u, (b, m), r) *
          (if y1 = boolSum b r ∧ y2 = xor m n ∧ yr1 = b then (1 / 2 : ℝ) else 0) := by
      simp only [ProbDist.map]
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.image fun v : Fin kV => (q, w, u, (b, m), r, (y1, y2), (yr1, n), v)))]
      · rw [Finset.sum_image (fun v₁ _ v₂ _ h => by simpa using h)]
        simp only [↓reduceIte, J, thm7Joint, base, channelK]
        trans (pQ.pmf q * pW.trans q w * pU.trans (w, q) u * pX.trans (u, q) (b, m) *
            pXr.trans (w, q) r * (if y1 = boolSum b r ∧ y2 = xor m n ∧ yr1 = b then (1 / 2 : ℝ) else 0)) *
            ∑ v : Fin kV, pV.trans (u, r, (yr1, n), q) v
        · rw [Finset.mul_sum]
        · rw [pV.sum_one, mul_one]
      · intro t _ ht
        rw [ite_eq_right]; intro heq
        apply ht
        refine Finset.mem_image.mpr ⟨t.2.2.2.2.2.2.2, Finset.mem_univ _, ?_⟩
        rcases t with ⟨q', w', u', x', xr', y', yr', v'⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
    rw [hlhs]
    simp only [ProbDist.map]
    by_cases hcond : y1 = boolSum b r ∧ y2 = xor m n ∧ yr1 = b
    · rw [ite_eq_left hcond]
      symm
      rw [Finset.sum_eq_single ((q, w, u, (b, m), r), n)]
      · simp only [proj, hcond.1, hcond.2.1, hcond.2.2, ↓reduceIte, P_BN, ProbDist.prod,
          ProbDist.uniform, Fintype.card_bool, Nat.cast_ofNat]
      · intro ω _ hne
        rw [ite_eq_right]; intro heq
        apply hne
        rcases ω with ⟨⟨q', w', u', x', r'⟩, n'⟩
        simp only [proj, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, _, ⟨_, rfl⟩⟩; rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hcond, mul_zero]
      symm
      refine Finset.sum_eq_zero fun ω _ => ?_
      rw [ite_eq_right]; intro heq
      rcases ω with ⟨⟨q', w', u', ⟨b', m'⟩, r'⟩, n'⟩
      simp only [proj, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, ⟨hy1, hy2⟩, ⟨hyr1, rfl⟩⟩
      exact hcond ⟨hy1.symm, hy2.symm, hyr1.symm⟩
  -- Helper: adding `xor m n` or `n` (with `n ~ Unif(Bool)` independent of `base`) adds `1` to entropy!
  have hadd_xor {α : Type} [Fintype α]
      (f : (Fin kQ × Fin kW × Fin kU × (Bool × Bool) × Bool) → α)
      (g : (Fin kQ × Fin kW × Fin kU × (Bool × Bool) × Bool) → Bool) :
      shannonEntropy (P_BN.map fun ω => (f ω.1, xor (g ω.1) ω.2)) =
        shannonEntropy (base.map f) + 1 :=
    shannonEntropy_prod_xor_uniform base f g
  -- Translate the three remaining CMI terms from `J` to `P_BN`, then to `base`!
  have hc_pull {α₁ β₁ γ₁ : Type} [Fintype α₁] [Fintype β₁] [Fintype γ₁]
      (f : (Fin kQ × Fin kW × Fin kU × (Bool × Bool) × Bool × (Fin 3 × Bool) × (Bool × Bool)) → α₁)
      (g : (Fin kQ × Fin kW × Fin kU × (Bool × Bool) × Bool × (Fin 3 × Bool) × (Bool × Bool)) → β₁)
      (h : (Fin kQ × Fin kW × Fin kU × (Bool × Bool) × Bool × (Fin 3 × Bool) × (Bool × Bool)) → γ₁) :
      cMI J (fun t => f (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1))
            (fun t => g (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1))
            (fun t => h (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1)) =
      cMI P_BN (fun ω => f (proj ω)) (fun ω => g (proj ω)) (fun ω => h (proj ω)) := by
    unfold cMI
    have h1 : J.map (fun t => (f (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1),
        g (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1),
        h (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1))) =
        (J.map fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1)).map
          (fun s => (f s, g s, h s)) := by rw [map_comp_probDist]; rfl
    rw [h1, hJ_marg, map_comp_probDist]; rfl
  have hbase_only {α : Type} [Fintype α]
      (f : (Fin kQ × Fin kW × Fin kU × (Bool × Bool) × Bool) → α) :
      shannonEntropy (P_BN.map fun ω => f ω.1) = shannonEntropy (base.map f) :=
    shannonEntropy_prod_map_fst base ProbDist.uniform f
  -- Evaluate the 3 mutual informations on `base`:
  -- (a) `I(X; Y | U, R, Q) = H(B + R | U, R, Q) = H(B | U, R, Q)`
  have hI1 : cMI J (fun t => t.2.2.2.1) (fun t => t.2.2.2.2.2.1) (fun t => (t.2.2.1, t.2.2.2.2.1, t.1)) =
      cEnt base (fun t => t.2.2.2.1.1) (fun t => (t.2.2.1, t.2.2.2.2, t.1)) := by
    rw [hc_pull (fun s => s.2.2.2.1) (fun s => s.2.2.2.2.2.1) (fun s => (s.2.2.1, s.2.2.2.2.1, s.1))]
    rw [cMI_eq_cEnt_sub]; unfold cEnt
    have h1 : shannonEntropy (P_BN.map fun ω =>
        ((boolSum ω.1.2.2.2.1.1 ω.1.2.2.2.2, xor ω.1.2.2.2.1.2 ω.2),
         (ω.1.2.2.1, ω.1.2.2.2.2, ω.1.1))) =
        shannonEntropy (base.map fun t => (t.2.2.2.1.1, (t.2.2.1, t.2.2.2.2, t.1))) + 1 := by
      have heq : shannonEntropy (P_BN.map fun ω =>
          ((boolSum ω.1.2.2.2.1.1 ω.1.2.2.2.2, xor ω.1.2.2.2.1.2 ω.2),
           (ω.1.2.2.1, ω.1.2.2.2.2, ω.1.1))) =
          shannonEntropy (P_BN.map fun ω =>
          ((ω.1.2.2.2.1.1, (ω.1.2.2.1, ω.1.2.2.2.2, ω.1.1)), xor ω.1.2.2.2.1.2 ω.2)) :=
        shannonEntropy_map_eq_of_iff P_BN _ _ fun ω₁ ω₂ => by
          simp only [Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hs, hx⟩, hu, hr, hq⟩
            rw [hr] at hs; exact ⟨⟨boolSum_inj_left _ hs, hu, hr, hq⟩, hx⟩
          · rintro ⟨⟨hb, hu, hr, hq⟩, hx⟩
            exact ⟨⟨by rw [hb, hr], hx⟩, hu, hr, hq⟩
      rw [heq]
      exact hadd_xor (fun t => (t.2.2.2.1.1, (t.2.2.1, t.2.2.2.2, t.1))) (fun t => t.2.2.2.1.2)
    have h2 : shannonEntropy (P_BN.map fun ω => (ω.1.2.2.1, ω.1.2.2.2.2, ω.1.1)) =
        shannonEntropy (base.map fun t => (t.2.2.1, t.2.2.2.2, t.1)) :=
      hbase_only (fun t => (t.2.2.1, t.2.2.2.2, t.1))
    have h3 : shannonEntropy (P_BN.map fun ω =>
        ((boolSum ω.1.2.2.2.1.1 ω.1.2.2.2.2, xor ω.1.2.2.2.1.2 ω.2),
         (ω.1.2.2.2.1, (ω.1.2.2.1, ω.1.2.2.2.2, ω.1.1)))) =
        shannonEntropy (base.map fun t => (t.2.2.2.1, (t.2.2.1, t.2.2.2.2, t.1))) + 1 := by
      have heq : shannonEntropy (P_BN.map fun ω =>
          ((boolSum ω.1.2.2.2.1.1 ω.1.2.2.2.2, xor ω.1.2.2.2.1.2 ω.2),
           (ω.1.2.2.2.1, (ω.1.2.2.1, ω.1.2.2.2.2, ω.1.1)))) =
          shannonEntropy (P_BN.map fun ω =>
          ((ω.1.2.2.2.1, (ω.1.2.2.1, ω.1.2.2.2.2, ω.1.1)), xor ω.1.2.2.2.1.2 ω.2)) :=
        shannonEntropy_map_eq_of_iff P_BN _ _ fun ω₁ ω₂ => by
          simp only [Prod.mk.injEq]
          exact ⟨fun ⟨⟨_, hx⟩, h⟩ => ⟨h, hx⟩, fun ⟨⟨hx1, hu, hr, hq⟩, hx⟩ =>
            ⟨⟨by rw [congrArg Prod.fst hx1, hr], hx⟩, hx1, hu, hr, hq⟩⟩
      rw [heq]
      exact hadd_xor (fun t => (t.2.2.2.1, (t.2.2.1, t.2.2.2.2, t.1))) (fun t => t.2.2.2.1.2)
    have h4 : shannonEntropy (P_BN.map fun ω => (ω.1.2.2.2.1, (ω.1.2.2.1, ω.1.2.2.2.2, ω.1.1))) =
        shannonEntropy (base.map fun t => (t.2.2.2.1, (t.2.2.1, t.2.2.2.2, t.1))) :=
      hbase_only (fun t => (t.2.2.2.1, (t.2.2.1, t.2.2.2.2, t.1)))
    simp only [proj]; linarith
  -- (b) `I(U; Yr | W, R, Q) = H(B | W, R, Q) - H(B | U, W, R, Q)`.
  have hI2 : cMI J (fun t => t.2.2.1) (fun t => t.2.2.2.2.2.2.1) (fun t => (t.2.1, t.2.2.2.2.1, t.1)) =
      cEnt base (fun t => t.2.2.2.1.1) (fun t => (t.2.1, t.2.2.2.2, t.1)) -
      cEnt base (fun t => t.2.2.2.1.1) (fun t => (t.2.2.1, t.2.1, t.2.2.2.2, t.1)) := by
    rw [hc_pull (fun s => s.2.2.1) (fun s => s.2.2.2.2.2.2) (fun s => (s.2.1, s.2.2.2.2.1, s.1))]
    rw [cMI_eq_cEnt_sub]; unfold cEnt
    have h1 : shannonEntropy (P_BN.map fun ω =>
        ((ω.1.2.2.2.1.1, ω.2), (ω.1.2.1, ω.1.2.2.2.2, ω.1.1))) =
        shannonEntropy (base.map fun t => (t.2.2.2.1.1, (t.2.1, t.2.2.2.2, t.1))) + 1 := by
      have heq : shannonEntropy (P_BN.map fun ω =>
          ((ω.1.2.2.2.1.1, ω.2), (ω.1.2.1, ω.1.2.2.2.2, ω.1.1))) =
          shannonEntropy (P_BN.map fun ω =>
          ((ω.1.2.2.2.1.1, (ω.1.2.1, ω.1.2.2.2.2, ω.1.1)), xor false ω.2)) :=
        shannonEntropy_map_eq_of_iff P_BN _ _ fun _ _ => by simp only [Bool.false_xor, Prod.mk.injEq]; tauto
      rw [heq]
      exact hadd_xor (fun t => (t.2.2.2.1.1, (t.2.1, t.2.2.2.2, t.1))) (fun _ => false)
    have h2 : shannonEntropy (P_BN.map fun ω => (ω.1.2.1, ω.1.2.2.2.2, ω.1.1)) =
        shannonEntropy (base.map fun t => (t.2.1, t.2.2.2.2, t.1)) :=
      hbase_only (fun t => (t.2.1, t.2.2.2.2, t.1))
    have h3 : shannonEntropy (P_BN.map fun ω =>
        ((ω.1.2.2.2.1.1, ω.2), (ω.1.2.2.1, (ω.1.2.1, ω.1.2.2.2.2, ω.1.1)))) =
        shannonEntropy (base.map fun t => (t.2.2.2.1.1, (t.2.2.1, t.2.1, t.2.2.2.2, t.1))) + 1 := by
      have heq : shannonEntropy (P_BN.map fun ω =>
          ((ω.1.2.2.2.1.1, ω.2), (ω.1.2.2.1, (ω.1.2.1, ω.1.2.2.2.2, ω.1.1)))) =
          shannonEntropy (P_BN.map fun ω =>
          ((ω.1.2.2.2.1.1, (ω.1.2.2.1, ω.1.2.1, ω.1.2.2.2.2, ω.1.1)), xor false ω.2)) :=
        shannonEntropy_map_eq_of_iff P_BN _ _ fun _ _ => by simp only [Bool.false_xor, Prod.mk.injEq]; tauto
      rw [heq]
      exact hadd_xor (fun t => (t.2.2.2.1.1, (t.2.2.1, t.2.1, t.2.2.2.2, t.1))) (fun _ => false)
    have h4 : shannonEntropy (P_BN.map fun ω => (ω.1.2.2.1, (ω.1.2.1, ω.1.2.2.2.2, ω.1.1))) =
        shannonEntropy (base.map fun t => (t.2.2.1, t.2.1, t.2.2.2.2, t.1)) :=
      hbase_only (fun t => (t.2.2.1, t.2.1, t.2.2.2.2, t.1))
    simp only [proj]; linarith
  -- (c) `I(R; Y | W, Q) = H(B + R | W, Q) - H(B | W, R, Q)`.
  have hI3 : cMI J (fun t => t.2.2.2.2.1) (fun t => t.2.2.2.2.2.1) (fun t => (t.2.1, t.1)) =
      cEnt base (fun t => boolSum t.2.2.2.1.1 t.2.2.2.2) (fun t => (t.2.1, t.1)) -
      cEnt base (fun t => t.2.2.2.1.1) (fun t => (t.2.1, t.2.2.2.2, t.1)) := by
    rw [hc_pull (fun s => s.2.2.2.2.1) (fun s => s.2.2.2.2.2.1) (fun s => (s.2.1, s.1))]
    rw [cMI_eq_cEnt_sub]; unfold cEnt
    have h1 : shannonEntropy (P_BN.map fun ω =>
        ((boolSum ω.1.2.2.2.1.1 ω.1.2.2.2.2, xor ω.1.2.2.2.1.2 ω.2), (ω.1.2.1, ω.1.1))) =
        shannonEntropy (base.map fun t => (boolSum t.2.2.2.1.1 t.2.2.2.2, (t.2.1, t.1))) + 1 := by
      have heq : shannonEntropy (P_BN.map fun ω =>
          ((boolSum ω.1.2.2.2.1.1 ω.1.2.2.2.2, xor ω.1.2.2.2.1.2 ω.2), (ω.1.2.1, ω.1.1))) =
          shannonEntropy (P_BN.map fun ω =>
          ((boolSum ω.1.2.2.2.1.1 ω.1.2.2.2.2, (ω.1.2.1, ω.1.1)), xor ω.1.2.2.2.1.2 ω.2)) :=
        shannonEntropy_map_eq_of_iff P_BN _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
      rw [heq]
      exact hadd_xor (fun t => (boolSum t.2.2.2.1.1 t.2.2.2.2, (t.2.1, t.1))) (fun t => t.2.2.2.1.2)
    have h2 : shannonEntropy (P_BN.map fun ω => (ω.1.2.1, ω.1.1)) =
        shannonEntropy (base.map fun t => (t.2.1, t.1)) :=
      hbase_only (fun t => (t.2.1, t.1))
    have h3 : shannonEntropy (P_BN.map fun ω =>
        ((boolSum ω.1.2.2.2.1.1 ω.1.2.2.2.2, xor ω.1.2.2.2.1.2 ω.2), (ω.1.2.2.2.2, (ω.1.2.1, ω.1.1)))) =
        shannonEntropy (base.map fun t => (t.2.2.2.1.1, (t.2.1, t.2.2.2.2, t.1))) + 1 := by
      have heq : shannonEntropy (P_BN.map fun ω =>
          ((boolSum ω.1.2.2.2.1.1 ω.1.2.2.2.2, xor ω.1.2.2.2.1.2 ω.2), (ω.1.2.2.2.2, (ω.1.2.1, ω.1.1)))) =
          shannonEntropy (P_BN.map fun ω =>
          ((ω.1.2.2.2.1.1, (ω.1.2.1, ω.1.2.2.2.2, ω.1.1)), xor ω.1.2.2.2.1.2 ω.2)) :=
        shannonEntropy_map_eq_of_iff P_BN _ _ fun ω₁ ω₂ => by
          simp only [Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hs, hx⟩, hr, hw, hq⟩
            rw [hr] at hs; exact ⟨⟨boolSum_inj_left _ hs, hw, hr, hq⟩, hx⟩
          · rintro ⟨⟨hb, hw, hr, hq⟩, hx⟩
            exact ⟨⟨by rw [hb, hr], hx⟩, hr, hw, hq⟩
      rw [heq]
      exact hadd_xor (fun t => (t.2.2.2.1.1, (t.2.1, t.2.2.2.2, t.1))) (fun t => t.2.2.2.1.2)
    have h4 : shannonEntropy (P_BN.map fun ω => (ω.1.2.2.2.2, (ω.1.2.1, ω.1.1))) =
        shannonEntropy (base.map fun t => (t.2.1, t.2.2.2.2, t.1)) := by
      rw [← hbase_only (fun t => (t.2.1, t.2.2.2.2, t.1))]
      exact shannonEntropy_map_eq_of_iff P_BN _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    simp only [proj]; linarith
  -- (d) `B ⊥ W | (U, R, Q)` so `H(B | U, W, R, Q) = H(B | U, R, Q)`.
  have hB_W_indep : condMutualInfo (base.map fun t => (t.2.2.2.1.1, t.2.1, (t.2.2.1, t.2.2.2.2, t.1))) = 0 := by
    refine condMutualInfo_eq_zero_of_factor _
      (fun b urq => ∑ m : Bool, pX.trans (urq.1, urq.2.2) (b, m))
      (fun w urq => pQ.pmf urq.2.2 * pW.trans urq.2.2 w * pU.trans (w, urq.2.2) urq.1 * pXr.trans (w, urq.2.2) urq.2.1)
      (fun b urq => Finset.sum_nonneg fun m _ => pX.nonneg _ _)
      (fun w urq => by
        have := pQ.nonneg urq.2.2; have := pW.nonneg urq.2.2 w
        have := pU.nonneg (w, urq.2.2) urq.1; have := pXr.nonneg (w, urq.2.2) urq.2.1; positivity) ?_
    intro b w ⟨u, xr, q⟩
    simp only [ProbDist.map]
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image fun m : Bool => (q, w, u, (b, m), xr)))]
    · rw [Finset.sum_image (fun m₁ _ m₂ _ h => by simpa using h)]
      simp only [↓reduceIte, base, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
    · intro t _ ht
      rw [ite_eq_right]; intro heq
      apply ht
      refine Finset.mem_image.mpr ⟨t.2.2.2.1.2, Finset.mem_univ _, ?_⟩
      rcases t with ⟨q', w', u', ⟨b', m'⟩, xr'⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl
  have hHB_eq : cEnt base (fun t => t.2.2.2.1.1) (fun t => (t.2.2.1, t.2.1, t.2.2.2.2, t.1)) =
      cEnt base (fun t => t.2.2.2.1.1) (fun t => (t.2.2.1, t.2.2.2.2, t.1)) := by
    have h0 : cMI base (fun t => t.2.2.2.1.1) (fun t => t.2.1) (fun t => (t.2.2.1, t.2.2.2.2, t.1)) = 0 :=
      hB_W_indep
    rw [cMI_eq_cEnt_sub_left] at h0
    have hre : cEnt base (fun t => t.2.2.2.1.1) (fun t => (t.2.1, (t.2.2.1, t.2.2.2.2, t.1))) =
        cEnt base (fun t => t.2.2.2.1.1) (fun t => (t.2.2.1, t.2.1, t.2.2.2.2, t.1)) :=
      cEnt_congr_cond base _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    linarith
  -- Combine: `c₃ ≤ H(B + R | W, Q)`!
  have hc3_le_sum : cMI J (fun t => t.2.2.2.1) (fun t => (t.2.2.2.2.2.2.2, t.2.2.2.2.2.1))
        (fun t => (t.2.2.1, t.2.2.2.2.1, t.1)) +
      cMI J (fun t => t.2.2.1) (fun t => t.2.2.2.2.2.2.1) (fun t => (t.2.1, t.2.2.2.2.1, t.1)) +
      cMI J (fun t => t.2.2.2.2.1) (fun t => t.2.2.2.2.2.1) (fun t => (t.2.1, t.1)) -
      cMI J (fun t => t.2.2.2.2.2.2.1) (fun t => t.2.2.2.2.2.2.2)
        (fun t => (t.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.1)) ≤
      cEnt base (fun t => boolSum t.2.2.2.1.1 t.2.2.2.2) (fun t => (t.2.1, t.1)) := by
    linarith [hc3_dropV, hI1, hI2, hI3, hHB_eq]
  -- Step 3: Evaluate `H(B + R | W, Q) = ∑ (w, q), P(w, q) H(Bern(p_{w,q}) + Bern(q_{w,q})) ≤ 3 / 2`!
  let pB_wq (wq : Fin kW × Fin kQ) : ℝ :=
    ∑ u : Fin kU, pU.trans wq u * ∑ m : Bool, pX.trans (u, wq.2) (true, m)
  let qR_wq (wq : Fin kW × Fin kQ) : ℝ := pXr.trans wq true
  have hpB_01 : ∀ wq, 0 ≤ pB_wq wq ∧ pB_wq wq ≤ 1 := by
    intro wq
    refine ⟨Finset.sum_nonneg fun u _ => mul_nonneg (pU.nonneg _ _)
      (Finset.sum_nonneg fun m _ => pX.nonneg _ _), ?_⟩
    calc pB_wq wq ≤ ∑ u : Fin kU, pU.trans wq u * (∑ x : Bool × Bool, pX.trans (u, wq.2) x) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (by
            rw [Fintype.sum_prod_type]
            have h2 : ∑ b : Bool, ∑ m : Bool, pX.trans (u, wq.2) (b, m) =
                (∑ m : Bool, pX.trans (u, wq.2) (true, m)) +
                (∑ m : Bool, pX.trans (u, wq.2) (false, m)) := Fintype.sum_bool _
            rw [h2]
            linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) => pX.nonneg (u, wq.2) (false, m)])
            (pU.nonneg _ _)
      _ = 1 := by simp [pX.sum_one, pU.sum_one]
  have hqR_01 : ∀ wq, 0 ≤ qR_wq wq ∧ qR_wq wq ≤ 1 := fun wq =>
    ⟨pXr.nonneg _ _, by
      have hs := pXr.sum_one wq; rw [Fintype.sum_bool] at hs
      linarith [pXr.nonneg wq false]⟩
  let K_sum : DMC (Fin kW × Fin kQ) (Fin 3) :=
    ⟨fun wq y => match y with
      | ⟨0, _⟩ => (1 - pB_wq wq) * (1 - qR_wq wq)
      | ⟨1, _⟩ => pB_wq wq * (1 - qR_wq wq) + (1 - pB_wq wq) * qR_wq wq
      | ⟨2, _⟩ => pB_wq wq * qR_wq wq,
     fun wq y => by
       have hp := hpB_01 wq; have hq := hqR_01 wq
       fin_cases y <;> dsimp <;> nlinarith,
     fun wq => by rw [Fin.sum_univ_three]; dsimp; ring⟩
  have hK_sum : ∀ wq y,
      (base.map fun t => ((t.2.1, t.1), boolSum t.2.2.2.1.1 t.2.2.2.2)).pmf (wq, y) =
      (base.map fun t => (t.2.1, t.1)).pmf wq * K_sum.trans wq y := by
    intro ⟨w, q⟩ y
    have hmarg : (base.map fun t => (t.2.1, t.1)).pmf (w, q) = pQ.pmf q * pW.trans q w := by
      simp only [ProbDist.map, base]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
        · simp only [↓reduceIte]
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, pXr.sum_one, mul_one]
          have hX1 : ∀ u : Fin kU, ∑ x : Bool × Bool, pQ.pmf q * pW.trans q w * pU.trans (w, q) u *
              pX.trans (u, q) x = pQ.pmf q * pW.trans q w * pU.trans (w, q) u := fun u => by
            rw [← Finset.mul_sum, pX.sum_one, mul_one]
          have hU1 : ∑ u : Fin kU, ∑ b : Bool, ∑ m : Bool,
              pQ.pmf q * pW.trans q w * pU.trans (w, q) u * pX.trans (u, q) (b, m) =
              ∑ u : Fin kU, pQ.pmf q * pW.trans q w * pU.trans (w, q) u :=
            Finset.sum_congr rfl fun u _ =>
              (Fintype.sum_prod_type (fun x : Bool × Bool =>
                pQ.pmf q * pW.trans q w * pU.trans (w, q) u * pX.trans (u, q) x)).symm.trans (hX1 u)
          rw [hU1, ← Finset.mul_sum, pU.sum_one, mul_one]
        · intro w' _ hw'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hw']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro q' _ hq'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hq']
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1pB : 1 - pB_wq (w, q) =
        ∑ u : Fin kU, pU.trans (w, q) u * ∑ m : Bool, pX.trans (u, q) (false, m) := by
      have htot : ∑ u : Fin kU, pU.trans (w, q) u *
          ((∑ m : Bool, pX.trans (u, q) (true, m)) + ∑ m : Bool, pX.trans (u, q) (false, m)) = 1 := by
        trans ∑ u : Fin kU, pU.trans (w, q) u * (∑ x : Bool × Bool, pX.trans (u, q) x)
        · refine Finset.sum_congr rfl fun u _ => ?_
          congr 1; rw [Fintype.sum_prod_type]
          exact (Fintype.sum_bool (fun b : Bool => ∑ m : Bool, pX.trans (u, q) (b, m))).symm
        · simp [pX.sum_one, pU.sum_one]
      simp_rw [mul_add, Finset.sum_add_distrib] at htot
      dsimp only [pB_wq]; linarith
    have h1qR : 1 - qR_wq (w, q) = pXr.trans (w, q) false := by
      have hs := pXr.sum_one (w, q); rw [Fintype.sum_bool] at hs
      dsimp only [qR_wq]; linarith
    rw [hmarg]
    simp only [ProbDist.map, base, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single w]
      · simp only [Prod.mk.injEq, true_and]
        have hstep : ∀ (c : Fin 3),
            (∑ u : Fin kU, ∑ b : Bool, ∑ m : Bool, ∑ r : Bool,
              if boolSum b r = c then
                pQ.pmf q * pW.trans q w * pU.trans (w, q) u * pX.trans (u, q) (b, m) * pXr.trans (w, q) r
              else 0) =
            pQ.pmf q * pW.trans q w *
              ∑ b : Bool, ∑ r : Bool,
                if boolSum b r = c then
                  (∑ u : Fin kU, pU.trans (w, q) u * ∑ m : Bool, pX.trans (u, q) (b, m)) * pXr.trans (w, q) r
                else 0 := by
          intro c
          have h1 : ∀ u : Fin kU, (∑ b : Bool, ∑ m : Bool, ∑ r : Bool,
              if boolSum b r = c then
                pQ.pmf q * pW.trans q w * pU.trans (w, q) u * pX.trans (u, q) (b, m) * pXr.trans (w, q) r
              else 0) =
              pQ.pmf q * pW.trans q w *
                ∑ b : Bool, ∑ r : Bool,
                  if boolSum b r = c then
                    (pU.trans (w, q) u * ∑ m : Bool, pX.trans (u, q) (b, m)) * pXr.trans (w, q) r
                  else 0 := by
            intro u
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hbr : boolSum b r = c
            · simp only [hbr, ↓reduceIte]
              rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => by ring
            · simp [hbr]
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hbr : boolSum b r = c
          · simp only [hbr, ↓reduceIte, Finset.sum_mul]
          · simp [hbr]
        rw [hstep y]
        congr 1
        rw [Fintype.sum_bool]
        simp_rw [Fintype.sum_bool]
        fin_cases y <;>
          simp only [K_sum, h1pB, h1qR, pB_wq, qR_wq, boolSum, Fin.mk.injEq] <;>
          norm_num
      · intro w' _ hw'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hw']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro q' _ hq'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hq']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hH_wq : cEnt base (fun t => boolSum t.2.2.2.1.1 t.2.2.2.2) (fun t => (t.2.1, t.1)) ≤ 3 / 2 := by
    have hsw : cEnt base (fun t => boolSum t.2.2.2.1.1 t.2.2.2.2) (fun t => (t.2.1, t.1)) =
        shannonEntropy (base.map fun t => ((t.2.1, t.1), boolSum t.2.2.2.1.1 t.2.2.2.2)) -
          shannonEntropy (base.map fun t => (t.2.1, t.1)) := by
      unfold cEnt; congr 1
      exact shannonEntropy_map_eq_of_iff base _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    rw [hsw, shannonEntropy_pair_sub_fst_of_kernel base (fun t => (t.2.1, t.1))
      (fun t => boolSum t.2.2.2.1.1 t.2.2.2.2) K_sum hK_sum]
    calc ∑ wq : Fin kW × Fin kQ, (base.map fun t => (t.2.1, t.1)).pmf wq *
          shannonEntropy ⟨K_sum.trans wq, K_sum.nonneg wq, K_sum.sum_one wq⟩
      _ ≤ ∑ wq : Fin kW × Fin kQ, (base.map fun t => (t.2.1, t.1)).pmf wq * (3 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun wq _ => mul_le_mul_of_nonneg_left ?_ ((base.map _).nonneg wq)
          unfold shannonEntropy
          rw [Fin.sum_univ_three]
          have hp := hpB_01 wq; have hq := hqR_01 wq
          have hb := indep_bernoulli_sum_entropy_le hp.1 hp.2 hq.1 hq.2
          have h1 := InfoTheory.Known.binaryEntropy_le_one hp.1 hp.2
          have h2 := InfoTheory.Known.binaryEntropy_le_one hq.1 hq.2
          dsimp only [K_sum]; linarith
      _ = 3 / 2 := by rw [← Finset.sum_mul, (base.map _).sum_one, one_mul]
  change cMI J _ _ _ + cMI J _ _ _ + cMI J _ _ _ - cMI J _ _ _ ≤ 3 / 2
  linarith

/-! ### 3. Multi-Letter Converse on `channelK` -/

/-- For any blocklength-`n` relay code `(enc, relay)` on `channelK`, let `Ω = Fin M × (Fin n → Bool)`
    carry the uniform product distribution of message `W` and independent mask noise `N^n`.
    Then the induced joint law of `(W, (Y^n, Y_r^n))` equals `relayCodeJoint channelK n M hM enc relay`. -/
private lemma channelK_codeJoint_eq_map (n M : ℕ) (hM : 0 < M)
    (enc : Fin M → Fin n → Bool × Bool)
    (relay : ∀ i : Fin n, (Fin i.1 → Bool × Bool) → Bool) :
    letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    let P : ProbDist (Fin M × (Fin n → Bool)) := ProbDist.uniform.prod ProbDist.uniform
    let B (m : Fin M) (i : Fin n) : Bool := (enc m i).1
    let M_in (m : Fin M) (i : Fin n) : Bool := (enc m i).2
    let R (ω : Fin M × (Fin n → Bool)) (i : Fin n) : Bool :=
      relay i (fun j => (B ω.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩, ω.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩))
    let out (ω : Fin M × (Fin n → Bool)) : Fin M × (Fin n → (Fin 3 × Bool) × (Bool × Bool)) :=
      (ω.1, fun i => ((boolSum (B ω.1 i) (R ω i), xor (M_in ω.1 i) (ω.2 i)), (B ω.1 i, ω.2 i)))
    P.map out = relayCodeJoint channelK n M hM enc relay := by
  classical
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  intro P B M_in R out
  refine probDist_ext fun ⟨m, w⟩ => ?_
  let noise : Fin n → Bool := fun i => (w i).2.2
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by
    simp
  have hP_pmf : ∀ ω : Fin M × (Fin n → Bool), P.pmf ω = ((1 : ℝ) / (M : ℝ)) * (1 / 2 : ℝ) ^ n := by
    intro ω
    simp only [P, ProbDist.prod, ProbDist.uniform, Fintype.card_fin, hcard, one_div_pow]
  simp only [ProbDist.map, relayCodeJoint, relayTransSeq, channelK]
  by_cases hcond : ∀ i : Fin n,
      (w i).1.1 = boolSum (B m i) (relay i (fun j => (w ⟨j.1, Nat.lt_trans j.2 i.2⟩).2)) ∧
      (w i).1.2 = xor (M_in m i) (w i).2.2 ∧
      (w i).2.1 = B m i
  · -- Unique preimage `(m, noise)`.
    have hR_eq : ∀ i : Fin n, R (m, noise) i = relay i (fun j => (w ⟨j.1, Nat.lt_trans j.2 i.2⟩).2) := by
      intro i
      dsimp only [R, noise]
      congr 1
      funext j
      exact Prod.ext (hcond ⟨j.1, Nat.lt_trans j.2 i.2⟩).2.2.symm rfl
    have hout_eq : out (m, noise) = (m, w) := by
      refine Prod.ext rfl (funext fun i => ?_)
      have hi := hcond i
      have hRi := hR_eq i
      rcases w i with ⟨⟨y1, y2⟩, ⟨yr1, n'⟩⟩
      dsimp only [out, noise] at hi hRi ⊢
      rw [hRi, ← hi.1, ← hi.2.1, ← hi.2.2]
    rw [Finset.sum_eq_single (m, noise)]
    · rw [ite_eq_left hout_eq, hP_pmf]
      congr 1
      trans ∏ _ : Fin n, (1 / 2 : ℝ)
      · simp
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hi := hcond i
        exact (ite_eq_left hi).symm
    · intro ω _ hne
      have : out ω ≠ (m, w) := fun h => by
        apply hne
        have hm : ω.1 = m := congrArg Prod.fst h
        have hw : (out ω).2 = w := congrArg Prod.snd h
        refine Prod.ext hm (funext fun i => ?_)
        have := congrFun hw i
        exact congrArg (fun p => p.2.2) this
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- No preimage, and the product has a zero factor.
    push Not at hcond
    obtain ⟨i₀, hi₀⟩ := hcond
    have hlhs : (P.map out).pmf (m, w) = 0 := by
      simp only [ProbDist.map]
      refine Finset.sum_eq_zero fun ω _ => ?_
      have : out ω ≠ (m, w) := fun h => by
        have hm : ω.1 = m := congrArg Prod.fst h
        subst hm
        have hw : ∀ i, (out (ω.1, ω.2)).2 i = w i := fun i => congrFun (congrArg Prod.snd h) i
        have hyr : ∀ i, (B ω.1 i, ω.2 i) = (w i).2 := fun i => congrArg Prod.snd (hw i)
        have hR0 : R (ω.1, ω.2) i₀ = relay i₀ (fun j => (w ⟨j.1, Nat.lt_trans j.2 i₀.2⟩).2) := by
          dsimp only [R]; congr 1; funext j; exact hyr ⟨j.1, Nat.lt_trans j.2 i₀.2⟩
        have hy0 := congrArg Prod.fst (hw i₀)
        have h1 : (w i₀).1.1 = boolSum (B ω.1 i₀) (relay i₀ (fun j => (w ⟨j.1, Nat.lt_trans j.2 i₀.2⟩).2)) := by
          rw [← hR0]; exact (congrArg Prod.fst hy0).symm
        have h2 : (w i₀).1.2 = xor (M_in ω.1 i₀) (w i₀).2.2 := by
          have hn0 : ω.2 i₀ = (w i₀).2.2 := congrArg Prod.snd (hyr i₀)
          rw [← hn0]; exact (congrArg Prod.snd hy0).symm
        have h3 : (w i₀).2.1 = B ω.1 i₀ := (congrArg Prod.fst (hyr i₀)).symm
        exact hi₀ h1 h2 h3
      simp [this]
    have hrhs : ∏ i : Fin n,
        (if (w i).1.1 = boolSum (enc m i).1 (relay i (fun j => (w ⟨j.1, Nat.lt_trans j.2 i.2⟩).2)) ∧
            (w i).1.2 = xor (enc m i).2 (w i).2.2 ∧ (w i).2.1 = (enc m i).1
         then (1 / 2 : ℝ) else 0) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      have hnot : ¬ ((w i₀).1.1 = boolSum (enc m i₀).1 (relay i₀ (fun j => (w ⟨j.1, Nat.lt_trans j.2 i₀.2⟩).2)) ∧
          (w i₀).1.2 = xor (enc m i₀).2 (w i₀).2.2 ∧ (w i₀).2.1 = (enc m i₀).1) := fun ⟨h1, h2, h3⟩ =>
        hi₀ h1 h2 h3
      simp [hnot]
    simp only [ProbDist.map] at hlhs
    rw [hlhs, hrhs, mul_zero]

/-- Chain rule for Shannon entropy of a sequence `X : Ω → (Fin n → α)`:
    `H(X) = ∑ i : Fin n, H(X_i | X_{<i})`. -/
lemma shannonEntropy_seq_chain {Ω α : Type*} [Fintype Ω] [Fintype α]
    (P : ProbDist Ω) :
    ∀ (n : ℕ) (X : Ω → Fin n → α),
      shannonEntropy (P.map X) =
        ∑ i : Fin n, cEnt P (fun ω => X ω i) (fun ω (j : Fin i.1) => X ω ⟨j.1, Nat.lt_trans j.2 i.2⟩)
  | 0, X => by
    have h0 : shannonEntropy (P.map X) = 0 := by
      have hle := shannonEntropy_le_log2_card (P.map X)
      have hge := shannonEntropy_nonneg (P.map X)
      simp [log2] at hle
      linarith
    simp [h0]
  | n + 1, X => by
    rw [Fin.sum_univ_castSucc]
    let Xinit : Ω → Fin n → α := fun ω i => X ω i.castSucc
    have ih := shannonEntropy_seq_chain P n Xinit
    have hsplit : shannonEntropy (P.map X) =
        shannonEntropy (P.map Xinit) + cEnt P (fun ω => X ω (Fin.last n)) Xinit := by
      unfold cEnt
      have heq : shannonEntropy (P.map X) =
          shannonEntropy (P.map fun ω => (X ω (Fin.last n), Xinit ω)) := by
        refine shannonEntropy_map_eq_of_iff P _ _ fun ω₁ ω₂ => ?_
        constructor
        · intro h; exact Prod.ext (congrFun h (Fin.last n)) (funext fun i => congrFun h i.castSucc)
        · intro h
          have hlast := (Prod.mk.inj h).1
          have hinit := (Prod.mk.inj h).2
          funext i
          refine Fin.lastCases hlast (fun j => congrFun hinit j) i
      linarith
    rw [hsplit, ih]
    congr 1

/-- Subadditivity for a sequence `X : Ω → (Fin n → α)`: `H(X) ≤ ∑ i, H(X_i)`. -/
lemma shannonEntropy_seq_le_sum {Ω α : Type*} [Fintype Ω] [Fintype α]
    (P : ProbDist Ω) (n : ℕ) (X : Ω → Fin n → α) :
    shannonEntropy (P.map X) ≤ ∑ i : Fin n, shannonEntropy (P.map fun ω => X ω i) := by
  rw [shannonEntropy_seq_chain P n X]
  exact Finset.sum_le_sum fun i _ => cEnt_le_shannonEntropy P _ _

/-- Conditional chain rule for a sequence `R : Ω → (Fin n → α)` given `Z : Ω → β`:
    `H(R | Z) = ∑ i : Fin n, H(R_i | Z, R_{<i})`. -/
lemma cEnt_seq_chain {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (P : ProbDist Ω) (Z : Ω → β) :
    ∀ (n : ℕ) (R : Ω → Fin n → α),
      cEnt P R Z =
        ∑ i : Fin n, cEnt P (fun ω => R ω i)
          (fun ω => (Z ω, fun (j : Fin i.1) => R ω ⟨j.1, Nat.lt_trans j.2 i.2⟩))
  | 0, R => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact shannonEntropy_pair_sub_of_determined P R Z fun _ _ _ => funext fun i => Fin.elim0 i
  | n + 1, R => by
    rw [Fin.sum_univ_castSucc]
    let Rinit : Ω → Fin n → α := fun ω i => R ω i.castSucc
    have ih := cEnt_seq_chain P Z n Rinit
    have hsplit : cEnt P R Z =
        cEnt P Rinit Z + cEnt P (fun ω => R ω (Fin.last n)) (fun ω => (Z ω, Rinit ω)) := by
      have h1 : cEnt P R Z = cEnt P (fun ω => (Rinit ω, R ω (Fin.last n))) Z := by
        refine cEnt_congr_left P _ _ Z fun ω₁ ω₂ => ?_
        constructor
        · intro h; exact Prod.ext (funext fun i => congrFun h i.castSucc) (congrFun h (Fin.last n))
        · intro h
          have hi := (Prod.mk.inj h).1
          have hl := (Prod.mk.inj h).2
          funext i; exact Fin.lastCases hl (fun j => congrFun hi j) i
      rw [h1, cEnt_chain]
      congr 1
      exact cEnt_congr_cond P _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    rw [hsplit, ih]
    congr 1

/-- **Multi-letter converse core on `channelK`**: for any `n > 0` and any `(n, M)` relay code
    `(enc, relay)` on `channelK`, the mutual information `I(W; Y^n)` satisfies BOTH:
    1. `I(W; Y^n) ≤ ∑ i, H(B_i + R_i)`
    2. `I(W; Y^n) ≤ ∑ i, (H(B_i | B_{<i}) + H(R_i | B_{<i}))`
    and `B_i ⊥ R_i | B_{<i}` for every `i`. -/
lemma channelK_multiletter_bounds (n M : ℕ) (hM : 0 < M)
    (enc : Fin M → Fin n → Bool × Bool)
    (relay : ∀ i : Fin n, (Fin i.1 → Bool × Bool) → Bool) :
    letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    let P : ProbDist (Fin M × (Fin n → Bool)) := ProbDist.uniform.prod ProbDist.uniform
    let B (ω : Fin M × (Fin n → Bool)) (i : Fin n) : Bool := (enc ω.1 i).1
    let R (ω : Fin M × (Fin n → Bool)) (i : Fin n) : Bool :=
      relay i (fun j => (B ω ⟨j.1, Nat.lt_trans j.2 i.2⟩, ω.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩))
    let Bpre (i : Fin n) (ω : Fin M × (Fin n → Bool)) : Fin i.1 → Bool :=
      fun j => B ω ⟨j.1, Nat.lt_trans j.2 i.2⟩
    let I := mutualInfo ((relayCodeJoint channelK n M hM enc relay).map fun mw => (mw.1, fun i => (mw.2 i).1))
    I ≤ (∑ i : Fin n, shannonEntropy (P.map fun ω => boolSum (B ω i) (R ω i))) ∧
    I ≤ (∑ i : Fin n, (cEnt P (fun ω => B ω i) (Bpre i) + cEnt P (fun ω => R ω i) (Bpre i))) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  intro P B R Bpre I
  let M_in (ω : Fin M × (Fin n → Bool)) (i : Fin n) : Bool := (enc ω.1 i).2
  let Y₁ (ω : Fin M × (Fin n → Bool)) (i : Fin n) : Fin 3 := boolSum (B ω i) (R ω i)
  let Y₂ (ω : Fin M × (Fin n → Bool)) (i : Fin n) : Bool := xor (M_in ω i) (ω.2 i)
  let Y (ω : Fin M × (Fin n → Bool)) (i : Fin n) : Fin 3 × Bool := (Y₁ ω i, Y₂ ω i)
  -- Express `I` on the canonical sample space `P`.
  have hI_eq : I = mutualInfo (P.map fun ω => (ω.1, Y ω)) := by
    dsimp only [I]
    rw [← channelK_codeJoint_eq_map n M hM enc relay, map_comp_probDist]
    rfl
  rw [hI_eq, mutualInfo_eq_shannonEntropy_sub_cEnt]
  -- Compute `cEnt P Y Prod.fst = H(W, Y) - H(W) = H(W, N) - H(W) = H(N) = n`.
  have hWY_inj : Function.Injective (fun ω : Fin M × (Fin n → Bool) => (Y ω, ω.1)) := by
    intro ω₁ ω₂ h
    have hm : ω₁.1 = ω₂.1 := (Prod.mk.inj h).2
    have hY : Y ω₁ = Y ω₂ := (Prod.mk.inj h).1
    refine Prod.ext hm (funext fun i => ?_)
    have h2 : xor (M_in ω₁ i) (ω₁.2 i) = xor (M_in ω₂ i) (ω₂.2 i) :=
      congrArg Prod.snd (congrFun hY i)
    have hM_eq : M_in ω₁ i = M_in ω₂ i := by simp [M_in, hm]
    rw [hM_eq] at h2
    exact xor_inj_right _ _ _ h2
  have hH_N : shannonEntropy (ProbDist.uniform (α := Fin n → Bool)) = (n : ℝ) := by
    rw [(shannonEntropy_eq_log2_card_iff (ProbDist.uniform (α := Fin n → Bool))).mpr rfl]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    unfold log2
    rw [Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have hH_W : shannonEntropy (P.map Prod.fst) = shannonEntropy (ProbDist.uniform (α := Fin M)) := by
    have hfst : P.map Prod.fst = ProbDist.uniform := by
      classical
      refine probDist_ext fun m => ?_
      simp only [ProbDist.map, P, ProbDist.prod, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single m]
      · simp [← Finset.mul_sum, ProbDist.sum_one]
      · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfst]
  have hcEnt_Y_W : cEnt P Y Prod.fst = (n : ℝ) := by
    unfold cEnt
    rw [shannonEntropy_map_injective P hWY_inj, hH_W, shannonEntropy_prod, hH_N]
    ring
  rw [hcEnt_Y_W]
  have hHY2 : shannonEntropy (P.map Y₂) ≤ (n : ℝ) := by
    have hle := shannonEntropy_le_log2_card (P.map Y₂)
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hle
    have hlog : log2 ((2 : ℝ) ^ n) = (n : ℝ) := by
      unfold log2; rw [Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
    linarith
  constructor
  · -- Bound 1: `H(Y) - n ≤ H(Y₁) ≤ ∑ i, H(Y₁ i)`.
    have hHY_split : shannonEntropy (P.map Y) ≤
        shannonEntropy (P.map Y₁) + shannonEntropy (P.map Y₂) := by
      have heq : shannonEntropy (P.map Y) = shannonEntropy (P.map fun ω => (Y₁ ω, Y₂ ω)) :=
        shannonEntropy_map_eq_of_iff P _ _ fun ω₁ ω₂ => by
          constructor
          · intro h; exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun h i))
              (funext fun i => congrArg Prod.snd (congrFun h i))
          · intro h
            have h1 := (Prod.mk.inj h).1
            have h2 := (Prod.mk.inj h).2
            funext i; exact Prod.ext (congrFun h1 i) (congrFun h2 i)
      rw [heq]
      have hsub := shannonEntropy_subadd (P.map fun ω => (Y₁ ω, Y₂ ω))
      have hf : (P.map fun ω => (Y₁ ω, Y₂ ω)).fst = P.map Y₁ := by
        classical
        refine probDist_ext fun a => ?_
        simp only [ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (Y₂ ω)]
        · simp
        · intro b _ hb; simp [Prod.mk.injEq, Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs : (P.map fun ω => (Y₁ ω, Y₂ ω)).snd = P.map Y₂ := by
        classical
        refine probDist_ext fun b => ?_
        simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (Y₁ ω)]
        · simp
        · intro a _ ha; simp [Prod.mk.injEq, Ne.symm ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hf, hs] at hsub; exact hsub
    have hsum := shannonEntropy_seq_le_sum P n Y₁
    linarith
  · -- Bound 2: `H(Y) - n ≤ H(B, Y) - n = H(B, R, Y₂) - n ≤ H(B, R) = H(B) + H(R | B)`.
    have h1 : shannonEntropy (P.map Y) ≤ shannonEntropy (P.map fun ω => (B ω, Y ω)) :=
      shannonEntropy_le_of_determined P Y (fun ω => (B ω, Y ω)) fun _ _ h => (Prod.mk.inj h).2
    have h2 : shannonEntropy (P.map fun ω => (B ω, Y ω)) =
        shannonEntropy (P.map fun ω => ((B ω, R ω), Y₂ ω)) := by
      refine shannonEntropy_map_eq_of_iff P _ _ fun ω₁ ω₂ => ?_
      constructor
      · rintro h
        have hB : B ω₁ = B ω₂ := (Prod.mk.inj h).1
        have hY : Y ω₁ = Y ω₂ := (Prod.mk.inj h).2
        refine Prod.ext (Prod.ext hB (funext fun i => ?_)) (funext fun i => congrArg Prod.snd (congrFun hY i))
        have hsum : boolSum (B ω₁ i) (R ω₁ i) = boolSum (B ω₂ i) (R ω₂ i) :=
          congrArg Prod.fst (congrFun hY i)
        rw [congrFun hB i] at hsum
        exact boolSum_inj_right _ hsum
      · rintro h
        have hB : B ω₁ = B ω₂ := (Prod.mk.inj (Prod.mk.inj h).1).1
        have hR : R ω₁ = R ω₂ := (Prod.mk.inj (Prod.mk.inj h).1).2
        have hY2 : Y₂ ω₁ = Y₂ ω₂ := (Prod.mk.inj h).2
        refine Prod.ext hB (funext fun i => Prod.ext ?_ (congrFun hY2 i))
        dsimp only [Y, Y₁]
        rw [congrFun hB i, congrFun hR i]
    have h3 : shannonEntropy (P.map fun ω => ((B ω, R ω), Y₂ ω)) ≤
        shannonEntropy (P.map fun ω => (B ω, R ω)) + shannonEntropy (P.map Y₂) := by
      have hsub := shannonEntropy_subadd (P.map fun ω => ((B ω, R ω), Y₂ ω))
      have hf : (P.map fun ω => ((B ω, R ω), Y₂ ω)).fst = P.map fun ω => (B ω, R ω) := by
        classical
        refine probDist_ext fun a => ?_
        simp only [ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (Y₂ ω)]
        · simp
        · intro b _ hb; simp [Prod.mk.injEq, Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs : (P.map fun ω => ((B ω, R ω), Y₂ ω)).snd = P.map Y₂ := by
        classical
        refine probDist_ext fun b => ?_
        simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (B ω, R ω)]
        · simp
        · intro a _ ha; simp [Prod.mk.injEq, Ne.symm ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hf, hs] at hsub; exact hsub
    have h4 : shannonEntropy (P.map fun ω => (B ω, R ω)) =
        shannonEntropy (P.map B) + cEnt P R B := by
      unfold cEnt
      have hsw : shannonEntropy (P.map fun ω => (B ω, R ω)) =
          shannonEntropy (P.map fun ω => (R ω, B ω)) :=
        shannonEntropy_map_eq_of_iff P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
      linarith
    rw [shannonEntropy_seq_chain P n B, cEnt_seq_chain P B n R] at h4
    have hR_le : ∀ i : Fin n,
        cEnt P (fun ω => R ω i) (fun ω => (B ω, fun (j : Fin i.1) => R ω ⟨j.1, Nat.lt_trans j.2 i.2⟩)) ≤
        cEnt P (fun ω => R ω i) (Bpre i) := by
      intro i
      have hd := cEnt_le_cEnt_drop P (fun ω => R ω i)
        (fun ω => (B ω, fun (j : Fin i.1) => R ω ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (Bpre i)
      have heq : cEnt P (fun ω => R ω i)
          (fun ω => ((B ω, fun (j : Fin i.1) => R ω ⟨j.1, Nat.lt_trans j.2 i.2⟩), Bpre i ω)) =
          cEnt P (fun ω => R ω i)
          (fun ω => (B ω, fun (j : Fin i.1) => R ω ⟨j.1, Nat.lt_trans j.2 i.2⟩)) :=
        cEnt_congr_cond P _ _ _ fun ω₁ ω₂ => by
          simp only [Prod.mk.injEq]
          exact ⟨fun h => h.1, fun h => ⟨h, funext fun j => congrFun h.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩⟩⟩
      linarith
    have hsumR := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hR_le i
    rw [Finset.sum_add_distrib]
    linarith

/-- Per-coordinate conditional independence `B_i ⊥ R_i | B_{<i}` and linear bound on
    `H(B_i | B_{<i}) + H(R_i | B_{<i})` in terms of `α_i = P(B_i ≠ R_i)`. -/
private lemma channelK_coord_entropy_le (n M : ℕ) (hM : 0 < M)
    (enc : Fin M → Fin n → Bool × Bool)
    (relay : ∀ i : Fin n, (Fin i.1 → Bool × Bool) → Bool) (i : Fin n) :
    letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    let P : ProbDist (Fin M × (Fin n → Bool)) := ProbDist.uniform.prod ProbDist.uniform
    let B (ω : Fin M × (Fin n → Bool)) (j : Fin n) : Bool := (enc ω.1 j).1
    let R (ω : Fin M × (Fin n → Bool)) (j : Fin n) : Bool :=
      relay j (fun k => (B ω ⟨k.1, Nat.lt_trans k.2 j.2⟩, ω.2 ⟨k.1, Nat.lt_trans k.2 j.2⟩))
    let Bpre (ω : Fin M × (Fin n → Bool)) : Fin i.1 → Bool :=
      fun j => B ω ⟨j.1, Nat.lt_trans j.2 i.2⟩
    let α := (P.map fun ω => boolSum (B ω i) (R ω i)).pmf 1
    cEnt P (fun ω => B ω i) Bpre + cEnt P (fun ω => R ω i) Bpre ≤
      4 - (9 / 4 : ℝ) * log2 3 + (2 * log2 3) * α := by
  classical
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  intro P B R Bpre α
  -- Marginal of `Bpre`, and conditional laws of `B_i` and `R_i` given `Bpre = pre`.
  let Pm : ProbDist (Fin M) := ProbDist.uniform
  let Pn : ProbDist (Fin n → Bool) := ProbDist.uniform
  let bpre_of_m (m : Fin M) : Fin i.1 → Bool := fun j => (enc m ⟨j.1, Nat.lt_trans j.2 i.2⟩).1
  let pPre (pre : Fin i.1 → Bool) : ℝ := (P.map Bpre).pmf pre
  have hpPre_eq : ∀ pre, pPre pre = ∑ m : Fin M, if bpre_of_m m = pre then Pm.pmf m else 0 := by
    intro pre
    simp only [pPre, ProbDist.map, P, ProbDist.prod, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    change (∑ ns : Fin n → Bool, if bpre_of_m m = pre then Pm.pmf m * Pn.pmf ns else 0) = _
    by_cases h : bpre_of_m m = pre
    · simp [h, ← Finset.mul_sum, Pn.sum_one]
    · simp [h]
  -- Define conditional Bernoulli probabilities `pB(pre)` and `qR(pre)`.
  let pB (pre : Fin i.1 → Bool) : ℝ :=
    if pPre pre = 0 then 0 else
      (∑ m : Fin M, if bpre_of_m m = pre ∧ (enc m i).1 = true then Pm.pmf m else 0) / pPre pre
  let rOf (pre : Fin i.1 → Bool) (ns : Fin n → Bool) : Bool :=
    relay i (fun j => (pre j, ns ⟨j.1, Nat.lt_trans j.2 i.2⟩))
  let qR (pre : Fin i.1 → Bool) : ℝ :=
    ∑ ns : Fin n → Bool, if rOf pre ns = true then Pn.pmf ns else 0
  have hpB_bounds : ∀ pre, 0 ≤ pB pre ∧ pB pre ≤ 1 := by
    intro pre
    dsimp only [pB]
    split_ifs with hz
    · norm_num
    · have hpos : 0 < pPre pre := lt_of_le_of_ne ((P.map Bpre).nonneg pre) (Ne.symm hz)
      refine ⟨div_nonneg (Finset.sum_nonneg fun m _ => by split_ifs; exact Pm.nonneg m; exact le_rfl) hpos.le,
        (div_le_one hpos).mpr ?_⟩
      rw [hpPre_eq]
      refine Finset.sum_le_sum fun m _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd h1.1 h2
      · exact Pm.nonneg m
      · exact le_rfl
  have hqR_bounds : ∀ pre, 0 ≤ qR pre ∧ qR pre ≤ 1 := by
    intro pre
    dsimp only [qR]
    refine ⟨Finset.sum_nonneg fun ns _ => by split_ifs; exact Pn.nonneg ns; exact le_rfl, ?_⟩
    rw [← Pn.sum_one]
    exact Finset.sum_le_sum fun ns _ => by split_ifs; exact le_rfl; exact Pn.nonneg ns
  -- Express `cEnt P (B · i) Bpre = ∑ pre, pPre pre * binaryEntropy (pB pre)`.
  let KB : DMC (Fin i.1 → Bool) Bool :=
    ⟨fun pre b => if b then pB pre else 1 - pB pre,
     fun pre b => by cases b <;> simp <;> linarith [(hpB_bounds pre).1, (hpB_bounds pre).2],
     fun pre => by simp⟩
  let KR : DMC (Fin i.1 → Bool) Bool :=
    ⟨fun pre r => if r then qR pre else 1 - qR pre,
     fun pre r => by cases r <;> simp <;> linarith [(hqR_bounds pre).1, (hqR_bounds pre).2],
     fun pre => by simp⟩
  have hKB_joint : ∀ pre b,
      (P.map fun ω => (Bpre ω, B ω i)).pmf (pre, b) = pPre pre * KB.trans pre b := by
    intro pre b
    have hsum_eq : (P.map fun ω => (Bpre ω, B ω i)).pmf (pre, b) =
        ∑ m : Fin M, if bpre_of_m m = pre ∧ (enc m i).1 = b then Pm.pmf m else 0 := by
      simp only [ProbDist.map, P, ProbDist.prod, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ => ?_
      change (∑ ns : Fin n → Bool,
        if (bpre_of_m m, (enc m i).1) = (pre, b) then Pm.pmf m * Pn.pmf ns else 0) = _
      by_cases h : bpre_of_m m = pre ∧ (enc m i).1 = b
      · simp [h, ← Finset.mul_sum, Pn.sum_one]
      · simp [Prod.mk.injEq, h]
    rw [hsum_eq]
    by_cases hz : pPre pre = 0
    · rw [hz, zero_mul]
      rw [hpPre_eq] at hz
      have hzero : ∀ m : Fin M, (if bpre_of_m m = pre then Pm.pmf m else 0) = 0 :=
        fun m => (Finset.sum_eq_zero_iff_of_nonneg fun m' _ => by
          split_ifs; exact Pm.nonneg m'; exact le_rfl).mp hz m (Finset.mem_univ m)
      refine Finset.sum_eq_zero fun m _ => ?_
      have hm := hzero m
      by_cases h1 : bpre_of_m m = pre
      · simp only [h1, ↓reduceIte] at hm; split_ifs <;> [exact hm; rfl]
      · simp [h1]
    · cases b
      · dsimp only [KB, pB]
        simp only [Bool.false_eq_true, ↓reduceIte, hz]
        have hcomp : pPre pre * (1 - (∑ m : Fin M, if bpre_of_m m = pre ∧ (enc m i).1 = true
              then Pm.pmf m else 0) / pPre pre) =
            pPre pre - ∑ m : Fin M, if bpre_of_m m = pre ∧ (enc m i).1 = true then Pm.pmf m else 0 := by
          field_simp [hz]
        rw [hcomp, hpPre_eq, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        cases (enc m i).1 <;> by_cases h : bpre_of_m m = pre <;> simp [h]
      · dsimp only [KB, pB]
        simp only [↓reduceIte, hz]
        field_simp [hz]
  have hKR_joint : ∀ pre r,
      (P.map fun ω => (Bpre ω, R ω i)).pmf (pre, r) = pPre pre * KR.trans pre r := by
    intro pre r
    have hsum_eq : (P.map fun ω => (Bpre ω, R ω i)).pmf (pre, r) =
        pPre pre * ∑ ns : Fin n → Bool, if rOf pre ns = r then Pn.pmf ns else 0 := by
      rw [hpPre_eq]
      simp only [ProbDist.map, P, ProbDist.prod, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases h : bpre_of_m m = pre
      · rw [ite_eq_left h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ns _ => ?_
        have hR : R (m, ns) i = rOf pre ns := by
          dsimp only [R, rOf]; congr 1; funext j; exact Prod.ext (congrFun h j) rfl
        have hb : Bpre (m, ns) = pre := h
        simp only [Prod.mk.injEq, hb, hR, true_and, mul_ite, mul_zero]; rfl
      · rw [ite_eq_right h, zero_mul]
        refine Finset.sum_eq_zero fun ns _ => ?_
        have hb : Bpre (m, ns) ≠ pre := h
        simp [Prod.mk.injEq, hb]
    rw [hsum_eq]
    congr 1
    cases r
    · dsimp only [KR, qR]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← Pn.sum_one, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ns _ => ?_
      cases rOf pre ns <;> simp
    · rfl
  have hcB : cEnt P (fun ω => B ω i) Bpre = ∑ pre, pPre pre * binaryEntropy (pB pre) := by
    have hswap : cEnt P (fun ω => B ω i) Bpre =
        shannonEntropy (P.map fun ω => (Bpre ω, B ω i)) - shannonEntropy (P.map Bpre) := by
      unfold cEnt
      congr 1
      exact shannonEntropy_map_eq_of_iff P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    rw [hswap, shannonEntropy_pair_sub_fst_of_kernel P Bpre (fun ω => B ω i) KB hKB_joint]
    refine Finset.sum_congr rfl fun pre _ => ?_
    congr 1
    unfold shannonEntropy binaryEntropy
    rw [Fintype.sum_bool]
    simp [KB]
  have hcR : cEnt P (fun ω => R ω i) Bpre = ∑ pre, pPre pre * binaryEntropy (qR pre) := by
    have hswap : cEnt P (fun ω => R ω i) Bpre =
        shannonEntropy (P.map fun ω => (Bpre ω, R ω i)) - shannonEntropy (P.map Bpre) := by
      unfold cEnt
      congr 1
      exact shannonEntropy_map_eq_of_iff P _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    rw [hswap, shannonEntropy_pair_sub_fst_of_kernel P Bpre (fun ω => R ω i) KR hKR_joint]
    refine Finset.sum_congr rfl fun pre _ => ?_
    congr 1
    unfold shannonEntropy binaryEntropy
    rw [Fintype.sum_bool]
    simp [KR]
  -- Compute `α = P(B_i ≠ R_i) = ∑ pre, pPre pre * (pB pre * (1 - qR pre) + (1 - pB pre) * qR pre)`!
  have hα_eq : α = ∑ pre, pPre pre * (pB pre * (1 - qR pre) + (1 - pB pre) * qR pre) := by
    have hα_pmf : α = ∑ ω : Fin M × (Fin n → Bool), if B ω i ≠ R ω i then P.pmf ω else 0 := by
      have h1 : ∀ a b : Bool, (boolSum a b = 1) ↔ (a ≠ b) := by decide
      dsimp only [α, ProbDist.map]
      exact Finset.sum_congr rfl fun ω _ => by simp only [h1]
    rw [hα_pmf]
    trans ∑ pre : Fin i.1 → Bool,
        ∑ m : Fin M, ∑ ns : Fin n → Bool,
          if bpre_of_m m = pre ∧ (enc m i).1 ≠ rOf pre ns then Pm.pmf m * Pn.pmf ns else 0
    · rw [Fintype.sum_prod_type]
      trans ∑ m : Fin M, ∑ ns : Fin n → Bool,
          ∑ pre : Fin i.1 → Bool,
            if bpre_of_m m = pre ∧ (enc m i).1 ≠ rOf pre ns then Pm.pmf m * Pn.pmf ns else 0
      · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ns _ => ?_
        rw [Finset.sum_eq_single (bpre_of_m m)]
        · have hR : R (m, ns) i = rOf (bpre_of_m m) ns := rfl
          simp only [B, hR, P, ProbDist.prod, true_and]; rfl
        · intro pre _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · trans ∑ m : Fin M, ∑ pre : Fin i.1 → Bool, ∑ ns : Fin n → Bool,
            if bpre_of_m m = pre ∧ (enc m i).1 ≠ rOf pre ns then Pm.pmf m * Pn.pmf ns else 0
        · exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
        · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun pre _ => ?_
      have hsplit_inner : ∀ m : Fin M,
          (∑ ns : Fin n → Bool,
            if bpre_of_m m = pre ∧ (enc m i).1 ≠ rOf pre ns then Pm.pmf m * Pn.pmf ns else 0) =
          (if bpre_of_m m = pre ∧ (enc m i).1 = true then Pm.pmf m else 0) * (1 - qR pre) +
          (if bpre_of_m m = pre ∧ (enc m i).1 = false then Pm.pmf m else 0) * qR pre := by
        intro m
        by_cases hm : bpre_of_m m = pre
        · cases hb : (enc m i).1
          · simp only [hm, Bool.false_eq_true, and_false, ↓reduceIte, zero_mul, zero_add,
              and_self, true_and, ne_eq]
            dsimp only [qR]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ns _ => ?_
            cases rOf pre ns <;> simp
          · simp only [hm, and_self, ↓reduceIte, Bool.true_eq_false, and_false, zero_mul,
              add_zero, true_and, ne_eq]
            have h1q : 1 - qR pre = ∑ ns : Fin n → Bool, if rOf pre ns = false then Pn.pmf ns else 0 := by
              dsimp only [qR]; rw [← Pn.sum_one, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun ns _ => by cases rOf pre ns <;> simp
            rw [h1q, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ns _ => ?_
            cases rOf pre ns <;> simp
        · simp [hm]
      simp_rw [hsplit_inner, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hsumB : ∀ b : Bool, (P.map fun ω => (Bpre ω, B ω i)).pmf (pre, b) =
          ∑ m : Fin M, if bpre_of_m m = pre ∧ (enc m i).1 = b then Pm.pmf m else 0 := by
        intro b
        simp only [ProbDist.map, P, ProbDist.prod]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun m _ => ?_
        change (∑ ns : Fin n → Bool,
          if (bpre_of_m m, (enc m i).1) = (pre, b) then Pm.pmf m * Pn.pmf ns else 0) = _
        by_cases h : bpre_of_m m = pre ∧ (enc m i).1 = b
        · simp [h, ← Finset.mul_sum, Pn.sum_one]
        · simp [Prod.mk.injEq, h]
      have htrue : (∑ m : Fin M, if bpre_of_m m = pre ∧ (enc m i).1 = true then Pm.pmf m else 0) =
          pPre pre * pB pre := by
        rw [← hsumB true, hKB_joint pre true]; rfl
      have hfalse : (∑ m : Fin M, if bpre_of_m m = pre ∧ (enc m i).1 = false then Pm.pmf m else 0) =
          pPre pre * (1 - pB pre) := by
        rw [← hsumB false, hKB_joint pre false]; rfl
      rw [htrue, hfalse]; ring
  -- Apply `binaryEntropy_le_linear_var` pointwise to `pB pre` and `qR pre`!
  rw [hcB, hcR, ← Finset.sum_add_distrib, hα_eq]
  have hsum_pre : ∑ pre : Fin i.1 → Bool, pPre pre = 1 := (P.map Bpre).sum_one
  have hle_pt : ∀ pre : Fin i.1 → Bool,
      pPre pre * binaryEntropy (pB pre) + pPre pre * binaryEntropy (qR pre) ≤
      pPre pre * (4 - (9 / 4 : ℝ) * log2 3) +
      (2 * log2 3) * (pPre pre * (pB pre * (1 - qR pre) + (1 - pB pre) * qR pre)) := by
    intro pre
    have h1 := binaryEntropy_le_linear_var (hpB_bounds pre).1 (hpB_bounds pre).2
    have h2 := binaryEntropy_le_linear_var (hqR_bounds pre).1 (hqR_bounds pre).2
    have hvar : pB pre * (1 - pB pre) + qR pre * (1 - qR pre) ≤
        pB pre * (1 - qR pre) + (1 - pB pre) * qR pre := by
      nlinarith [sq_nonneg (pB pre - qR pre)]
    have hlog3 : 0 ≤ log2 3 := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos one_lt_two).le
    have hp0 : 0 ≤ pPre pre := (P.map Bpre).nonneg pre
    have hsum_h : binaryEntropy (pB pre) + binaryEntropy (qR pre) ≤
        (4 - (9 / 4 : ℝ) * log2 3) +
        (2 * log2 3) * (pB pre * (1 - qR pre) + (1 - pB pre) * qR pre) := by
      have hlog2_var : (2 * log2 3) * (pB pre * (1 - pB pre) + qR pre * (1 - qR pre)) ≤
          (2 * log2 3) * (pB pre * (1 - qR pre) + (1 - pB pre) * qR pre) :=
        mul_le_mul_of_nonneg_left hvar (by linarith)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_h hp0
    linarith
  calc ∑ pre, (pPre pre * binaryEntropy (pB pre) + pPre pre * binaryEntropy (qR pre))
    _ ≤ ∑ pre, (pPre pre * (4 - (9 / 4 : ℝ) * log2 3) +
          (2 * log2 3) * (pPre pre * (pB pre * (1 - qR pre) + (1 - pB pre) * qR pre))) :=
        Finset.sum_le_sum fun pre _ => hle_pt pre
    _ = (∑ pre, pPre pre) * (4 - (9 / 4 : ℝ) * log2 3) +
          (2 * log2 3) * ∑ pre, pPre pre * (pB pre * (1 - qR pre) + (1 - pB pre) * qR pre) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = 4 - (9 / 4 : ℝ) * log2 3 +
          (2 * log2 3) * ∑ pre, pPre pre * (pB pre * (1 - qR pre) + (1 - pB pre) * qR pre) := by
        rw [hsum_pre, one_mul]

/-- **Strict upper bound on `relayCapacity channelK` below `log₂ 3`** (elementary multi-letter converse). -/
theorem relayCapacity_channelK_le_strict_bound :
    relayCapacity channelK ≤
      max (binaryEntropy (9 / 25 : ℝ) + 16 / 25) (4 - (153 / 100 : ℝ) * log2 3) := by
  set C := max (binaryEntropy (9 / 25 : ℝ) + 16 / 25) (4 - (153 / 100 : ℝ) * log2 3)
  have hC0 : 0 ≤ C := by
    refine le_trans ?_ (le_max_left _ _)
    have h0 := InfoTheory.Known.binaryEntropy_nonneg (show (0 : ℝ) ≤ 9 / 25 by norm_num) (by norm_num)
    linarith
  refine relayCapacity_le_of_mi_le channelK C hC0 fun n M hM enc relay => ?_
  by_cases hn : n = 0
  · subst hn
    have h0 : mutualInfo ((relayCodeJoint channelK 0 M hM enc relay).map fun mw => (mw.1, fun i => (mw.2 i).1)) = 0 := by
      rw [mutualInfo_eq_shannonEntropy_sub_cEnt]
      have hle := shannonEntropy_le_log2_card
        ((relayCodeJoint channelK 0 M hM enc relay).map fun mw => fun i => (mw.2 i).1)
      have hge := shannonEntropy_nonneg
        ((relayCodeJoint channelK 0 M hM enc relay).map fun mw => fun i => (mw.2 i).1)
      have hc0 := cEnt_nonneg (relayCodeJoint channelK 0 M hM enc relay)
        (fun mw => fun i => (mw.2 i).1) Prod.fst
      have hcle := cEnt_le_shannonEntropy (relayCodeJoint channelK 0 M hM enc relay)
        (fun mw => fun i => (mw.2 i).1) Prod.fst
      simp [log2] at hle
      linarith
    simp [h0]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    let P : ProbDist (Fin M × (Fin n → Bool)) := ProbDist.uniform.prod ProbDist.uniform
    let B (ω : Fin M × (Fin n → Bool)) (i : Fin n) : Bool := (enc ω.1 i).1
    let R (ω : Fin M × (Fin n → Bool)) (i : Fin n) : Bool :=
      relay i (fun j => (B ω ⟨j.1, Nat.lt_trans j.2 i.2⟩, ω.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩))
    obtain ⟨hB1, hB2⟩ := channelK_multiletter_bounds n M hM enc relay
    let αi (i : Fin n) : ℝ := (P.map fun ω => boolSum (B ω i) (R ω i)).pmf 1
    let α : ℝ := (∑ i : Fin n, αi i) / (n : ℝ)
    have hαi_mem : ∀ i : Fin n, αi i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
      ⟨(P.map _).nonneg 1, le_trans (Finset.single_le_sum (fun a _ => (P.map _).nonneg a)
        (Finset.mem_univ 1)) (P.map _).sum_one.le⟩
    have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hαi_mem i).1) hn_pos.le,
        (div_le_one hn_pos).mpr ?_⟩
      calc ∑ i : Fin n, αi i ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hαi_mem i).2
        _ = (n : ℝ) := by simp
    -- Bound 1 via grouping + concavity of `binaryEntropy`.
    have hb1_alpha : (∑ i : Fin n, shannonEntropy (P.map fun ω => boolSum (B ω i) (R ω i))) ≤
        (n : ℝ) * (binaryEntropy α + 1 - α) := by
      have hstep1 : ∑ i : Fin n, shannonEntropy (P.map fun ω => boolSum (B ω i) (R ω i)) ≤
          ∑ i : Fin n, (binaryEntropy (αi i) + 1 - αi i) :=
        Finset.sum_le_sum fun i _ => shannonEntropy_fin3_le _
      have hjensen : ∑ i : Fin n, ((1 : ℝ) / (n : ℝ)) * binaryEntropy (αi i) ≤
          binaryEntropy (∑ i : Fin n, ((1 : ℝ) / (n : ℝ)) * αi i) := by
        simpa [smul_eq_mul] using concaveOn_binaryEntropy.le_map_sum
          (t := Finset.univ) (w := fun _ : Fin n => (1 : ℝ) / (n : ℝ)) (p := αi)
          (fun _ _ => by positivity) (by simp [hn_pos.ne']) (fun i _ => hαi_mem i)
      have havg : ∑ i : Fin n, ((1 : ℝ) / (n : ℝ)) * αi i = α := by
        rw [← Finset.mul_sum]; dsimp only [α]; ring
      rw [havg, ← Finset.mul_sum] at hjensen
      have hsum_h : ∑ i : Fin n, binaryEntropy (αi i) ≤ (n : ℝ) * binaryEntropy α := by
        have := mul_le_mul_of_nonneg_left hjensen hn_pos.le
        field_simp [hn_pos.ne'] at this ⊢
        linarith
      have hsum_eq : ∑ i : Fin n, (binaryEntropy (αi i) + 1 - αi i) =
          (∑ i : Fin n, binaryEntropy (αi i)) + (n : ℝ) - (n : ℝ) * α := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have : (n : ℝ) * α = ∑ i : Fin n, αi i := by dsimp only [α]; field_simp [hn_pos.ne']
        linarith
      nlinarith
    -- Bound 2 via `channelK_coord_entropy_le`.
    have hb2_alpha : (∑ i : Fin n, (cEnt P (fun ω => B ω i) (fun ω (j : Fin i.1) => B ω ⟨j.1, Nat.lt_trans j.2 i.2⟩) +
          cEnt P (fun ω => R ω i) (fun ω (j : Fin i.1) => B ω ⟨j.1, Nat.lt_trans j.2 i.2⟩))) ≤
        (n : ℝ) * (4 - (9 / 4 : ℝ) * log2 3 + (2 * log2 3) * α) := by
      have hstep : _ ≤ ∑ i : Fin n, (4 - (9 / 4 : ℝ) * log2 3 + (2 * log2 3) * αi i) :=
        Finset.sum_le_sum fun i _ => channelK_coord_entropy_le n M hM enc relay i
      have hsum_eq : ∑ i : Fin n, (4 - (9 / 4 : ℝ) * log2 3 + (2 * log2 3) * αi i) =
          (n : ℝ) * (4 - (9 / 4 : ℝ) * log2 3 + (2 * log2 3) * α) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        have : ∑ i : Fin n, αi i = (n : ℝ) * α := by dsimp only [α]; field_simp [hn_pos.ne']
        rw [this]; ring
      linarith
    -- Case split `α ≥ 9/25` vs `α ≤ 9/25`.
    rcases le_total (9 / 25 : ℝ) α with hge | hle
    · have hmono := binaryEntropy_add_one_sub_antitone
        ⟨by norm_num, by norm_num⟩ ⟨by linarith, hα_mem.2⟩ hge
      have hC1 : binaryEntropy (9 / 25 : ℝ) + 16 / 25 ≤ C := le_max_left _ _
      have hI1 : _ ≤ (n : ℝ) * (binaryEntropy α + 1 - α) := le_trans hB1 hb1_alpha
      nlinarith
    · have hlog3 : 0 ≤ log2 3 :=
        div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos one_lt_two).le
      have hlin : 4 - (9 / 4 : ℝ) * log2 3 + (2 * log2 3) * α ≤ 4 - (153 / 100 : ℝ) * log2 3 := by
        nlinarith
      have hC2 : 4 - (153 / 100 : ℝ) * log2 3 ≤ C := le_max_right _ _
      have hI2 : _ ≤ (n : ℝ) * (4 - (9 / 4 : ℝ) * log2 3 + (2 * log2 3) * α) :=
        le_trans hB2 hb2_alpha
      nlinarith

/-- **Strict cut-set gap on channel `K`**: `relayCapacity channelK < log₂ 3`. -/
theorem relayCapacity_channelK_lt_log2_three :
    relayCapacity channelK < log2 3 :=
  lt_of_le_of_lt relayCapacity_channelK_le_strict_bound
    (max_lt f1_nine_twentyfifths_lt_log2_three linear_nine_twentyfifths_lt_log2_three)

/-- The cut-set bound of `channelK` is at least `log₂ 3` (in fact equal to `log₂ 3`). -/
theorem log2_three_le_relayCutsetBound_channelK :
    log2 3 ≤ relayCutsetBound channelK := by
  -- Input law: `P(B, R) = [[1/3, 1/6], [1/6, 1/3]]` with independent uniform `M`.
  let P : ProbDist ((Bool × Bool) × Bool) :=
    { pmf := fun x => if x.1.1 = x.2 then (1 / 6 : ℝ) else (1 / 12 : ℝ)
      nonneg := fun x => by split_ifs <;> norm_num
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        simp; norm_num }
  let J := channelK.joint P
  -- `I(X, R; Y) = H(B + R) = log₂ 3` and `I(X; Y, Y_r | R) = 1 + h(1/3) ≥ log₂ 3`.
  have h1 : mutualInfo (J.map fun z => (z.1, z.2.1)) = log2 3 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [mutualInfo_eq_shannonEntropy_sub_cEnt]
    -- Compute `H(Y) = log₂ 6` and `H(Y | X, R) = 1`.
    have hY_unif : (J.map fun z => z.2.1) = ProbDist.uniform := by
      classical
      refine probDist_ext fun ⟨y1, y2⟩ => ?_
      simp only [ProbDist.map, J, DMC.joint, channelK, P, ProbDist.uniform, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      fin_cases y1 <;> cases y2 <;>
        simp [boolSum] <;> norm_num
    have hHY : shannonEntropy (J.map fun z => z.2.1) = log2 3 + 1 := by
      rw [hY_unif, (shannonEntropy_eq_log2_card_iff _).mpr rfl]
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
      rw [log2_mul_pos (by norm_num) (by norm_num)]
      have h2 : log2 2 = 1 := by unfold log2; exact div_self hlog2_pos.ne'
      linarith
    -- Compute `H(Y | X, R) = 1`: given `x = ((b, m), r)`, `Y` is uniform on 2 elements.
    let KY : DMC ((Bool × Bool) × Bool) (Fin 3 × Bool) :=
      ⟨fun x y => if y.1 = boolSum x.1.1 x.2 then (1 / 2 : ℝ) else 0,
       fun _ _ => by split_ifs <;> norm_num,
       fun x => by
         rw [Fintype.sum_prod_type]
         rcases x with ⟨⟨b, m⟩, r⟩
         cases b <;> cases r <;> simp [boolSum]⟩
    have hKY : ∀ x y, (J.map fun z => (z.1, z.2.1)).pmf (x, y) = (J.map Prod.fst).pmf x * KY.trans x y := by
      classical
      intro ⟨⟨b, m⟩, r⟩ ⟨y1, y2⟩
      have hfst : (J.map Prod.fst).pmf ((b, m), r) = P.pmf ((b, m), r) := by
        simp only [ProbDist.map, J, DMC.joint]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single ((b, m), r)]
        · simp only [↓reduceIte, ← Finset.mul_sum, channelK.sum_one, mul_one]
        · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [hx']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hfst]
      simp only [ProbDist.map, J, DMC.joint]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ((b, m), r)]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single (y1, y2)]
        · simp only [↓reduceIte, ← Finset.mul_sum]
          have hsum_yr : (∑ x : Bool × Bool, channelK.trans ((b, m), r) ((y1, y2), x)) =
              KY.trans ((b, m), r) (y1, y2) := by
            simp only [channelK, KY]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single (xor m y2)]
              · have hxor : xor m (xor m y2) = y2 := by cases m <;> cases y2 <;> rfl
                simp [hxor]
              · intro n' _ hn'
                have hne : y2 ≠ xor m n' := fun h => hn' (by rw [h]; cases m <;> cases n' <;> rfl)
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ => by simp [hb']
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum_yr]
        · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hx'
        exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hx']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcY : cEnt J (fun z => z.2.1) Prod.fst = 1 := by
      have hsw : cEnt J (fun z => z.2.1) Prod.fst =
          shannonEntropy (J.map fun z => (z.1, z.2.1)) - shannonEntropy (J.map Prod.fst) := by
        unfold cEnt
        rw [shannonEntropy_map_eq_of_iff J (fun z => (z.2.1, z.1)) (fun z => (z.1, z.2.1))
          (fun _ _ => by simp only [Prod.mk.injEq]; tauto)]
      rw [hsw, shannonEntropy_pair_sub_fst_of_kernel J Prod.fst (fun z => z.2.1) KY hKY]
      have hrow : ∀ x, shannonEntropy ⟨KY.trans x, KY.nonneg x, KY.sum_one x⟩ = 1 := by
        intro ⟨⟨b, m⟩, r⟩
        unfold shannonEntropy
        rw [Fintype.sum_prod_type]
        cases b <;> cases r <;>
          simp [KY, Fin.sum_univ_three, boolSum, negPLogP, log2, Real.log_inv] <;>
          norm_num
      simp_rw [hrow, mul_one]
      exact (J.map Prod.fst).sum_one
    linarith
  have h2 : log2 3 ≤ condMutualInfo (J.map fun z => (z.1.1, z.2, z.1.2)) := by
    -- Notice `(Y, Yr, R)` determines `X = (B, M)` uniquely (`B = Yr.1`, `M = Y.2 ⊕ Yr.2`)!
    -- So `I(X; Y, Yr | R) = H(X | R) - H(X | Y, Yr, R) = H(X | R) = 1 + h(1/3) ≥ log₂ 3`!
    change log2 3 ≤ cMI J (fun z => z.1.1) (fun z => z.2) (fun z => z.1.2)
    rw [cMI_eq_cEnt_sub_left]
    have hdet : cEnt J (fun z => z.1.1) (fun z => (z.2, z.1.2)) = 0 := by
      -- On the support of `J`, `(Y, Yr)` determines `(B, M)`!
      -- Show directly `shannonEntropy (J.map (X, Y, Yr, R)) = shannonEntropy (J.map (Y, Yr, R))`.
      have hle := cEnt_nonneg J (fun z => z.1.1) (fun z => (z.2, z.1.2))
      unfold cEnt at hle ⊢
      have heq : shannonEntropy (J.map fun z => (z.1.1, (z.2, z.1.2))) =
          shannonEntropy (J.map fun z => (z.2, z.1.2)) := by
        -- Use `shannonEntropy_map_fibres` or direct bijection on support!
        let recov : ((Fin 3 × Bool) × (Bool × Bool)) × Bool → (Bool × Bool) × ((Fin 3 × Bool) × (Bool × Bool)) × Bool :=
          fun p => ((p.1.2.1, xor p.1.1.2 p.1.2.2), p)
        have hrec : J.map (fun z => (z.1.1, (z.2, z.1.2))) = (J.map fun z => (z.2, z.1.2)).map recov := by
          classical
          rw [map_comp_probDist]
          refine probDist_ext fun q => ?_
          simp only [ProbDist.map, Function.comp_def, recov]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hJ0 : J.pmf z = 0
          · simp [hJ0]
          · have hsupp : z.2.1.1 = boolSum z.1.1.1 z.1.2 ∧
                z.2.1.2 = xor z.1.1.2 z.2.2.2 ∧ z.2.2.1 = z.1.1.1 := by
              by_contra hnot
              apply hJ0
              simp [J, DMC.joint, channelK, hnot]
            have hx_eq : (z.2.2.1, xor z.2.1.2 z.2.2.2) = z.1.1 := by
              refine Prod.ext hsupp.2.2 ?_
              rw [hsupp.2.1]
              cases z.1.1.2 <;> cases z.2.2.2 <;> rfl
            simp [hx_eq]
        rw [hrec]
        exact shannonEntropy_map_injective _ fun _ _ h => (Prod.mk.inj h).2
      linarith
    rw [hdet, sub_zero]
    -- Compute `H(X | R) = 1 + h(1/3)`!
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hR_unif : (J.map fun z => z.1.2) = ProbDist.uniform := by
      classical
      refine probDist_ext fun r => ?_
      have h1 : (J.map fun z => z.1.2) = P.map Prod.snd := by
        refine probDist_ext fun r' => ?_
        simp only [ProbDist.map, J, DMC.joint]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x.2 = r'
        · simp only [hx, ↓reduceIte, ← Finset.mul_sum, channelK.sum_one, mul_one]
        · simp [hx]
      rw [h1]
      simp only [ProbDist.map, P, ProbDist.uniform, Fintype.sum_prod_type, Fintype.card_bool]
      cases r <;> simp <;> norm_num
    have hXR : (J.map fun z => (z.1.1, z.1.2)) = P := by
      classical
      refine probDist_ext fun x => ?_
      simp only [ProbDist.map, J, DMC.joint]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp only [Prod.mk.eta, ↓reduceIte, ← Finset.mul_sum, channelK.sum_one, mul_one]
      · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [hx']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hH_P : shannonEntropy P = (2 / 3 : ℝ) * log2 6 + (1 / 3 : ℝ) * log2 12 := by
      unfold shannonEntropy
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      simp only [P, Fintype.sum_bool, negPLogP, log2]
      norm_num
      rw [one_div, Real.log_inv, one_div, Real.log_inv]
      ring
    have hH_R : shannonEntropy (J.map fun z => z.1.2) = 1 := by
      rw [hR_unif, (shannonEntropy_eq_log2_card_iff _).mpr rfl]
      simp [log2, hlog2_pos.ne']
    have hcXR : cEnt J (fun z => z.1.1) (fun z => z.1.2) =
        (2 / 3 : ℝ) * log2 6 + (1 / 3 : ℝ) * log2 12 - 1 := by
      unfold cEnt; rw [hXR, hH_P, hH_R]
    rw [hcXR]
    have h6 : log2 6 = 1 + log2 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, log2_mul_pos (by norm_num) (by norm_num)]
      have h2' : log2 2 = 1 := by unfold log2; exact div_self hlog2_pos.ne'
      linarith
    have h12 : log2 12 = 2 + log2 3 := by
      rw [show (12 : ℝ) = 2 * 6 by norm_num, log2_mul_pos (by norm_num) (by norm_num), h6]
      have h2' : log2 2 = 1 := by unfold log2; exact div_self hlog2_pos.ne'
      linarith
    rw [h6, h12]; linarith
  refine le_trans (le_min h2 h1.ge) ?_
  exact le_csSup (relayCutsetBound_bddAbove channelK) ⟨P, rfl⟩

/-- **Strict cut-set gap on `channelK`**: `relayCapacity channelK < relayCutsetBound channelK`. -/
theorem relayCapacity_channelK_lt_cutsetBound :
    relayCapacity channelK < relayCutsetBound channelK :=
  lt_of_lt_of_le relayCapacity_channelK_lt_log2_three log2_three_le_relayCutsetBound_channelK

/-! ### 4. Exact Converse `relayCapacity channelK ≤ chongMotaniRate channelK` -/

/-- Any `p(s) p(b | s) p(r | s)` on a finite `S` embeds into `chongMotaniJoint channelK`
    with `U = B`, `V = Y_r = (B, N)`, and independent uniform `M ~ Bern(1/2)`, giving
    `c₁ = H(B + R)`, `c₂ = H(B | S) + 1`, `c₃ = H(B | S) + H(R | S)`. -/
lemma channelK_chongMotani_eval {S : Type*} [Fintype S]
    (pS : ProbDist S) (pB : DMC S Bool) (pR : DMC S Bool) :
    let pU : DMC S Bool := pB
    let pX : DMC (S × Bool) (Bool × Bool) :=
      ⟨fun su x => if x.1 = su.2 then (1 / 2 : ℝ) else 0,
       fun _ _ => by split_ifs <;> norm_num,
       fun su => by rw [Fintype.sum_prod_type]; cases su.2 <;> simp⟩
    let pV : DMC (S × Bool × Bool × (Bool × Bool)) (Bool × Bool) :=
      ⟨fun t v => if v = t.2.2.2 then 1 else 0,
       fun _ _ => by split_ifs <;> norm_num,
       fun _ => by simp⟩
    let J := chongMotaniJoint channelK pS pU pX pR pV
    let base : ProbDist (S × Bool × Bool) :=
      { pmf := fun t => pS.pmf t.1 * pB.trans t.1 t.2.1 * pR.trans t.1 t.2.2
        nonneg := fun t => mul_nonneg (mul_nonneg (pS.nonneg t.1) (pB.nonneg t.1 t.2.1)) (pR.nonneg t.1 t.2.2)
        sum_one := by
          simp only [Fintype.sum_prod_type, ← Finset.mul_sum, pR.sum_one, mul_one, pB.sum_one]
          exact pS.sum_one }
    chongMotaniMinRate J =
      min (shannonEntropy (base.map fun t => boolSum t.2.1 t.2.2))
          (min (cEnt base (fun t => t.2.1) Prod.fst + 1)
               (cEnt base (fun t => t.2.1) Prod.fst + cEnt base (fun t => t.2.2) Prod.fst)) := by
  classical
  intro pU pX pV J base
  -- Realize `J` as the pushforward of `Ω := (S × Bool × Bool) × (Bool × Bool)` (base × (M, N) uniform)!
  let P_MN : ProbDist (Bool × Bool) := ProbDist.uniform
  let ΩP : ProbDist ((S × Bool × Bool) × (Bool × Bool)) := base.prod P_MN
  let pack : (S × Bool × Bool) × (Bool × Bool) →
      S × Bool × (Bool × Bool) × Bool × (Fin 3 × Bool) × (Bool × Bool) × (Bool × Bool) :=
    fun ω => (ω.1.1, ω.1.2.1, (ω.1.2.1, ω.2.1), ω.1.2.2,
      (boolSum ω.1.2.1 ω.1.2.2, xor ω.2.1 ω.2.2), (ω.1.2.1, ω.2.2), (ω.1.2.1, ω.2.2))
  have hJ_eq : J = ΩP.map pack := by
    refine probDist_ext fun ⟨s, u, ⟨b, m⟩, r, ⟨y1, y2⟩, ⟨yr1, n⟩, ⟨v1, v2⟩⟩ => ?_
    simp only [ProbDist.map, ΩP, ProbDist.prod, P_MN, ProbDist.uniform, Fintype.card_prod,
      Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    by_cases hcond : u = b ∧ y1 = boolSum b r ∧ y2 = xor m n ∧ yr1 = b ∧ v1 = b ∧ v2 = n
    · rcases hcond with ⟨hu, hy1, hy2, hyr1, hv1, hv2⟩
      rw [hu, hy1, hy2, hyr1, hv1, hv2]
      rw [Finset.sum_eq_single ((s, b, r), (m, n))]
      · simp only [pack, ↓reduceIte, J, chongMotaniJoint, pU, pX, pV, channelK, base, and_self]
        ring
      · intro ω _ hne
        have : pack ω ≠ (s, b, (b, m), r, (boolSum b r, xor m n), (b, n), (b, n)) := fun h => by
          apply hne
          rcases ω with ⟨⟨s', b', r'⟩, ⟨m', n'⟩⟩
          simp only [pack, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, ⟨_, rfl⟩, rfl, _, ⟨_, rfl⟩, _⟩
          rfl
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp only [J, chongMotaniJoint, pX, pV, channelK]
        by_cases h1 : b = u
        · subst h1
          by_cases h2 : y1 = boolSum b r ∧ y2 = xor m n ∧ yr1 = b
          · by_cases h3 : (v1, v2) = (yr1, n)
            · exfalso; apply hcond
              rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
              exact ⟨rfl, h2.1, h2.2.1, h2.2.2, h2.2.2, rfl⟩
            · simp [h3]
          · simp [h2]
        · simp [h1]
      · intro ω _
        have : pack ω ≠ (s, u, (b, m), r, (y1, y2), (yr1, n), (v1, v2)) := fun h => by
          rcases ω with ⟨⟨s', b', r'⟩, ⟨m', n'⟩⟩
          simp only [pack, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
          exact hcond ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        simp [this]
  have hg_xor : ∀ b : Bool, ∑ mn : Bool × Bool, (if xor mn.1 mn.2 = b then (1 / 4 : ℝ) else 0) = 1 / 2 := by
    intro b; rw [Fintype.sum_prod_type]; cases b <;> simp <;> norm_num
  -- Now evaluate all 4 pieces on `ΩP` via `hJ_eq`!
  rw [hJ_eq]
  unfold chongMotaniMinRate
  dsimp only
  simp only [map_comp_probDist, Function.comp_def, pack]
  -- 1. Penalty `I(Yr; V | S, U, X, Xr, Y) = 0` because `V = Yr` is determined by `(X, Y)`!
  have hpen : condMutualInfo (ΩP.map fun ω =>
      ((ω.1.2.1, ω.2.2), (ω.1.2.1, ω.2.2),
        (ω.1.1, ω.1.2.1, (ω.1.2.1, ω.2.1), ω.1.2.2, (boolSum ω.1.2.1 ω.1.2.2, xor ω.2.1 ω.2.2)))) = 0 := by
    change cMI ΩP _ _ _ = 0
    rw [cMI_eq_cEnt_sub]
    have hdet : ∀ ω₁ ω₂ : (S × Bool × Bool) × (Bool × Bool),
        (ω₁.1.1, ω₁.1.2.1, (ω₁.1.2.1, ω₁.2.1), ω₁.1.2.2, (boolSum ω₁.1.2.1 ω₁.1.2.2, xor ω₁.2.1 ω₁.2.2)) =
        (ω₂.1.1, ω₂.1.2.1, (ω₂.1.2.1, ω₂.2.1), ω₂.1.2.2, (boolSum ω₂.1.2.1 ω₂.1.2.2, xor ω₂.2.1 ω₂.2.2)) →
        (ω₁.1.2.1, ω₁.2.2) = (ω₂.1.2.1, ω₂.2.2) := by
      intro ω₁ ω₂ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨_, hb, ⟨_, hm⟩, _, ⟨_, hxor⟩⟩
      refine Prod.ext hb ?_
      rw [hm] at hxor
      exact xor_inj_right _ _ _ hxor
    have h0a := shannonEntropy_pair_sub_of_determined ΩP _ _ hdet
    have h0b := shannonEntropy_pair_sub_of_determined ΩP
      (fun ω => (ω.1.2.1, ω.2.2))
      (fun ω => ((ω.1.2.1, ω.2.2), (ω.1.1, ω.1.2.1, (ω.1.2.1, ω.2.1), ω.1.2.2,
        (boolSum ω.1.2.1 ω.1.2.2, xor ω.2.1 ω.2.2))))
      (fun _ _ h => (Prod.mk.inj h).1)
    unfold cEnt; linarith
  -- 2. `I(X, R; Y) = H(B + R)`.
  have hc1 : mutualInfo (ΩP.map fun ω =>
      (((ω.1.2.1, ω.2.1), ω.1.2.2), (boolSum ω.1.2.1 ω.1.2.2, xor ω.2.1 ω.2.2))) =
      shannonEntropy (base.map fun t => boolSum t.2.1 t.2.2) := by
    rw [mutualInfo_eq_shannonEntropy_sub_cEnt]
    have hY := shannonEntropy_prod_two_bit_fn base (fun t => boolSum t.2.1 t.2.2) (fun mn => xor mn.1 mn.2) hg_xor
    have hXR : shannonEntropy (ΩP.map fun ω => ((ω.1.2.1, ω.2.1), ω.1.2.2)) =
        shannonEntropy (base.map fun t => (t.2.1, t.2.2)) + 1 := by
      have heq : shannonEntropy (ΩP.map fun ω => ((ω.1.2.1, ω.2.1), ω.1.2.2)) =
          shannonEntropy (ΩP.map fun ω => ((ω.1.2.1, ω.1.2.2), ω.2.1)) :=
        shannonEntropy_map_eq_of_iff ΩP _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
      rw [heq]
      exact shannonEntropy_prod_two_bit_fn base (fun t => (t.2.1, t.2.2)) Prod.fst fun b => by
        rw [Fintype.sum_prod_type]; cases b <;> simp <;> norm_num
    have hY_XR : shannonEntropy (ΩP.map fun ω =>
        ((boolSum ω.1.2.1 ω.1.2.2, xor ω.2.1 ω.2.2), ((ω.1.2.1, ω.2.1), ω.1.2.2))) =
        shannonEntropy (base.map fun t => (t.2.1, t.2.2)) + 2 := by
      have heq : shannonEntropy (ΩP.map fun ω =>
          ((boolSum ω.1.2.1 ω.1.2.2, xor ω.2.1 ω.2.2), ((ω.1.2.1, ω.2.1), ω.1.2.2))) =
          shannonEntropy (ΩP.map fun ω => ((ω.1.2.1, ω.1.2.2), ω.2)) := by
        refine shannonEntropy_map_eq_of_iff ΩP _ _ fun ω₁ ω₂ => ?_
        simp only [Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, hxor⟩, ⟨⟨hb, hm⟩, hr⟩⟩
          refine ⟨⟨hb, hr⟩, Prod.ext hm ?_⟩
          rw [hm] at hxor; exact xor_inj_right _ _ _ hxor
        · rintro ⟨⟨hb, hr⟩, hmn⟩
          have hm : ω₁.2.1 = ω₂.2.1 := congrArg Prod.fst hmn
          have hn : ω₁.2.2 = ω₂.2.2 := congrArg Prod.snd hmn
          simp [hb, hr, hm, hn]
      rw [heq]
      exact shannonEntropy_prod_two_bits base (fun t => (t.2.1, t.2.2))
    unfold cEnt; linarith
  -- 3. `I(X; V, Y | S, U, R) = 1`.
  have hc2a : condMutualInfo (ΩP.map fun ω =>
      ((ω.1.2.1, ω.2.1), ((ω.1.2.1, ω.2.2), (boolSum ω.1.2.1 ω.1.2.2, xor ω.2.1 ω.2.2)),
        (ω.1.1, ω.1.2.1, ω.1.2.2))) = 1 := by
    change cMI ΩP _ _ _ = 1
    rw [cMI_eq_cEnt_sub_left]
    unfold cEnt
    have h1 : shannonEntropy (ΩP.map fun ω => ((ω.1.2.1, ω.2.1), (ω.1.1, ω.1.2.1, ω.1.2.2))) =
        shannonEntropy (base.map id) + 1 := by
      have heq : shannonEntropy (ΩP.map fun ω => ((ω.1.2.1, ω.2.1), (ω.1.1, ω.1.2.1, ω.1.2.2))) =
          shannonEntropy (ΩP.map fun ω => (ω.1, ω.2.1)) :=
        shannonEntropy_map_eq_of_iff ΩP _ _ fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => by
          simp only [Prod.mk.injEq]; tauto
      rw [heq]
      exact shannonEntropy_prod_two_bit_fn base id Prod.fst fun b => by
        rw [Fintype.sum_prod_type]; cases b <;> simp <;> norm_num
    have h2 : shannonEntropy (ΩP.map fun ω => (ω.1.1, ω.1.2.1, ω.1.2.2)) =
        shannonEntropy (base.map id) := shannonEntropy_prod_map_fst base P_MN id
    have h3 : shannonEntropy (ΩP.map fun ω => ((ω.1.2.1, ω.2.1),
        (((ω.1.2.1, ω.2.2), (boolSum ω.1.2.1 ω.1.2.2, xor ω.2.1 ω.2.2)), (ω.1.1, ω.1.2.1, ω.1.2.2)))) =
        shannonEntropy (ΩP.map fun ω =>
        (((ω.1.2.1, ω.2.2), (boolSum ω.1.2.1 ω.1.2.2, xor ω.2.1 ω.2.2)), (ω.1.1, ω.1.2.1, ω.1.2.2))) := by
      refine shannonEntropy_map_eq_of_iff ΩP _ _ fun ω₁ ω₂ => ?_
      simp only [Prod.mk.injEq]
      constructor
      · intro h; exact h.2
      · rintro ⟨⟨⟨hb, hn⟩, ⟨_, hxor⟩⟩, ⟨hs, _, hr⟩⟩
        refine ⟨⟨hb, ?_⟩, ⟨⟨⟨hb, hn⟩, ⟨by rw [hb, hr], hxor⟩⟩, ⟨hs, hb, hr⟩⟩⟩
        rw [hn] at hxor; exact xor_inj_left _ _ _ hxor
    linarith
  -- 4. `I(X; Y | S, U, R) = 0` (since `M ⊕ N` is uniform independent of `(S, B, R, M)`).
  have hc3a : condMutualInfo (ΩP.map fun ω =>
      ((ω.1.2.1, ω.2.1), (boolSum ω.1.2.1 ω.1.2.2, xor ω.2.1 ω.2.2), (ω.1.1, ω.1.2.1, ω.1.2.2))) = 0 := by
    change cMI ΩP _ _ _ = 0
    rw [cMI_eq_cEnt_sub]
    unfold cEnt
    have h1 : shannonEntropy (ΩP.map fun ω =>
        ((boolSum ω.1.2.1 ω.1.2.2, xor ω.2.1 ω.2.2), (ω.1.1, ω.1.2.1, ω.1.2.2))) =
        shannonEntropy (base.map id) + 1 := by
      have heq : shannonEntropy (ΩP.map fun ω =>
          ((boolSum ω.1.2.1 ω.1.2.2, xor ω.2.1 ω.2.2), (ω.1.1, ω.1.2.1, ω.1.2.2))) =
          shannonEntropy (ΩP.map fun ω => (ω.1, xor ω.2.1 ω.2.2)) :=
        shannonEntropy_map_eq_of_iff ΩP _ _ fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => by
          simp only [Prod.mk.injEq]
          exact ⟨fun ⟨⟨_, hx⟩, hs, hb, hr⟩ => ⟨⟨hs, hb, hr⟩, hx⟩,
            fun ⟨⟨hs, hb, hr⟩, hx⟩ => ⟨⟨by rw [hb, hr], hx⟩, hs, hb, hr⟩⟩
      rw [heq]; exact shannonEntropy_prod_two_bit_fn base id (fun mn => xor mn.1 mn.2) hg_xor
    have h2 : shannonEntropy (ΩP.map fun ω => (ω.1.1, ω.1.2.1, ω.1.2.2)) =
        shannonEntropy (base.map id) := shannonEntropy_prod_map_fst base P_MN id
    have h3 : shannonEntropy (ΩP.map fun ω =>
        ((boolSum ω.1.2.1 ω.1.2.2, xor ω.2.1 ω.2.2), ((ω.1.2.1, ω.2.1), (ω.1.1, ω.1.2.1, ω.1.2.2)))) =
        shannonEntropy (base.map id) + 2 := by
      have heq : shannonEntropy (ΩP.map fun ω =>
          ((boolSum ω.1.2.1 ω.1.2.2, xor ω.2.1 ω.2.2), ((ω.1.2.1, ω.2.1), (ω.1.1, ω.1.2.1, ω.1.2.2)))) =
          shannonEntropy (ΩP.map fun ω => (ω.1, ω.2)) := by
        refine shannonEntropy_map_eq_of_iff ΩP _ _ fun ⟨⟨_, _, _⟩, ⟨m1, n1⟩⟩ ⟨⟨_, _, _⟩, ⟨m2, n2⟩⟩ => ?_
        simp only [Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, hx⟩, ⟨_, hm⟩, hs, hb, hr⟩
          refine ⟨⟨hs, hb, hr⟩, hm, ?_⟩
          rw [hm] at hx; exact xor_inj_right _ _ _ hx
        · rintro ⟨⟨hs, hb, hr⟩, hm, hn⟩
          simp [hs, hb, hr, hm, hn]
      rw [heq]; exact shannonEntropy_prod_two_bits base id
    have h4 : shannonEntropy (ΩP.map fun ω => ((ω.1.2.1, ω.2.1), (ω.1.1, ω.1.2.1, ω.1.2.2))) =
        shannonEntropy (base.map id) + 1 := by
      have heq : shannonEntropy (ΩP.map fun ω => ((ω.1.2.1, ω.2.1), (ω.1.1, ω.1.2.1, ω.1.2.2))) =
          shannonEntropy (ΩP.map fun ω => (ω.1, ω.2.1)) :=
        shannonEntropy_map_eq_of_iff ΩP _ _ fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => by
          simp only [Prod.mk.injEq]; tauto
      rw [heq]
      exact shannonEntropy_prod_two_bit_fn base id Prod.fst fun b => by
        rw [Fintype.sum_prod_type]; cases b <;> simp <;> norm_num
    linarith
  -- 5. `I(U; Y_r | S, R) = H(B | S)` (since `U = B`, `Y_r = (B, N)`, and `B ⊥ R | S`).
  have hBR_indep : condMutualInfo (base.map fun t => (t.2.1, t.2.2, t.1)) = 0 := by
    refine condMutualInfo_eq_zero_of_factor _
      (fun b s => pS.pmf s * pB.trans s b) (fun r s => pR.trans s r)
      (fun b s => mul_nonneg (pS.nonneg s) (pB.nonneg s b)) (fun r s => pR.nonneg s r) ?_
    intro b r s
    simp only [ProbDist.map, base]
    rw [Finset.sum_eq_single (s, b, r)]
    · simp
    · intro t _ hne
      have : (t.2.1, t.2.2, t.1) ≠ (b, r, s) := fun h => by
        apply hne; rcases t with ⟨s', b', r'⟩; simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; rfl
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hHB_SR : cEnt base (fun t => t.2.1) (fun t => (t.1, t.2.2)) =
      cEnt base (fun t => t.2.1) Prod.fst := by
    have h0 : cMI base (fun t => t.2.1) (fun t => t.2.2) Prod.fst = 0 := hBR_indep
    rw [cMI_eq_cEnt_sub_left] at h0
    have hre : cEnt base (fun t => t.2.1) (fun t => (t.2.2, t.1)) =
        cEnt base (fun t => t.2.1) (fun t => (t.1, t.2.2)) :=
      cEnt_congr_cond base _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    linarith
  have hHR_SB : cEnt base (fun t => t.2.2) (fun t => (t.1, t.2.1)) =
      cEnt base (fun t => t.2.2) Prod.fst := by
    have h0 : cMI base (fun t => t.2.1) (fun t => t.2.2) Prod.fst = 0 := hBR_indep
    rw [cMI_eq_cEnt_sub] at h0
    have hre : cEnt base (fun t => t.2.2) (fun t => (t.2.1, t.1)) =
        cEnt base (fun t => t.2.2) (fun t => (t.1, t.2.1)) :=
      cEnt_congr_cond base _ _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    linarith
  have hc2b : condMutualInfo (ΩP.map fun ω =>
      (ω.1.2.1, (ω.1.2.1, ω.2.2), (ω.1.1, ω.1.2.2))) =
      cEnt base (fun t => t.2.1) Prod.fst := by
    change cMI ΩP _ _ _ = _
    rw [cMI_eq_cEnt_sub_left]
    unfold cEnt
    have h1 : shannonEntropy (ΩP.map fun ω => (ω.1.2.1, (ω.1.1, ω.1.2.2))) =
        shannonEntropy (base.map fun t => (t.2.1, (t.1, t.2.2))) :=
      shannonEntropy_prod_map_fst base P_MN (fun t => (t.2.1, (t.1, t.2.2)))
    have h2 : shannonEntropy (ΩP.map fun ω => (ω.1.1, ω.1.2.2)) =
        shannonEntropy (base.map fun t => (t.1, t.2.2)) :=
      shannonEntropy_prod_map_fst base P_MN (fun t => (t.1, t.2.2))
    have h3 : shannonEntropy (ΩP.map fun ω => (ω.1.2.1, ((ω.1.2.1, ω.2.2), (ω.1.1, ω.1.2.2)))) =
        shannonEntropy (ΩP.map fun ω => ((ω.1.2.1, ω.2.2), (ω.1.1, ω.1.2.2))) :=
      shannonEntropy_map_eq_of_iff ΩP _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    unfold cEnt at hHB_SR
    linarith
  -- 6. `I(R; Y | S, U) = H(R | S)` (since `boolSum b r` is injective in `r`, and `B ⊥ R | S`).
  have hc3c : condMutualInfo (ΩP.map fun ω =>
      (ω.1.2.2, (boolSum ω.1.2.1 ω.1.2.2, xor ω.2.1 ω.2.2), (ω.1.1, ω.1.2.1))) =
      cEnt base (fun t => t.2.2) Prod.fst := by
    change cMI ΩP _ _ _ = _
    rw [cMI_eq_cEnt_sub_left]
    unfold cEnt
    have h1 : shannonEntropy (ΩP.map fun ω => (ω.1.2.2, (ω.1.1, ω.1.2.1))) =
        shannonEntropy (base.map fun t => (t.2.2, (t.1, t.2.1))) :=
      shannonEntropy_prod_map_fst base P_MN (fun t => (t.2.2, (t.1, t.2.1)))
    have h2 : shannonEntropy (ΩP.map fun ω => (ω.1.1, ω.1.2.1)) =
        shannonEntropy (base.map fun t => (t.1, t.2.1)) :=
      shannonEntropy_prod_map_fst base P_MN (fun t => (t.1, t.2.1))
    have h3 : shannonEntropy (ΩP.map fun ω =>
        (ω.1.2.2, ((boolSum ω.1.2.1 ω.1.2.2, xor ω.2.1 ω.2.2), (ω.1.1, ω.1.2.1)))) =
        shannonEntropy (ΩP.map fun ω =>
        ((boolSum ω.1.2.1 ω.1.2.2, xor ω.2.1 ω.2.2), (ω.1.1, ω.1.2.1))) := by
      refine shannonEntropy_map_eq_of_iff ΩP _ _ fun ω₁ ω₂ => ?_
      simp only [Prod.mk.injEq]
      constructor
      · intro h; exact h.2
      · rintro ⟨⟨hsum, hxor⟩, hs, hb⟩
        have hr : ω₁.1.2.2 = ω₂.1.2.2 := by rw [hb] at hsum; exact boolSum_inj_right _ hsum
        exact ⟨hr, ⟨hsum, hxor⟩, hs, hb⟩
    unfold cEnt at hHR_SB
    linarith
  rw [hpen, hc1, hc2a, hc2b, hc3a, hc3c]
  simp only [sub_zero, zero_add]
  congr 1; congr 1; ring

/-- **Exact multi-letter converse on `channelK`**: `relayCapacity channelK ≤ chongMotaniRate channelK`. -/
theorem relayCapacity_channelK_le_chongMotaniRate :
    relayCapacity channelK ≤ chongMotaniRate channelK := by
  have hCM0 : 0 ≤ chongMotaniRate channelK := by
    let pS : ProbDist (Fin 1) := ProbDist.uniform
    let pB : DMC (Fin 1) Bool := ⟨fun _ _ => 1 / 2, fun _ _ => by norm_num, fun _ => by simp⟩
    let base0 : ProbDist (Fin 1 × Bool × Bool) :=
      { pmf := fun t => pS.pmf t.1 * pB.trans t.1 t.2.1 * pB.trans t.1 t.2.2
        nonneg := fun t => by
          have := pS.nonneg t.1; have := pB.nonneg t.1 t.2.1; have := pB.nonneg t.1 t.2.2; positivity
        sum_one := by
          simp only [Fintype.sum_prod_type, ← Finset.mul_sum, pB.sum_one, mul_one]
          exact pS.sum_one }
    have heval := channelK_chongMotani_eval pS pB pB
    have hle := chongMotaniMinRate_le_chongMotaniRate channelK pS pB
      ⟨fun su x => if x.1 = su.2 then (1 / 2 : ℝ) else 0,
       fun _ _ => by split_ifs <;> norm_num,
       fun su => by rw [Fintype.sum_prod_type]; cases su.2 <;> simp⟩
      pB
      ⟨fun t v => if v = t.2.2.2 then 1 else 0,
       fun _ _ => by split_ifs <;> norm_num, fun _ => by simp⟩
    rw [heval] at hle
    have h1 := shannonEntropy_nonneg (base0.map fun t => boolSum t.2.1 t.2.2)
    have h2 := cEnt_nonneg base0 (fun t => t.2.1) Prod.fst
    have h3 := cEnt_nonneg base0 (fun t => t.2.2) Prod.fst
    have hmin : 0 ≤ min (shannonEntropy (base0.map fun t => boolSum t.2.1 t.2.2))
        (min (cEnt base0 (fun t => t.2.1) Prod.fst + 1)
             (cEnt base0 (fun t => t.2.1) Prod.fst + cEnt base0 (fun t => t.2.2) Prod.fst)) :=
      le_min h1 (le_min (by linarith) (by linarith))
    exact le_trans hmin hle
  refine relayCapacity_le_of_mi_le channelK (chongMotaniRate channelK) hCM0 fun n M hM enc relay => ?_
  by_cases hn : n = 0
  · subst hn
    have h0 : mutualInfo ((relayCodeJoint channelK 0 M hM enc relay).map fun mw => (mw.1, fun i => (mw.2 i).1)) = 0 := by
      rw [mutualInfo_eq_shannonEntropy_sub_cEnt]
      have hle := shannonEntropy_le_log2_card
        ((relayCodeJoint channelK 0 M hM enc relay).map fun mw => fun i => (mw.2 i).1)
      have hge := shannonEntropy_nonneg
        ((relayCodeJoint channelK 0 M hM enc relay).map fun mw => fun i => (mw.2 i).1)
      have hc0 := cEnt_nonneg (relayCodeJoint channelK 0 M hM enc relay)
        (fun mw => fun i => (mw.2 i).1) Prod.fst
      have hcle := cEnt_le_shannonEntropy (relayCodeJoint channelK 0 M hM enc relay)
        (fun mw => fun i => (mw.2 i).1) Prod.fst
      simp [log2] at hle
      linarith
    simp [h0]
  · classical
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    let P : ProbDist (Fin M × (Fin n → Bool)) := ProbDist.uniform.prod ProbDist.uniform
    let Pm : ProbDist (Fin M) := ProbDist.uniform
    let Pn : ProbDist (Fin n → Bool) := ProbDist.uniform
    let B (ω : Fin M × (Fin n → Bool)) (i : Fin n) : Bool := (enc ω.1 i).1
    let R (ω : Fin M × (Fin n → Bool)) (i : Fin n) : Bool :=
      relay i (fun j => (B ω ⟨j.1, Nat.lt_trans j.2 i.2⟩, ω.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩))
    let Bpre (i : Fin n) (ω : Fin M × (Fin n → Bool)) : Fin i.1 → Bool :=
      fun j => B ω ⟨j.1, Nat.lt_trans j.2 i.2⟩
    -- Time-sharing auxiliary `S := Σ i : Fin n, (Fin i.1 → Bool)`.
    let S := Σ i : Fin n, (Fin i.1 → Bool)
    let pPre (i : Fin n) (pre : Fin i.1 → Bool) : ℝ := (P.map (Bpre i)).pmf pre
    let pS : ProbDist S :=
      { pmf := fun s => pPre s.1 s.2 / (n : ℝ)
        nonneg := fun s => div_nonneg ((P.map (Bpre s.1)).nonneg s.2) hn_r.le
        sum_one := by
          rw [Fintype.sum_sigma]
          simp_rw [← Finset.sum_div, show ∀ i : Fin n, ∑ pre : Fin i.1 → Bool, pPre i pre = 1 from
            fun i => (P.map (Bpre i)).sum_one]
          simp [hn_r.ne'] }
    let pB : DMC S Bool :=
      ⟨fun s b =>
        if pPre s.1 s.2 = 0 then (if b then 1 else 0)
        else (P.map fun ω => (Bpre s.1 ω, B ω s.1)).pmf (s.2, b) / pPre s.1 s.2,
       fun s b => by
         split_ifs
         · norm_num
         · norm_num
         · exact div_nonneg ((P.map _).nonneg _) ((P.map _).nonneg _),
       fun s => by
         by_cases hz : pPre s.1 s.2 = 0
         · simp [hz]
         · simp only [hz, ↓reduceIte, ← Finset.sum_div]
           have hmarg : ∑ b : Bool, (P.map fun ω => (Bpre s.1 ω, B ω s.1)).pmf (s.2, b) = pPre s.1 s.2 := by
             simp only [pPre, ProbDist.map]; rw [Finset.sum_comm]
             refine Finset.sum_congr rfl fun ω _ => ?_
             rw [Finset.sum_eq_single (B ω s.1)]
             · simp [Prod.mk.injEq]
             · intro b _ hb; simp [Prod.mk.injEq, Ne.symm hb]
             · intro h; exact absurd (Finset.mem_univ _) h
           rw [hmarg, div_self hz]⟩
    let pR : DMC S Bool :=
      ⟨fun s r => ∑ ns : Fin n → Bool,
        if relay s.1 (fun j => (s.2 j, ns ⟨j.1, Nat.lt_trans j.2 s.1.2⟩)) = r then Pn.pmf ns else 0,
       fun s r => Finset.sum_nonneg fun ns _ => by split_ifs; exact Pn.nonneg ns; exact le_rfl,
       fun s => by
         rw [Finset.sum_comm]
         simp [Pn.sum_one]⟩
    -- Base distribution on `S × Bool × Bool`.
    let base : ProbDist (S × Bool × Bool) :=
      { pmf := fun t => pS.pmf t.1 * pB.trans t.1 t.2.1 * pR.trans t.1 t.2.2
        nonneg := fun t => mul_nonneg (mul_nonneg (pS.nonneg t.1) (pB.nonneg t.1 t.2.1)) (pR.nonneg t.1 t.2.2)
        sum_one := by
          simp only [Fintype.sum_prod_type, ← Finset.mul_sum, pR.sum_one, mul_one, pB.sum_one]
          exact pS.sum_one }
    -- Show `base` is the pushforward of `Unif(Fin n) × P` via `(i, ω) ↦ (⟨i, Bpre i ω⟩, B ω i, R ω i)`!
    let Q := ProbDist.uniform (α := Fin n)
    let QP : ProbDist (Fin n × (Fin M × (Fin n → Bool))) := Q.prod P
    let φ : Fin n × (Fin M × (Fin n → Bool)) → S × Bool × Bool :=
      fun x => (⟨x.1, Bpre x.1 x.2⟩, B x.2 x.1, R x.2 x.1)
    have hbase_eq : base = QP.map φ := by
      refine probDist_ext fun ⟨⟨i, pre⟩, b, r⟩ => ?_
      simp only [ProbDist.map, QP, ProbDist.prod, Q, ProbDist.uniform, Fintype.card_fin]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simp only [φ, Prod.mk.injEq]
        have hstep : (∑ ω : Fin M × (Fin n → Bool),
            if Bpre i ω = pre ∧ B ω i = b ∧ R ω i = r then (1 / (n : ℝ)) * P.pmf ω else 0) =
            (1 / (n : ℝ)) * ((P.map fun ω => (Bpre i ω, B ω i)).pmf (pre, b) * pR.trans ⟨i, pre⟩ r) := by
          trans (1 / (n : ℝ)) * ∑ ω : Fin M × (Fin n → Bool),
              if Bpre i ω = pre ∧ B ω i = b ∧ R ω i = r then P.pmf ω else 0
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
          congr 1
          simp only [ProbDist.map, P, ProbDist.prod, pR]
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hm : (fun j : Fin i.1 => (enc m ⟨j.1, Nat.lt_trans j.2 i.2⟩).1) = pre ∧ (enc m i).1 = b
          · have h1 : (∑ ns : Fin n → Bool,
                if (Bpre i (m, ns), B (m, ns) i) = (pre, b) then Pm.pmf m * Pn.pmf ns else 0) = Pm.pmf m := by
              have hb : ∀ ns, (Bpre i (m, ns), B (m, ns) i) = (pre, b) := fun _ => Prod.ext hm.1 hm.2
              simp [hb, ← Finset.mul_sum, Pn.sum_one]
            rw [h1, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ns _ => ?_
            have hR : R (m, ns) i = relay i (fun j => (pre j, ns ⟨j.1, Nat.lt_trans j.2 i.2⟩)) := by
              dsimp only [R]; congr 1; funext j; exact Prod.ext (congrFun hm.1 j) rfl
            have hBp : Bpre i (m, ns) = pre := hm.1
            have hBi : B (m, ns) i = b := hm.2
            simp only [hBp, hBi, hR, true_and, mul_ite, mul_zero]; rfl
          · have h1 : (∑ ns : Fin n → Bool,
                if (Bpre i (m, ns), B (m, ns) i) = (pre, b) then Pm.pmf m * Pn.pmf ns else 0) = 0 := by
              refine Finset.sum_eq_zero fun ns _ => ?_
              have hne : (Bpre i (m, ns), B (m, ns) i) ≠ (pre, b) := fun h => hm ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
              simp [hne]
            rw [h1, zero_mul]
            refine Finset.sum_eq_zero fun ns _ => ?_
            have hne : ¬ (Bpre i (m, ns) = pre ∧ B (m, ns) i = b ∧ R (m, ns) i = r) := fun h => hm ⟨h.1, h.2.1⟩
            simp [hne]
        have hstep' : (∑ ω : Fin M × (Fin n → Bool),
            if Bpre i ω = pre ∧ B ω i = b ∧ R ω i = r then (1 / (n : ℝ)) * P.pmf ω else 0) =
            ∑ ω : Fin M × (Fin n → Bool),
              if (⟨i, Bpre i ω⟩ : S) = ⟨i, pre⟩ ∧ B ω i = b ∧ R ω i = r then (1 / (n : ℝ)) * P.pmf ω else 0 :=
          Finset.sum_congr rfl fun ω _ => by simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq]
        rw [← hstep', hstep]
        dsimp only [base, pS, pB]
        by_cases hz : pPre i pre = 0
        · simp only [hz, zero_div, zero_mul]
          have hjoint0 : (P.map fun ω => (Bpre i ω, B ω i)).pmf (pre, b) = 0 := by
            have hle : (P.map fun ω => (Bpre i ω, B ω i)).pmf (pre, b) ≤ pPre i pre := by
              simp only [pPre, ProbDist.map]
              exact Finset.sum_le_sum fun ω _ => by
                split_ifs with h1 h2
                · exact le_rfl
                · exact absurd (Prod.mk.inj h1).1 h2
                · exact P.nonneg ω
                · exact le_rfl
            linarith [(P.map fun ω => (Bpre i ω, B ω i)).nonneg (pre, b)]
          rw [hjoint0, zero_mul, mul_zero]
        · simp only [hz, ↓reduceIte]
          field_simp [hz, hn_r.ne']
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun ω _ => ?_
        rw [ite_eq_right]
        intro h
        exact hi' (congrArg Sigma.fst (Prod.mk.inj h).1)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hQP_fst : ∀ i : Fin n, (QP.map Prod.fst).pmf i = (1 / (n : ℝ)) := fun i => by
      simp only [ProbDist.map, QP, ProbDist.prod, Q, ProbDist.uniform, Fintype.card_fin]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simp only [↓reduceIte, ← Finset.mul_sum, P.sum_one, mul_one]
      · intro i' _ hi'; exact Finset.sum_eq_zero fun _ _ => by simp [hi']
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Relate entropies of `base` to time averages over `i : Fin n`!
    have hH_sum : (∑ i : Fin n, shannonEntropy (P.map fun ω => boolSum (B ω i) (R ω i))) / (n : ℝ) ≤
        shannonEntropy (base.map fun t => boolSum t.2.1 t.2.2) := by
      -- `H(Y₁_Q | Q) ≤ H(Y₁_Q)`!
      have hdrop := cEnt_le_shannonEntropy QP (fun x => boolSum (B x.2 x.1) (R x.2 x.1)) Prod.fst
      have hmap_eq : QP.map (fun x => boolSum (B x.2 x.1) (R x.2 x.1)) =
          base.map (fun t => boolSum t.2.1 t.2.2) := by
        rw [hbase_eq, map_comp_probDist]; rfl
      rw [hmap_eq] at hdrop
      have hcQ : cEnt QP (fun x => boolSum (B x.2 x.1) (R x.2 x.1)) Prod.fst =
          (∑ i : Fin n, shannonEntropy (P.map fun ω => boolSum (B ω i) (R ω i))) / (n : ℝ) := by
        let K : DMC (Fin n) (Fin 3) :=
          ⟨fun i y => (P.map fun ω => boolSum (B ω i) (R ω i)).pmf y,
           fun i y => (P.map _).nonneg y, fun i => (P.map _).sum_one⟩
        have hK : ∀ i y, (QP.map fun x => (x.1, boolSum (B x.2 x.1) (R x.2 x.1))).pmf (i, y) =
            (QP.map Prod.fst).pmf i * K.trans i y := by
          intro i y
          rw [hQP_fst i]
          simp only [ProbDist.map, QP, ProbDist.prod, Q, ProbDist.uniform, Fintype.card_fin, K]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
          · simp only [Prod.mk.injEq, true_and]
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
          · intro i' _ hi'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hi']
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsw : cEnt QP (fun x => boolSum (B x.2 x.1) (R x.2 x.1)) Prod.fst =
            shannonEntropy (QP.map fun x => (x.1, boolSum (B x.2 x.1) (R x.2 x.1))) -
              shannonEntropy (QP.map Prod.fst) := by
          unfold cEnt; congr 1
          exact shannonEntropy_map_eq_of_iff QP _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
        rw [hsw, shannonEntropy_pair_sub_fst_of_kernel QP Prod.fst _ K hK]
        simp_rw [hQP_fst, ← Finset.mul_sum, one_div, inv_mul_eq_div]
        rfl
      linarith
    -- Compute `cEnt base (B) S = (1/n) ∑ i, cEnt P (B · i) (Bpre i)` and similarly for `R`!
    have hc_avg (F : (Fin n) → (Fin M × (Fin n → Bool)) → Bool)
        (g : S × Bool × Bool → Bool) (hg : ∀ x, g (φ x) = F x.1 x.2) :
        cEnt base g Prod.fst =
          (∑ i : Fin n, cEnt P (F i) (Bpre i)) / (n : ℝ) := by
      have h1 : cEnt base g Prod.fst = cEnt QP (fun x => F x.1 x.2) (fun x => (⟨x.1, Bpre x.1 x.2⟩ : S)) := by
        rw [hbase_eq]; unfold cEnt; simp only [map_comp_probDist, Function.comp_def, φ, hg]
      rw [h1]
      -- Use `H(F_Q | Q, Bpre_Q) = H(Q, Bpre_Q, F_Q) - H(Q, Bpre_Q)` via kernel from `Q = i`!
      have hnum : shannonEntropy (QP.map fun x => (F x.1 x.2, (⟨x.1, Bpre x.1 x.2⟩ : S))) -
          shannonEntropy (QP.map Prod.fst) =
          (∑ i : Fin n, shannonEntropy (P.map fun ω => (F i ω, Bpre i ω))) / (n : ℝ) := by
        let K : DMC (Fin n) (Bool × S) :=
          ⟨fun i p => (P.map fun ω => (F i ω, (⟨i, Bpre i ω⟩ : S))).pmf p,
           fun _ _ => (P.map _).nonneg _, fun _ => (P.map _).sum_one⟩
        have hK : ∀ i p, (QP.map fun x => (x.1, (F x.1 x.2, (⟨x.1, Bpre x.1 x.2⟩ : S)))).pmf (i, p) =
            (QP.map Prod.fst).pmf i * K.trans i p := by
          intro i p
          rw [hQP_fst i]
          simp only [ProbDist.map, QP, ProbDist.prod, Q, ProbDist.uniform, Fintype.card_fin, K]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
          · simp only [Prod.mk.injEq, true_and]
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
          · intro i' _ hi'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hi']
          · intro h; exact absurd (Finset.mem_univ _) h
        have hiff : shannonEntropy (QP.map fun x => (F x.1 x.2, (⟨x.1, Bpre x.1 x.2⟩ : S))) =
            shannonEntropy (QP.map fun x => (x.1, (F x.1 x.2, (⟨x.1, Bpre x.1 x.2⟩ : S)))) :=
          shannonEntropy_map_eq_of_iff QP _ _ fun x₁ x₂ => by
            simp only [Prod.mk.injEq, Sigma.mk.inj_iff]
            exact ⟨fun ⟨hF, hi, hpre⟩ => ⟨hi, hF, hi, hpre⟩, fun ⟨_, hF, hi, hpre⟩ => ⟨hF, hi, hpre⟩⟩
        rw [hiff, shannonEntropy_pair_sub_fst_of_kernel QP Prod.fst _ K hK]
        simp_rw [hQP_fst, ← Finset.mul_sum, one_div, inv_mul_eq_div]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        exact shannonEntropy_map_eq_of_iff P _ _ fun ω₁ ω₂ => by
          simp only [Prod.mk.injEq, Sigma.mk.inj_iff, true_and, heq_eq_eq]
      have hden : shannonEntropy (QP.map fun x => (⟨x.1, Bpre x.1 x.2⟩ : S)) -
          shannonEntropy (QP.map Prod.fst) =
          (∑ i : Fin n, shannonEntropy (P.map (Bpre i))) / (n : ℝ) := by
        let K : DMC (Fin n) S :=
          ⟨fun i s => (P.map fun ω => (⟨i, Bpre i ω⟩ : S)).pmf s,
           fun _ _ => (P.map _).nonneg _, fun _ => (P.map _).sum_one⟩
        have hK : ∀ i s, (QP.map fun x => (x.1, (⟨x.1, Bpre x.1 x.2⟩ : S))).pmf (i, s) =
            (QP.map Prod.fst).pmf i * K.trans i s := by
          intro i s
          rw [hQP_fst i]
          simp only [ProbDist.map, QP, ProbDist.prod, Q, ProbDist.uniform, Fintype.card_fin, K]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
          · simp only [Prod.mk.injEq, true_and]
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
          · intro i' _ hi'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hi']
          · intro h; exact absurd (Finset.mem_univ _) h
        have hiff : shannonEntropy (QP.map fun x => (⟨x.1, Bpre x.1 x.2⟩ : S)) =
            shannonEntropy (QP.map fun x => (x.1, (⟨x.1, Bpre x.1 x.2⟩ : S))) :=
          shannonEntropy_map_eq_of_iff QP _ _ fun x₁ x₂ => by
            simp only [Prod.mk.injEq, Sigma.mk.inj_iff]
            exact ⟨fun ⟨hi, hpre⟩ => ⟨hi, hi, hpre⟩, fun ⟨_, hi, hpre⟩ => ⟨hi, hpre⟩⟩
        rw [hiff, shannonEntropy_pair_sub_fst_of_kernel QP Prod.fst _ K hK]
        simp_rw [hQP_fst, ← Finset.mul_sum, one_div, inv_mul_eq_div]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        exact shannonEntropy_map_eq_of_iff P _ _ fun ω₁ ω₂ =>
          ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.mp h).2, fun h => by rw [h]⟩
      unfold cEnt at *
      rw [Finset.sum_sub_distrib, sub_div]
      linarith
    have hcB_avg := hc_avg (fun i ω => B ω i) (fun t => t.2.1) (fun _ => rfl)
    have hcR_avg := hc_avg (fun i ω => R ω i) (fun t => t.2.2) (fun _ => rfl)
    -- `H(R | S) ≤ 1` since `R : Bool`.
    have hHR_le1 : cEnt base (fun t => t.2.2) Prod.fst ≤ 1 := by
      have h := cEnt_le_log2_card base (fun t => t.2.2) Prod.fst
      simp [Fintype.card_bool, log2, (Real.log_pos one_lt_two).ne'] at h
      exact h
    obtain ⟨hB1, hB2⟩ := channelK_multiletter_bounds n M hM enc relay
    have hCM_le : min (shannonEntropy (base.map fun t => boolSum t.2.1 t.2.2))
        (min (cEnt base (fun t => t.2.1) Prod.fst + 1)
             (cEnt base (fun t => t.2.1) Prod.fst + cEnt base (fun t => t.2.2) Prod.fst)) ≤
        chongMotaniRate channelK := by
      rw [← channelK_chongMotani_eval pS pB pR]
      exact chongMotaniMinRate_le_chongMotaniRate channelK pS pB _ pR _
    have h1 : mutualInfo ((relayCodeJoint channelK n M hM enc relay).map fun mw => (mw.1, fun i => (mw.2 i).1)) ≤
        (n : ℝ) * shannonEntropy (base.map fun t => boolSum t.2.1 t.2.2) := by
      have := (div_le_iff₀ hn_r).mp hH_sum
      linarith
    have h2 : mutualInfo ((relayCodeJoint channelK n M hM enc relay).map fun mw => (mw.1, fun i => (mw.2 i).1)) ≤
        (n : ℝ) * (cEnt base (fun t => t.2.1) Prod.fst + cEnt base (fun t => t.2.2) Prod.fst) := by
      rw [hcB_avg, hcR_avg, ← add_div, ← Finset.sum_add_distrib]
      have : (n : ℝ) * ((∑ i : Fin n, (cEnt P (fun ω => B ω i) (Bpre i) +
          cEnt P (fun ω => R ω i) (Bpre i))) / (n : ℝ)) =
          ∑ i : Fin n, (cEnt P (fun ω => B ω i) (Bpre i) + cEnt P (fun ω => R ω i) (Bpre i)) := by
        field_simp [hn_r.ne']
      linarith
    have h3 : mutualInfo ((relayCodeJoint channelK n M hM enc relay).map fun mw => (mw.1, fun i => (mw.2 i).1)) ≤
        (n : ℝ) * (cEnt base (fun t => t.2.1) Prod.fst + 1) := by
      nlinarith
    have hmin_le : mutualInfo ((relayCodeJoint channelK n M hM enc relay).map fun mw => (mw.1, fun i => (mw.2 i).1)) ≤
        (n : ℝ) * min (shannonEntropy (base.map fun t => boolSum t.2.1 t.2.2))
          (min (cEnt base (fun t => t.2.1) Prod.fst + 1)
               (cEnt base (fun t => t.2.1) Prod.fst + cEnt base (fun t => t.2.2) Prod.fst)) := by
      rw [mul_min_of_nonneg _ _ hn_r.le, mul_min_of_nonneg _ _ hn_r.le]
      exact le_min h1 (le_min h3 h2)
    exact le_trans hmin_le (mul_le_mul_of_nonneg_left hCM_le hn_r.le)

/-! ### 5. Explicit Rational `p = 19/80` Witness & Chong–Motani Remark 6 Resolution -/

/-- Explicit rational `p = 19/80` Chong–Motani witness on `channelK`, certifying
    `15817 / 10000 < chongMotaniRate channelK`. -/
theorem chongMotaniRate_channelK_gt :
    (15817 / 10000 : ℝ) < chongMotaniRate channelK := by
  let pS : ProbDist Bool := ProbDist.uniform
  let pB : DMC Bool Bool :=
    ⟨fun s b => if s = b then (61 / 80 : ℝ) else (19 / 80 : ℝ),
     fun s b => by split_ifs <;> norm_num,
     fun s => by cases s <;> simp <;> norm_num⟩
  let base : ProbDist (Bool × Bool × Bool) :=
    { pmf := fun t => pS.pmf t.1 * pB.trans t.1 t.2.1 * pB.trans t.1 t.2.2
      nonneg := fun t => mul_nonneg (mul_nonneg (pS.nonneg t.1) (pB.nonneg t.1 t.2.1)) (pB.nonneg t.1 t.2.2)
      sum_one := by
        simp only [Fintype.sum_prod_type, ← Finset.mul_sum, pB.sum_one, mul_one]
        exact pS.sum_one }
  have hle := chongMotaniMinRate_le_chongMotaniRate channelK pS pB
    ⟨fun su x => if x.1 = su.2 then (1 / 2 : ℝ) else 0,
     fun _ _ => by split_ifs <;> norm_num,
     fun su => by rw [Fintype.sum_prod_type]; cases su.2 <;> simp⟩
    pB
    ⟨fun t v => if v = t.2.2.2 then 1 else 0,
     fun _ _ => by split_ifs <;> norm_num, fun _ => by simp⟩
  rw [channelK_chongMotani_eval pS pB pB] at hle
  -- Evaluate the three terms of `base` explicitly!
  have hH_sum : shannonEntropy (base.map fun t => boolSum t.2.1 t.2.2) =
      binaryEntropy (1159 / 3200 : ℝ) + 2041 / 3200 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hpmf0 : (base.map fun t => boolSum t.2.1 t.2.2).pmf 0 = 2041 / 6400 := by
      classical
      simp only [ProbDist.map, base, pS, pB, ProbDist.uniform, Fintype.sum_prod_type,
        Fintype.sum_bool, Fintype.card_bool, boolSum]
      norm_num
    have hpmf1 : (base.map fun t => boolSum t.2.1 t.2.2).pmf 1 = 1159 / 3200 := by
      classical
      simp only [ProbDist.map, base, pS, pB, ProbDist.uniform, Fintype.sum_prod_type,
        Fintype.sum_bool, Fintype.card_bool, boolSum]
      norm_num
    have hpmf2 : (base.map fun t => boolSum t.2.1 t.2.2).pmf 2 = 2041 / 6400 := by
      classical
      simp only [ProbDist.map, base, pS, pB, ProbDist.uniform, Fintype.sum_prod_type,
        Fintype.sum_bool, Fintype.card_bool, boolSum]
      norm_num
    unfold shannonEntropy
    rw [Fin.sum_univ_three, hpmf0, hpmf1, hpmf2]
    unfold binaryEntropy negPLogP log2
    norm_num
    rw [show (2041 / 6400 : ℝ) = (2041 / 3200 : ℝ) / 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    field_simp [hlog2_pos.ne']
    ring
  have hHB : cEnt base (fun t => t.2.1) Prod.fst = binaryEntropy (19 / 80 : ℝ) := by
    have hsw : cEnt base (fun t => t.2.1) Prod.fst =
        shannonEntropy (base.map fun t => (t.1, t.2.1)) - shannonEntropy (base.map Prod.fst) := by
      unfold cEnt; congr 1
      exact shannonEntropy_map_eq_of_iff base _ _ fun _ _ => by simp only [Prod.mk.injEq]; tauto
    have hK : ∀ s b, (base.map fun t => (t.1, t.2.1)).pmf (s, b) =
        (base.map Prod.fst).pmf s * pB.trans s b := by
      classical
      intro s b
      have h1 : (base.map Prod.fst).pmf s = pS.pmf s := by
        simp only [ProbDist.map, base]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
        · simp only [↓reduceIte, Fintype.sum_prod_type, ← Finset.mul_sum, pB.sum_one, mul_one]
        · intro s' _ hs'; exact Finset.sum_eq_zero fun _ _ => by simp [hs']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1]
      simp only [ProbDist.map, base]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
        · simp only [↓reduceIte, ← Finset.mul_sum, pB.sum_one, mul_one]
        · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s' _ hs'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hs']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsw, shannonEntropy_pair_sub_fst_of_kernel base Prod.fst (fun t => t.2.1) pB hK]
    have hrow : ∀ s : Bool, shannonEntropy ⟨pB.trans s, pB.nonneg s, pB.sum_one s⟩ =
        binaryEntropy (19 / 80 : ℝ) := by
      intro s
      unfold shannonEntropy binaryEntropy
      rw [Fintype.sum_bool]
      cases s <;> simp [pB] <;> norm_num; ring
    simp_rw [hrow, mul_comm _ (binaryEntropy _), ← Finset.mul_sum, (base.map Prod.fst).sum_one, mul_one]
  have hHR : cEnt base (fun t => t.2.2) Prod.fst = binaryEntropy (19 / 80 : ℝ) := by
    have heq : cEnt base (fun t => t.2.2) Prod.fst = cEnt base (fun t => t.2.1) Prod.fst := by
      let sw : Bool × Bool × Bool ≃ Bool × Bool × Bool :=
        { toFun := fun t => (t.1, t.2.2, t.2.1), invFun := fun t => (t.1, t.2.2, t.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have hbase_sw : base.map sw = base := by
        classical
        refine probDist_ext fun ⟨s, b, r⟩ => ?_
        simp only [ProbDist.map, base]
        rw [Finset.sum_eq_single (s, r, b)]
        · simp [sw]; ring
        · intro t _ hne
          have : sw t ≠ (s, b, r) := fun h => hne (by simpa [sw] using congrArg sw.symm h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      unfold cEnt
      conv_lhs => rw [← hbase_sw]
      simp only [map_comp_probDist, Function.comp_def]
      rfl
    rw [heq, hHB]
  rw [hH_sum, hHB, hHR] at hle
  have h1 := c1_19_80_gt
  have h3 := two_mul_binaryEntropy_19_80_gt
  have h2 : (15817 / 10000 : ℝ) < binaryEntropy (19 / 80 : ℝ) + 1 := by linarith
  have hmin : (15817 / 10000 : ℝ) < min (binaryEntropy (1159 / 3200 : ℝ) + 2041 / 3200)
      (min (binaryEntropy (19 / 80 : ℝ) + 1) (binaryEntropy (19 / 80 : ℝ) + binaryEntropy (19 / 80 : ℝ))) :=
    lt_min h1 (lt_min h2 (by linarith))
  linarith

/-- **Resolution of Chong–Motani (2011) Remark 6**: Chong–Motani Theorem 2 is strictly larger than
    Cover–El Gamal Theorem 7 on `channelK` (`3/2 < 1.5817 < R_CM(K)`). -/
theorem chongMotani_remark6_resolution :
    coverElGamalTheorem7Rate channelK < chongMotaniRate channelK :=
  lt_of_le_of_lt coverElGamalTheorem7Rate_channelK_le
    (lt_trans (by norm_num) chongMotaniRate_channelK_gt)

end InfoTheory.Solutions.RelayChannelSupport.ChongMotani
