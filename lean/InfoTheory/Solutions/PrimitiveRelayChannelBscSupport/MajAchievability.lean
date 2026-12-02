import InfoTheory.Problems.PrimitiveRelayChannelBsc
import InfoTheory.Bridge.ChannelAchievability
import InfoTheory.Known.Certificates.PrimitiveRelayChannelBsc

/-!
# 3-Repetition Majority-Forwarding Achievability

For the symmetric primitive BSC relay channel `bscRelayBroadcast p p` with relay bit-pipe rate
`R₀ = 1 / 3`, repeating each coded bit `3` times (`enc m` repeats every symbol of an outer length-`k`
code on blocks of length `3`, padding the remaining `n - 3 k < 3` coordinates with `false`) and
having the relay forward the 1-bit majority `maj3` of each length-`3` block turns `3` channel uses
into a single use of the memoryless binary-input DMC `W_eff = bscRelayBroadcast q q` where
`q = 3 p^2 (1 - p) + p^3`.

No Slepian–Wolf binning or randomized relay map is needed: `k = n / 3` raw majority bits fit
directly into `M₀ = max 1 ⌊2^(n / 3)⌋`, and `InfoTheory.Bridge.dmc_random_coding_bound` yields
operational achievability of every rate `0 ≤ R < I_unif(W_eff) / 3`, hence
`I_unif(W_eff) / 3 ≤ primitiveBscRelayCapacity p p ... (1 / 3)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Known.Certificates.PrimitiveRelayChannelBsc

namespace InfoTheory.Solutions.PrimitiveRelayChannelBscSupport

/-! ### 1. Majority-of-3 function and single-block channel law -/

/-- Majority vote of three bits. -/
def maj3 (v : Fin 3 → Bool) : Bool :=
  (v 0 && v 1) || (v 0 && v 2) || (v 1 && v 2)

/-- Equivalence `(Fin 3 → Bool) ≃ Bool × Bool × Bool`. -/
private def fin3BoolEquiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun v := (v 0, v 1, v 2)
  invFun t i := match i with
    | ⟨0, _⟩ => t.1
    | ⟨1, _⟩ => t.2.1
    | ⟨2, _⟩ => t.2.2
  left_inv v := by
    funext i
    fin_cases i <;> rfl
  right_inv t := by
    rcases t with ⟨a, b, c⟩
    rfl

private lemma sum_bsc_maj3 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x b : Bool) :
    ∑ v : Fin 3 → Bool,
      (if maj3 v = b then ((bsc p hp0 hp1).power 3).trans (fun _ => x) v else 0) =
    if x = b then 1 - (3 * p ^ 2 * (1 - p) + p ^ 3) else 3 * p ^ 2 * (1 - p) + p ^ 3 := by
  have hsum :
      ∑ v : Fin 3 → Bool,
        (if maj3 v = b then ((bsc p hp0 hp1).power 3).trans (fun _ => x) v else 0) =
      ∑ t : Bool × Bool × Bool,
        (if ((t.1 && t.2.1) || (t.1 && t.2.2) || (t.2.1 && t.2.2)) = b then
          (if x = t.1 then 1 - p else p) *
          (if x = t.2.1 then 1 - p else p) *
          (if x = t.2.2 then 1 - p else p) else 0) := by
    refine Fintype.sum_equiv fin3BoolEquiv _ _ fun v => ?_
    simp only [fin3BoolEquiv, Equiv.coe_fn_mk, maj3, DMC.power, Fin.prod_univ_three, bsc]
    rfl
  rw [hsum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases x <;> cases b <;> simp <;> ring

private def fin3ProdBoolEquiv : (Fin 3 → Bool × Bool) ≃ (Fin 3 → Bool) × (Fin 3 → Bool) where
  toFun y := (fun j => (y j).1, fun j => (y j).2)
  invFun uv j := (uv.1 j, uv.2 j)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Passing `(x, x, x)` through `3` independent uses of `bscRelayBroadcast p p` and applying
    `maj3` to destination and relay blocks yields `bscRelayBroadcast q q` with
    `q = 3 p^2 (1 - p) + p^3`. -/
lemma sum_bscRelayBroadcast_maj3 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ 3 * p ^ 2 * (1 - p) + p ^ 3) (hq1 : 3 * p ^ 2 * (1 - p) + p ^ 3 ≤ 1)
    (x : Bool) (z : Bool × Bool) :
    ∑ y : Fin 3 → Bool × Bool,
      (if (maj3 (fun j => (y j).1), maj3 (fun j => (y j).2)) = z then
        ((bscRelayBroadcast p p hp0 hp1 hp0 hp1).power 3).trans (fun _ => x) y else 0) =
    (bscRelayBroadcast (3 * p ^ 2 * (1 - p) + p ^ 3) (3 * p ^ 2 * (1 - p) + p ^ 3)
      hq0 hq1 hq0 hq1).trans x z := by
  rcases z with ⟨z1, z2⟩
  have hfact : ∀ y : Fin 3 → Bool × Bool,
      ((bscRelayBroadcast p p hp0 hp1 hp0 hp1).power 3).trans (fun _ => x) y =
        ((bsc p hp0 hp1).power 3).trans (fun _ => x) (fun j => (y j).1) *
        ((bsc p hp0 hp1).power 3).trans (fun _ => x) (fun j => (y j).2) := fun y => by
    dsimp only [DMC.power, bscRelayBroadcast, bsc]
    exact Finset.prod_mul_distrib
  have hsum :
      ∑ y : Fin 3 → Bool × Bool,
        (if (maj3 (fun j => (y j).1), maj3 (fun j => (y j).2)) = (z1, z2) then
          ((bscRelayBroadcast p p hp0 hp1 hp0 hp1).power 3).trans (fun _ => x) y else 0) =
      ∑ uv : (Fin 3 → Bool) × (Fin 3 → Bool),
        (if maj3 uv.1 = z1 then ((bsc p hp0 hp1).power 3).trans (fun _ => x) uv.1 else 0) *
        (if maj3 uv.2 = z2 then ((bsc p hp0 hp1).power 3).trans (fun _ => x) uv.2 else 0) := by
    refine Fintype.sum_equiv fin3ProdBoolEquiv _ _ fun y => ?_
    rw [hfact y]
    simp only [fin3ProdBoolEquiv, Equiv.coe_fn_mk, Prod.mk.injEq]
    by_cases h1 : maj3 (fun j => (y j).1) = z1 <;>
      by_cases h2 : maj3 (fun j => (y j).2) = z2 <;> simp [h1, h2]
  rw [hsum, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_bsc_maj3 p hp0 hp1 x z1, sum_bsc_maj3 p hp0 hp1 x z2]
  rfl

/-! ### 2. `k`-block majority lifting and tail padding -/

/-- Block-wise majority map on `k` blocks of length `3`. -/
private def blockMaj {k : ℕ} (yb : Fin k → Fin 3 → Bool × Bool) : Fin k → Bool × Bool :=
  fun t => (maj3 (fun j => (yb t j).1), maj3 (fun j => (yb t j).2))

/-- Pushing a product of `k` length-`3` blocks forward through `blockMaj` gives `(W_eff)^k`. -/
private lemma sum_blocks_maj3 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ 3 * p ^ 2 * (1 - p) + p ^ 3) (hq1 : 3 * p ^ 2 * (1 - p) + p ^ 3 ≤ 1)
    (k : ℕ) (u : Fin k → Bool) (f : (Fin k → Bool × Bool) → ℝ) :
    ∑ yb : Fin k → Fin 3 → Bool × Bool,
      (∏ t : Fin k, ((bscRelayBroadcast p p hp0 hp1 hp0 hp1).power 3).trans (fun _ => u t) (yb t)) *
        f (blockMaj yb) =
    ∑ z : Fin k → Bool × Bool,
      ((bscRelayBroadcast (3 * p ^ 2 * (1 - p) + p ^ 3) (3 * p ^ 2 * (1 - p) + p ^ 3)
        hq0 hq1 hq0 hq1).power k).trans u z * f z := by
  classical
  set W := bscRelayBroadcast p p hp0 hp1 hp0 hp1
  set W_eff := bscRelayBroadcast (3 * p ^ 2 * (1 - p) + p ^ 3) (3 * p ^ 2 * (1 - p) + p ^ 3)
    hq0 hq1 hq0 hq1
  have hgroup :
      ∑ yb : Fin k → Fin 3 → Bool × Bool,
        (∏ t : Fin k, (W.power 3).trans (fun _ => u t) (yb t)) * f (blockMaj yb) =
      ∑ z : Fin k → Bool × Bool,
        (∑ yb : Fin k → Fin 3 → Bool × Bool,
          if blockMaj yb = z then ∏ t : Fin k, (W.power 3).trans (fun _ => u t) (yb t) else 0) *
          f z := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun yb _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hgroup]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  have hprod_ite : ∀ yb : Fin k → Fin 3 → Bool × Bool,
      (if blockMaj yb = z then ∏ t : Fin k, (W.power 3).trans (fun _ => u t) (yb t) else 0) =
      ∏ t : Fin k, (if (maj3 (fun j => (yb t j).1), maj3 (fun j => (yb t j).2)) = z t then
        (W.power 3).trans (fun _ => u t) (yb t) else 0) := fun yb => by
    by_cases h : blockMaj yb = z
    · rw [ite_eq_left h]
      refine Finset.prod_congr rfl fun t _ => ?_
      have ht : (maj3 (fun j => (yb t j).1), maj3 (fun j => (yb t j).2)) = z t := congrFun h t
      rw [ite_eq_left ht]
    · rw [ite_eq_right h]
      have hex : ∃ t : Fin k,
          (maj3 (fun j => (yb t j).1), maj3 (fun j => (yb t j).2)) ≠ z t := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      obtain ⟨t₀, ht₀⟩ := hex
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ t₀) (ite_eq_right ht₀)
  simp_rw [hprod_ite]
  have hps :
      ∑ yb : Fin k → Fin 3 → Bool × Bool,
        ∏ t : Fin k, (if (maj3 (fun j => (yb t j).1), maj3 (fun j => (yb t j).2)) = z t then
          (W.power 3).trans (fun _ => u t) (yb t) else 0) =
      ∏ t : Fin k, ∑ y : Fin 3 → Bool × Bool,
        (if (maj3 (fun j => (y j).1), maj3 (fun j => (y j).2)) = z t then
          (W.power 3).trans (fun _ => u t) y else 0) :=
    (Fintype.prod_sum (fun t y =>
      if (maj3 (fun j => (y j).1), maj3 (fun j => (y j).2)) = z t then
        (W.power 3).trans (fun _ => u t) y else 0)).symm
  refine hps.trans ?_
  unfold DMC.power
  refine Finset.prod_congr rfl fun t _ => ?_
  exact sum_bscRelayBroadcast_maj3 p hp0 hp1 hq0 hq1 (u t) (z t)

/-- Index equivalence splitting `Fin n` (with `3 * k ≤ n`) into `Fin k × Fin 3` plus tail
    `Fin (n - 3 * k)`. -/
private def splitBlocksEquiv (n k : ℕ) (h : 3 * k ≤ n) :
    Fin n ≃ (Fin k × Fin 3) ⊕ Fin (n - 3 * k) where
  toFun i :=
    if hi : i.val < 3 * k then
      Sum.inl (⟨i.val / 3, by omega⟩, ⟨i.val % 3, by omega⟩)
    else
      Sum.inr ⟨i.val - 3 * k, by omega⟩
  invFun s := match s with
    | Sum.inl (t, j) => ⟨3 * t.val + j.val, by omega⟩
    | Sum.inr r => ⟨3 * k + r.val, by omega⟩
  left_inv i := by
    by_cases hi : i.val < 3 * k
    · simp only [hi, ↓reduceDIte]
      ext; dsimp only; omega
    · simp only [hi, ↓reduceDIte]
      ext; dsimp only; omega
  right_inv s := by
    cases s with
    | inl tj =>
      rcases tj with ⟨t, j⟩
      have hlt : 3 * t.val + j.val < 3 * k := by omega
      simp only [hlt, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq]
      constructor <;> (ext; dsimp only; omega)
    | inr r =>
      have hge : ¬ (3 * k + r.val < 3 * k) := by omega
      simp only [hge, ↓reduceDIte, Sum.inr.injEq]
      ext; dsimp only; omega

/-- Function-space equivalence corresponding to `splitBlocksEquiv`. -/
private def splitFunEquiv (n k : ℕ) (h : 3 * k ≤ n) (α : Type*) :
    (Fin n → α) ≃ (Fin k → Fin 3 → α) × (Fin (n - 3 * k) → α) :=
  ((Equiv.arrowCongr (splitBlocksEquiv n k h) (Equiv.refl α)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (Equiv.prodCongr (Equiv.curry (Fin k) (Fin 3) α) (Equiv.refl _))

/-- Lifting a length-`k` code for `W_eff = bscRelayBroadcast q q` to a length-`n` primitive relay
    code for `W = bscRelayBroadcast p p` whenever `3 * k ≤ n` and `2^k ≤ M₀`. -/
lemma lift_maj3_code (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ 3 * p ^ 2 * (1 - p) + p ^ 3) (hq1 : 3 * p ^ 2 * (1 - p) + p ^ 3 ≤ 1)
    {n k M M₀ : ℕ} (hkn : 3 * k ≤ n) (hM : 0 < M) (hM₀ : 2 ^ k ≤ M₀)
    (enc' : Fin M → Fin k → Bool) (dec' : (Fin k → Bool × Bool) → Fin M) :
    ∃ (enc : Fin M → Fin n → Bool) (relay : (Fin n → Bool) → Fin M₀)
      (dec : (Fin n → Bool) → Fin M₀ → Fin M),
      ((1 : ℝ) / (M : ℝ)) *
        ∑ m : Fin M, ∑ y : Fin n → Bool × Bool,
          (if dec (fun i => (y i).1) (relay (fun i => (y i).2)) ≠ m then
            ((bscRelayBroadcast p p hp0 hp1 hp0 hp1).power n).trans (enc m) y else 0) =
      dmcAvgError
        (bscRelayBroadcast (3 * p ^ 2 * (1 - p) + p ^ 3) (3 * p ^ 2 * (1 - p) + p ^ 3)
          hq0 hq1 hq0 hq1)
        k M enc' dec' := by
  classical
  set W := bscRelayBroadcast p p hp0 hp1 hp0 hp1
  set W_eff := bscRelayBroadcast (3 * p ^ 2 * (1 - p) + p ^ 3) (3 * p ^ 2 * (1 - p) + p ^ 3)
    hq0 hq1 hq0 hq1
  have hcard : Fintype.card (Fin k → Bool) ≤ Fintype.card (Fin M₀) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]
    exact hM₀
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hinv : ∀ v, Function.invFun emb (emb v) = v := Function.leftInverse_invFun emb.injective
  let enc : Fin M → Fin n → Bool := fun m i =>
    if hi : i.val < 3 * k then enc' m ⟨i.val / 3, by omega⟩ else false
  let relay : (Fin n → Bool) → Fin M₀ := fun yr =>
    emb (fun t : Fin k => maj3 (fun j : Fin 3 => yr ⟨3 * t.val + j.val, by omega⟩))
  let dec : (Fin n → Bool) → Fin M₀ → Fin M := fun y₁ r =>
    dec' (fun t : Fin k =>
      (maj3 (fun j : Fin 3 => y₁ ⟨3 * t.val + j.val, by omega⟩), Function.invFun emb r t))
  refine ⟨enc, relay, dec, ?_⟩
  have hMne : M ≠ 0 := hM.ne'
  unfold dmcAvgError
  rw [ite_eq_right hMne]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  -- Reindex `y : Fin n → Bool × Bool` via `splitFunEquiv n k hkn`
  have hreidx :
      ∑ y : Fin n → Bool × Bool,
        (if dec (fun i => (y i).1) (relay (fun i => (y i).2)) ≠ m then
          (W.power n).trans (enc m) y else 0) =
      ∑ pbt : (Fin k → Fin 3 → Bool × Bool) × (Fin (n - 3 * k) → Bool × Bool),
        ((∏ t : Fin k, (W.power 3).trans (fun _ => enc' m t) (pbt.1 t)) *
          (if dec' (blockMaj pbt.1) ≠ m then (1 : ℝ) else 0)) *
        (∏ r : Fin (n - 3 * k), W.trans false (pbt.2 r)) := by
    refine Fintype.sum_equiv (splitFunEquiv n k hkn (Bool × Bool)) _ _ fun y => ?_
    set yb := (splitFunEquiv n k hkn (Bool × Bool) y).1
    set yt := (splitFunEquiv n k hkn (Bool × Bool) y).2
    have hyb : ∀ (t : Fin k) (j : Fin 3), yb t j = y ⟨3 * t.val + j.val, by omega⟩ := fun t j => by
      rfl
    have hyt : ∀ r : Fin (n - 3 * k), yt r = y ⟨3 * k + r.val, by omega⟩ := fun r => by
      rfl
    have hdec_eq : dec (fun i => (y i).1) (relay (fun i => (y i).2)) = dec' (blockMaj yb) := by
      dsimp only [dec, relay, blockMaj]
      rw [hinv]
      rfl
    have htrans : (W.power n).trans (enc m) y =
        (∏ t : Fin k, (W.power 3).trans (fun _ => enc' m t) (yb t)) *
        (∏ r : Fin (n - 3 * k), W.trans false (yt r)) := by
      unfold DMC.power
      dsimp only
      rw [← Equiv.prod_comp (splitBlocksEquiv n k hkn).symm]
      rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
      congr 1
      · refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun j _ => ?_
        have hlt : 3 * t.val + j.val < 3 * k := by omega
        have hdiv : (⟨(3 * t.val + j.val) / 3, by omega⟩ : Fin k) = t := by
          ext; dsimp only; omega
        change W.trans (enc m ⟨3 * t.val + j.val, by omega⟩) (y ⟨3 * t.val + j.val, by omega⟩) =
          W.trans (enc' m t) (yb t j)
        dsimp only [enc]
        rw [dite_eq_left hlt, hdiv, hyb]
      · refine Finset.prod_congr rfl fun r _ => ?_
        have hge : ¬ (3 * k + r.val < 3 * k) := by omega
        change W.trans (enc m ⟨3 * k + r.val, by omega⟩) (y ⟨3 * k + r.val, by omega⟩) =
          W.trans false (yt r)
        dsimp only [enc]
        rw [dite_eq_right hge, hyt]
    rw [hdec_eq, htrans]
    by_cases hne : dec' (blockMaj yb) ≠ m <;> simp [hne]
  rw [hreidx, Fintype.sum_prod_type]
  have htail :
      ∑ yt : Fin (n - 3 * k) → Bool × Bool, ∏ r : Fin (n - 3 * k), W.trans false (yt r) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ => W.sum_one false
  have hcollapse :
      ∑ yb : Fin k → Fin 3 → Bool × Bool,
        ∑ yt : Fin (n - 3 * k) → Bool × Bool,
          ((∏ t : Fin k, (W.power 3).trans (fun _ => enc' m t) (yb t)) *
            (if dec' (blockMaj yb) ≠ m then (1 : ℝ) else 0)) *
          (∏ r : Fin (n - 3 * k), W.trans false (yt r)) =
      ∑ yb : Fin k → Fin 3 → Bool × Bool,
        (∏ t : Fin k, (W.power 3).trans (fun _ => enc' m t) (yb t)) *
          (if dec' (blockMaj yb) ≠ m then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun yb _ => ?_
    rw [← Finset.mul_sum, htail, mul_one]
  rw [hcollapse]
  rw [sum_blocks_maj3 p hp0 hp1 hq0 hq1 k (enc' m) (fun z => if dec' z ≠ m then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hne : dec' z ≠ m <;> simp [hne, W_eff]

/-! ### 3. Achievability of `I_unif(W_eff) / 3` at `R₀ = 1 / 3` -/

/-- Every rate `0 ≤ R < I_unif(bscRelayBroadcast q q) / 3` (with `q = 3 p^2 (1 - p) + p^3`)
    is operationally achievable over `bscRelayBroadcast p p` at relay bit-pipe rate `R₀ = 1 / 3`. -/
theorem isPrimitiveBscAchievable_maj3 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ 3 * p ^ 2 * (1 - p) + p ^ 3) (hq1 : 3 * p ^ 2 * (1 - p) + p ^ 3 ≤ 1)
    {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < (bscRelayBroadcast (3 * p ^ 2 * (1 - p) + p ^ 3) (3 * p ^ 2 * (1 - p) + p ^ 3)
      hq0 hq1 hq0 hq1).mutualInfo ProbDist.uniform / 3) :
    IsPrimitiveBscAchievable p p hp0 hp1 hp0 hp1 (1 / 3) R := by
  classical
  set W_eff := bscRelayBroadcast (3 * p ^ 2 * (1 - p) + p ^ 3) (3 * p ^ 2 * (1 - p) + p ^ 3)
    hq0 hq1 hq0 hq1
  refine ⟨hR0, fun δ hδ => ?_⟩
  let ε : ℝ := (W_eff.mutualInfo ProbDist.uniform - 3 * R) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hδ2 : 0 < δ / 2 := by linarith
  obtain ⟨K₁, hK₁⟩ := joint_aep_prob_tendsto_one (W_eff.joint ProbDist.uniform) hε hδ2
  let C : ℝ := (2 : ℝ) ^ (2 * R) * (2 / δ)
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)
  obtain ⟨K₂, hK₂⟩ := exists_nat_ge (log2 C / ε)
  refine ⟨3 * max K₁ K₂, fun n hn => ?_⟩
  dsimp only
  let k : ℕ := n / 3
  have hk_ge_K₁ : K₁ ≤ k := le_trans (le_max_left K₁ K₂) (by dsimp [k]; omega)
  have hk_ge_K₂ : K₂ ≤ k := le_trans (le_max_right K₁ K₂) (by dsimp [k]; omega)
  have h3k_le : 3 * k ≤ n := by dsimp [k]; omega
  have hn_le_3k2 : n ≤ 3 * k + 2 := by dsimp [k]; omega
  let M : ℕ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
  let M₀ : ℕ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (1 / 3 : ℝ))))
  have hM : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hM₀ : 2 ^ k ≤ M₀ := by
    refine le_trans (Nat.le_floor ?_) (le_max_right 1 _)
    push_cast
    rw [← Real.rpow_natCast]
    have hk_le : (k : ℝ) ≤ (n : ℝ) * (1 / 3 : ℝ) := by
      have h3k_r : (3 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3k_le
      linarith
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
  obtain ⟨enc', dec', hbound⟩ := dmc_random_coding_bound W_eff ProbDist.uniform k M hM ε
  obtain ⟨enc, relay, dec, herr_eq⟩ := lift_maj3_code p hp0 hp1 hq0 hq1 h3k_le hM hM₀ enc' dec'
  refine ⟨enc, relay, dec, ?_⟩
  rw [herr_eq]
  refine le_trans hbound ?_
  have hterm1 :
      1 - ∑ xy ∈ jointTypicalSet (W_eff.joint ProbDist.uniform) k ε,
        (jointIidDist (W_eff.joint ProbDist.uniform) k).pmf xy ≤ δ / 2 := by
    have hprob := hK₁ k hk_ge_K₁
    linarith
  have hMsub : ((M - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
    by_cases h1 : M ≤ 1
    · have hzero : M - 1 = 0 := Nat.sub_eq_zero_of_le h1
      rw [hzero, Nat.cast_zero]
      exact le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
    · push Not at h1
      have hMeq : M = Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) := by
        change max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) = Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))
        rw [max_eq_right]
        by_contra hlt
        push Not at hlt
        have hM1 : max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) = 1 :=
          max_eq_left (Nat.le_of_lt_succ (Nat.lt_succ_of_lt hlt))
        change M = 1 at hM1
        omega
      have hle_M : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.sub_le M 1)
      have hfloor_le : (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
        rw [hMeq]
        exact Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
      linarith
  have hterm2 :
      ((M - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (W_eff.mutualInfo ProbDist.uniform - 3 * ε))) ≤
        δ / 2 := by
    have hpow_pos :
        (0 : ℝ) < (2 : ℝ) ^ (-((k : ℝ) * (W_eff.mutualInfo ProbDist.uniform - 3 * ε))) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hnR_le : (n : ℝ) * R ≤ (k : ℝ) * (3 * R) + 2 * R := by
      have hn_r : (n : ℝ) ≤ 3 * (k : ℝ) + 2 := by exact_mod_cast hn_le_3k2
      nlinarith
    have h2nR : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (2 : ℝ) ^ (2 * R) * (2 : ℝ) ^ ((k : ℝ) * (3 * R)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hprod :
        (2 : ℝ) ^ ((k : ℝ) * (3 * R)) *
          (2 : ℝ) ^ (-((k : ℝ) * (W_eff.mutualInfo ProbDist.uniform - 3 * ε))) =
        (2 : ℝ) ^ (-((k : ℝ) * ε)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp only [ε]
      ring
    have hk2 : log2 C / ε ≤ (k : ℝ) := le_trans hK₂ (by exact_mod_cast hk_ge_K₂)
    have hlog_le : Real.log C ≤ (k : ℝ) * ε * Real.log 2 := by
      have h1 : log2 C ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp hk2
      unfold log2 at h1
      exact (div_le_iff₀ (Real.log_pos one_lt_two)).mp h1
    have hexp_le : C ≤ (2 : ℝ) ^ ((k : ℝ) * ε) := by
      calc C
        _ = Real.exp (Real.log C) := (Real.exp_log hC).symm
        _ ≤ Real.exp ((k : ℝ) * ε * Real.log 2) := Real.exp_le_exp.mpr hlog_le
        _ = Real.exp (Real.log 2 * ((k : ℝ) * ε)) := by ring_nf
        _ = (2 : ℝ) ^ ((k : ℝ) * ε) := (Real.rpow_def_of_pos (by norm_num) _).symm
    have hneg_le : (2 : ℝ) ^ (2 * R) * (2 : ℝ) ^ (-((k : ℝ) * ε)) ≤ δ / 2 := by
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (-((k : ℝ) * ε)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have hmul1 : (2 : ℝ) ^ (-((k : ℝ) * ε)) * (2 : ℝ) ^ ((k : ℝ) * ε) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
      have hmul2 : C * (2 : ℝ) ^ (-((k : ℝ) * ε)) ≤ 1 := by
        calc C * (2 : ℝ) ^ (-((k : ℝ) * ε))
          _ ≤ (2 : ℝ) ^ ((k : ℝ) * ε) * (2 : ℝ) ^ (-((k : ℝ) * ε)) :=
              mul_le_mul_of_nonneg_right hexp_le hpos1.le
          _ = 1 := by rw [mul_comm, hmul1]
      have hmul3 := mul_le_mul_of_nonneg_left hmul2 hδ2.le
      have hsimp : δ / 2 * (C * (2 : ℝ) ^ (-((k : ℝ) * ε))) =
          (2 : ℝ) ^ (2 * R) * (2 : ℝ) ^ (-((k : ℝ) * ε)) := by
        dsimp only [C]
        field_simp [hδ.ne']
      linarith
    calc ((M - 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ (-((k : ℝ) * (W_eff.mutualInfo ProbDist.uniform - 3 * ε)))
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * R) *
          (2 : ℝ) ^ (-((k : ℝ) * (W_eff.mutualInfo ProbDist.uniform - 3 * ε))) :=
          mul_le_mul_of_nonneg_right hMsub hpow_pos.le
      _ ≤ ((2 : ℝ) ^ (2 * R) * (2 : ℝ) ^ ((k : ℝ) * (3 * R))) *
          (2 : ℝ) ^ (-((k : ℝ) * (W_eff.mutualInfo ProbDist.uniform - 3 * ε))) :=
          mul_le_mul_of_nonneg_right h2nR hpow_pos.le
      _ = (2 : ℝ) ^ (2 * R) * (2 : ℝ) ^ (-((k : ℝ) * ε)) := by
          rw [mul_assoc, hprod]
      _ ≤ δ / 2 := hneg_le
  linarith

/-- Capacity lower bound: `I_unif(bscRelayBroadcast q q) / 3 ≤ C_BSC(p, p, 1 / 3)` where
    `q = 3 p^2 (1 - p) + p^3`. -/
theorem maj3_rate_le_primitiveBscRelayCapacity (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ 3 * p ^ 2 * (1 - p) + p ^ 3) (hq1 : 3 * p ^ 2 * (1 - p) + p ^ 3 ≤ 1) :
    (bscRelayBroadcast (3 * p ^ 2 * (1 - p) + p ^ 3) (3 * p ^ 2 * (1 - p) + p ^ 3)
      hq0 hq1 hq0 hq1).mutualInfo ProbDist.uniform / 3 ≤
      primitiveBscRelayCapacity p p hp0 hp1 hp0 hp1 (1 / 3) :=
  le_csSup_of_forall_Ico
    (isPrimitive_bddAbove hp0 hp1 hp0 hp1 (1 / 3))
    (isPrimitive_zero hp0 hp1 hp0 hp1 (1 / 3))
    (fun _ hr0 hr => isPrimitiveBscAchievable_maj3 p hp0 hp1 hq0 hq1 hr0 hr)

end InfoTheory.Solutions.PrimitiveRelayChannelBscSupport
