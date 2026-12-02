import InfoTheory.Problems.DegradedMessageSetsBcThreeReceivers
import InfoTheory.Bridge.CoverThomas

/-!
# The Erasure-Blackwell 3-DMBC `W_{1/16}` and Witness Rates

Defines the 3-input, 3-receiver broadcast channel `W_eb`:
- Input `X ∈ Fin 3` (`0, 1, 2`)
- Receiver 1: `Y₁ = BEC_{1/16}(X) ∈ Fin 4` (`0, 1, 2` = un-erased `X`, `3` = erasure)
- Receiver 2: `Y₂ = 1[X = 2] ∈ Fin 2` (deterministic)
- Receiver 3: `Y₃ = 1[X = 1] ∈ Fin 2` (deterministic)

Also defines the exact rational witness rates `(R₀, R₁) = (2545/10000, 12144/10000)` and proves
the exact erasure-subset expansion of `(W_eb.power n).trans x y`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.DegradedMessageSetsBcThreeReceivers

namespace InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport

noncomputable section

/-- Erasure probability `e = 1/16`. -/
def eProb : ℝ := 1 / 16

/-- Deterministic output of Receiver 2: `Y₂ = 1[X = 2]`. -/
def f2 (x : Fin 3) : Fin 2 := if x = 2 then 1 else 0

/-- Deterministic output of Receiver 3: `Y₃ = 1[X = 1]`. -/
def f3 (x : Fin 3) : Fin 2 := if x = 1 then 1 else 0

/-- Deterministic map `(U₂, U₃) ↦ X` on the support `{(false,false), (false,true), (true,false)}`. -/
def fX (u2 u3 : Bool) : Fin 3 :=
  match u2, u3 with
  | false, false => 0
  | false, true  => 1
  | true,  false => 2
  | true,  true  => 0

lemma f2_fX {u2 u3 : Bool} (h : ¬(u2 = true ∧ u3 = true)) :
    f2 (fX u2 u3) = if u2 then 1 else 0 := by
  cases u2 <;> cases u3 <;> simp [f2, fX] at h ⊢

lemma f3_fX {u2 u3 : Bool} (h : ¬(u2 = true ∧ u3 = true)) :
    f3 (fX u2 u3) = if u3 then 1 else 0 := by
  cases u2 <;> cases u3 <;> simp [f3, fX] at h ⊢

lemma fX_inj_right {u2 u3 u3' : Bool}
    (h : ¬(u2 = true ∧ u3 = true)) (h' : ¬(u2 = true ∧ u3' = true))
    (heq : fX u2 u3 = fX u2 u3') : u3 = u3' := by
  cases u2 <;> cases u3 <;> cases u3' <;> simp [fX] at h h' heq ⊢

lemma fX_inj_left {u2 u2' u3 : Bool}
    (h : ¬(u2 = true ∧ u3 = true)) (h' : ¬(u2' = true ∧ u3 = true))
    (heq : fX u2 u3 = fX u2' u3) : u2 = u2' := by
  cases u2 <;> cases u2' <;> cases u3 <;> simp [fX] at h h' heq ⊢

/-- Single-letter transition probability of `BEC_{1/16}` from `Fin 3` to `Fin 4`
    (`3` denotes erasure). -/
def becTrans (x : Fin 3) (y1 : Fin 4) : ℝ :=
  if y1 = 3 then 1 / 16
  else if y1 = x.castSucc then 15 / 16
  else 0

lemma becTrans_nonneg (x : Fin 3) (y1 : Fin 4) : 0 ≤ becTrans x y1 := by
  unfold becTrans
  split_ifs <;> norm_num

lemma becTrans_sum_one (x : Fin 3) : ∑ y1 : Fin 4, becTrans x y1 = 1 := by
  fin_cases x <;> simp [becTrans, Fin.sum_univ_four] <;> norm_num

/-- The Erasure-Blackwell 3-DMBC `W_{1/16}` on `Fin 3 → Fin 4 × Fin 2 × Fin 2`. -/
def W_eb : BroadcastChannel3 (Fin 3) (Fin 4) (Fin 2) (Fin 2) where
  trans := fun x y =>
    becTrans x y.1 * (if y.2.1 = f2 x then 1 else 0) * (if y.2.2 = f3 x then 1 else 0)
  nonneg := fun x y => by
    have h1 := becTrans_nonneg x y.1
    split_ifs <;> nlinarith
  sum_one := fun x => by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ y1 : Fin 4,
        ∑ y23 : Fin 2 × Fin 2,
          becTrans x y1 * (if y23.1 = f2 x then 1 else 0) * (if y23.2 = f3 x then 1 else 0) =
        becTrans x y1 := by
      intro y1
      rw [Fintype.sum_prod_type]
      simp [Finset.sum_ite_eq']
    simp_rw [hinner]
    exact becTrans_sum_one x

/-! ### Erasure-subset expansion of `W_eb.power n` -/

/-- Apply erasure pattern `E` (non-erased positions) to codeword `x : Fin n → Fin 3`. -/
def eraseAt {n : ℕ} (E : Finset (Fin n)) (x : Fin n → Fin 3) : Fin n → Fin 4 :=
  fun i => if i ∈ E then (x i).castSucc else 3

/-- Probability of non-erased coordinate subset `E ⊆ Fin n` under `BEC_{1/16}^n`. -/
def erasureProb {n : ℕ} (E : Finset (Fin n)) : ℝ :=
  (15 / 16 : ℝ) ^ E.card * (1 / 16 : ℝ) ^ (n - E.card)

lemma erasureProb_nonneg {n : ℕ} (E : Finset (Fin n)) : 0 ≤ erasureProb E := by
  unfold erasureProb; positivity

lemma erasureProb_eq_prod {n : ℕ} (E : Finset (Fin n)) :
    erasureProb E = ∏ i : Fin n, if i ∈ E then (15 / 16 : ℝ) else 1 / 16 := by
  have h1 : ∏ i : Fin n, (if i ∈ E then (15 / 16 : ℝ) else 1 / 16) =
      (∏ i ∈ E, (15 / 16 : ℝ)) * (∏ i ∈ Finset.univ \ E, (1 / 16 : ℝ)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ E)]
    congr 1
    · refine Finset.prod_congr (by ext i; simp) fun i hi => ?_
      simp [hi]
    · refine Finset.prod_congr (by ext i; simp) fun i hi => ?_
      have hi' : i ∉ E := (Finset.mem_sdiff.mp hi).2
      simp [hi']
  rw [h1, Finset.prod_const, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin]
  rfl

lemma sum_erasureProb {n : ℕ} : ∑ E : Finset (Fin n), erasureProb E = 1 := by
  let e : Finset (Fin n) ≃ (Fin n → Bool) :=
    { toFun := fun E i => decide (i ∈ E)
      invFun := fun b => Finset.univ.filter (fun i => b i = true)
      left_inv := fun E => by ext i; simp
      right_inv := fun b => by funext i; simp }
  have hbij : ∑ E : Finset (Fin n), erasureProb E =
      ∑ b : Fin n → Bool, ∏ i : Fin n, (if b i then (15 / 16 : ℝ) else 1 / 16) := by
    refine Fintype.sum_equiv e _ _ fun E => ?_
    rw [erasureProb_eq_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ E <;> simp [e, hi]
  rw [hbij]
  have hps := (Fintype.prod_sum (fun (_ : Fin n) (c : Bool) =>
    if c then (15 / 16 : ℝ) else 1 / 16)).symm
  rw [hps]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool]
  norm_num

/-- Exact collapse of `∑ y, g y * (W_eb.power n).trans x y` to an expectation over non-erased
    coordinate subsets `E : Finset (Fin n)`. -/
lemma sum_W_eb_power_eq_sum_erasure {n : ℕ} (x : Fin n → Fin 3)
    (g : (Fin n → Fin 4 × Fin 2 × Fin 2) → ℝ) :
    ∑ y : Fin n → Fin 4 × Fin 2 × Fin 2, g y * (W_eb.power n).trans x y =
      ∑ E : Finset (Fin n), erasureProb E *
        g (fun i => (eraseAt E x i, f2 (x i), f3 (x i))) := by
  -- Map `E ↦ fun i => (eraseAt E x i, f2 (x i), f3 (x i))` is injective and carries all support
  let φ : Finset (Fin n) → (Fin n → Fin 4 × Fin 2 × Fin 2) :=
    fun E i => (eraseAt E x i, f2 (x i), f3 (x i))
  have hφ_inj : Function.Injective φ := by
    intro E₁ E₂ h
    ext i
    have hi := congrArg (fun f => (f i).1) h
    dsimp only [φ, eraseAt] at hi
    by_cases h1 : i ∈ E₁ <;> by_cases h2 : i ∈ E₂
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte] at hi
      exact absurd hi (Fin.castSucc_lt_last (x i)).ne
    · simp only [h1, h2, ↓reduceIte] at hi
      exact absurd hi.symm (Fin.castSucc_lt_last (x i)).ne
    · simp [h1, h2]
  have htrans_φ : ∀ E : Finset (Fin n), (W_eb.power n).trans x (φ E) = erasureProb E := by
    intro E
    rw [erasureProb_eq_prod]
    change ∏ i : Fin n, W_eb.trans (x i) (φ E i) = _
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [W_eb, φ, eraseAt, becTrans]
    by_cases hi : i ∈ E
    · have hne : (x i).castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last (x i)).ne
      simp [hi, hne]
    · simp [hi]
  have hzero : ∀ y : Fin n → Fin 4 × Fin 2 × Fin 2,
      y ∉ Finset.univ.image φ → (W_eb.power n).trans x y = 0 := by
    intro y hy
    change ∏ i : Fin n, W_eb.trans (x i) (y i) = 0
    by_contra hne
    apply hy
    rw [Finset.mem_image]
    refine ⟨Finset.univ.filter (fun i => (y i).1 ≠ 3), Finset.mem_univ _, ?_⟩
    funext i
    have hi : W_eb.trans (x i) (y i) ≠ 0 :=
      fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    dsimp only [W_eb, becTrans] at hi
    have h2 : (y i).2.1 = f2 (x i) := by
      by_contra hc; simp [hc] at hi
    have h3 : (y i).2.2 = f3 (x i) := by
      by_contra hc; simp [hc] at hi
    dsimp only [φ, eraseAt]
    refine Prod.ext ?_ (Prod.ext h2.symm h3.symm)
    by_cases h1 : (y i).1 = 3
    · simp [h1]
    · have heq : (y i).1 = (x i).castSucc := by
        by_contra hc; simp [h1, hc] at hi
      have hne : (x i).castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last (x i)).ne
      simp [heq, hne]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ))
    (fun y _ hy => by rw [hzero y hy, mul_zero])]
  rw [Finset.sum_image (fun E₁ _ E₂ _ h => hφ_inj h)]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [htrans_φ E, mul_comm]

/-! ### Witness rational rates -/

/-- Common message rate `R₀ = 0.2545`. -/
def R0_wit : ℝ := 2545 / 10000

/-- Private message rate `R₁ = 1.2144`. -/
def R1_wit : ℝ := 12144 / 10000

/-- Split rates `S₂ = S₃ = 0.6072`, with `S₂ + S₃ = R₁`. -/
def S_wit : ℝ := 6072 / 10000

/-- Binning rates `B₂ = B₃ = 0.0723`. -/
def B_wit : ℝ := 723 / 10000

/-- Satellite total rate `T₂ = T₃ = S + B = 0.6795`. -/
def T_wit : ℝ := S_wit + B_wit

lemma R0_wit_nonneg : 0 ≤ R0_wit := by unfold R0_wit; norm_num
lemma R1_wit_nonneg : 0 ≤ R1_wit := by unfold R1_wit; norm_num
lemma S_wit_pos : 0 < S_wit := by unfold S_wit; norm_num
lemma B_wit_pos : 0 < B_wit := by unfold B_wit; norm_num
lemma R1_wit_eq : R1_wit = S_wit + S_wit := by unfold R1_wit S_wit; norm_num

lemma witness_objective_val : (4 / 3 : ℝ) * R0_wit + R1_wit = 46612 / 30000 := by
  unfold R0_wit R1_wit; norm_num

end

end InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport
