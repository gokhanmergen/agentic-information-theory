import InfoTheory.Problems.PrimitiveRelayChannelBsc
import InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.LogSum
import InfoTheory.Known.Channels

/-!
# A ceiling on the (time-shared) compress-and-forward rate of the primitive BSC relay channel

For `p ∈ (0, 1/2)` and `R₀ ≥ 0`:
`primitiveBscCFRateConcave p p R₀ ≤ 1 - h(p) + (1 - 2p) R₀`.

Proof (one CF candidate `(Px, Q)`): with `a = I(U; X | Y)`, `b = I(U; Y_r | Y)`,
* `b₁ = I(X; Y, U) = I(X; Y) + a` (chain rule),
* `I(U; Y_r | X, Y) = b - a` (Markov chain `U - Y_r - (X, Y)`),
* `a ≤ (1 - 2p) b` (binary SDPI: given `Y = y`, the backward channel `Y_r → X` has
  Dobrushin coefficient at most `1 - 2p`; `sdpi_slice`),
* `I(X; Y) ≤ 1 - h(p)` (BSC capacity).
Then `min(b₁, b₂) ≤ I(X; Y) + (1 - 2p) R₀` by cases on `b ≤ R₀`.
The bound is affine in `R₀`, so it passes to the time-shared rate.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.PrimitiveRelayChannelBscSupport

open InfoTheory

/-- One BSC letter `w(y | x)`. -/
def wf (p : ℝ) (x y : Bool) : ℝ := if x = y then 1 - p else p

theorem wf_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x y : Bool) : 0 < wf p x y := by
  unfold wf; split_ifs <;> linarith

theorem wf_ge {p : ℝ} (hp1 : p < 1 / 2) (x y : Bool) : p ≤ wf p x y := by
  unfold wf; split_ifs <;> linarith

theorem wf_sum (p : ℝ) (x : Bool) : wf p x false + wf p x true = 1 := by
  cases x <;> simp [wf]

section Joint

variable {U : Type*} [Fintype U] [DecidableEq U] (p : ℝ) (Px : ProbDist Bool) (Q : DMC Bool U)

/-- `P(X = x, Y = y, Y_r = yr)`. -/
def Aj (x y yr : Bool) : ℝ := Px.pmf x * (wf p x y * wf p x yr)
/-- `P(Y = y, Y_r = yr)`. -/
def Bj (y yr : Bool) : ℝ := Aj p Px false y yr + Aj p Px true y yr
/-- `P(Y = y)`. -/
def Myj (y : Bool) : ℝ := Bj p Px y false + Bj p Px y true
/-- `P(X = x, Y = y)`. -/
def Mxyj (x y : Bool) : ℝ := Aj p Px x y false + Aj p Px x y true
/-- `P(U = u, Y = y)`. -/
def Muyj (u : U) (y : Bool) : ℝ :=
  Bj p Px y false * Q.trans false u + Bj p Px y true * Q.trans true u
/-- `P(X = x, U = u, Y = y)`. -/
def Mxuyj (x : Bool) (u : U) (y : Bool) : ℝ :=
  Aj p Px x y false * Q.trans false u + Aj p Px x y true * Q.trans true u

/-- `a = I(X; U | Y)` in `psi` form. -/
noncomputable def aSum : ℝ :=
  ∑ y, ∑ x, ∑ u, psi (Mxuyj p Px Q x u y) (Mxyj p Px x y * Muyj p Px Q u y / Myj p Px y)

/-- `b = I(Y_r; U | Y)` in `psi` form. -/
noncomputable def bSum : ℝ :=
  ∑ y, ∑ yr, ∑ u, psi (Bj p Px y yr * Q.trans yr u) (Bj p Px y yr * Muyj p Px Q u y / Myj p Px y)

variable {p}

theorem Aj_nonneg (hp0 : 0 < p) (hp1 : p < 1) (x y yr : Bool) : 0 ≤ Aj p Px x y yr :=
  mul_nonneg (Px.nonneg x) (mul_nonneg (wf_pos hp0 hp1 x y).le (wf_pos hp0 hp1 x yr).le)

theorem Px_sum : Px.pmf false + Px.pmf true = 1 := by
  have := Px.sum_one; rw [Fintype.sum_bool] at this; linarith

theorem Bj_pos (hp0 : 0 < p) (hp1 : p < 1 / 2) (y yr : Bool) : 0 < Bj p Px y yr := by
  unfold Bj Aj
  have h1 := wf_ge hp1 false y; have h2 := wf_ge hp1 false yr
  have h3 := wf_ge hp1 true y; have h4 := wf_ge hp1 true yr
  have hs := Px_sum Px
  have hf := Px.nonneg false; have ht := Px.nonneg true
  have e1 : p * p ≤ wf p false y * wf p false yr := mul_le_mul h1 h2 hp0.le (by linarith)
  have e2 : p * p ≤ wf p true y * wf p true yr := mul_le_mul h3 h4 hp0.le (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left e1 hf, mul_le_mul_of_nonneg_left e2 ht]

theorem Myj_pos (hp0 : 0 < p) (hp1 : p < 1 / 2) (y : Bool) : 0 < Myj p Px y := by
  unfold Myj
  linarith [Bj_pos Px hp0 hp1 y false, Bj_pos Px hp0 hp1 y true]

theorem Muyj_nonneg (hp0 : 0 < p) (hp1 : p < 1 / 2) (u : U) (y : Bool) :
    0 ≤ Muyj p Px Q u y := by
  unfold Muyj
  nlinarith [Bj_pos Px hp0 hp1 y false, Bj_pos Px hp0 hp1 y true, Q.nonneg false u,
    Q.nonneg true u]

theorem Mxuyj_nonneg (hp0 : 0 < p) (hp1 : p < 1) (x : Bool) (u : U) (y : Bool) :
    0 ≤ Mxuyj p Px Q x u y := by
  unfold Mxuyj
  nlinarith [Aj_nonneg Px hp0 hp1 x y false, Aj_nonneg Px hp0 hp1 x y true, Q.nonneg false u,
    Q.nonneg true u]

theorem Muyj_ge (hp0 : 0 < p) (hp1 : p < 1) (x : Bool) (u : U) (y : Bool) :
    Mxuyj p Px Q x u y ≤ Muyj p Px Q u y := by
  unfold Muyj Mxuyj Bj
  have := Aj_nonneg Px hp0 hp1
  have hq1 := Q.nonneg false u; have hq2 := Q.nonneg true u
  cases x
  · nlinarith [this true y false, this true y true]
  · nlinarith [this false y false, this false y true]

theorem Mxyj_pos_of (hp0 : 0 < p) (hp1 : p < 1) (x : Bool) (u : U) (y : Bool)
    (h : 0 < Mxuyj p Px Q x u y) : 0 < Mxyj p Px x y := by
  unfold Mxuyj at h; unfold Mxyj
  have := Aj_nonneg Px hp0 hp1
  rcases lt_or_eq_of_le (add_nonneg (this x y false) (this x y true)) with h' | h'
  · exact h'
  · exfalso
    have e1 : Aj p Px x y false = 0 := by linarith [this x y false, this x y true]
    have e2 : Aj p Px x y true = 0 := by linarith [this x y false, this x y true]
    rw [e1, e2] at h; simp at h

variable (J : ProbDist (Bool × (Bool × Bool) × U))

/-! ### Explicit marginals of the CF joint law -/

section Marginals

variable (hJ : ∀ t, J.pmf t = Aj p Px t.1 t.2.1.1 t.2.1.2 * Q.trans t.2.1.2 t.2.2)
include hJ

theorem marg_xuy (x : Bool) (u : U) (y : Bool) :
    (J.map (fun t => (t.1, t.2.2, t.2.1.1))).pmf (x, u, y) = Mxuyj p Px Q x u y := by
  rw [map_pmf]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hJ]
  cases x <;> cases y <;> simp [Mxuyj] <;> ring

theorem marg_xy (x y : Bool) :
    (J.map (fun t => (t.1, t.2.1.1))).pmf (x, y) = Mxyj p Px x y := by
  rw [map_pmf]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hJ]
  cases x <;> cases y <;> simp [Mxyj, ← Finset.mul_sum, Q.sum_one] <;> ring

theorem marg_uy (u : U) (y : Bool) :
    (J.map (fun t => (t.2.2, t.2.1.1))).pmf (u, y) = Muyj p Px Q u y := by
  rw [map_pmf]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hJ]
  cases y <;> simp [Muyj, Bj] <;> ring

theorem marg_y (y : Bool) :
    (J.map (fun t => t.2.1.1)).pmf y = Myj p Px y := by
  rw [map_pmf]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hJ]
  cases y <;> simp [Myj, Bj, ← Finset.mul_sum, Q.sum_one] <;> ring

theorem marg_yry (yr y : Bool) :
    (J.map (fun t => (t.2.1.2, t.2.1.1))).pmf (yr, y) = Bj p Px y yr := by
  rw [map_pmf]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hJ]
  cases yr <;> cases y <;> simp [Bj, ← Finset.mul_sum, Q.sum_one] <;> ring

theorem marg_yruy (yr : Bool) (u : U) (y : Bool) :
    (J.map (fun t => (t.2.1.2, t.2.2, t.2.1.1))).pmf (yr, u, y) = Bj p Px y yr * Q.trans yr u := by
  rw [map_pmf]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hJ]
  cases yr <;> cases y <;> simp [Bj] <;> ring

theorem marg_yrxy (yr x y : Bool) :
    (J.map (fun t => (t.2.1.2, (t.1, t.2.1.1)))).pmf (yr, (x, y)) = Aj p Px x y yr := by
  rw [map_pmf]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hJ]
  cases yr <;> cases x <;> cases y <;> simp [← Finset.mul_sum, Q.sum_one]

end Marginals

theorem ent_explicit {T β : Type*} [Fintype T] [Fintype β] [DecidableEq β] (P : ProbDist T)
    (f : T → β) (M : T → ℝ) (h : ∀ t, (P.map f).pmf (f t) = M t) :
    shannonEntropy (P.map f) = -∑ t, P.pmf t * log2 (M t) := by
  rw [ent_map]
  simp_rw [h]

variable {Px Q J}

theorem a_eq (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hJ : ∀ t, J.pmf t = Aj p Px t.1 t.2.1.1 t.2.1.2 * Q.trans t.2.1.2 t.2.2) :
    shannonEntropy (J.map (fun t => (t.1, t.2.1.1))) +
      shannonEntropy (J.map (fun t => (t.2.2, t.2.1.1))) -
      shannonEntropy (J.map (fun t => (t.1, t.2.2, t.2.1.1))) -
      shannonEntropy (J.map (fun t => t.2.1.1)) = aSum p Px Q := by
  have hp1' : p < 1 := by linarith
  rw [ent_explicit J _ (fun t => Mxyj p Px t.1 t.2.1.1) (fun t => marg_xy Px Q J hJ _ _),
    ent_explicit J _ (fun t => Muyj p Px Q t.2.2 t.2.1.1) (fun t => marg_uy Px Q J hJ _ _),
    ent_explicit J _ (fun t => Mxuyj p Px Q t.1 t.2.2 t.2.1.1)
      (fun t => marg_xuy Px Q J hJ _ _ _),
    ent_explicit J _ (fun t => Myj p Px t.2.1.1) (fun t => marg_y Px Q J hJ _)]
  have key : ∀ x y u, psi (Mxuyj p Px Q x u y) (Mxyj p Px x y * Muyj p Px Q u y / Myj p Px y) =
      (Aj p Px x y false * Q.trans false u + Aj p Px x y true * Q.trans true u) *
        (log2 (Mxuyj p Px Q x u y) + log2 (Myj p Px y) - log2 (Mxyj p Px x y) -
          log2 (Muyj p Px Q u y)) := by
    intro x y u
    rw [psi_split (Mxuyj_nonneg Px Q hp0 hp1' x u y) (Mxyj_pos_of Px Q hp0 hp1' x u y)
      (fun h => lt_of_lt_of_le h (Muyj_ge Px Q hp0 hp1' x u y)) (Myj_pos Px hp0 hp1 y)]
    rfl
  unfold aSum
  simp_rw [key]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hJ, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

theorem b_eq (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hJ : ∀ t, J.pmf t = Aj p Px t.1 t.2.1.1 t.2.1.2 * Q.trans t.2.1.2 t.2.2) :
    shannonEntropy (J.map (fun t => (t.2.1.2, t.2.1.1))) +
      shannonEntropy (J.map (fun t => (t.2.2, t.2.1.1))) -
      shannonEntropy (J.map (fun t => (t.2.1.2, t.2.2, t.2.1.1))) -
      shannonEntropy (J.map (fun t => t.2.1.1)) = bSum p Px Q := by
  rw [ent_explicit J _ (fun t => Bj p Px t.2.1.1 t.2.1.2) (fun t => marg_yry Px Q J hJ _ _),
    ent_explicit J _ (fun t => Muyj p Px Q t.2.2 t.2.1.1) (fun t => marg_uy Px Q J hJ _ _),
    ent_explicit J _ (fun t => Bj p Px t.2.1.1 t.2.1.2 * Q.trans t.2.1.2 t.2.2)
      (fun t => marg_yruy Px Q J hJ _ _ _),
    ent_explicit J _ (fun t => Myj p Px t.2.1.1) (fun t => marg_y Px Q J hJ _)]
  have key : ∀ y yr u, psi (Bj p Px y yr * Q.trans yr u)
      (Bj p Px y yr * Muyj p Px Q u y / Myj p Px y) =
      (Aj p Px false y yr * Q.trans yr u + Aj p Px true y yr * Q.trans yr u) *
        (log2 (Bj p Px y yr * Q.trans yr u) + log2 (Myj p Px y) - log2 (Bj p Px y yr) -
          log2 (Muyj p Px Q u y)) := by
    intro y yr u
    rw [psi_split (mul_nonneg (Bj_pos Px hp0 hp1 y yr).le (Q.nonneg yr u))
      (fun _ => Bj_pos Px hp0 hp1 y yr)
      (fun h => lt_of_lt_of_le h (by
        unfold Muyj
        have := Bj_pos Px hp0 hp1 y
        have hq1 := Q.nonneg false u; have hq2 := Q.nonneg true u
        cases yr
        · nlinarith [this true]
        · nlinarith [this false])) (Myj_pos Px hp0 hp1 y)]
    rw [show Aj p Px false y yr * Q.trans yr u + Aj p Px true y yr * Q.trans yr u =
      Bj p Px y yr * Q.trans yr u by unfold Bj; ring]
  unfold bSum
  simp_rw [key]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hJ, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

theorem decomp_id_ff (a b p B0 B1 : ℝ) (h0 : B0 ≠ 0) (h1 : B1 ≠ 0)
    (hB0 : B0 = a * (1 - p) + b * p) (hB1 : B1 = a * p + b * (1 - p)) :
    a * (1 - p) = B0 * (a * p / B1) + (1 - 2 * p) * (a * b) / (B0 * B1) * B0 := by
  field_simp
  subst hB0 hB1; ring

theorem decomp_id_tt (a b p B0 B1 : ℝ) (h0 : B0 ≠ 0) (h1 : B1 ≠ 0)
    (hB0 : B0 = a * (1 - p) + b * p) (hB1 : B1 = a * p + b * (1 - p)) :
    b * (1 - p) = B1 * (b * p / B0) + (1 - 2 * p) * (a * b) / (B0 * B1) * B1 := by
  field_simp
  subst hB0 hB1; ring

/-- Decomposition of the backward channel given `Y = y`. -/
theorem bsc_decomp (hp0 : 0 < p) (hp1 : p < 1 / 2) (y : Bool) :
    ∃ (r : Bool → ℝ) (τ : ℝ), (∀ x, 0 ≤ r x) ∧ 0 ≤ τ ∧ τ ≤ 1 - 2 * p ∧
      ∀ x yr, Aj p Px x y yr = Bj p Px y yr * r x + τ * (if x = yr then Bj p Px y yr else 0) := by
  obtain ⟨a, ha⟩ : ∃ a, a = Px.pmf false * wf p false y := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Px.pmf true * wf p true y := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ mul_nonneg (Px.nonneg _) (wf_pos hp0 (by linarith) _ _).le
  have hb0 : 0 ≤ b := hb ▸ mul_nonneg (Px.nonneg _) (wf_pos hp0 (by linarith) _ _).le
  have wff : wf p false false = 1 - p := by simp [wf]
  have wft : wf p false true = p := by simp [wf]
  have wtf : wf p true false = p := by simp [wf]
  have wtt : wf p true true = 1 - p := by simp [wf]
  have hB0 : Bj p Px y false = a * (1 - p) + b * p := by
    rw [ha, hb]; simp only [Bj, Aj]; rw [wff, wtf]; ring
  have hB1 : Bj p Px y true = a * p + b * (1 - p) := by
    rw [ha, hb]; simp only [Bj, Aj]; rw [wft, wtt]; ring
  have hP0 : 0 < a * (1 - p) + b * p := hB0 ▸ Bj_pos Px hp0 hp1 y false
  have hP1 : 0 < a * p + b * (1 - p) := hB1 ▸ Bj_pos Px hp0 hp1 y true
  have hAf : ∀ yr, Aj p Px false y yr = a * wf p false yr := by
    intro yr; rw [ha]; simp only [Aj]; ring
  have hAt : ∀ yr, Aj p Px true y yr = b * wf p true yr := by
    intro yr; rw [hb]; simp only [Aj]; ring
  refine ⟨fun x => if x then b * p / (a * (1 - p) + b * p) else a * p / (a * p + b * (1 - p)),
    (1 - 2 * p) * (a * b) / ((a * (1 - p) + b * p) * (a * p + b * (1 - p))), ?_, ?_, ?_, ?_⟩
  · intro x; cases x
    · simp only [Bool.false_eq_true, if_false]; positivity
    · simp only [if_true]; positivity
  · have : 0 ≤ 1 - 2 * p := by linarith
    positivity
  · rw [div_le_iff₀ (by positivity)]
    have hab : a * b ≤ (a * (1 - p) + b * p) * (a * p + b * (1 - p)) := by
      nlinarith [sq_nonneg (a - b), mul_pos hp0 (show (0:ℝ) < 1 - p by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hab (show (0:ℝ) ≤ 1 - 2 * p by linarith)]
  · intro x yr
    cases x <;> cases yr
    · rw [hAf, hB0, wff]; simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, eq_self_iff_true, ↓reduceIte]
      exact decomp_id_ff a b p _ _ hP0.ne' hP1.ne' rfl rfl
    · rw [hAf, hB1, wft]; simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, eq_self_iff_true, ↓reduceIte]
      field_simp; ring
    · rw [hAt, hB0, wtf]; simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, eq_self_iff_true, ↓reduceIte]
      field_simp; ring
    · rw [hAt, hB1, wtt]; simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, eq_self_iff_true, ↓reduceIte]
      exact decomp_id_tt a b p _ _ hP0.ne' hP1.ne' rfl rfl

theorem bslice_nonneg (hp0 : 0 < p) (hp1 : p < 1 / 2) (y : Bool) :
    0 ≤ ∑ yr, ∑ u, psi (Bj p Px y yr * Q.trans yr u)
      (Bj p Px y yr * Muyj p Px Q u y / Myj p Px y) := by
  have hMy := Myj_pos Px hp0 hp1 y
  have hsumM : ∑ u, Muyj p Px Q u y = Myj p Px y := by
    unfold Muyj Myj
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Q.sum_one, Q.sum_one]
    ring
  have hab : ∀ z : Bool × U, Bj p Px y z.1 * Muyj p Px Q z.2 y / Myj p Px y = 0 →
      Bj p Px y z.1 * Q.trans z.1 z.2 = 0 := by
    intro z hz
    have hm : Muyj p Px Q z.2 y = 0 := by
      rcases div_eq_zero_iff.mp hz with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' (Bj_pos Px hp0 hp1 y z.1).ne'
        · exact h'
      · exact absurd h hMy.ne'
    have hle : Bj p Px y z.1 * Q.trans z.1 z.2 ≤ Muyj p Px Q z.2 y := by
      unfold Muyj
      have h0 := Bj_pos Px hp0 hp1 y false
      have h1 := Bj_pos Px hp0 hp1 y true
      have hq1 := Q.nonneg false z.2
      have hq2 := Q.nonneg true z.2
      obtain ⟨zr, u⟩ := z
      cases zr
      · show Bj p Px y false * Q.trans false u ≤ _
        nlinarith
      · show Bj p Px y true * Q.trans true u ≤ _
        nlinarith
    exact le_antisymm (hm ▸ hle) (mul_nonneg (Bj_pos Px hp0 hp1 y z.1).le (Q.nonneg _ _))
  have h1 : ∑ z : Bool × U, Bj p Px y z.1 * Q.trans z.1 z.2 = Myj p Px y := by
    rw [Fintype.sum_prod_type]
    have : ∀ yr, ∑ u, Bj p Px y yr * Q.trans yr u = Bj p Px y yr := fun yr => by
      rw [← Finset.mul_sum, Q.sum_one, mul_one]
    simp only [this]
    rw [Fintype.sum_bool]; unfold Myj; ring
  have h2 : ∑ z : Bool × U, Bj p Px y z.1 * Muyj p Px Q z.2 y / Myj p Px y = Myj p Px y := by
    rw [Fintype.sum_prod_type]
    have : ∀ yr, ∑ u, Bj p Px y yr * Muyj p Px Q u y / Myj p Px y = Bj p Px y yr := fun yr => by
      rw [← Finset.sum_div, ← Finset.mul_sum, hsumM, mul_div_assoc, div_self hMy.ne', mul_one]
    simp only [this]
    rw [Fintype.sum_bool]; unfold Myj; ring
  have h := psi_sum_nonneg (fun z : Bool × U => Bj p Px y z.1 * Q.trans z.1 z.2)
      (fun z => Bj p Px y z.1 * Muyj p Px Q z.2 y / Myj p Px y)
      (fun z => mul_nonneg (Bj_pos Px hp0 hp1 y z.1).le (Q.nonneg _ _))
      (fun z => div_nonneg (mul_nonneg (Bj_pos Px hp0 hp1 y z.1).le
        (Muyj_nonneg Px Q hp0 hp1 _ _)) hMy.le) hab (by rw [h1, h2])
  simp only [Fintype.sum_prod_type] at h
  exact h

theorem a_le_b (hp0 : 0 < p) (hp1 : p < 1 / 2) : aSum p Px Q ≤ (1 - 2 * p) * bSum p Px Q := by
  unfold aSum bSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  obtain ⟨r, τ, hr, hτ0, hτ1, hdec⟩ := bsc_decomp (Px := Px) hp0 hp1 y
  have hslice := sdpi_slice (fun x yr => Aj p Px x y yr) Q.trans (Bj p Px y)
    (fun u => Muyj p Px Q u y) (Myj p Px y) τ r Q.nonneg (Bj_pos Px hp0 hp1 y) hr hτ0
    (fun u => rfl) rfl hdec
  have hb_nonneg := bslice_nonneg (Px := Px) (Q := Q) hp0 hp1 y
  calc ∑ x, ∑ u, psi (Mxuyj p Px Q x u y) (Mxyj p Px x y * Muyj p Px Q u y / Myj p Px y)
      ≤ τ * ∑ yr, ∑ u, psi (Bj p Px y yr * Q.trans yr u)
          (Bj p Px y yr * Muyj p Px Q u y / Myj p Px y) := hslice
    _ ≤ (1 - 2 * p) * ∑ yr, ∑ u, psi (Bj p Px y yr * Q.trans yr u)
          (Bj p Px y yr * Muyj p Px Q u y / Myj p Px y) :=
        mul_le_mul_of_nonneg_right hτ1 hb_nonneg

/-! ### Chain rule, Markov identity, and the BSC term -/

theorem b1_eq (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hJ : ∀ t, J.pmf t = Aj p Px t.1 t.2.1.1 t.2.1.2 * Q.trans t.2.1.2 t.2.2) :
    mutualInfo (J.map (fun t => (t.1, (t.2.1.1, t.2.2)))) =
      mutualInfo (J.map (fun t => (t.1, t.2.1.1))) + aSum p Px Q := by
  rw [← a_eq hp0 hp1 hJ]
  unfold mutualInfo
  rw [ent_congr (fst_map_pmf J _), ent_congr (snd_map_pmf J _),
    ent_congr (fst_map_pmf J _), ent_congr (snd_map_pmf J _)]
  have e1 := ent_map_comp_inj J (fun t => (t.2.2, t.2.1.1)) Prod.swap Prod.swap_injective
  have e2 := ent_map_comp_inj J (fun t => (t.1, t.2.2, t.2.1.1))
    (fun z : Bool × U × Bool => (z.1, (z.2.2, z.2.1)))
    (fun z w h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1))
  simp only [Prod.swap_prod_mk] at e1 e2
  rw [e1, e2]
  ring

theorem c_eq (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hJ : ∀ t, J.pmf t = Aj p Px t.1 t.2.1.1 t.2.1.2 * Q.trans t.2.1.2 t.2.2) :
    condMutualInfo (J.map (fun t => (t.2.2, t.2.1.2, (t.1, t.2.1.1)))) =
      bSum p Px Q - aSum p Px Q := by
  have hp1' : p < 1 := by linarith
  rw [← a_eq hp0 hp1 hJ, ← b_eq hp0 hp1 hJ]
  unfold condMutualInfo
  dsimp only
  rw [ent_congr (map_map_pmf J _ _), ent_congr (map_map_pmf J _ _),
    ent_congr (map_map_pmf J _ _)]
  dsimp only
  -- `H(U, (X, Y)) = H(X, U, Y)`
  have e1 := ent_map_comp_inj J (fun t => (t.1, t.2.2, t.2.1.1))
    (fun z : Bool × U × Bool => (z.2.1, (z.1, z.2.2)))
    (fun z w h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2))
  dsimp only at e1
  rw [e1]
  -- Markov identity
  have hinj : Function.Injective (fun t : Bool × (Bool × Bool) × U =>
      (t.2.2, t.2.1.2, (t.1, t.2.1.1))) := by
    intro s t h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact Prod.ext h3 (Prod.ext (Prod.ext h4 h2) h1)
  have m1 := ent_explicit J _ (fun t => J.pmf t) (fun t => map_pmf_inj J _ hinj t)
  have m2 := ent_explicit J (fun t => (t.2.1.2, (t.1, t.2.1.1)))
    (fun t => Aj p Px t.1 t.2.1.1 t.2.1.2) (fun t => marg_yrxy Px Q J hJ _ _ _)
  have m3 := ent_explicit J (fun t => (t.2.1.2, t.2.2, t.2.1.1))
    (fun t => Bj p Px t.2.1.1 t.2.1.2 * Q.trans t.2.1.2 t.2.2)
    (fun t => marg_yruy Px Q J hJ _ _ _)
  have m4 := ent_explicit J (fun t => (t.2.1.2, t.2.1.1))
    (fun t => Bj p Px t.2.1.1 t.2.1.2) (fun t => marg_yry Px Q J hJ _ _)
  have markov : shannonEntropy (J.map (fun t => (t.2.2, t.2.1.2, (t.1, t.2.1.1)))) -
      shannonEntropy (J.map (fun t => (t.2.1.2, (t.1, t.2.1.1)))) =
      shannonEntropy (J.map (fun t => (t.2.1.2, t.2.2, t.2.1.1))) -
      shannonEntropy (J.map (fun t => (t.2.1.2, t.2.1.1))) := by
    rw [m1, m2, m3, m4]
    rw [neg_sub_neg, neg_sub_neg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_sub, ← mul_sub]
    by_cases ht : J.pmf t = 0
    · rw [ht, zero_mul, zero_mul]
    · congr 1
      have hJt := hJ t
      have hA : 0 < Aj p Px t.1 t.2.1.1 t.2.1.2 := by
        rcases lt_or_eq_of_le (Aj_nonneg Px hp0 hp1' t.1 t.2.1.1 t.2.1.2) with h | h
        · exact h
        · exfalso; apply ht; rw [hJt, ← h, zero_mul]
      have hQ : 0 < Q.trans t.2.1.2 t.2.2 := by
        rcases lt_or_eq_of_le (Q.nonneg t.2.1.2 t.2.2) with h | h
        · exact h
        · exfalso; apply ht; rw [hJt, ← h, mul_zero]
      have hB := Bj_pos Px hp0 hp1 t.2.1.1 t.2.1.2
      rw [hJt]
      unfold log2
      rw [Real.log_mul hA.ne' hQ.ne', Real.log_mul hB.ne' hQ.ne']
      ring
  linarith

theorem mi_xy_le (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hJ : ∀ t, J.pmf t = Aj p Px t.1 t.2.1.1 t.2.1.2 * Q.trans t.2.1.2 t.2.2) :
    mutualInfo (J.map (fun t => (t.1, t.2.1.1))) ≤ 1 - binaryEntropy p := by
  have h0 : 0 ≤ p := hp0.le
  have h1 : p ≤ 1 := by linarith
  have heq : mutualInfo (J.map (fun t => (t.1, t.2.1.1))) = (bsc p h0 h1).mutualInfo Px := by
    unfold DMC.mutualInfo
    apply mutualInfo_congr
    rintro ⟨x, y⟩
    rw [marg_xy Px Q J hJ]
    simp only [Mxyj, Aj, DMC.joint, bsc]
    rw [← mul_add, ← mul_add, wf_sum, mul_one]
    rfl
  rw [heq, ← InfoTheory.Known.bsc_capacity h0 h1]
  exact InfoTheory.Known.mutualInfo_le_capacity _ _

theorem cf_min_le (hp0 : 0 < p) (hp1 : p < 1 / 2) (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
    (hJ : ∀ t, J.pmf t = Aj p Px t.1 t.2.1.1 t.2.1.2 * Q.trans t.2.1.2 t.2.2) :
    min (mutualInfo (J.map (fun t => (t.1, (t.2.1.1, t.2.2)))))
      (mutualInfo (J.map (fun t => (t.1, t.2.1.1))) + R₀ -
        condMutualInfo (J.map (fun t => (t.2.2, t.2.1.2, (t.1, t.2.1.1)))))
      ≤ 1 - binaryEntropy p + (1 - 2 * p) * R₀ := by
  rw [b1_eq hp0 hp1 hJ, c_eq hp0 hp1 hJ]
  have hI := mi_xy_le hp0 hp1 hJ
  have hab := a_le_b (Px := Px) (Q := Q) hp0 hp1
  set I := mutualInfo (J.map (fun t => (t.1, t.2.1.1)))
  set a := aSum p Px Q
  set b := bSum p Px Q
  rcases le_or_gt b R₀ with h | h
  · refine (min_le_left _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 1 - 2 * p by linarith)]
  · refine (min_le_right _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h.le (show (0:ℝ) ≤ 2 * p by linarith)]

end Joint

open InfoTheory.Problems.PrimitiveRelayChannelBsc in
/-- **CF ceiling** for one relay rate. -/
theorem cfRate_le (p R₀ : ℝ) (h10 : 0 ≤ p) (h11 : p ≤ 1) (h20 : 0 ≤ p) (h21 : p ≤ 1)
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (hR₀ : 0 ≤ R₀) :
    primitiveBscCFRate p p h10 h11 h20 h21 R₀ ≤ 1 - binaryEntropy p + (1 - 2 * p) * R₀ := by
  unfold primitiveBscCFRate
  apply Real.sSup_le
  · rintro r ⟨kU, Px, Q, hr⟩
    dsimp only at hr
    rw [hr]
    exact cf_min_le hp0 hp1 R₀ hR₀ (fun t => rfl)
  · have hc : 0 ≤ 1 - binaryEntropy p := by
      rw [← InfoTheory.Known.bsc_capacity h10 h11]
      exact InfoTheory.Known.capacity_nonneg _
    have : 0 ≤ (1 - 2 * p) * R₀ := mul_nonneg (by linarith) hR₀
    linarith

open InfoTheory.Problems.PrimitiveRelayChannelBsc in
/-- **CF ceiling, time-shared.** -/
theorem cfRateConcave_le (p R₀ : ℝ) (h10 : 0 ≤ p) (h11 : p ≤ 1) (h20 : 0 ≤ p) (h21 : p ≤ 1)
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (hR₀ : 0 ≤ R₀) :
    primitiveBscCFRateConcave p p h10 h11 h20 h21 R₀ ≤
      1 - binaryEntropy p + (1 - 2 * p) * R₀ := by
  have hc : 0 ≤ 1 - binaryEntropy p := by
    rw [← InfoTheory.Known.bsc_capacity h10 h11]
    exact InfoTheory.Known.capacity_nonneg _
  unfold primitiveBscCFRateConcave
  apply Real.sSup_le
  · rintro r ⟨m, w, Rs, hw, hw1, hRs, hwR, rfl⟩
    calc ∑ i, w i * primitiveBscCFRate p p h10 h11 h20 h21 (Rs i)
        ≤ ∑ i, w i * (1 - binaryEntropy p + (1 - 2 * p) * Rs i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (cfRate_le p (Rs i) h10 h11 h20 h21 hp0 hp1 (hRs i)) (hw i)
      _ = (1 - binaryEntropy p) * ∑ i, w i + (1 - 2 * p) * ∑ i, w i * Rs i := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ ≤ 1 - binaryEntropy p + (1 - 2 * p) * R₀ := by
          rw [hw1]
          nlinarith [mul_le_mul_of_nonneg_left hwR (show (0:ℝ) ≤ 1 - 2 * p by linarith)]
  · have : 0 ≤ (1 - 2 * p) * R₀ := mul_nonneg (by linarith) hR₀
    linarith

end InfoTheory.Solutions.PrimitiveRelayChannelBscSupport
