import InfoTheory.PaperProofs.ExactCommonInformationNonattainment
import InfoTheory.Known.Certificates.CommonInformationExactVsWyner

/-!
# General Wyner chain for one-shot exact common information, and the attainment criterion

Notation: `P` is an arbitrary finite bipartite source, `G₁ = exactCommonInfoSingle`,
`C_W = wynerCommonInfo`, `G = exactCommonInfo`, `P^{⊗ n} = bipartitePower P n`.

* `chain_step`: `G₁(P^{⊗ m}) + C_W(P) ≤ G₁(P^{⊗ (m+1)})` for every finite source.
  Proof: for a finite coupling `(X^{m+1}, Y^{m+1}, W)` with `X ⊥ Y | W`, split off the first
  letter `Z₁ = (X₁, Y₁)`: `H(W) = H(W | Z₁) + I(Z₁; W)`.
  (i) `(X₁, Y₁, W)` is a coupling of `P` with `X₁ ⊥ Y₁ | W`, so `I(Z₁; W) ≥ C_W(P)`.
  (ii) For each `z₁` of positive probability the conditional law of `(X_2^{m+1}, Y_2^{m+1}, W)`
  given `Z₁ = z₁` is a coupling of `P^{⊗ m}` with conditional independence, so
  `H(W | Z₁) ≥ G₁(P^{⊗ m})`.
  No tensorization of Wyner's common information is needed.
* `chain_general`: `G₁(P^{⊗ k}) + j C_W(P) ≤ G₁(P^{⊗ (k+j)})`.
* `chain_from_one`: `G₁(P) + (n - 1) C_W(P) ≤ G₁(P^{⊗ n})` for `n ≥ 1`.
* `excess_monotone`: `n ↦ G₁(P^{⊗ n}) - n C_W(P)` is nondecreasing.
* `wyner_le_exactCommonInfo`: `C_W(P) ≤ G(P)` (Kumar–Li–El Gamal 2014), for every source.
* `attainment_forces_gap_bound`: if `G(P) = G₁(P^{⊗ n})/n` with `n ≥ 1` then
  `G₁(P) - G(P) ≤ (n - 1)(G(P) - C_W(P))`.
* `attainment_iff_of_eq_wyner`: if `G(P) = C_W(P)`, then the infimum defining `G` is attained
  at some finite blocklength iff `G₁(P) = C_W(P)`, iff it is attained at `n = 1`.
* `uniform_excess_of_eq_wyner`, `not_attained_of_eq_wyner_lt`: if `G(P) = C_W(P) < G₁(P)` then
  `G₁(P^{⊗ n}) - n G(P) ≥ G₁(P) - G(P) > 0` for every `n ≥ 1`; no finite blocklength attains `G`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.CommonInformationExactVsWyner
open InfoTheory.Solutions.CommonInformationExactVsWyner
open InfoTheory.PaperProofs.ExactCommonInformationNonattainment
open InfoTheory.Known.Certificates.CommonInformationExactVsWyner
  (wyner_bddBelow wynerCommonInfo_le_exactCommonInfoSingle exactCommonInfo_le_single_power
    map_pmf_of_injective)

namespace InfoTheory.PaperProofs.ExactCommonInformationChain

section Head

variable {X Y : Type*} [Fintype X] [Fintype Y] {m kW : ℕ}

/-- Joint pmf of the first letter `Z₁ = (X₁, Y₁)` and `W`. -/
noncomputable def headWFun (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW)) :
    (X × Y) × Fin kW → ℝ :=
  fun zw => ∑ x', ∑ y', Q.pmf (Fin.cons zw.1.1 x', Fin.cons zw.1.2 y', zw.2)

theorem sum_swap4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d := Finset.sum_comm

theorem sum_headWFun (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW))
    (w : Fin kW) :
    ∑ z, headWFun Q (z, w) = (Q.map (fun t => t.2.2)).pmf w := by
  rw [InfoTheory.Known.map_z_pmf, Fintype.sum_prod_type]
  unfold headWFun
  dsimp only
  rw [sum_fun_succ (fun x => ∑ y, Q.pmf (x, y, w))]
  have hy : ∀ x : Fin (m + 1) → X, ∑ y, Q.pmf (x, y, w) =
      ∑ y' : Fin m → Y, ∑ b : Y, Q.pmf (x, Fin.cons b y', w) := fun x => sum_fun_succ _
  simp_rw [hy]
  exact sum_swap4 (fun a b x' y' => Q.pmf (Fin.cons a x', Fin.cons b y', w))

/-- The law of `(Z₁, W)`. -/
noncomputable def headW (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW)) :
    ProbDist ((X × Y) × Fin kW) where
  pmf := headWFun Q
  nonneg zw := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Q.nonneg _
  sum_one := by
    rw [Fintype.sum_prod_type_right]
    simp_rw [sum_headWFun]
    exact (Q.map (fun t => t.2.2)).sum_one

/-- The law of `(W, Z₁)`. -/
noncomputable def wHead (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW)) :
    ProbDist (Fin kW × (X × Y)) where
  pmf wz := headWFun Q (wz.2, wz.1)
  nonneg wz := (headW Q).nonneg (wz.2, wz.1)
  sum_one := by
    rw [← (headW Q).sum_one]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ => rfl)

/-- The law of `(X₁, Y₁, W)` as a triple. -/
noncomputable def headTriple (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW)) :
    ProbDist (X × Y × Fin kW) where
  pmf t := headWFun Q ((t.1, t.2.1), t.2.2)
  nonneg t := (headW Q).nonneg ((t.1, t.2.1), t.2.2)
  sum_one := by
    rw [← (headW Q).sum_one]
    exact (Fintype.sum_equiv (Equiv.prodAssoc _ _ _) _ _ (fun _ => rfl)).symm

theorem headW_snd (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW)) :
    (headW Q).snd = Q.map (fun t => t.2.2) :=
  probDist_ext fun w => sum_headWFun Q w

theorem shannonEntropy_wHead (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW)) :
    shannonEntropy (wHead Q) = shannonEntropy (headW Q) := by
  unfold shannonEntropy
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ => rfl)

theorem wHead_snd (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW)) :
    (wHead Q).snd = (headW Q).fst :=
  probDist_ext fun _ => rfl

theorem headTriple_map_eq (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW)) :
    (headTriple Q).map (fun t => ((t.1, t.2.1), t.2.2)) = headW Q := by
  have hinj : Function.Injective (fun t : X × Y × Fin kW => ((t.1, t.2.1), t.2.2)) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rfl
  refine probDist_ext fun ⟨⟨a, b⟩, w⟩ => ?_
  exact map_pmf_of_injective (headTriple Q) hinj (a, b, w)

theorem headW_fst (P : ProbDist (X × Y))
    (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW))
    (hXY : Q.map (fun t => (t.1, t.2.1)) = bipartitePower P (m + 1)) :
    (headW Q).fst = P := by
  refine probDist_ext fun ⟨a, b⟩ => ?_
  change ∑ w, ∑ x', ∑ y', Q.pmf (Fin.cons a x', Fin.cons b y', w) = _
  rw [← sum_comm3]
  simp_rw [sum_pmf_eq_bipartitePower_succ P Q hXY, ← Finset.mul_sum]
  rw [sum_sum_pmf_eq_one, mul_one]

/-- `(X₁, Y₁, W)` is a coupling of `P`: correct marginal. -/
theorem headTriple_marginal (P : ProbDist (X × Y))
    (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW))
    (hXY : Q.map (fun t => (t.1, t.2.1)) = bipartitePower P (m + 1)) :
    (headTriple Q).map (fun t => (t.1, t.2.1)) = P := by
  rw [← headW_fst P Q hXY]
  refine probDist_ext fun ⟨a, b⟩ => ?_
  rw [map_xy_pmf]
  rfl

/-- `(X₁, Y₁, W)` is a coupling of `P`: marginalization preserves `X ⊥ Y | W`. -/
theorem headTriple_condMutualInfo
    (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW))
    (hcmi : condMutualInfo Q = 0) :
    condMutualInfo (headTriple Q) = 0 := by
  obtain ⟨f, g, hfg⟩ := factor_of_condMutualInfo_eq_zero Q hcmi
  refine condMutualInfo_eq_zero_of_factor (headTriple Q)
    (fun a w => ∑ x', f (Fin.cons a x') w) (fun b w => ∑ y', g (Fin.cons b y') w) fun a b w => ?_
  change ∑ x', ∑ y', Q.pmf (Fin.cons a x', Fin.cons b y', w) = _
  rw [Finset.sum_mul_sum]
  simp_rw [hfg]

/-- Step (i): `I(Z₁; W) ≥ C_W(P)`. -/
theorem wyner_le_mutualInfo_headW (P : ProbDist (X × Y))
    (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW))
    (hXY : Q.map (fun t => (t.1, t.2.1)) = bipartitePower P (m + 1))
    (hcmi : condMutualInfo Q = 0) :
    wynerCommonInfo P ≤ mutualInfo (headW Q) := by
  unfold wynerCommonInfo
  refine csInf_le (wyner_bddBelow P) ⟨kW, headTriple Q, headTriple_marginal P Q hXY,
    headTriple_condMutualInfo Q hcmi, ?_⟩
  rw [headTriple_map_eq]

/-- Conditional law of `(X_2^{m+1}, Y_2^{m+1}, W)` given `Z₁ = z₁`. -/
noncomputable def restGiven (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW))
    (z : X × Y) (hz : 0 < (wHead Q).snd.pmf z) :
    ProbDist ((Fin m → X) × (Fin m → Y) × Fin kW) where
  pmf t := Q.pmf (Fin.cons z.1 t.1, Fin.cons z.2 t.2.1, t.2.2) / (wHead Q).snd.pmf z
  nonneg t := div_nonneg (Q.nonneg _) hz.le
  sum_one := by
    rw [← Finset.sum_div, div_eq_one_iff_eq hz.ne']
    simp only [Fintype.sum_prod_type]
    rw [sum_comm3]
    rfl

theorem restGiven_map_w (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW))
    (z : X × Y) (hz : 0 < (wHead Q).snd.pmf z) :
    (restGiven Q z hz).map (fun t => t.2.2) = condDist (wHead Q) z hz := by
  refine probDist_ext fun w => ?_
  rw [InfoTheory.Known.map_z_pmf]
  change ∑ x', ∑ y', Q.pmf (Fin.cons z.1 x', Fin.cons z.2 y', w) / (wHead Q).snd.pmf z =
    headWFun Q (z, w) / (wHead Q).snd.pmf z
  simp_rw [← Finset.sum_div]
  rfl

theorem restGiven_marginal (P : ProbDist (X × Y))
    (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW))
    (hXY : Q.map (fun t => (t.1, t.2.1)) = bipartitePower P (m + 1))
    (z : X × Y) (hz : 0 < (wHead Q).snd.pmf z) :
    (restGiven Q z hz).map (fun t => (t.1, t.2.1)) = bipartitePower P m := by
  have hc : (wHead Q).snd.pmf z = P.pmf z := by
    rw [wHead_snd, headW_fst P Q hXY]
  refine probDist_ext fun ⟨x, y⟩ => ?_
  rw [map_xy_pmf]
  change ∑ w, Q.pmf (Fin.cons z.1 x, Fin.cons z.2 y, w) / (wHead Q).snd.pmf z = _
  rw [← Finset.sum_div, sum_pmf_eq_bipartitePower_succ P Q hXY, hc]
  have hP : P.pmf z ≠ 0 := by rw [← hc]; exact hz.ne'
  field_simp

theorem restGiven_condMutualInfo
    (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW))
    (hcmi : condMutualInfo Q = 0)
    (z : X × Y) (hz : 0 < (wHead Q).snd.pmf z) :
    condMutualInfo (restGiven Q z hz) = 0 := by
  obtain ⟨f, g, hfg⟩ := factor_of_condMutualInfo_eq_zero Q hcmi
  refine condMutualInfo_eq_zero_of_factor (restGiven Q z hz)
    (fun x w => f (Fin.cons z.1 x) w / (wHead Q).snd.pmf z) (fun y w => g (Fin.cons z.2 y) w)
    fun x y w => ?_
  change Q.pmf (Fin.cons z.1 x, Fin.cons z.2 y, w) / (wHead Q).snd.pmf z = _
  rw [hfg]
  ring

/-- Step (ii): `H(W | Z₁) ≥ G₁(P^{⊗ m})`. -/
theorem condEntropy_wHead_ge (P : ProbDist (X × Y))
    (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW))
    (hXY : Q.map (fun t => (t.1, t.2.1)) = bipartitePower P (m + 1))
    (hcmi : condMutualInfo Q = 0) :
    exactCommonInfoSingle (bipartitePower P m) ≤ condEntropy (wHead Q) := by
  rw [condEntropy_eq_sum_condDist]
  have hterm : ∀ z, (wHead Q).snd.pmf z * exactCommonInfoSingle (bipartitePower P m) ≤
      (if h : 0 < (wHead Q).snd.pmf z then
        (wHead Q).snd.pmf z * shannonEntropy (condDist (wHead Q) z h) else 0) := by
    intro z
    split_ifs with h
    · refine mul_le_mul_of_nonneg_left ?_ h.le
      rw [← restGiven_map_w Q z h]
      exact le_exactCommonInfoSingle_of_coupling _ _ (restGiven_marginal P Q hXY z h)
        (restGiven_condMutualInfo Q hcmi z h)
    · have h0 : (wHead Q).snd.pmf z = 0 := le_antisymm (not_lt.mp h) ((wHead Q).snd.nonneg z)
      rw [h0, zero_mul]
  calc exactCommonInfoSingle (bipartitePower P m)
      = ∑ z, (wHead Q).snd.pmf z * exactCommonInfoSingle (bipartitePower P m) := by
        rw [← Finset.sum_mul, (wHead Q).snd.sum_one, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun z _ => hterm z

/-- Chain identity `H(W) = H(W | Z₁) + I(Z₁; W)`. -/
theorem entropy_w_eq (Q : ProbDist ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Fin kW)) :
    shannonEntropy (Q.map (fun t => t.2.2)) = condEntropy (wHead Q) + mutualInfo (headW Q) := by
  unfold condEntropy mutualInfo
  rw [wHead_snd, shannonEntropy_wHead, headW_snd]
  ring

end Head

section Consequences

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **General Wyner chain step.** `G₁(P^{⊗ m}) + C_W(P) ≤ G₁(P^{⊗ (m+1)})`. -/
theorem chain_step (P : ProbDist (X × Y)) (m : ℕ) :
    exactCommonInfoSingle (bipartitePower P m) + wynerCommonInfo P ≤
      exactCommonInfoSingle (bipartitePower P (m + 1)) := by
  apply le_csInf (exactCommonInfoSingle_set_nonempty _)
  rintro r ⟨kW, Q, hXY, hcmi, rfl⟩
  rw [entropy_w_eq Q]
  exact add_le_add (condEntropy_wHead_ge P Q hXY hcmi) (wyner_le_mutualInfo_headW P Q hXY hcmi)

/-- `G₁(P^{⊗ k}) + j C_W(P) ≤ G₁(P^{⊗ (k + j)})`. -/
theorem chain_general (P : ProbDist (X × Y)) (k j : ℕ) :
    exactCommonInfoSingle (bipartitePower P k) + (j : ℝ) * wynerCommonInfo P ≤
      exactCommonInfoSingle (bipartitePower P (k + j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := chain_step P (k + j)
    rw [show k + (j + 1) = k + j + 1 by omega]
    push_cast
    linarith

/-- `G₁(P) ≤ G₁(P^{⊗ 1})`: a one-letter-block coupling is a coupling of `P` once the
    trivial tail is dropped (`H(tail | W) = 0`). -/
theorem exactCommonInfoSingle_le_bipartitePower_one (P : ProbDist (X × Y)) :
    exactCommonInfoSingle P ≤ exactCommonInfoSingle (bipartitePower P 1) := by
  apply le_csInf (exactCommonInfoSingle_set_nonempty _)
  rintro r ⟨kW, Q, hXY, hcmi, rfl⟩
  have h1 := chain_entropy_bound P Q hXY hcmi
  have h0 : shannonEntropy (bipartitePower P 0) = 0 := by
    rw [shannonEntropy_bipartitePower]; simp
  have hle : condEntropy (tailW Q) ≤ 0 := by
    have := condEntropy_le_log2_card (tailW Q)
    have hl : log2 (1 : ℝ) = 0 := by simp [log2]
    simpa [hl] using this
  linarith

/-- `G₁(P^{⊗ 1}) = G₁(P)`. -/
theorem exactCommonInfoSingle_bipartitePower_one (P : ProbDist (X × Y)) :
    exactCommonInfoSingle (bipartitePower P 1) = exactCommonInfoSingle P :=
  le_antisymm (exactCommonInfoSingle_bipartitePower_one_le P)
    (exactCommonInfoSingle_le_bipartitePower_one P)

/-- **General chain inequality.** `G₁(P) + (n - 1) C_W(P) ≤ G₁(P^{⊗ n})` for `n ≥ 1`. -/
theorem chain_from_one (P : ProbDist (X × Y)) (n : ℕ) (hn : 1 ≤ n) :
    exactCommonInfoSingle P + ((n : ℝ) - 1) * wynerCommonInfo P ≤
      exactCommonInfoSingle (bipartitePower P n) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 1 + j := ⟨n - 1, by omega⟩
  have h := chain_general P 1 j
  rw [exactCommonInfoSingle_bipartitePower_one] at h
  have hc : ((1 + j : ℕ) : ℝ) - 1 = (j : ℝ) := by push_cast; ring
  rw [hc]
  exact h

/-- The excess `G₁(P^{⊗ n}) - n C_W(P)` is nondecreasing in `n`. -/
theorem excess_monotone (P : ProbDist (X × Y)) (n : ℕ) :
    exactCommonInfoSingle (bipartitePower P n) - (n : ℝ) * wynerCommonInfo P ≤
      exactCommonInfoSingle (bipartitePower P (n + 1)) - ((n + 1 : ℕ) : ℝ) * wynerCommonInfo P := by
  have h := chain_step P n
  push_cast
  linarith

/-- `n C_W(P) ≤ G₁(P^{⊗ n})` for every `n` (the per-letter Wyner bound). -/
theorem wyner_mul_le (P : ProbDist (X × Y)) (n : ℕ) :
    (n : ℝ) * wynerCommonInfo P ≤ exactCommonInfoSingle (bipartitePower P n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul]
    exact InfoTheory.Solutions.CommonInformationExactVsWyner.exactCommonInfoSingle_nonneg _
  · have h := chain_from_one P n hn
    have hw := wynerCommonInfo_le_exactCommonInfoSingle P
    nlinarith

/-- **`C_W(P) ≤ G(P)`** (Kumar–Li–El Gamal 2014) for every finite source. -/
theorem wyner_le_exactCommonInfo (P : ProbDist (X × Y)) :
    wynerCommonInfo P ≤ exactCommonInfo P := by
  refine le_csInf ⟨_, 1, one_pos, rfl⟩ ?_
  rintro r ⟨n, hn, hr⟩
  rw [hr]
  have h := wyner_mul_le P n
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ hnpos]
  have he : exactCommonInfoSingle (bipartitePower P n) =
      exactCommonInfoSingle
        ({ pmf := fun xy => ∏ i : Fin n, P.pmf (xy.1 i, xy.2 i)
           nonneg := (bipartitePower P n).nonneg
           sum_one := (bipartitePower P n).sum_one } : ProbDist ((Fin n → X) × (Fin n → Y))) :=
    rfl
  rw [he] at h
  linarith

/-- **Attainment forces a gap bound.** If `G(P) = G₁(P^{⊗ n}) / n` for some `n ≥ 1`, then
    `G₁(P) - G(P) ≤ (n - 1) (G(P) - C_W(P))`. -/
theorem attainment_forces_gap_bound (P : ProbDist (X × Y)) (n : ℕ) (hn : 0 < n)
    (hatt : exactCommonInfo P = exactCommonInfoSingle (bipartitePower P n) / (n : ℝ)) :
    exactCommonInfoSingle P - exactCommonInfo P ≤
      ((n : ℝ) - 1) * (exactCommonInfo P - wynerCommonInfo P) := by
  have h := chain_from_one P n hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hG : exactCommonInfoSingle (bipartitePower P n) = (n : ℝ) * exactCommonInfo P := by
    rw [hatt]; field_simp
  rw [hG] at h
  nlinarith

/-- `G(P) ≤ G₁(P)`. -/
theorem exactCommonInfo_le_single (P : ProbDist (X × Y)) :
    exactCommonInfo P ≤ exactCommonInfoSingle P := by
  have h := exactCommonInfo_le_single_power P one_pos
  rw [Nat.cast_one, div_one, exactCommonInfoSingle_bipartitePower_one] at h
  exact h

/-- **Attainment criterion when `G = C_W`.** If `G(P) = C_W(P)`, the infimum defining `G(P)` is
    attained at some finite blocklength iff `G₁(P) = C_W(P)`. -/
theorem attainment_iff_of_eq_wyner (P : ProbDist (X × Y))
    (hGW : exactCommonInfo P = wynerCommonInfo P) :
    (∃ n : ℕ, 0 < n ∧ exactCommonInfo P = exactCommonInfoSingle (bipartitePower P n) / (n : ℝ)) ↔
      exactCommonInfoSingle P = wynerCommonInfo P := by
  constructor
  · rintro ⟨n, hn, hatt⟩
    have h := attainment_forces_gap_bound P n hn hatt
    rw [hGW, sub_self, mul_zero] at h
    exact le_antisymm (by linarith) (wynerCommonInfo_le_exactCommonInfoSingle P)
  · intro h1
    refine ⟨1, one_pos, ?_⟩
    rw [Nat.cast_one, div_one, exactCommonInfoSingle_bipartitePower_one, h1, hGW]

/-- Equivalently: when `G = C_W`, attainment at some finite blocklength is equivalent to
    attainment at blocklength one. -/
theorem attainment_iff_one_of_eq_wyner (P : ProbDist (X × Y))
    (hGW : exactCommonInfo P = wynerCommonInfo P) :
    (∃ n : ℕ, 0 < n ∧ exactCommonInfo P = exactCommonInfoSingle (bipartitePower P n) / (n : ℝ)) ↔
      exactCommonInfo P = exactCommonInfoSingle P := by
  rw [attainment_iff_of_eq_wyner P hGW, hGW]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- **Uniform excess when `G = C_W`.** `G₁(P) - G(P) ≤ G₁(P^{⊗ n}) - n G(P)` for `n ≥ 1`. -/
theorem uniform_excess_of_eq_wyner (P : ProbDist (X × Y))
    (hGW : exactCommonInfo P = wynerCommonInfo P) (n : ℕ) (hn : 1 ≤ n) :
    exactCommonInfoSingle P - exactCommonInfo P ≤
      exactCommonInfoSingle (bipartitePower P n) - (n : ℝ) * exactCommonInfo P := by
  have h := chain_from_one P n hn
  rw [hGW]
  linarith

/-- **Non-attainment criterion.** If `G(P) = C_W(P) < G₁(P)`, then `G(P) < G₁(P^{⊗ n}) / n` for
    every `n ≥ 1`: the infimum defining `G(P)` is attained at no finite blocklength. -/
theorem not_attained_of_eq_wyner_lt (P : ProbDist (X × Y))
    (hGW : exactCommonInfo P = wynerCommonInfo P)
    (hlt : wynerCommonInfo P < exactCommonInfoSingle P) (n : ℕ) (hn : 0 < n) :
    exactCommonInfo P < exactCommonInfoSingle (bipartitePower P n) / (n : ℝ) := by
  have h := uniform_excess_of_eq_wyner P hGW n hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [lt_div_iff₀ hnpos]
  rw [hGW] at h ⊢
  linarith

end Consequences

end InfoTheory.PaperProofs.ExactCommonInformationChain

/-! ### Axiom guard -/

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.ExactCommonInformationChain.headTriple_marginal,
      ``InfoTheory.PaperProofs.ExactCommonInformationChain.headTriple_condMutualInfo,
      ``InfoTheory.PaperProofs.ExactCommonInformationChain.wyner_le_mutualInfo_headW,
      ``InfoTheory.PaperProofs.ExactCommonInformationChain.restGiven_marginal,
      ``InfoTheory.PaperProofs.ExactCommonInformationChain.restGiven_condMutualInfo,
      ``InfoTheory.PaperProofs.ExactCommonInformationChain.condEntropy_wHead_ge,
      ``InfoTheory.PaperProofs.ExactCommonInformationChain.entropy_w_eq,
      ``InfoTheory.PaperProofs.ExactCommonInformationChain.chain_step,
      ``InfoTheory.PaperProofs.ExactCommonInformationChain.chain_general,
      ``InfoTheory.PaperProofs.ExactCommonInformationChain.exactCommonInfoSingle_le_bipartitePower_one,
      ``InfoTheory.PaperProofs.ExactCommonInformationChain.exactCommonInfoSingle_bipartitePower_one,
      ``InfoTheory.PaperProofs.ExactCommonInformationChain.chain_from_one,
      ``InfoTheory.PaperProofs.ExactCommonInformationChain.excess_monotone,
      ``InfoTheory.PaperProofs.ExactCommonInformationChain.wyner_mul_le,
      ``InfoTheory.PaperProofs.ExactCommonInformationChain.wyner_le_exactCommonInfo,
      ``InfoTheory.PaperProofs.ExactCommonInformationChain.attainment_forces_gap_bound,
      ``InfoTheory.PaperProofs.ExactCommonInformationChain.exactCommonInfo_le_single,
      ``InfoTheory.PaperProofs.ExactCommonInformationChain.attainment_iff_of_eq_wyner,
      ``InfoTheory.PaperProofs.ExactCommonInformationChain.attainment_iff_one_of_eq_wyner,
      ``InfoTheory.PaperProofs.ExactCommonInformationChain.uniform_excess_of_eq_wyner,
      ``InfoTheory.PaperProofs.ExactCommonInformationChain.not_attained_of_eq_wyner_lt] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
