import IVSK.Basic

/-!
# IVSK.Hybrid — tensorizing a less-noisy comparison by a hybrid argument

A world `ω ~ μ` carries a source word `src ω : Fin n → S`; coordinate `i` is observed through
channel `W (c i)`. If `W true` is less noisy than `W false` in the unnormalized `colEnt` sense
(`hLN`), then `H(κ | O, φ)` is antitone in `c`, for any key `κ` and public value `φ` that are
functions of the world. Flipping one coordinate is the single-letter inequality applied to the
column `P(k, s) = Σ_ω [κ = k, φ = f, srcᵢ = s] μ Π_{j ≠ i} W`.
-/

open scoped BigOperators

namespace InfoTheory.Attempts.IVSK

open InfoTheory InfoTheory.Bridge

section Hybrid

open Classical

variable {Ω S O K F : Type*} [Fintype Ω] [Fintype S] [Fintype O] [Fintype K] [Fintype F]

/-- The world law with coordinate `i` observed through `W (c i)`. -/
noncomputable def ivskWorld {n : ℕ} (μ : ProbDist Ω) (src : Ω → Fin n → S)
    (W : Bool → DMC S O) (c : Fin n → Bool) : ProbDist (Ω × (Fin n → O)) where
  pmf p := μ.pmf p.1 * ∏ i, (W (c i)).trans (src p.1 i) (p.2 i)
  nonneg p := mul_nonneg (μ.nonneg _) (Finset.prod_nonneg fun i _ => (W _).nonneg _ _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    calc ∑ ω, ∑ o : Fin n → O, μ.pmf ω * ∏ i, (W (c i)).trans (src ω i) (o i)
        = ∑ ω, μ.pmf ω * 1 := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← Finset.mul_sum, ivsk_sum_prod_trans (fun i => W (c i)) (src ω)]
      _ = 1 := by simp [μ.sum_one]

/-- Summing out the observations leaves the world law. -/
lemma ivskWorld_sum_fst {n : ℕ} (μ : ProbDist Ω) (src : Ω → Fin n → S) (W : Bool → DMC S O)
    (c : Fin n → Bool) (g : Ω → ℝ) :
    ∑ p, g p.1 * (ivskWorld μ src W c).pmf p = ∑ ω, g ω * μ.pmf ω := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  show ∑ o : Fin n → O, g ω * (μ.pmf ω * ∏ i, (W (c i)).trans (src ω i) (o i)) = _
  rw [← Finset.mul_sum, ← Finset.mul_sum, ivsk_sum_prod_trans (fun i => W (c i)) (src ω),
    mul_one]

/-- `H(κ | O, φ)` under `ivskWorld`. -/
noncomputable def ivskHC {n : ℕ} (μ : ProbDist Ω) (src : Ω → Fin n → S) (W : Bool → DMC S O)
    (κ : Ω → K) (φ : Ω → F) (c : Fin n → Bool) : ℝ :=
  condEntropy ((ivskWorld μ src W c).map (fun p => (κ p.1, (p.2, φ p.1))))

/-- pmf of `(u, O, v)` under `ivskWorld`. -/
lemma ivskWorld_map_pmf {A B : Type*} [Fintype A] [Fintype B] {n : ℕ} (μ : ProbDist Ω)
    (src : Ω → Fin n → S) (W : Bool → DMC S O) (c : Fin n → Bool) (u : Ω → A) (v : Ω → B)
    (a : A) (o : Fin n → O) (b : B) :
    ((ivskWorld μ src W c).map (fun p => (u p.1, (p.2, v p.1)))).pmf (a, (o, b)) =
      ∑ ω, if u ω = a ∧ v ω = b then μ.pmf ω * ∏ i, (W (c i)).trans (src ω i) (o i) else 0 := by
  rw [ivsk_map_pmf, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single o]
  · by_cases h : u ω = a ∧ v ω = b
    · rw [if_pos (by simp [h.1, h.2]), if_pos h]; rfl
    · rw [if_neg (by simpa using h), if_neg h]
  · intro o' _ h
    exact if_neg (by simp [h])
  · intro h; exact absurd (Finset.mem_univ o) h

/-- The column of `(κ, O, φ)` at `(o, f)`. -/
noncomputable def ivskCol {n : ℕ} (μ : ProbDist Ω) (src : Ω → Fin n → S) (W : Bool → DMC S O)
    (κ : Ω → K) (φ : Ω → F) (c : Fin n → Bool) (o : Fin n → O) (f : F) (k : K) : ℝ :=
  ∑ ω, if κ ω = k ∧ φ ω = f then μ.pmf ω * ∏ i, (W (c i)).trans (src ω i) (o i) else 0

lemma ivskHC_eq {n : ℕ} (μ : ProbDist Ω) (src : Ω → Fin n → S) (W : Bool → DMC S O)
    (κ : Ω → K) (φ : Ω → F) (c : Fin n → Bool) :
    ivskHC μ src W κ φ c = ∑ o, ∑ f, colEnt (ivskCol μ src W κ φ c o f) := by
  unfold ivskHC
  rw [ivsk_condEntropy_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun f _ => colEnt_congr fun k => ?_
  rw [ivskWorld_map_pmf]
  rfl

lemma ivsk_sum_fiber {S' : Type*} [Fintype S'] (p : Ω → Prop) [DecidablePred p] (g : Ω → S')
    (X : Ω → ℝ) (w : S' → ℝ) :
    ∑ s, (∑ ω, if p ω ∧ g ω = s then X ω else 0) * w s = ∑ ω, if p ω then X ω * w (g ω) else 0 := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hp : p ω
  · rw [if_pos hp, Finset.sum_eq_single (g ω)]
    · rw [if_pos ⟨hp, rfl⟩]
    · intro s _ hs
      rw [if_neg (fun h => hs h.2.symm), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hp]
    exact Finset.sum_eq_zero fun s _ => by rw [if_neg (fun h => hp h.1), zero_mul]

/-- The unnormalized column `P(k, s)` seen by coordinate `i` once the other coordinates
    (`o'`) and the public value (`f`) are fixed. -/
noncomputable def ivskPf {m : ℕ} (μ : ProbDist Ω) (src : Ω → Fin (m + 1) → S)
    (W : Bool → DMC S O) (κ : Ω → K) (φ : Ω → F) (c : Fin (m + 1) → Bool) (i : Fin (m + 1))
    (o' : Fin m → O) (f : F) (k : K) (s : S) : ℝ :=
  ∑ ω, if (κ ω = k ∧ φ ω = f) ∧ src ω i = s then
    μ.pmf ω * ∏ j : Fin m, (W (c (i.succAbove j))).trans (src ω (i.succAbove j)) (o' j) else 0

lemma ivskPf_nonneg {m : ℕ} (μ : ProbDist Ω) (src : Ω → Fin (m + 1) → S)
    (W : Bool → DMC S O) (κ : Ω → K) (φ : Ω → F) (c : Fin (m + 1) → Bool) (i : Fin (m + 1))
    (o' : Fin m → O) (f : F) (k : K) (s : S) : 0 ≤ ivskPf μ src W κ φ c i o' f k s :=
  Finset.sum_nonneg fun ω _ => by
    split_ifs
    · exact mul_nonneg (μ.nonneg _) (Finset.prod_nonneg fun j _ => (W _).nonneg _ _)
    · exact le_rfl

lemma ivskCol_insertNth {m : ℕ} (μ : ProbDist Ω) (src : Ω → Fin (m + 1) → S)
    (W : Bool → DMC S O) (κ : Ω → K) (φ : Ω → F) (c : Fin (m + 1) → Bool) (i : Fin (m + 1))
    (a : O) (o' : Fin m → O) (f : F) :
    ivskCol μ src W κ φ c (Fin.insertNth i a o') f =
      fun k => ∑ s, ivskPf μ src W κ φ c i o' f k s * (W (c i)).trans s a := by
  funext k
  unfold ivskCol ivskPf
  rw [ivsk_sum_fiber (fun ω => κ ω = k ∧ φ ω = f) (fun ω => src ω i)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : κ ω = k ∧ φ ω = f
  · rw [if_pos h, if_pos h, Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    ring
  · rw [if_neg h, if_neg h]

/-- One hybrid step: switching coordinate `i` from `W false` to `W true` can only lower
    `H(κ | O, φ)`. -/
theorem ivskHC_step {m : ℕ} (μ : ProbDist Ω) (src : Ω → Fin (m + 1) → S)
    (W : Bool → DMC S O) (κ : Ω → K) (φ : Ω → F)
    (hLN : ∀ P : K → S → ℝ, (∀ k s, 0 ≤ P k s) →
      ∑ a, colEnt (fun k => ∑ s, P k s * (W true).trans s a) ≤
        ∑ a, colEnt (fun k => ∑ s, P k s * (W false).trans s a))
    (c c' : Fin (m + 1) → Bool) (i : Fin (m + 1)) (hc : c i = false) (hc' : c' i = true)
    (hcc : ∀ j, j ≠ i → c j = c' j) :
    ivskHC μ src W κ φ c' ≤ ivskHC μ src W κ φ c := by
  rw [ivskHC_eq, ivskHC_eq, Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset _))
    (t := (Finset.univ : Finset F))]
  refine Finset.sum_le_sum fun f _ => ?_
  have hre : ∀ g : (Fin (m + 1) → O) → ℝ,
      ∑ o, g o = ∑ o' : Fin m → O, ∑ a : O, g (Fin.insertNth i a o') := by
    intro g
    rw [← (Fin.insertNthEquiv (fun _ => O) i).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [hre, hre]
  refine Finset.sum_le_sum fun o' _ => ?_
  have hPf : ∀ k s, ivskPf μ src W κ φ c' i o' f k s = ivskPf μ src W κ φ c i o' f k s := by
    intro k s
    unfold ivskPf
    refine Finset.sum_congr rfl fun ω _ => ?_
    have : ∀ j : Fin m, c' (i.succAbove j) = c (i.succAbove j) :=
      fun j => (hcc _ (Fin.succAbove_ne i j)).symm
    simp only [this]
  simp only [ivskCol_insertNth, hPf, hc, hc']
  exact hLN _ (ivskPf_nonneg μ src W κ φ c i o' f)

/-- **Hybrid tensorization.** All-`true` observations leave at most the conditional entropy
    left by all-`false` observations. -/
theorem ivskHC_mono {n : ℕ} (μ : ProbDist Ω) (src : Ω → Fin n → S) (W : Bool → DMC S O)
    (κ : Ω → K) (φ : Ω → F)
    (hLN : ∀ P : K → S → ℝ, (∀ k s, 0 ≤ P k s) →
      ∑ a, colEnt (fun k => ∑ s, P k s * (W true).trans s a) ≤
        ∑ a, colEnt (fun k => ∑ s, P k s * (W false).trans s a)) :
    ivskHC μ src W κ φ (fun _ => true) ≤ ivskHC μ src W κ φ (fun _ => false) := by
  cases n with
  | zero =>
    have : (fun _ : Fin 0 => true) = (fun _ => false) := funext fun i => Fin.elim0 i
    rw [this]
  | succ m =>
    let cc : ℕ → Fin (m + 1) → Bool := fun k j => decide (j.val < k)
    have hall : ∀ k, ivskHC μ src W κ φ (cc k) ≤ ivskHC μ src W κ φ (cc 0) := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        refine le_trans ?_ ih
        by_cases hk : k < m + 1
        · refine ivskHC_step μ src W κ φ hLN (cc k) (cc (k + 1)) ⟨k, hk⟩ ?_ ?_ ?_
          · simp [cc]
          · simp [cc]
          · intro j hj
            have : j.val ≠ k := fun h => hj (Fin.ext h)
            show decide (j.val < k) = decide (j.val < k + 1)
            rw [decide_eq_decide]
            constructor <;> intro <;> omega
        · have : cc (k + 1) = cc k := by
            funext j
            have := j.isLt
            show decide (j.val < k + 1) = decide (j.val < k)
            rw [decide_eq_decide]
            constructor <;> intro <;> omega
          rw [this]
    have h1 : cc (m + 1) = fun _ => true := by funext j; exact decide_eq_true j.isLt
    have h0 : cc 0 = fun _ => false := by funext j; exact decide_eq_false (Nat.not_lt_zero _)
    have := hall (m + 1)
    rwa [h1, h0] at this

end Hybrid

end InfoTheory.Attempts.IVSK
