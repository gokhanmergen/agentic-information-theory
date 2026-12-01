import InfoTheory.Problems.CorrelatedSourcesOverBc
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.CorrelatedSourcesOverBc`

The frozen statement asks whether the optimal source–channel rate
`ρ_BC*(P, W) = optimalBcTransmissionRatio P W` for lossless transmission of a 2-DMS `P` over a
two-receiver DMBC `W` is algorithmically computable from rational descriptions of `P` and `W`,
excluding degenerate sources concentrated on a single pair.

## Certified (about exactly these objects)
* `isBcTransmissibleAtRatio_zero` — `ρ = 0` is always transmissible (for nonempty input alphabet
  `X`), so the `sSup` is over a nonempty set.
* `bcSuccess_le` — elementary counting converse: any code sending `k` source pairs over `n` uses
  of `W` has joint success probability at most `pₘₐₓᵏ (|Y₁| · |Y₂|)ⁿ`.
* `le_of_isBcTransmissibleAtRatio`, `bcTransmissibleSet_bddAbove`,
  `optimalBcTransmissionRatio_nonneg`, `optimalBcTransmissionRatio_le` — hence whenever
  `pₘₐₓ < 1`, `0 ≤ ρ_BC* ≤ (log₂(|Y₁| · |Y₂|) + 1 + L) / L` with `L = -log₂ pₘₐₓ > 0`.
* `instance_bounds` — for every rational instance quantified in `Statement`,
  `0 ≤ ρ_BC* ≤ (log₂(d · e) + 1 + L) / L` with `L = -log₂(1 - 1 / S) > 0`.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.CorrelatedSourcesOverBc

open InfoTheory InfoTheory.Problems.CorrelatedSourcesOverBc

private lemma trans_le_one {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) (x : α) (y : β) :
    W.trans x y ≤ 1 := by
  rw [← W.sum_one x]
  exact Finset.single_le_sum (fun y _ => W.nonneg x y) (Finset.mem_univ y)

private lemma log2_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : log2 a ≤ log2 b := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log ha hab) (Real.log_pos one_lt_two).le

variable {U V X Y₁ Y₂ : Type*}
  [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
  [DecidableEq U] [DecidableEq V]

/-- `ρ = 0` is transmissible: zero source pairs are sent with zero error. -/
theorem isBcTransmissibleAtRatio_zero [Nonempty X]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) :
    IsBcTransmissibleAtRatio P W 0 := by
  refine ⟨le_rfl, fun δ hδ => ⟨0, fun n _ => ?_⟩⟩
  have h0 : Nat.floor ((0 : ℝ) * n) = 0 := by simp
  rw [h0]
  refine ⟨fun _ _ => Classical.arbitrary X, fun _ i => i.elim0, fun _ i => i.elim0, ?_⟩
  have herr : bcJsccError P W 0 n (fun _ _ => Classical.arbitrary X)
      (fun _ i => i.elim0) (fun _ i => i.elim0) = 0 := by
    unfold bcJsccError
    refine Finset.sum_eq_zero fun s _ => ?_
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ => ?_)
    have h1 : (fun i : Fin 0 => i.elim0) = (fun i : Fin 0 => (s i).1) := Subsingleton.elim _ _
    have h2 : (fun i : Fin 0 => i.elim0) = (fun i : Fin 0 => (s i).2) := Subsingleton.elim _ _
    simp [h1, h2]
  rw [herr]
  exact hδ.le

/-- **Elementary converse.** If `P(u, v) ≤ pm` pointwise, the joint success probability `1 - P_e`
    of any `(k, n)` broadcast JSCC is at most `pmᵏ (|Y₁| · |Y₂|)ⁿ`. -/
theorem bcSuccess_le (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) {pm : ℝ}
    (hpm : ∀ z, P.pmf z ≤ pm) (k n : ℕ)
    (enc : (Fin k → U × V) → Fin n → X)
    (dec₁ : (Fin n → Y₁) → Fin k → U) (dec₂ : (Fin n → Y₂) → Fin k → V) :
    1 - bcJsccError P W k n enc dec₁ dec₂ ≤
      pm ^ k * ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) ^ n := by
  classical
  set T : (Fin k → U × V) → (Fin n → Y₁ × Y₂) → ℝ :=
    fun s y => (W.power n).trans (enc s) y with hT
  set Pk : (Fin k → U × V) → ℝ := fun s => ∏ i : Fin k, P.pmf (s i) with hPk
  have hPk1 : ∑ s, Pk s = 1 := by
    show ∑ s : Fin k → U × V, ∏ i : Fin k, P.pmf (s i) = 1
    rw [← Fintype.prod_sum (fun _ a => P.pmf a)]
    simp [P.sum_one]
  have hpm0 : 0 ≤ pm := by
    obtain ⟨z⟩ : Nonempty (U × V) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := P.sum_one
      simp at this
    exact (P.nonneg z).trans (hpm z)
  have hPkle : ∀ s, Pk s ≤ pm ^ k := by
    intro s
    show ∏ i : Fin k, P.pmf (s i) ≤ pm ^ k
    calc ∏ i : Fin k, P.pmf (s i) ≤ ∏ _i : Fin k, pm :=
          Finset.prod_le_prod₀ (fun i _ => P.nonneg _) (fun i _ => hpm _)
      _ = pm ^ k := by simp
  have herr : bcJsccError P W k n enc dec₁ dec₂ =
      1 - ∑ s, Pk s * ∑ y : Fin n → Y₁ × Y₂,
        (if dec₁ (fun i => (y i).1) = (fun i => (s i).1) ∧
            dec₂ (fun i => (y i).2) = (fun i => (s i).2) then T s y else 0) := by
    have herr0 : bcJsccError P W k n enc dec₁ dec₂ =
        ∑ s, Pk s * ∑ y : Fin n → Y₁ × Y₂,
          (if dec₁ (fun i => (y i).1) ≠ (fun i => (s i).1) ∨
              dec₂ (fun i => (y i).2) ≠ (fun i => (s i).2) then T s y else 0) := rfl
    rw [herr0]
    have hrow : ∀ s, (∑ y : Fin n → Y₁ × Y₂,
        if dec₁ (fun i => (y i).1) ≠ (fun i => (s i).1) ∨
           dec₂ (fun i => (y i).2) ≠ (fun i => (s i).2) then T s y else 0) =
        1 - ∑ y : Fin n → Y₁ × Y₂,
          if dec₁ (fun i => (y i).1) = (fun i => (s i).1) ∧
             dec₂ (fun i => (y i).2) = (fun i => (s i).2) then T s y else 0 := by
      intro s
      rw [← (W.power n).sum_one (enc s), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h1 : dec₁ (fun i => (y i).1) = (fun i => (s i).1) <;>
        by_cases h2 : dec₂ (fun i => (y i).2) = (fun i => (s i).2) <;> simp [h1, h2, hT]
    simp_rw [hrow, mul_sub, mul_one, Finset.sum_sub_distrib, hPk1]
  have hinner : ∀ y : Fin n → Y₁ × Y₂,
      ∑ s, (if dec₁ (fun i => (y i).1) = (fun i => (s i).1) ∧
               dec₂ (fun i => (y i).2) = (fun i => (s i).2) then T s y else 0) ≤ 1 := by
    intro y
    set s₀ : Fin k → U × V := fun i => (dec₁ (fun j => (y j).1) i, dec₂ (fun j => (y j).2) i)
    calc ∑ s, (if dec₁ (fun i => (y i).1) = (fun i => (s i).1) ∧
                  dec₂ (fun i => (y i).2) = (fun i => (s i).2) then T s y else 0)
        ≤ ∑ s, (if s₀ = s then T s y else 0) := by
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases h : dec₁ (fun i => (y i).1) = (fun i => (s i).1) ∧
              dec₂ (fun i => (y i).2) = (fun i => (s i).2)
          · have hs : s₀ = s := by
              funext i
              exact Prod.ext (congrFun h.1 i) (congrFun h.2 i)
            rw [if_pos h, if_pos hs]
          · rw [if_neg h]
            split_ifs
            · exact (W.power n).nonneg _ _
            · exact le_rfl
      _ = T s₀ y := by rw [Finset.sum_ite_eq]; simp
      _ ≤ 1 := trans_le_one _ _ _
  have hsucc : ∑ s, Pk s * ∑ y : Fin n → Y₁ × Y₂,
      (if dec₁ (fun i => (y i).1) = (fun i => (s i).1) ∧
          dec₂ (fun i => (y i).2) = (fun i => (s i).2) then T s y else 0) ≤
      pm ^ k * ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) ^ n := by
    calc ∑ s, Pk s * ∑ y : Fin n → Y₁ × Y₂,
            (if dec₁ (fun i => (y i).1) = (fun i => (s i).1) ∧
                dec₂ (fun i => (y i).2) = (fun i => (s i).2) then T s y else 0)
        ≤ ∑ s, pm ^ k * ∑ y : Fin n → Y₁ × Y₂,
            (if dec₁ (fun i => (y i).1) = (fun i => (s i).1) ∧
                dec₂ (fun i => (y i).2) = (fun i => (s i).2) then T s y else 0) := by
          refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hPkle s) ?_
          exact Finset.sum_nonneg fun y _ => by
            split_ifs
            · exact (W.power n).nonneg _ _
            · exact le_rfl
      _ = pm ^ k * ∑ y : Fin n → Y₁ × Y₂, ∑ s,
            (if dec₁ (fun i => (y i).1) = (fun i => (s i).1) ∧
                dec₂ (fun i => (y i).2) = (fun i => (s i).2) then T s y else 0) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ pm ^ k * ∑ _y : Fin n → Y₁ × Y₂, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hinner y) (pow_nonneg hpm0 _)
      _ = pm ^ k * ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) ^ n := by
          simp [Fintype.card_prod]
  rw [herr]
  linarith

theorem le_of_isBcTransmissibleAtRatio [Nonempty Y₁] [Nonempty Y₂]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {pm : ℝ} (hpm : ∀ z, P.pmf z ≤ pm) (hpm0 : 0 < pm) (hpm1 : pm < 1) {ρ : ℝ}
    (h : IsBcTransmissibleAtRatio P W ρ) :
    ρ ≤ (log2 ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) + 1 + (-log2 pm)) / (-log2 pm) := by
  obtain ⟨hρ0, hach⟩ := h
  obtain ⟨N, hN⟩ := hach (1 / 2) (by norm_num)
  set n := N + 1 with hn
  have hc := hN n (by omega)
  generalize hk : Nat.floor (ρ * n) = k at hc
  obtain ⟨enc, dec₁, dec₂, herr⟩ := hc
  have hs := bcSuccess_le P W hpm k n enc dec₁ dec₂
  have hhalf : (1 / 2 : ℝ) ≤
      pm ^ k * ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) ^ n := by linarith
  have hY : (0 : ℝ) < ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
  set L := -log2 pm with hL
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLpos : 0 < L := by
    have : Real.log pm / Real.log 2 < 0 := div_neg_of_neg_of_pos (Real.log_neg hpm0 hpm1) hlog2pos
    rw [hL]; unfold log2; linarith
  have hlog := log2_mono (by norm_num) hhalf
  have e1 : log2 (1 / 2 : ℝ) = -1 := by
    unfold log2; rw [one_div, Real.log_inv]; field_simp
  have e2 : log2 (pm ^ k * ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) ^ n) =
      (k : ℝ) * log2 pm + (n : ℝ) * log2 ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) := by
    unfold log2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    ring
  rw [e1, e2] at hlog
  have hkL : (k : ℝ) * L ≤
      (n : ℝ) * log2 ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) + 1 := by rw [hL]; linarith
  have hρk : ρ * n < (k : ℝ) + 1 := hk ▸ Nat.lt_floor_add_one _
  have hn1 : (1 : ℝ) ≤ n := by rw [hn]; push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  rw [le_div_iff₀ hLpos]
  have h1 : ρ * n * L ≤ ((k : ℝ) + 1) * L := mul_le_mul_of_nonneg_right hρk.le hLpos.le
  have h2 : ρ * L * n ≤
      (log2 ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) + 1 + L) * n := by nlinarith
  exact le_of_mul_le_mul_right h2 (by linarith)

theorem bcTransmissibleSet_bddAbove [Nonempty Y₁] [Nonempty Y₂]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {pm : ℝ} (hpm : ∀ z, P.pmf z ≤ pm) (hpm0 : 0 < pm) (hpm1 : pm < 1) :
    BddAbove { ρ : ℝ | IsBcTransmissibleAtRatio P W ρ } :=
  ⟨_, fun _ h => le_of_isBcTransmissibleAtRatio P W hpm hpm0 hpm1 h⟩

theorem optimalBcTransmissionRatio_nonneg [Nonempty X] [Nonempty Y₁] [Nonempty Y₂]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {pm : ℝ} (hpm : ∀ z, P.pmf z ≤ pm) (hpm0 : 0 < pm) (hpm1 : pm < 1) :
    0 ≤ optimalBcTransmissionRatio P W :=
  le_csSup (bcTransmissibleSet_bddAbove P W hpm hpm0 hpm1) (isBcTransmissibleAtRatio_zero P W)

theorem optimalBcTransmissionRatio_le [Nonempty X] [Nonempty Y₁] [Nonempty Y₂]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {pm : ℝ} (hpm : ∀ z, P.pmf z ≤ pm) (hpm0 : 0 < pm) (hpm1 : pm < 1) :
    optimalBcTransmissionRatio P W ≤
      (log2 ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) + 1 + (-log2 pm)) / (-log2 pm) :=
  csSup_le ⟨0, isBcTransmissibleAtRatio_zero P W⟩
    fun _ h => le_of_isBcTransmissibleAtRatio P W hpm hpm0 hpm1 h

/-- **Bounds for the rational instances of `Statement`.** With total source weight `S = ∑ w`,
    the non-degeneracy hypothesis gives `P ≤ 1 - 1/S < 1`, whence
    `0 ≤ ρ_BC* ≤ (log₂(d · e) + 1 + L) / L` with `L = -log₂(1 - 1/S)`. -/
theorem instance_bounds {a b c d e : ℕ} (w : Fin a → Fin b → ℕ) (v : Fin c → Fin d → Fin e → ℕ)
    (hw : 0 < ∑ u, ∑ t, w u t) (hv : ∀ x, 0 < ∑ y₁, ∑ y₂, v x y₁ y₂) (hc : 0 < c)
    (hnd : ∀ u t, w u t < ∑ u', ∑ t', w u' t') :
    let S : ℝ := ∑ u, ∑ t, (w u t : ℝ)
    let L : ℝ := -log2 (1 - 1 / S)
    0 ≤ optimalBcTransmissionRatio (sourceOfWeights w hw) (dmbcOfWeights v hv) ∧
      optimalBcTransmissionRatio (sourceOfWeights w hw) (dmbcOfWeights v hv) ≤
        (log2 ((d * e : ℕ) : ℝ) + 1 + L) / L := by
  intro S L
  have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  have hd : 0 < d := by
    have := hv ⟨0, hc⟩
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at this
    · exact h
  have he : 0 < e := by
    have := hv ⟨0, hc⟩
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; simp at this
    · exact h
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (Fin e) := ⟨⟨0, he⟩⟩
  have hSnat : 2 ≤ ∑ u, ∑ t, w u t := by
    by_contra hlt
    push Not at hlt
    have h1 : ∑ u, ∑ t, w u t = 1 := by omega
    have hall : ∀ u t, w u t = 0 := fun u t => by have := hnd u t; omega
    simp [hall] at hw
  have hS2 : (2 : ℝ) ≤ S := by
    show (2 : ℝ) ≤ ∑ u, ∑ t, (w u t : ℝ)
    exact_mod_cast hSnat
  have hSpos : 0 < S := by linarith
  set pm : ℝ := 1 - 1 / S with hpmdef
  have hpm0 : 0 < pm := by
    have : 1 / S ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hS2
    linarith [hpmdef]
  have hpm1 : pm < 1 := by
    have : 0 < 1 / S := by positivity
    linarith [hpmdef]
  have hpm : ∀ z, (sourceOfWeights w hw).pmf z ≤ pm := by
    intro z
    show (w z.1 z.2 : ℝ) / S ≤ 1 - 1 / S
    have hlt : w z.1 z.2 + 1 ≤ ∑ u, ∑ t, w u t := hnd z.1 z.2
    have hlt' : (w z.1 z.2 : ℝ) + 1 ≤ S := by
      show (w z.1 z.2 : ℝ) + 1 ≤ ∑ u, ∑ t, (w u t : ℝ)
      exact_mod_cast hlt
    rw [div_le_iff₀ hSpos, sub_mul, one_div_mul_cancel hSpos.ne', one_mul]
    linarith
  refine ⟨optimalBcTransmissionRatio_nonneg _ _ hpm hpm0 hpm1, ?_⟩
  simpa using optimalBcTransmissionRatio_le (sourceOfWeights w hw) (dmbcOfWeights v hv) hpm hpm0 hpm1

end InfoTheory.Known.Certificates.CorrelatedSourcesOverBc
