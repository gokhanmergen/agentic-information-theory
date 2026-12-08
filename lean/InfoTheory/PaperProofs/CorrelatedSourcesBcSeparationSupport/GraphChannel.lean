import InfoTheory.Problems.CorrelatedSourcesOverBc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

open InfoTheory.Problems.CorrelatedSourcesOverBc
open scoped BigOperators

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

/-- The input is an edge and each receiver observes its respective endpoint. -/
def graphChannel (G : Finset (U × V)) : BroadcastChannel ↥G U V where
  trans x y := if x.val = y then 1 else 0
  nonneg x y := by split_ifs <;> norm_num
  sum_one x := by simp

/-- The uniform edge law, viewed as a distribution on pairs of vertices. -/
noncomputable def edgeSource (G : Finset (U × V)) (hG : G.Nonempty) : ProbDist (U × V) where
  pmf z := if z ∈ G then 1 / (G.card : ℝ) else 0
  nonneg z := by split_ifs <;> positivity
  sum_one := by
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_div_cancel₀ 1 (by exact_mod_cast hG.card_ne_zero)

private theorem graphChannel_power (G : Finset (U × V)) {n : ℕ}
    (x : Fin n → ↥G) (y : Fin n → U × V) :
    ((graphChannel G).power n).trans x y = if (fun i => (x i).val) = y then 1 else 0 := by
  change (∏ i, if (x i).val = y i then (1 : ℝ) else 0) = _
  split_ifs with h
  · simp [congrFun h]
  · obtain ⟨i, hi⟩ : ∃ i, (x i).val ≠ y i := by
      simpa only [funext_iff, not_forall] using h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem graphJsccError (G : Finset (U × V)) (hG : G.Nonempty) {k n : ℕ}
    (enc : (Fin k → U × V) → Fin n → ↥G)
    (dec₁ : (Fin n → U) → Fin k → U) (dec₂ : (Fin n → V) → Fin k → V) :
    bcJsccError (edgeSource G hG) (graphChannel G) k n enc dec₁ dec₂ =
      ∑ s : Fin k → U × V, (∏ i, (edgeSource G hG).pmf (s i)) *
        if dec₁ (fun i => (enc s i).val.1) ≠ (fun i => (s i).1) ∨
           dec₂ (fun i => (enc s i).val.2) ≠ (fun i => (s i).2) then 1 else 0 := by
  unfold bcJsccError
  congr 1
  funext s
  congr 1
  simp_rw [graphChannel_power]
  rw [Finset.sum_eq_single (fun i => (enc s i).val)]
  · simp
  · intro y _ hy
    split_ifs with herr hn
    · exact (hy hn.symm).elim
    · rfl
    · rfl
  · simp

theorem graphTransmissible_one (G : Finset (U × V)) (hG : G.Nonempty) :
    IsBcTransmissibleAtRatio (edgeSource G hG) (graphChannel G) 1 := by
  let e : ↥G := ⟨hG.choose, hG.choose_spec⟩
  refine ⟨zero_le_one, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  have hfloor : ⌊(1 : ℝ) * n⌋₊ = n := by simp
  rw [hfloor]
  let enc (s : Fin n → U × V) (i : Fin n) : ↥G :=
    if h : s i ∈ G then ⟨s i, h⟩ else e
  refine ⟨enc, id, id, ?_⟩
  rw [graphJsccError G hG enc id id]
  apply le_of_eq_of_le _ hε.le
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : ∀ i, s i ∈ G
  · simp [enc, hs]
  · obtain ⟨i, hi⟩ := not_forall.mp hs
    have hz : ∏ j, (edgeSource G hG).pmf (s j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [edgeSource, hi])
    rw [hz, zero_mul]

private theorem graphSuccess_le (G : Finset (U × V)) (hG : G.Nonempty) {k n : ℕ}
    (enc : (Fin k → U × V) → Fin n → ↥G)
    (dec₁ : (Fin n → U) → Fin k → U) (dec₂ : (Fin n → V) → Fin k → V) :
    1 - bcJsccError (edgeSource G hG) (graphChannel G) k n enc dec₁ dec₂ ≤
      (G.card : ℝ)^n / (G.card : ℝ)^k := by
  classical
  let p (s : Fin k → U × V) := ∏ i, (edgeSource G hG).pmf (s i)
  let ok (s : Fin k → U × V) :=
    dec₁ (fun i => (enc s i).val.1) = (fun i => (s i).1) ∧
    dec₂ (fun i => (enc s i).val.2) = (fun i => (s i).2)
  let good : Finset (Fin k → U × V) := Finset.univ.filter (fun s => ok s ∧ ∀ i, s i ∈ G)
  have hp : ∑ s, p s = 1 := by
    dsimp [p]
    rw [← Fintype.prod_sum]
    simp [(edgeSource G hG).sum_one]
  have hsucc : 1 - bcJsccError (edgeSource G hG) (graphChannel G) k n enc dec₁ dec₂ =
      ∑ s ∈ good, (1 / (G.card : ℝ)) ^ k := by
    have hone : 1 - bcJsccError (edgeSource G hG) (graphChannel G) k n enc dec₁ dec₂ =
        (∑ s, p s) - bcJsccError (edgeSource G hG) (graphChannel G) k n enc dec₁ dec₂ := by rw [hp]
    rw [hone, graphJsccError, ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : ∀ i, s i ∈ G
    · have hps : p s = (1 / (G.card : ℝ)) ^ k := by simp [p, edgeSource, hs]
      by_cases ho : ok s
      · have h₁ := ho.1
        have h₂ := ho.2
        simp [hps, ho, hs, h₁, h₂]
      · have hbad : dec₁ (fun i => (enc s i).val.1) ≠ (fun i => (s i).1) ∨
            dec₂ (fun i => (enc s i).val.2) ≠ (fun i => (s i).2) := by
          simpa only [ok, not_and_or] using ho
        simp [ho, hbad, show (∏ i, (edgeSource G hG).pmf (s i)) = p s from rfl]
    · obtain ⟨i, hi⟩ := not_forall.mp hs
      have hz : p s = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [edgeSource, hi])
      simp [hs, hz, show (∏ i, (edgeSource G hG).pmf (s i)) = p s from rfl]
  have hc : good.card ≤ G.card ^ n := by
    have hinj : Set.InjOn enc ↑good := by
      intro s hs t ht he
      have h₁ : ok s := (Finset.mem_filter.mp hs).2.1
      have h₂ : ok t := (Finset.mem_filter.mp ht).2.1
      have hfst := h₁.1.symm.trans (he ▸ h₂.1)
      have hsnd := h₁.2.symm.trans (he ▸ h₂.2)
      funext i
      exact Prod.ext (congrFun hfst i) (congrFun hsnd i)
    have hd := Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) hinj
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using hd
  rw [hsucc, Finset.sum_const, nsmul_eq_mul, div_pow, one_pow, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

/-- Uniform edges and the corresponding deterministic channel have frozen joint ratio one. -/
theorem optimalBcTransmissionRatio_graph (G : Finset (U × V)) (hG : 2 ≤ G.card) :
    optimalBcTransmissionRatio (edgeSource G (Finset.card_pos.mp (by omega)))
      (graphChannel G) = 1 := by
  have he : G.Nonempty := Finset.card_pos.mp (by omega)
  have h₁ := graphTransmissible_one G he
  have hupper (r : ℝ) (hr : IsBcTransmissibleAtRatio (edgeSource G he) (graphChannel G) r) :
      r ≤ 1 := by
    by_contra! h
    obtain ⟨N, hN⟩ := hr.2 (1 / 4) (by norm_num)
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (r - 1))
    let n := max m N
    have hn : (n : ℝ) ≥ m := by exact_mod_cast le_max_left m N
    have hrn : (n : ℝ) + 1 ≤ r * n := by
      have hpos : 0 < r - 1 := by linarith
      have := (div_lt_iff₀ hpos).mp (hm.trans_le hn)
      nlinarith
    obtain ⟨enc, d₁, d₂, herr⟩ := hN n (le_max_right m N)
    have hk : n + 1 ≤ ⌊r * n⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hrn)
    have hcount := graphSuccess_le G he enc d₁ d₂
    have hcard : (2 : ℝ) ≤ G.card := by exact_mod_cast hG
    have hpow : (G.card : ℝ) ^ (n + 1) ≤ (G.card : ℝ) ^ ⌊r * n⌋₊ :=
      pow_le_pow_right₀ (by linarith) hk
    have hbound : (G.card : ℝ)^n / (G.card : ℝ)^⌊r * n⌋₊ ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      rw [pow_succ] at hpow
      nlinarith [mul_le_mul_of_nonneg_left hcard (show 0 ≤ (G.card : ℝ)^n by positivity)]
    linarith [hcount.trans hbound]
  exact le_antisymm (csSup_le ⟨1, h₁⟩ hupper) (le_csSup ⟨1, hupper⟩ h₁)

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
