import InfoTheory.Solutions.MacWithFeedbackSupport.CounterexampleReduction

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open Set Filter
open scoped Topology
open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat)

set_option maxRecDepth 2048

private def scoreAt (k : ℕ) (r : ℝ × ℝ) : Prop :=
  ∃ (u : ℕ) (p : ProbDist (Fin u)) (P₁ P₂ : Fin u → ProbDist (MACFeedbackStrat k (Fin 2) (Fin 2))),
    r = selectorStrategyPair k p P₁ P₂

private theorem scoreAt_concat {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {r s : ℝ × ℝ} (hr : scoreAt m r) (hs : scoreAt n s) :
    scoreAt (m + n)
      (((m : ℝ) / ((m + n : ℕ) : ℝ)) • r + ((n : ℝ) / ((m + n : ℕ) : ℝ)) • s) := by
  rcases hr with ⟨u, p, P₁, P₂, rfl⟩
  rcases hs with ⟨v, q, Q₁, Q₂, rfl⟩
  obtain ⟨j, z, z₁, z₂, h₁, h₂, h₁₂⟩ := concatStrategy_information randomSelector p P₁ P₂ q Q₁ Q₂
  refine ⟨j, z, z₁, z₂, ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by positivity
  simp only [selectorStrategyPair, h₁, h₂, h₁₂, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul]
  congr 1 <;> field_simp <;> ring

private theorem scoreAt_repeat {m : ℕ} (hm : 0 < m) {r : ℝ × ℝ} (hr : scoreAt m r)
    (n : ℕ) (hn : 0 < n) : scoreAt (n * m) r := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      simpa using hr
    · have hpos : 0 < n * m := Nat.mul_pos (Nat.pos_of_ne_zero h) hm
      have ht := scoreAt_concat hpos hm (ih (Nat.pos_of_ne_zero h)) hr
      rw [← add_smul, ← add_div, ← Nat.cast_add,
        div_self (by positivity : (((n * m + m : ℕ) : ℝ)) ≠ 0), one_smul,
        ← Nat.succ_mul] at ht
      exact ht

private theorem scoreAt_integer_mix {m : ℕ} (hm : 0 < m)
    {r s : ℝ × ℝ} (hr : scoreAt m r) (hs : scoreAt m s) (j k : ℕ) (hk : 0 < k) (hj : j ≤ k) :
    ((j : ℝ) / k) • r + (1 - (j : ℝ) / k) • s ∈ selectorInformationSet := by
  by_cases hj0 : j = 0
  · subst j
    rcases hs with ⟨u, p, P₁, P₂, rfl⟩
    simpa using (show selectorStrategyPair m p P₁ P₂ ∈ selectorInformationSet from
      ⟨m, u, hm, p, P₁, P₂, rfl⟩)
  by_cases hjk : j = k
  · subst j
    rcases hr with ⟨u, p, P₁, P₂, rfl⟩
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    simpa [hk'] using (show selectorStrategyPair m p P₁ P₂ ∈ selectorInformationSet from
      ⟨m, u, hm, p, P₁, P₂, rfl⟩)
  let l := k - j
  have hl : 0 < l := Nat.sub_pos_of_lt (lt_of_le_of_ne hj hjk)
  have hJ := scoreAt_repeat hm hr j (Nat.pos_of_ne_zero hj0)
  have hL := scoreAt_repeat hm hs l hl
  have hmix := scoreAt_concat (Nat.mul_pos (Nat.pos_of_ne_zero hj0) hm) (Nat.mul_pos hl hm) hJ hL
  have hlen : j * m + l * m = k * m := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hj]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [hlen] at hmix
  have hratio₁ : ((j * m : ℕ) : ℝ) / ((k * m : ℕ) : ℝ) = (j : ℝ) / k := by
    push_cast
    field_simp
  have hratio₂ : ((l * m : ℕ) : ℝ) / ((k * m : ℕ) : ℝ) = 1 - (j : ℝ) / k := by
    dsimp [l]
    push_cast [Nat.cast_sub hj]
    field_simp
    <;> ring
  rw [hratio₁, hratio₂] at hmix
  obtain ⟨u, p, P₁, P₂, heq⟩ := hmix
  exact ⟨k * m, u, Nat.mul_pos hk hm, p, P₁, P₂, heq⟩

private theorem floor_fraction_tendsto {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => ((Nat.floor (((n : ℝ) + 1) * a) : ℕ) : ℝ) / ((n : ℝ) + 1))
      atTop (𝓝 a) := by
  have hl : Tendsto (fun n : ℕ => a - 1 / ((n : ℝ) + 1)) atTop (𝓝 a) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := a)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro n
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    apply (le_div_iff₀ hpos).mpr
    rw [sub_mul, div_mul_cancel₀ _ hpos.ne', mul_comm a]
    linarith only [Nat.lt_floor_add_one (((n : ℝ) + 1) * a)]
  · intro n
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    exact (div_le_iff₀ hpos).mpr (by rw [mul_comm a]; exact Nat.floor_le (by positivity))

private theorem mix_mem_of_raw {r s : ℝ × ℝ}
    (hr : r ∈ selectorInformationSet) (hs : s ∈ selectorInformationSet) {a : ℝ}
    (ha : a ∈ Icc 0 1) : a • r + (1 - a) • s ∈ closure selectorInformationSet := by
  obtain ⟨m, u, hm, p, P₁, P₂, hp⟩ := hr
  obtain ⟨n, v, hn, q, Q₁, Q₂, hq⟩ := hs
  have hr' : scoreAt (m * n) r := by
    rw [Nat.mul_comm]
    exact scoreAt_repeat hm ⟨u, p, P₁, P₂, hp⟩ n hn
  have hs' : scoreAt (m * n) s := scoreAt_repeat hn ⟨v, q, Q₁, Q₂, hq⟩ m hm
  let c (j : ℕ) : ℝ := ((Nat.floor (((j : ℝ) + 1) * a) : ℕ) : ℝ) / ((j : ℝ) + 1)
  have ht : Tendsto (fun j => c j • r + (1 - c j) • s) atTop (𝓝 (a • r + (1 - a) • s)) :=
    ((floor_fraction_tendsto ha.1).smul_const r).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (floor_fraction_tendsto ha.1)).smul_const s)
  apply isClosed_closure.mem_of_tendsto ht
  filter_upwards [] with j
  have hJ : Nat.floor (((j : ℝ) + 1) * a) ≤ j + 1 := by
    have h := Nat.floor_mono (mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1) ha.2)
    have hf : Nat.floor ((j : ℝ) + 1) = j + 1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Nat.floor_natCast (R := ℝ) (j + 1))
    exact h.trans_eq hf
  apply subset_closure
  simpa only [c, Nat.cast_add, Nat.cast_one] using
    scoreAt_integer_mix (Nat.mul_pos hm hn) hr' hs' _ (j + 1) (Nat.succ_pos j) hJ

/-- Independent repetitions and concatenation make the closure of all normalized
binary-selector information pairs convex. -/
theorem selectorInformationSet_convex : Convex ℝ (closure selectorInformationSet) := by
  intro r hr s hs a b ha hb hab
  have hb' : b = 1 - a := by linarith only [hab]
  subst b
  have ha' : a ∈ Icc 0 1 := ⟨ha, by linarith only [hb]⟩
  let T := closure selectorInformationSet
  have hraw (x y : ℝ × ℝ) (hx : x ∈ selectorInformationSet)
      (hy : y ∈ selectorInformationSet) : a • x + (1 - a) • y ∈ T :=
    mix_mem_of_raw hx hy ha'
  have hleft (x : ℝ × ℝ) (hx : x ∈ selectorInformationSet) :
      a • x + (1 - a) • s ∈ T := by
    let f : ℝ × ℝ → ℝ × ℝ := fun y => a • x + (1 - a) • y
    have hf : Continuous f := continuous_const.add (continuous_id.const_smul (1 - a))
    exact closure_minimal (fun y hy => hraw x y hx hy) (isClosed_closure.preimage hf) hs
  let f : ℝ × ℝ → ℝ × ℝ := fun x => a • x + (1 - a) • s
  have hf : Continuous f := (continuous_id.const_smul a).add continuous_const
  change f r ∈ T
  exact closure_minimal (fun x hx => hleft x hx) (isClosed_closure.preimage hf) hr

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.selectorInformationSet_convex
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
