import HLL40.Soundness

/-!
# `TableOK`: the 514 log-table enclosures, discharged by kernel evaluation

Each entry is checked against the atanh-series enclosure of `log (1 + x)` (`log_one_add_mem`):
the partial sum `S_K` and the geometric tail are evaluated exactly over `ℚ` by the kernel
(`decide +kernel`), with the same `K` as the Python generator (`schemek.build_table`:
24 terms for `LA`, 6 for `LB`, 44 for `log 2`).
-/

namespace InfoTheory.HLL40

open Real

set_option linter.constructorNameAsVariable false

/-- Partial atanh sum `Σ_{k<K} 2/(2k+1) y^(2k+1)` over `ℚ`. -/
def atanhSum (y : ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => atanhSum y k + 2 * (1 / (2 * (k : ℚ) + 1)) * y ^ (2 * k + 1)

theorem atanhSum_cast (y : ℚ) : ∀ K : ℕ, ((atanhSum y K : ℚ) : ℝ) =
    ∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (y : ℝ) ^ (2 * k + 1)
  | 0 => by simp [atanhSum]
  | K + 1 => by
    rw [Finset.sum_range_succ, ← atanhSum_cast y K]
    simp only [atanhSum]
    push_cast
    ring

/-- Kernel-checkable test: `lo ≤ 2^64 S_K` and `2^64 (S_K + tail) ≤ hi`, `y = x/(x+2)`. -/
def enclOK (x : ℚ) (K : ℕ) (lo hi : Int) : Bool :=
  decide ((lo : ℚ) ≤ 2 ^ 64 * atanhSum (x / (x + 2)) K) &&
    decide (2 ^ 64 * (atanhSum (x / (x + 2)) K + 2 * (x / (x + 2)) ^ (2 * K + 1) /
      ((2 * K + 1) * (1 - (x / (x + 2)) ^ 2))) ≤ (hi : ℚ))

theorem enclOK_sound {x : ℚ} (hx : 0 ≤ x) {K : ℕ} {lo hi : Int} (h : enclOK x K lo hi = true) :
    (lo : ℝ) ≤ 2 ^ 64 * log (1 + (x : ℝ)) ∧ 2 ^ 64 * log (1 + (x : ℝ)) ≤ hi := by
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hm := log_one_add_mem hx' K
  simp only at hm
  obtain ⟨h1, h2⟩ := hm
  simp only [enclOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨c1, c2⟩ := h
  have c1' : ((lo : ℚ) : ℝ) ≤ ((2 ^ 64 * atanhSum (x / (x + 2)) K : ℚ) : ℝ) := by exact_mod_cast c1
  have c2' : ((2 ^ 64 * (atanhSum (x / (x + 2)) K + 2 * (x / (x + 2)) ^ (2 * K + 1) /
      ((2 * K + 1) * (1 - (x / (x + 2)) ^ 2))) : ℚ) : ℝ) ≤ ((hi : ℚ) : ℝ) := by exact_mod_cast c2
  push_cast at c1' c2'
  rw [atanhSum_cast] at c1' c2'
  push_cast at c1' c2'
  constructor <;> linarith

theorem LA_ok : ∀ i : ℕ, i < 256 → enclOK ((i : ℚ) / 256) 24 (LA.get i).1 (LA.get i).2 = true := by
  decide +kernel

theorem LB_ok : ∀ j : ℕ, j < 257 → enclOK ((j : ℚ) / 65536) 6 (LB.get j).1 (LB.get j).2 = true := by
  decide +kernel

theorem ln2_ok : enclOK 1 44 ln2lo ln2hi = true := by
  decide +kernel

/-- **The log table is correct.** -/
theorem tableOK : TableOK := by
  refine ⟨fun i hi => ?_, fun j hj => ?_, ?_⟩
  · have := enclOK_sound (by positivity) (LA_ok i hi)
    push_cast at this
    exact this
  · have := enclOK_sound (by positivity) (LB_ok j hj)
    push_cast at this
    exact this
  · have := enclOK_sound (x := 1) (by norm_num) ln2_ok
    rw [show (1 : ℝ) + ((1 : ℚ) : ℝ) = 2 by norm_num] at this
    exact this

end InfoTheory.HLL40

#print axioms InfoTheory.HLL40.tableOK
