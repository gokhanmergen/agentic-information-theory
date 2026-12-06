import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.Tree
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.BlockLaw
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-! The unbounded recursion and its coding probabilities. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped BigOperators ENNReal

private theorem child_history_length (b : Bool) {rs : List Row} {r : Row}
    (hr : r ∈ child b rs) : ∃ u ∈ rs, u.1.length = r.1.length + 1 := by
  rw [child, List.mem_filterMap] at hr
  obtain ⟨⟨hist, bit⟩, hu, he⟩ := hr
  cases hist with
  | nil => simp at he
  | cons head past =>
    by_cases h : head = b
    · simp [h] at he
      subst r
      exact ⟨(head :: past, bit), hu, rfl⟩
    · simp [h] at he

private theorem child_pairwise_lengths (b : Bool) {rs : List Row}
    (hr : rs.Pairwise fun x y => x.1.length ≠ y.1.length) :
    (child b rs).Pairwise fun x y => x.1.length ≠ y.1.length := by
  rw [child, List.pairwise_filterMap]
  apply hr.imp
  rintro ⟨hx, bx⟩ ⟨hy, by'⟩ hne x hx' y hy'
  cases hx with
  | nil => simp at hx'
  | cons a xs =>
    cases hy with
    | nil => simp at hy'
    | cons c ys =>
      by_cases ha : a = b <;> by_cases hc : c = b <;> simp [ha, hc] at hx' hy'
      subst x
      subst y
      simpa using hne

/-- Above the maximum available history length, adding a level leaves the recursion unchanged. -/
theorem depthWeight_stable_succ (d : ℕ) (rs : List Row)
    (hd : ∀ r ∈ rs, r.1.length ≤ d)
    (hr : rs.Pairwise fun x y => x.1.length ≠ y.1.length) :
    depthWeight (d + 1) rs = depthWeight d rs := by
  induction d generalizing rs with
  | zero =>
    match rs with
    | [] => simp [depthWeight_nil]
    | [r] => simp [depthWeight_singleton]
    | x :: y :: rest =>
      have hx := hd x (by simp)
      have hy := hd y (by simp)
      exact False.elim ((List.pairwise_cons.mp hr).1 y (by simp) (by omega))
  | succ d ih =>
    have hc (b : Bool) : depthWeight (d + 1) (child b rs) = depthWeight d (child b rs) := by
      refine ih _ (fun r h => ?_) (child_pairwise_lengths b hr)
      obtain ⟨u, hu, hlen⟩ := child_history_length b h
      have := hd u hu
      omega
    change (kt (rs.map Prod.snd) + (2⁻¹ : ℝ) ^ missing rs *
      depthWeight (d + 1) (child false rs) * depthWeight (d + 1) (child true rs)) / 2 =
      (kt (rs.map Prod.snd) + (2⁻¹ : ℝ) ^ missing rs *
        depthWeight d (child false rs) * depthWeight d (child true rs)) / 2
    rw [hc false, hc true]

theorem depthWeight_stable {d e : ℕ} (hde : d ≤ e) (rs : List Row)
    (hd : ∀ r ∈ rs, r.1.length ≤ d)
    (hr : rs.Pairwise fun x y => x.1.length ≠ y.1.length) :
    depthWeight e rs = depthWeight d rs := by
  induction e, hde using Nat.le_induction with
  | base => rfl
  | succ e hde ih =>
    rw [depthWeight_stable_succ e rs (fun r h => (hd r h).trans hde) hr, ih]

theorem depthWeight_append_bit (d : ℕ) (rs : List Row) (history : List Bool) :
    depthWeight d (rs ++ [(history, false)]) +
      depthWeight d (rs ++ [(history, true)]) = depthWeight d rs := by
  have hk (rs : List Row) (history : List Bool) :
      kt ((rs ++ [(history, false)]).map Prod.snd) +
      kt ((rs ++ [(history, true)]).map Prod.snd) = kt (rs.map Prod.snd) := by
    simpa [kt] using ktFrom_append_bit 0 0 (rs.map Prod.snd)
  induction d generalizing rs history with
  | zero => exact hk rs history
  | succ d ih =>
    simp only [depthWeight]
    rw [← add_div]
    congr 1
    rw [add_add_add_comm, hk rs history]
    congr 1
    cases history with
    | nil =>
      simp [child_append, missing_append, pow_succ]
      ring
    | cons bit past =>
      cases bit
      · simp [child_append, missing_append]
        rw [← add_mul, ← mul_add, ih]
      · simp [child_append, missing_append]
        rw [← mul_add, ih]

private theorem rowsFrom_length_bound (history word : List Bool) :
    ∀ r ∈ rowsFrom history word, r.1.length < history.length + word.length := by
  induction word generalizing history with
  | nil => simp [rowsFrom]
  | cons bit rest ih =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · simp
    · have := ih (bit :: history) r hr
      simp only [List.length_cons] at this ⊢
      omega

private theorem rowsFrom_length_lower (history word : List Bool) :
    ∀ r ∈ rowsFrom history word, history.length ≤ r.1.length := by
  induction word generalizing history with
  | nil => simp [rowsFrom]
  | cons bit rest ih =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact le_rfl
    · have := ih (bit :: history) r hr
      simp only [List.length_cons] at this
      omega

private theorem rowsFrom_pairwise (history word : List Bool) :
    (rowsFrom history word).Pairwise fun x y => x.1.length ≠ y.1.length := by
  induction word generalizing history with
  | nil => exact List.Pairwise.nil
  | cons bit rest ih =>
    refine List.Pairwise.cons (fun r hr => ?_) (ih _)
    have h := rowsFrom_length_lower (bit :: history) rest r hr
    simp only [List.length_cons] at h
    change history.length ≠ r.1.length
    omega

theorem rowsFrom_append_bit (history word : List Bool) (bit : Bool) :
    rowsFrom history (word ++ [bit]) =
      rowsFrom history word ++ [(word.reverse ++ history, bit)] := by
  induction word generalizing history with
  | nil => rfl
  | cons head rest ih =>
    simp [rowsFrom, ih, List.reverse_cons, List.append_assoc]

/-- The unknown-past infinite-depth Willems KT-CTW probability. -/
noncomputable def ctwWeight (word : List Bool) : ℝ :=
  depthWeight word.length (rows word)

theorem ctwWeight_capacity (word : List Bool) {d : ℕ} (hd : word.length ≤ d) :
    ctwWeight word = depthWeight d (rows word) := by
  symm
  exact depthWeight_stable hd _ (fun r h => by
    simpa only [List.length_nil, zero_add] using (rowsFrom_length_bound [] word r h).le)
    (rowsFrom_pairwise [] word)

theorem ctwWeight_append_bit (word : List Bool) :
    ctwWeight (word ++ [false]) + ctwWeight (word ++ [true]) = ctwWeight word := by
  rw [ctwWeight_capacity word (Nat.le_succ _)]
  simp only [ctwWeight, List.length_append, List.length_singleton, rows, rowsFrom_append_bit,
    List.append_nil]
  exact depthWeight_append_bit _ _ _

/-- The comb has a separate leaf for each visible renewal age below the cutoff. -/
def comb : ℕ → Tree
  | 0 => .leaf
  | k + 1 => .split (comb k) .leaf

theorem comb_height (k : ℕ) : (comb k).height = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [comb, Tree.height, ih]

theorem comb_nodes (k : ℕ) : (comb k).nodes = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [comb, Tree.nodes, ih]; omega

/-- The oracle comparison for any finite tree, with the exact unbounded-tree prior weight. -/
theorem ctwWeight_ge_tree (tree : Tree) (word : List Bool) :
    (2⁻¹ : ℝ) ^ tree.nodes * treeWeight tree (rows word) ≤ ctwWeight word := by
  rw [ctwWeight_capacity word (le_max_right tree.height word.length)]
  exact depthWeight_ge_treeWeight tree (le_max_left _ _) _

theorem ctwWeight_ge_comb (k : ℕ) (word : List Bool) :
    (2⁻¹ : ℝ) ^ (2 * k + 1) * treeWeight (comb k) (rows word) ≤ ctwWeight word := by
  simpa only [comb_nodes] using ctwWeight_ge_tree (comb k) word

theorem ofFn_snoc {n : ℕ} (word : Word n) (bit : Bool) :
    List.ofFn (Fin.snoc word bit) = List.ofFn word ++ [bit] := by
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

theorem sum_words_snoc {n : ℕ} (f : Word (n + 1) → ℝ) :
    ∑ word : Word (n + 1), f word =
      ∑ word : Word n, (f (Fin.snoc word false) + f (Fin.snoc word true)) := by
  let e : Bool × Word n ≃ Word (n + 1) := Fin.snocEquiv (fun _ : Fin (n + 1) => Bool)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp [e, Fin.snocEquiv, Fintype.sum_bool, add_comm]

theorem ctwWeight_sum (n : ℕ) : ∑ word : Word n, ctwWeight (List.ofFn word) = 1 := by
  induction n with
  | zero =>
    simp [ctwWeight, depthWeight_nil, rows, rowsFrom]
  | succ n ih =>
    rw [sum_words_snoc]
    simpa only [ofFn_snoc, ctwWeight_append_bit] using ih

/-- The normalized length-`n` CTW coding distribution. -/
noncomputable def ctwBlock (n : ℕ) : PMF (Word n) :=
  PMF.ofFintype (fun w => ENNReal.ofReal (ctwWeight (List.ofFn w))) (by
    have hw (w : Word n) : 0 ≤ ctwWeight (List.ofFn w) := (depthWeight_pos _ _).le
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => hw w),
      ctwWeight_sum, ENNReal.ofReal_one])

end InfoTheory.PaperProofs.RenewalCtwRedundancy
