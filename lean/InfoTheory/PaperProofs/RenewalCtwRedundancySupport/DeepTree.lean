import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.PureSubtree

/-! The pure-age likelihood penalty along a deep zero path. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

def Tree.zeroDepth : Tree → ℕ
  | .leaf => 0
  | .split zero _ => zero.zeroDepth + 1

/-- Rows that follow the zero branch the given number of times. -/
def zeroRows : ℕ → List Row → List Row
  | 0, rs => rs
  | r + 1, rs => zeroRows r (child false rs)

/-- Rows reaching the subtree rooted at the reversed context `0^r1`. -/
def ageRows (r : ℕ) (rs : List Row) : List Row := child true (zeroRows r rs)

theorem ageRows_succ (r : ℕ) (rs : List Row) :
    ageRows (r + 1) rs = ageRows r (child false rs) := rfl

/-- At each selected age there are at least `m` pure-zero observations and all
of that age's rows are deleted from the comparison likelihood. -/
def PureAgeInterval (m s k : ℕ) (full keep : List Row) : Prop :=
  ∀ r, s ≤ r → r < s + k →
    ageRows r keep = [] ∧ m ≤ (ageRows r full).length ∧ ∀ row ∈ ageRows r full, row.2 = false

theorem PureAgeInterval.shift {m s k : ℕ} {full keep : List Row}
    (h : PureAgeInterval m (s + 1) k full keep) :
    PureAgeInterval m s k (child false full) (child false keep) := by
  intro r hr hr'
  simpa only [ageRows_succ] using h (r + 1) (by omega) (by omega)

private theorem missing_factor_le {full keep : List Row} (h : keep.Sublist full) :
    (2⁻¹ : ℝ) ^ missing full ≤ (2⁻¹ : ℝ) ^ missing keep :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (missing_mono h)

/-- At depth at least `s + k`, removing the prescribed pure ages costs a factor
of at least `pureKT m ^ k` in the original tree likelihood. -/
theorem deep_tree_likelihood_bound (tree : Tree) {m s k : ℕ} {full keep : List Row}
    (hdepth : s + k ≤ tree.zeroDepth) (hsub : keep.Sublist full)
    (h : PureAgeInterval m s k full keep) :
    treeWeight tree full ≤ pureKT m ^ k * treeWeight tree keep := by
  induction tree generalizing s k full keep with
  | leaf =>
    have hk : k = 0 := by simp [Tree.zeroDepth] at hdepth; omega
    simpa [hk] using treeWeight_sublist_mono Tree.leaf hsub
  | split zero one ihzero _ =>
    cases k with
    | zero => simpa using treeWeight_sublist_mono (.split zero one) hsub
    | succ k =>
      have hzsub := child_sublist false hsub
      have hms := missing_factor_le hsub
      simp only [Tree.zeroDepth] at hdepth
      cases s with
      | zero =>
        have hone := h 0 (by omega) (by omega)
        have hshift : PureAgeInterval m 1 k full keep := fun r hr hr' =>
          h r (by omega) (by omega)
        have hz := ihzero (s := 0) (k := k) (by omega) hzsub hshift.shift
        have h1 : treeWeight one (child true full) ≤ pureKT m := by
          exact (treeWeight_le_pureKT _ _ hone.2.2).trans (pureKT_antitone hone.2.1)
        have he : treeWeight one (child true keep) = 1 := by
          rw [show child true keep = [] from hone.1, treeWeight_nil]
        simp only [treeWeight, he, mul_one, pow_succ]
        calc
          _ ≤ (2⁻¹ : ℝ) ^ missing keep *
              (pureKT m ^ k * treeWeight zero (child false keep)) * pureKT m :=
            mul_le_mul (mul_le_mul hms hz (treeWeight_pos _ _).le (by positivity))
              h1 (treeWeight_pos _ _).le
              (mul_nonneg (by positivity)
                (mul_nonneg (pow_nonneg (pureKT_pos _).le _) (treeWeight_pos _ _).le))
          _ = _ := by ring
      | succ s =>
        have hz := ihzero (s := s) (k := k + 1) (by omega) hzsub h.shift
        have h1 := treeWeight_sublist_mono one (child_sublist true hsub)
        simp only [treeWeight]
        calc
          _ ≤ (2⁻¹ : ℝ) ^ missing keep *
              (pureKT m ^ (k + 1) * treeWeight zero (child false keep)) *
                treeWeight one (child true keep) :=
            mul_le_mul (mul_le_mul hms hz (treeWeight_pos _ _).le (by positivity))
              h1 (treeWeight_pos _ _).le
              (mul_nonneg (by positivity)
                (mul_nonneg (pow_nonneg (pureKT_pos _).le _) (treeWeight_pos _ _).le))
          _ = _ := by ring

end InfoTheory.PaperProofs.RenewalCtwRedundancy
