import InfoTheory.Problems.ListDecodingCapacityBinaryLinear

/-!
# Binary linear list decoding near capacity: fixed-list form and a coset-convexity bound

Two results used by the attempt
`attempts/list-decoding-capacity-binary-linear/2026-12-08-claude-opus-5-5-fixed-list-ensemble-barrier.md`.

* `statement_iff_fixedList`: the frozen `Statement` (quantified over the capacity gap `ε`,
  with list size `⌊c/ε⌋`) is equivalent to a fixed-list-size form: for every `p ∈ (0,1/2)` and
  `c < h(p)`, for all sufficiently large `L`, eventually in `n` no binary linear code of rate
  at least `1 - h(p) - c/L` is `(p, L)`-list-decodable.
* `card_mul_choose_le_sum_choose`: discrete Jensen inequality for binomial coefficients. If
  `M` bins hold at least `M * q` points in total, then the number of `(j+1)`-subsets lying in a
  single bin is at least `M * C(q, j+1)`. Applied to the `2^{n-D}` cosets of an ambient space
  `U`, it lower-bounds the number of `(L+1)`-sets of ball points sharing a coset of `U`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ListDecodingLinearFixedList

open InfoTheory InfoTheory.Problems.ListDecodingCapacityBinaryLinear

/-- Fixed-list-size form of the frozen statement. -/
def FixedListForm : Prop :=
  ∀ (p c : ℝ), 0 < p → p < 1 / 2 → 0 < c → c < binaryEntropy p →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ N : ℕ, ∀ (n k : ℕ), N ≤ n →
        (1 - binaryEntropy p - c / (L : ℝ)) * (n : ℝ) ≤ (k : ℝ) →
        ¬ ExistsBinaryLinearListDecodable n k p L

theorem statement_iff_fixedList : Statement ↔ FixedListForm := by
  constructor
  · intro hS p c hp0 hp1 hc0 hch
    obtain ⟨ε₀, hε₀, hε⟩ := hS p c hp0 hp1 hc0 hch
    refine ⟨⌊c / ε₀⌋₊ + 1, fun L hL => ?_⟩
    have hlt : c / ε₀ < (L : ℝ) := by
      have h1 := Nat.lt_floor_add_one (c / ε₀)
      have h2 : ((⌊c / ε₀⌋₊ + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      push_cast at h2
      linarith
    have hLpos : (0 : ℝ) < L := lt_of_le_of_lt (div_nonneg hc0.le hε₀.le) hlt
    have hεpos : 0 < c / (L : ℝ) := div_pos hc0 hLpos
    have hεlt : c / (L : ℝ) < ε₀ := by
      rw [div_lt_iff₀ hLpos]
      rw [div_lt_iff₀ hε₀] at hlt
      linarith
    obtain ⟨N, hN⟩ := hε (c / L) hεpos hεlt
    refine ⟨N, fun n k hn hk => ?_⟩
    have hfl : Nat.floor (c / (c / (L : ℝ))) = L := by
      rw [div_div_cancel₀ hc0.ne']
      exact Nat.floor_natCast L
    have := hN n k hn hk
    rwa [hfl] at this
  · intro hF p c hp0 hp1 hc0 hch
    obtain ⟨L₀, hL₀⟩ := hF p c hp0 hp1 hc0 hch
    have hL₀pos : (0 : ℝ) < (L₀ : ℝ) + 1 := by positivity
    refine ⟨c / ((L₀ : ℝ) + 1), div_pos hc0 hL₀pos, fun ε hε hεlt => ?_⟩
    set L := Nat.floor (c / ε) with hLdef
    have hbig : (L₀ : ℝ) + 1 < c / ε := by
      rw [lt_div_iff₀ hε]
      rw [lt_div_iff₀ hL₀pos] at hεlt
      linarith
    have hLge : L₀ + 1 ≤ L := by
      rw [hLdef]
      apply Nat.le_floor
      push_cast
      exact hbig.le
    have hLpos : (0 : ℝ) < L := by
      have : (1 : ℝ) ≤ L := by exact_mod_cast (le_trans (Nat.le_add_left 1 L₀) hLge)
      linarith
    have hLle : (L : ℝ) ≤ c / ε := Nat.floor_le (div_nonneg hc0.le hε.le)
    have hεle : ε ≤ c / (L : ℝ) := by
      rw [le_div_iff₀ hLpos]
      rw [le_div_iff₀ hε] at hLle
      linarith
    obtain ⟨N, hN⟩ := hL₀ L (le_trans (Nat.le_succ L₀) hLge)
    refine ⟨N, fun n k hn hk => hN n k hn ?_⟩
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

/-- Discrete tangent line of `N ↦ C(N, j+1)` at `q`, upper side. -/
theorem choose_tangent_above (q j d : ℕ) :
    Nat.choose q (j + 1) + d * Nat.choose q j ≤ Nat.choose (q + d) (j + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hmono : Nat.choose q j ≤ Nat.choose (q + d) j :=
      Nat.choose_le_choose j (Nat.le_add_right q d)
    have hstep : Nat.choose (q + (d + 1)) (j + 1) =
        Nat.choose (q + d) j + Nat.choose (q + d) (j + 1) := by
      rw [← add_assoc, Nat.choose_succ_succ]
    rw [hstep, Nat.succ_mul]
    omega

/-- Discrete tangent line of `N ↦ C(N, j+1)` at `q`, lower side. -/
theorem choose_tangent_below (q j : ℕ) :
    ∀ d N : ℕ, N + d = q → Nat.choose q (j + 1) ≤ Nat.choose N (j + 1) + d * Nat.choose q j := by
  intro d
  induction d with
  | zero => intro N h; subst h; simp
  | succ d ih =>
    intro N h
    have h' : (N + 1) + d = q := by omega
    have := ih (N + 1) h'
    have hmono : Nat.choose N j ≤ Nat.choose q j := Nat.choose_le_choose j (by omega)
    rw [Nat.choose_succ_succ] at this
    simp only [Nat.succ_eq_add_one] at this
    rw [Nat.succ_mul]
    omega

/-- Integer tangent-line inequality: `C(q,j+1) + (N - q) C(q,j) ≤ C(N,j+1)` for all `N, q`. -/
theorem choose_tangent (N q j : ℕ) :
    (Nat.choose q (j + 1) : ℤ) + ((N : ℤ) - q) * Nat.choose q j ≤ Nat.choose N (j + 1) := by
  rcases le_total q N with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := choose_tangent_above q j d
    push_cast
    have h2 : ((Nat.choose q (j + 1) + d * Nat.choose q j : ℕ) : ℤ) ≤
        (Nat.choose (q + d) (j + 1) : ℤ) := by exact_mod_cast this
    push_cast at h2
    linarith
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    have := choose_tangent_below q j d N hd.symm
    have h2 : (Nat.choose q (j + 1) : ℤ) ≤
        ((Nat.choose N (j + 1) + d * Nat.choose q j : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h2
    have hq : (q : ℤ) = N + d := by exact_mod_cast hd
    rw [hq]
    linarith

/-- Discrete Jensen for binomial coefficients: if bins `i ∈ s` hold `N i` points with
`s.card * q ≤ ∑ N i`, then `s.card * C(q, j+1) ≤ ∑ C(N i, j+1)`. -/
theorem card_mul_choose_le_sum_choose {ι : Type*} (s : Finset ι) (N : ι → ℕ) (q j : ℕ)
    (hq : s.card * q ≤ ∑ i ∈ s, N i) :
    s.card * Nat.choose q (j + 1) ≤ ∑ i ∈ s, Nat.choose (N i) (j + 1) := by
  have key : ((s.card * Nat.choose q (j + 1) : ℕ) : ℤ) ≤
      ((∑ i ∈ s, Nat.choose (N i) (j + 1) : ℕ) : ℤ) := by
    push_cast
    have hsum : ∑ i ∈ s, ((Nat.choose q (j + 1) : ℤ) + ((N i : ℤ) - q) * Nat.choose q j) ≤
        ∑ i ∈ s, (Nat.choose (N i) (j + 1) : ℤ) :=
      Finset.sum_le_sum fun i _ => choose_tangent (N i) q j
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.sum_const] at hsum
    simp only [nsmul_eq_mul] at hsum
    have hq' : ((s.card : ℤ) * q) ≤ ∑ i ∈ s, (N i : ℤ) := by exact_mod_cast hq
    have hc : (0 : ℤ) ≤ Nat.choose q j := Nat.cast_nonneg _
    have : (0 : ℤ) ≤ (∑ i ∈ s, (N i : ℤ) - s.card * q) * Nat.choose q j :=
      mul_nonneg (by linarith) hc
    nlinarith
  exact_mod_cast key

/-- Balanced form: with `q = ⌊S / M⌋`. -/
theorem card_mul_choose_avg_le {ι : Type*} (s : Finset ι) (N : ι → ℕ) (j : ℕ) :
    s.card * Nat.choose ((∑ i ∈ s, N i) / s.card) (j + 1) ≤
      ∑ i ∈ s, Nat.choose (N i) (j + 1) := by
  apply card_mul_choose_le_sum_choose
  rw [mul_comm]
  exact Nat.div_mul_le_self _ _

run_cmd do
  for result in #[``statement_iff_fixedList, ``choose_tangent, ``card_mul_choose_le_sum_choose,
      ``card_mul_choose_avg_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ListDecodingLinearFixedList
