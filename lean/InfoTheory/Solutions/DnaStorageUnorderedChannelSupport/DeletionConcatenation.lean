import InfoTheory.Known.Channels

/-!
# Finite binary deletion rows

The exact transition row for two concatenated inputs is the convolution of the
two transition rows. The sum includes every possible location of the input
boundary in the untagged output. The same row recurrence establishes
normalization, giving a DMC with the exact frozen mutual information and
block capacity.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

private lemma deletionProb_eq_count (d : ℝ) (x y : List Bool) :
    deletionProb d x y =
      (subseqCount x y : ℝ) * (1 - d) ^ y.length * d ^ (x.length - y.length) := by
  unfold deletionProb
  split_ifs with h
  · rfl
  · rw [Known.subseqCount_eq_zero_of_length_lt x y (by omega)]
    simp

private def prependMass (a : Bool) (f : List Bool → ℝ) : List Bool → ℝ
  | [] => 0
  | b :: y => if a = b then f y else 0

private lemma deletionProb_cons (d : ℝ) (a : Bool) (x y : List Bool) :
    deletionProb d (a :: x) y =
      d * deletionProb d x y + (1 - d) * prependMass a (deletionProb d x) y := by
  cases y with
  | nil =>
      have hnil : subseqCount x ([] : List Bool) = 1 := by cases x <;> rfl
      simp [deletionProb_eq_count, subseqCount, hnil, prependMass, pow_succ, mul_comm]
  | cons b y =>
      have hlength : (a :: x).length - (b :: y).length = x.length - y.length := by
        simp
      have hskip :
          (subseqCount x (b :: y) : ℝ) * (1 - d) ^ (b :: y).length *
              d ^ (x.length - y.length) = d * deletionProb d x (b :: y) := by
        rw [deletionProb_eq_count]
        by_cases h : (b :: y).length ≤ x.length
        · have hs : x.length - y.length = (x.length - (b :: y).length) + 1 := by
            simp only [List.length_cons] at *
            omega
          rw [hs, pow_succ]
          ring
        · rw [Known.subseqCount_eq_zero_of_length_lt x (b :: y) (by omega)]
          simp
      rw [deletionProb_eq_count d (a :: x), hlength, subseqCount, Nat.cast_add, add_mul,
        add_mul, hskip]
      by_cases hab : a = b
      · rw [prependMass, ite_eq_left hab, ite_eq_left hab, deletionProb_eq_count d x y]
        simp only [List.length_cons, pow_succ]
        ring
      · rw [prependMass, ite_eq_right hab, ite_eq_right hab]
        simp

private def convolution (f g : List Bool → ℝ) : List Bool → ℝ
  | [] => f [] * g []
  | a :: y => f [] * g (a :: y) + convolution (fun z => f (a :: z)) g y

private lemma convolution_add (f g h : List Bool → ℝ) (y : List Bool) :
    convolution (fun z => f z + g z) h y = convolution f h y + convolution g h y := by
  induction y generalizing f g with
  | nil => simp [convolution, add_mul]
  | cons a y ih =>
      simp only [convolution, ih, add_mul]
      ring

private lemma convolution_mul (s : ℝ) (f g : List Bool → ℝ) (y : List Bool) :
    convolution (fun z => s * f z) g y = s * convolution f g y := by
  induction y generalizing f with
  | nil => simp [convolution, mul_assoc]
  | cons a y ih =>
      simp only [convolution, ih]
      ring

private lemma convolution_zero (g : List Bool → ℝ) (y : List Bool) :
    convolution (fun _ => 0) g y = 0 := by
  simpa using convolution_mul 0 g g y

private lemma convolution_prepend (a : Bool) (f g : List Bool → ℝ) (y : List Bool) :
    convolution (prependMass a f) g y = prependMass a (convolution f g) y := by
  cases y with
  | nil => simp [convolution, prependMass]
  | cons b y =>
      by_cases hab : a = b
      · simp [convolution, prependMass, hab]
      · simp [convolution, prependMass, hab, convolution_zero]

private lemma convolution_deletionProb (d : ℝ) (x x' y : List Bool) :
    convolution (deletionProb d x) (deletionProb d x') y = deletionProb d (x ++ x') y := by
  induction x generalizing y with
  | nil =>
      cases y with
      | nil => simp [convolution, deletionProb, subseqCount]
      | cons a y =>
          rw [convolution]
          have hzero : (fun z => deletionProb d [] (a :: z)) = fun _ => 0 := by
            funext z
            simp [deletionProb]
          rw [hzero, convolution_zero]
          simp [deletionProb, subseqCount]
  | cons a x ih =>
      have hrow : deletionProb d (a :: x) = fun z =>
          d * deletionProb d x z + (1 - d) * prependMass a (deletionProb d x) z :=
        funext (deletionProb_cons d a x)
      rw [hrow, convolution_add, convolution_mul, convolution_mul, convolution_prepend]
      simp only [ih, List.cons_append, deletionProb_cons]
      congr 2
      cases y <;> simp [prependMass, ih]

private lemma convolution_eq_sum (f g : List Bool → ℝ) (y : List Bool) :
    convolution f g y = ∑ i ∈ Finset.range (y.length + 1), f (y.take i) * g (y.drop i) := by
  induction y generalizing f with
  | nil => simp [convolution]
  | cons a y ih =>
      rw [convolution, ih]
      simp only [List.length_cons, Finset.sum_range_succ', List.take_zero, List.drop_zero,
        List.take_succ_cons, List.drop_succ_cons]
      ac_rfl

/-- The frozen finite deletion row at an untagged output sums the products of
its tagged prefix and suffix rows over every possible boundary. -/
theorem deletionProb_append (d : ℝ) (x x' y : List Bool) :
    deletionProb d (x ++ x') y =
      ∑ i ∈ Finset.range (y.length + 1),
        deletionProb d x (y.take i) * deletionProb d x' (y.drop i) := by
  rw [← convolution_deletionProb, convolution_eq_sum]


private lemma sum_prependMass (a : Bool) (f : List Bool → ℝ) (n : ℕ) :
    (∑ y : Σ k : Fin (n + 2), Fin k.val → Bool, prependMass a f (List.ofFn y.2)) =
      ∑ y : Σ k : Fin (n + 1), Fin k.val → Bool, f (List.ofFn y.2) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Fin.sum_univ_succ]
  simp only [Fin.val_zero, List.ofFn_zero, prependMass, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  change (∑ v : Fin (k.val + 1) → Bool, prependMass a f (List.ofFn v)) = _
  rw [← (Fin.consEquiv (fun _ : Fin (k.val + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
  change (∑ b : Bool, ∑ v : Fin k.val → Bool, prependMass a f (List.ofFn (Fin.cons b v))) = _
  simp only [List.ofFn_cons, prependMass]
  rw [Finset.sum_comm]
  cases a <;> simp

/-- The frozen deletion row sums to one over all traces of length at most any
bound at least as large as its input length. -/
theorem deletionProb_sum_one (d : ℝ) (x : List Bool) (n : ℕ) (hn : x.length ≤ n) :
    (∑ y : Σ k : Fin (n + 1), Fin k.val → Bool, deletionProb d x (List.ofFn y.2)) = 1 := by
  induction x generalizing n with
  | nil =>
      have hzero : (∑ v : Fin 0 → Bool, deletionProb d [] (List.ofFn v)) = 1 := by
        rw [Fintype.sum_unique]
        simp [deletionProb, subseqCount]
      rw [Fintype.sum_sigma, Fin.sum_univ_succ]
      change (∑ v : Fin 0 → Bool, deletionProb d [] (List.ofFn v)) + _ = 1
      rw [hzero]
      simp [deletionProb]
  | cons a x ih =>
      cases n with
      | zero => simp at hn
      | succ n =>
          have hx : x.length ≤ n := by simpa using hn
          simp_rw [deletionProb_cons d a x]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_prependMass,
            ih n.succ (by omega), ih n hx]
          ring

/-- The binary deletion channel on the exact output alphabet used in the
frozen achievability predicate. -/
noncomputable def deletionDMC (d : ℝ) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) (n : ℕ) :
    DMC (Fin n → Bool) (Σ k : Fin (n + 1), Fin k.val → Bool) where
  trans x y := deletionProb d (List.ofFn x) (List.ofFn y.2)
  nonneg x y := by
    rw [deletionProb_eq_count]
    positivity
  sum_one x := deletionProb_sum_one d (List.ofFn x) n (by simp)

theorem deletionDMC_mutualInfo (d : ℝ) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) (n : ℕ)
    (P : ProbDist (Fin n → Bool)) :
    (deletionDMC d hd₀ hd₁ n).mutualInfo P = deletionChannelMI d n P := by
  rw [Known.mutualInfo_eq_entropy_output_sub]
  simp only [shannonEntropy, Known.joint_snd_pmf, deletionDMC, deletionChannelMI]

theorem deletionDMC_capacity (d : ℝ) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) (n : ℕ) :
    (deletionDMC d hd₀ hd₁ n).capacity = binaryDeletionMaxMI d n := by
  unfold DMC.capacity binaryDeletionMaxMI
  simp_rw [deletionDMC_mutualInfo]

run_cmd do
  for decl in [``deletionProb_append, ``deletionProb_sum_one, ``deletionDMC,
      ``deletionDMC_mutualInfo, ``deletionDMC_capacity] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
