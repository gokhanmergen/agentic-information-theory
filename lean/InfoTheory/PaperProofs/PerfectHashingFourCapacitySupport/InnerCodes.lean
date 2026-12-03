import InfoTheory.PaperProofs.PerfectHashingFourCapacitySupport.InnerCode

/-!
# Table III: the `F₂`-additive inner codes `A_{8,32}` and `A_{10,32}`

Each code is defined from its dual generator pairs `(h_i, k_i)` (Table IV) exactly as `A_{9,32}` in
`InnerCode.lean`: coordinate `i` of the codeword of `u ∈ F₂^m` is `⟨u, h_i⟩ + 2⟨u, k_i⟩`.  All
finite facts are decided by the kernel (`decide +kernel`, no `native_decide`): the lines
`{h_i, k_i, h_i ⊕ k_i}` form a partial spread (`A_{8,32}`) or not (`A_{10,32}`); the
codewords are distinct; `N = M · K` ordered separated 4-tuples (translation invariance) with `K`
counted by the kernel; `S` separated 4-subsets counted by the kernel; `π = N/M⁴`; and
the rate bound of Lemma 6 with its printed decimal (outward-rounded down).
-/

open scoped BigOperators
open Finset
open InfoTheory InfoTheory.Problems.PerfectHashingFourCapacity

namespace InfoTheory.PaperProofs.PerfectHashingFourCapacity

/-! ### `A8_{32}`: `ℓ = 8`, `M = 32` -/

namespace InnerA8

def gH : Fin 8 → ℕ := ![5, 16, 23, 10, 6, 7, 29, 9]
def gK : Fin 8 → ℕ := ![28, 31, 12, 30, 14, 3, 22, 17]

def symN (u : ℕ) (i : Fin 8) : ℕ := par5 (u &&& gH i) + 2 * par5 (u &&& gK i)

lemma symN_lt (u : ℕ) (i : Fin 8) : symN u i < 4 := by
  unfold symN; have := par5_lt (u &&& gH i); have := par5_lt (u &&& gK i); omega

/-- The code `A8_{32} ⊆ [4]^8`. -/
def code (u : Fin 32) : Fin 8 → Fin 4 := fun i => ⟨symN u.1 i, symN_lt u.1 i⟩

/-- The projective line `{h_i, k_i, h_i ⊕ k_i}`. -/
def spreadLine (i : Fin 8) : Finset ℕ := {gH i, gK i, gH i ^^^ gK i}

/-- The `8` lines are lines of `PG(4,2)` and pairwise disjoint (a partial spread). -/
theorem lines :
    (∀ i, spreadLine i ⊆ (Finset.range 32).erase 0 ∧ (spreadLine i).card = 3) ∧
    (∀ i j, i ≠ j → Disjoint (spreadLine i) (spreadLine j)) := by
  decide +kernel

theorem code_injective : Function.Injective code := by
  have h : ∀ a b : Fin 32, code a = code b → a = b := by
    intro a b hab
    have : ∀ i, symN a.1 i = symN b.1 i := fun i => congrArg Fin.val (congrFun hab i)
    revert this
    revert a b
    decide +kernel
  exact h

def sepN (a b c d : ℕ) : Bool :=
  (List.finRange 8).any fun i =>
    let x := symN a i; let y := symN b i; let z := symN c i; let w := symN d i
    x != y && x != z && x != w && y != z && y != w && z != w

/-- Ordered separated tuples `(0, b, c, d)`. -/
def countK : ℕ := ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32, if sepN 0 b c d = true then 1 else 0

set_option maxRecDepth 100000 in
theorem countK_eq : countK = 18546 := by decide +kernel

/-- `S`: the number of separated 4-subsets `{a < b < c < d}`. -/
def countS : ℕ := ∑ a : Fin 32, ∑ b : Fin 32,
  if a < b then ∑ c : Fin 32, if b < c then ∑ d : Fin 32,
    (if c < d ∧ sepN a b c d = true then 1 else 0) else 0 else 0

set_option maxRecDepth 100000 in
theorem countS_eq : countS = 24728 := by decide +kernel

theorem symN_xor : ∀ a : Fin 32, ∀ t : Fin 32, ∀ i : Fin 8,
    symN (a.1 ^^^ t.1) i = symN a.1 i ^^^ symN t.1 i := by
  decide +kernel

lemma sepN_xor (a b c d t : Fin 32) :
    sepN (xorF a t) (xorF b t) (xorF c t) (xorF d t) = sepN a b c d := by
  unfold sepN xorF
  congr 1
  funext i
  simp only [symN_xor]
  have ha := symN_lt a.1 i; have hb := symN_lt b.1 i; have hc := symN_lt c.1 i
  have hd := symN_lt d.1 i; have ht := symN_lt t.1 i
  rw [bne_xor4 _ ha _ hb _ ht, bne_xor4 _ ha _ hc _ ht, bne_xor4 _ ha _ hd _ ht,
    bne_xor4 _ hb _ hc _ ht, bne_xor4 _ hb _ hd _ ht, bne_xor4 _ hc _ hd _ ht]

lemma ordered_count_eq :
    (∑ a : Fin 32, ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
      if sepN a b c d = true then 1 else 0) = 32 * countK := by
  have h : ∀ a : Fin 32, (∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
      if sepN a b c d = true then 1 else 0) = countK := by
    intro a
    have e : ∀ b c d : Fin 32, sepN a b c d = sepN 0 (xorF b a) (xorF c a) (xorF d a) := by
      intro b c d
      rw [← sepN_xor a b c d a]
      congr 1
      simp [xorF]
    simp_rw [e]
    unfold countK
    exact sum3_xor a (fun b c d => if sepN 0 b c d = true then 1 else 0)
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

lemma sep4_iff (u : Fin 4 → Fin 32) :
    Sep4 (fun r => code (u r)) ↔ sepN (u 0) (u 1) (u 2) (u 3) = true := by
  unfold Sep4 sepN
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne, ne_eq,
    injective_fin4_iff, code, Fin.mk.injEq, and_assoc]

/-- `N = 32 K = 24 · 24728` ordered separated 4-tuples. -/
theorem ordered_sep_count :
    ((Finset.univ : Finset (Fin 4 → Fin 32)).filter
      (fun u => Sep4 (fun r => code (u r)))).card = 24 * 24728 := by
  rw [Finset.card_filter, sum_fin4_fun]
  have hpt : ∀ a b c d : Fin 32,
      (if Sep4 (fun r => code ((![a, b, c, d] : Fin 4 → Fin 32) r)) then 1 else 0) =
        (if sepN a b c d = true then 1 else 0) :=
    fun a b c d => if_congr (sep4_iff ![a, b, c, d]) rfl rfl
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => hpt a b c d).trans ?_
  rw [ordered_count_eq, countK_eq]

lemma lower_pow : 2 ^ 1215 * 7111 ^ 1009 < 2 ^ (14 * 1009) := by decide +kernel

/-- **Table III, row `A8_{32}`.** -/
theorem table3_row :
    Function.Injective code ∧
    ((Finset.univ : Finset (Fin 4 → Fin 32)).filter
      (fun u => Sep4 (fun r => code (u r)))).card = 24 * 24728 ∧
    piSep (codeDist code) = 9273 / 16384 ∧
    1 / 24 * log2 (16384 / 7111) ≤ fourHashRate ∧
    (501734 : ℝ) / 10000000 < 1 / 24 * log2 (16384 / 7111) := by
  have hπ : piSep (codeDist code) = 9273 / 16384 := by
    rw [piSep_codeDist, ordered_sep_count]; norm_num
  refine ⟨code_injective, ordered_sep_count, hπ, ?_, ?_⟩
  · have h := (lemma6 (ℓ := 8) (by norm_num) (codeDist code) (codeDist_nonneg code)
      (codeDist_sum (by norm_num) code)).2
    rw [hπ] at h
    convert h using 2 <;> norm_num
  · have h : (1215 : ℝ) / 1009 < log2 (16384 / 7111) := by
      unfold log2
      have hl2 := Real.log_pos one_lt_two
      have hN : ((2 ^ 1215 * 7111 ^ 1009 : ℕ) : ℝ) < ((2 ^ (14 * 1009) : ℕ) : ℝ) :=
        Nat.cast_lt.mpr lower_pow
      have hlog := Real.log_lt_log (by positivity) hN
      push_cast at hlog
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_pow] at hlog
      rw [Real.log_div (by norm_num) (by norm_num), lt_div_iff₀ hl2]
      have hX : Real.log 16384 = 14 * Real.log 2 := by
        rw [show (16384 : ℝ) = 2 ^ 14 by norm_num, Real.log_pow]; norm_num
      rw [hX]
      push_cast at hlog
      nlinarith
    have : (501734 : ℝ) / 10000000 * 24 ≤ 1215 / 1009 := by norm_num
    linarith

end InnerA8

/-! ### `A10_{32}`: `ℓ = 10`, `M = 32` -/

namespace InnerA10

def gH : Fin 10 → ℕ := ![10, 24, 21, 30, 13, 20, 29, 11, 25, 16]
def gK : Fin 10 → ℕ := ![27, 14, 9, 12, 5, 19, 31, 15, 3, 17]

def symN (u : ℕ) (i : Fin 10) : ℕ := par5 (u &&& gH i) + 2 * par5 (u &&& gK i)

lemma symN_lt (u : ℕ) (i : Fin 10) : symN u i < 4 := by
  unfold symN; have := par5_lt (u &&& gH i); have := par5_lt (u &&& gK i); omega

/-- The code `A10_{32} ⊆ [4]^10`. -/
def code (u : Fin 32) : Fin 10 → Fin 4 := fun i => ⟨symN u.1 i, symN_lt u.1 i⟩

/-- The projective line `{h_i, k_i, h_i ⊕ k_i}`. -/
def spreadLine (i : Fin 10) : Finset ℕ := {gH i, gK i, gH i ^^^ gK i}

/-- The `10` lines are lines of `PG(4,2)` but do not form a partial spread. -/
theorem lines :
    (∀ i, spreadLine i ⊆ (Finset.range 32).erase 0 ∧ (spreadLine i).card = 3) ∧
    ¬ (∀ i j, i ≠ j → Disjoint (spreadLine i) (spreadLine j)) := by
  decide +kernel

theorem code_injective : Function.Injective code := by
  have h : ∀ a b : Fin 32, code a = code b → a = b := by
    intro a b hab
    have : ∀ i, symN a.1 i = symN b.1 i := fun i => congrArg Fin.val (congrFun hab i)
    revert this
    revert a b
    decide +kernel
  exact h

def sepN (a b c d : ℕ) : Bool :=
  (List.finRange 10).any fun i =>
    let x := symN a i; let y := symN b i; let z := symN c i; let w := symN d i
    x != y && x != z && x != w && y != z && y != w && z != w

/-- Ordered separated tuples `(0, b, c, d)`. -/
def countK : ℕ := ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32, if sepN 0 b c d = true then 1 else 0

set_option maxRecDepth 100000 in
theorem countK_eq : countK = 21282 := by decide +kernel

/-- `S`: the number of separated 4-subsets `{a < b < c < d}`. -/
def countS : ℕ := ∑ a : Fin 32, ∑ b : Fin 32,
  if a < b then ∑ c : Fin 32, if b < c then ∑ d : Fin 32,
    (if c < d ∧ sepN a b c d = true then 1 else 0) else 0 else 0

set_option maxRecDepth 100000 in
theorem countS_eq : countS = 28376 := by decide +kernel

theorem symN_xor : ∀ a : Fin 32, ∀ t : Fin 32, ∀ i : Fin 10,
    symN (a.1 ^^^ t.1) i = symN a.1 i ^^^ symN t.1 i := by
  decide +kernel

lemma sepN_xor (a b c d t : Fin 32) :
    sepN (xorF a t) (xorF b t) (xorF c t) (xorF d t) = sepN a b c d := by
  unfold sepN xorF
  congr 1
  funext i
  simp only [symN_xor]
  have ha := symN_lt a.1 i; have hb := symN_lt b.1 i; have hc := symN_lt c.1 i
  have hd := symN_lt d.1 i; have ht := symN_lt t.1 i
  rw [bne_xor4 _ ha _ hb _ ht, bne_xor4 _ ha _ hc _ ht, bne_xor4 _ ha _ hd _ ht,
    bne_xor4 _ hb _ hc _ ht, bne_xor4 _ hb _ hd _ ht, bne_xor4 _ hc _ hd _ ht]

lemma ordered_count_eq :
    (∑ a : Fin 32, ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
      if sepN a b c d = true then 1 else 0) = 32 * countK := by
  have h : ∀ a : Fin 32, (∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
      if sepN a b c d = true then 1 else 0) = countK := by
    intro a
    have e : ∀ b c d : Fin 32, sepN a b c d = sepN 0 (xorF b a) (xorF c a) (xorF d a) := by
      intro b c d
      rw [← sepN_xor a b c d a]
      congr 1
      simp [xorF]
    simp_rw [e]
    unfold countK
    exact sum3_xor a (fun b c d => if sepN 0 b c d = true then 1 else 0)
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

lemma sep4_iff (u : Fin 4 → Fin 32) :
    Sep4 (fun r => code (u r)) ↔ sepN (u 0) (u 1) (u 2) (u 3) = true := by
  unfold Sep4 sepN
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne, ne_eq,
    injective_fin4_iff, code, Fin.mk.injEq, and_assoc]

/-- `N = 32 K = 24 · 28376` ordered separated 4-tuples. -/
theorem ordered_sep_count :
    ((Finset.univ : Finset (Fin 4 → Fin 32)).filter
      (fun u => Sep4 (fun r => code (u r)))).card = 24 * 28376 := by
  rw [Finset.card_filter, sum_fin4_fun]
  have hpt : ∀ a b c d : Fin 32,
      (if Sep4 (fun r => code ((![a, b, c, d] : Fin 4 → Fin 32) r)) then 1 else 0) =
        (if sepN a b c d = true then 1 else 0) :=
    fun a b c d => if_congr (sep4_iff ![a, b, c, d]) rfl rfl
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => hpt a b c d).trans ?_
  rw [ordered_count_eq, countK_eq]

lemma lower_pow : 2 ^ 7860 * 5743 ^ 5197 < 2 ^ (14 * 5197) := by decide +kernel

/-- **Table III, row `A10_{32}`.** -/
theorem table3_row :
    Function.Injective code ∧
    ((Finset.univ : Finset (Fin 4 → Fin 32)).filter
      (fun u => Sep4 (fun r => code (u r)))).card = 24 * 28376 ∧
    piSep (codeDist code) = 10641 / 16384 ∧
    1 / 30 * log2 (16384 / 5743) ≤ fourHashRate ∧
    (504137 : ℝ) / 10000000 < 1 / 30 * log2 (16384 / 5743) := by
  have hπ : piSep (codeDist code) = 10641 / 16384 := by
    rw [piSep_codeDist, ordered_sep_count]; norm_num
  refine ⟨code_injective, ordered_sep_count, hπ, ?_, ?_⟩
  · have h := (lemma6 (ℓ := 10) (by norm_num) (codeDist code) (codeDist_nonneg code)
      (codeDist_sum (by norm_num) code)).2
    rw [hπ] at h
    convert h using 2 <;> norm_num
  · have h : (7860 : ℝ) / 5197 < log2 (16384 / 5743) := by
      unfold log2
      have hl2 := Real.log_pos one_lt_two
      have hN : ((2 ^ 7860 * 5743 ^ 5197 : ℕ) : ℝ) < ((2 ^ (14 * 5197) : ℕ) : ℝ) :=
        Nat.cast_lt.mpr lower_pow
      have hlog := Real.log_lt_log (by positivity) hN
      push_cast at hlog
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_pow] at hlog
      rw [Real.log_div (by norm_num) (by norm_num), lt_div_iff₀ hl2]
      have hX : Real.log 16384 = 14 * Real.log 2 := by
        rw [show (16384 : ℝ) = 2 ^ 14 by norm_num, Real.log_pow]; norm_num
      rw [hX]
      push_cast at hlog
      nlinarith
    have : (504137 : ℝ) / 10000000 * 30 ≤ 7860 / 5197 := by norm_num
    linarith

end InnerA10


end InfoTheory.PaperProofs.PerfectHashingFourCapacity
