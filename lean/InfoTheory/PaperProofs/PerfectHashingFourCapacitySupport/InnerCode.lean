import InfoTheory.PaperProofs.PerfectHashingFourCapacitySupport.Concat

/-!
# Theorem 4: the `F₂`-additive inner code `A_{9,32}` and `R₄ ≥ (1/27) log₂(16384/6319)`

Elements of `F₂⁵` are 5-bit integers `u < 32`; `⟨u, h⟩ = parity(u AND h)`, and coordinate `i`
of the codeword of `u` is the symbol `⟨u, h_i⟩ + 2 ⟨u, k_i⟩ ∈ {0,1,2,3}` (eq. (additive_enc)).
All finite facts are decided by the kernel (`decide +kernel`, no `native_decide`):
the nine lines `{h_i, k_i, h_i ⊕ k_i}` are pairwise disjoint and cover all points of
`PG(4,2)` except `{9, 11, 20, 22}`, which contains no line (maximality); the 32 codewords are
distinct; `S = 26840` separated 4-subsets; and `644160 = 24 S` ordered separated 4-tuples
(counted as `32 × 20130` using translation invariance of the additive code).
-/

open scoped BigOperators
open Finset
open InfoTheory InfoTheory.Problems.PerfectHashingFourCapacity

namespace InfoTheory.PaperProofs.PerfectHashingFourCapacity

/-- Parity of the low five bits. -/
def par5 (x : ℕ) : ℕ := (x % 2 + x / 2 % 2 + x / 4 % 2 + x / 8 % 2 + x / 16 % 2) % 2

/-- The dual generator pairs `(h_i, k_i)` of eq. (A9_32_gens). -/
def gH : Fin 9 → ℕ := ![27, 31, 18, 3, 8, 19, 16, 7, 2]
def gK : Fin 9 → ℕ := ![21, 25, 10, 15, 13, 23, 17, 29, 28]

/-- Coordinate symbol `⟨u, h_i⟩ + 2 ⟨u, k_i⟩` as a natural number. -/
def symN (u : ℕ) (i : Fin 9) : ℕ := par5 (u &&& gH i) + 2 * par5 (u &&& gK i)

lemma par5_lt (x : ℕ) : par5 x < 2 := Nat.mod_lt _ two_pos

lemma symN_lt (u : ℕ) (i : Fin 9) : symN u i < 4 := by
  unfold symN; have := par5_lt (u &&& gH i); have := par5_lt (u &&& gK i); omega

/-- The code `A_{9,32} ⊆ [4]^9`. -/
def A932 (u : Fin 32) : Fin 9 → Fin 4 := fun i => ⟨symN u.1 i, symN_lt u.1 i⟩

/-! ### Part (1): the partial spread -/

/-- The projective line `L_i = {h_i, k_i, h_i ⊕ k_i}`. -/
def spreadLine (i : Fin 9) : Finset ℕ := {gH i, gK i, gH i ^^^ gK i}

theorem theorem4_lines :
    (∀ i, spreadLine i ⊆ (Finset.range 32).erase 0 ∧ (spreadLine i).card = 3) ∧
    (∀ i j, i ≠ j → Disjoint (spreadLine i) (spreadLine j)) ∧
    (Finset.univ.biUnion spreadLine = ((Finset.range 32).erase 0) \ {9, 11, 20, 22}) ∧
    (9 ^^^ 11 ^^^ 20 ^^^ 22 = 0) ∧
    (∀ p ∈ ({9, 11, 20, 22} : Finset ℕ), ∀ q ∈ ({9, 11, 20, 22} : Finset ℕ), p ≠ q →
      p ^^^ q ∉ ({9, 11, 20, 22} : Finset ℕ)) := by
  decide +kernel

/-! ### Part (2): distinct codewords and separation counts -/

theorem A932_injective : Function.Injective A932 := by
  have h : ∀ a b : Fin 32, A932 a = A932 b → a = b := by
    intro a b hab
    have : ∀ i, symN a.1 i = symN b.1 i := fun i => congrArg Fin.val (congrFun hab i)
    revert this
    revert a b
    decide +kernel
  exact h

/-- Boolean separation test of four words of the code. -/
def sepN (a b c d : ℕ) : Bool :=
  (List.finRange 9).any fun i =>
    let x := symN a i; let y := symN b i; let z := symN c i; let w := symN d i
    x != y && x != z && x != w && y != z && y != w && z != w

/-- `S`: the number of 4-subsets `{a < b < c < d}` of `A_{9,32}` separated in some coordinate. -/
def countS : ℕ := ∑ a : Fin 32, ∑ b : Fin 32,
  if a < b then ∑ c : Fin 32, if b < c then ∑ d : Fin 32,
    (if c < d ∧ sepN a b c d = true then 1 else 0) else 0 else 0

set_option maxRecDepth 100000 in
theorem countS_eq : countS = 26840 := by decide +kernel

/-- The ordered tuples `(0, b, c, d)` that are separated. -/
def countK : ℕ := ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32, if sepN 0 b c d = true then 1 else 0

set_option maxRecDepth 100000 in
theorem countK_eq : countK = 20130 := by decide +kernel

/-! ### Translation invariance and the ordered count -/

theorem symN_xor : ∀ a : Fin 32, ∀ t : Fin 32, ∀ i : Fin 9,
    symN (a.1 ^^^ t.1) i = symN a.1 i ^^^ symN t.1 i := by
  decide +kernel

lemma bne_xor4 : ∀ x < 4, ∀ y < 4, ∀ s < 4, ((x ^^^ s) != (y ^^^ s)) = (x != y) := by decide

lemma xor_lt32 (a t : Fin 32) : a.1 ^^^ t.1 < 32 := by
  have := Nat.xor_lt_two_pow (n := 5) (show a.1 < 2 ^ 5 from a.2) (show t.1 < 2 ^ 5 from t.2)
  simpa using this

/-- XOR on `F₂⁵ ≅ Fin 32`. -/
def xorF (a t : Fin 32) : Fin 32 := ⟨a.1 ^^^ t.1, xor_lt32 a t⟩

lemma xorF_xorF (a t : Fin 32) : xorF (xorF a t) t = a := by
  apply Fin.ext; simp [xorF, Nat.xor_assoc, Nat.xor_self]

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

/-- XOR by `t` as a permutation of `Fin 32`. -/
def xorPerm (t : Fin 32) : Equiv.Perm (Fin 32) :=
  Function.Involutive.toPerm (fun a => xorF a t) (fun a => xorF_xorF a t)

lemma sum3_xor (a : Fin 32) (F : Fin 32 → Fin 32 → Fin 32 → ℕ) :
    ∑ b, ∑ c, ∑ d, F (xorF b a) (xorF c a) (xorF d a) = ∑ b, ∑ c, ∑ d, F b c d := by
  have h1 : ∀ g : Fin 32 → ℕ, ∑ x, g (xorF x a) = ∑ x, g x :=
    fun g => Equiv.sum_comp (xorPerm a) g
  calc ∑ b, ∑ c, ∑ d, F (xorF b a) (xorF c a) (xorF d a)
      = ∑ b, ∑ c, ∑ d, F b (xorF c a) (xorF d a) :=
        h1 (fun b => ∑ c, ∑ d, F b (xorF c a) (xorF d a))
    _ = ∑ b, ∑ c, ∑ d, F b c (xorF d a) :=
        Finset.sum_congr rfl fun b _ => h1 (fun c => ∑ d, F b c (xorF d a))
    _ = ∑ b, ∑ c, ∑ d, F b c d :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => h1 (fun d => F b c d)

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

lemma injective_fin4_iff {β : Type*} (f : Fin 4 → β) :
    Function.Injective f ↔
      f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3 ∧ f 2 ≠ f 3 := by
  constructor
  · intro h
    exact ⟨fun e => absurd (h e) (by decide), fun e => absurd (h e) (by decide),
      fun e => absurd (h e) (by decide), fun e => absurd (h e) (by decide),
      fun e => absurd (h e) (by decide), fun e => absurd (h e) (by decide)⟩
  · rintro ⟨h01, h02, h03, h12, h13, h23⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

lemma sep4_A932_iff (u : Fin 4 → Fin 32) :
    Sep4 (fun r => A932 (u r)) ↔ sepN (u 0) (u 1) (u 2) (u 3) = true := by
  unfold Sep4 sepN
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne, ne_eq,
    injective_fin4_iff, A932, Fin.mk.injEq, and_assoc]

lemma sum_fin4_fun {α : Type*} [Fintype α] (f : (Fin 4 → α) → ℕ) :
    ∑ u : Fin 4 → α, f u = ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, f ![a, b, c, d] := by
  let e : (Fin 4 → α) ≃ α × α × α × α :=
    { toFun := fun u => (u 0, u 1, u 2, u 3)
      invFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      left_inv := by intro u; funext r; fin_cases r <;> rfl
      right_inv := by intro p; rfl }
  rw [Fintype.sum_equiv e f (fun p => f ![p.1, p.2.1, p.2.2.1, p.2.2.2]) (fun u => by
    congr 1; funext r; fin_cases r <;> rfl)]
  simp only [Fintype.sum_prod_type]

/-- Number of ordered 4-tuples of words of `A_{9,32}` that are separated: `644160 = 24 · 26840`. -/
theorem ordered_sep_count :
    ((Finset.univ : Finset (Fin 4 → Fin 32)).filter
      (fun u => Sep4 (fun r => A932 (u r)))).card = 644160 := by
  rw [Finset.card_filter, sum_fin4_fun]
  have hpt : ∀ a b c d : Fin 32,
      (if Sep4 (fun r => A932 ((![a, b, c, d] : Fin 4 → Fin 32) r)) then 1 else 0) =
        (if sepN a b c d = true then 1 else 0) :=
    fun a b c d => if_congr (sep4_A932_iff ![a, b, c, d]) rfl rfl
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => hpt a b c d).trans ?_
  rw [ordered_count_eq, countK_eq]

/-! ### `π` of a uniform inner code -/

/-- The uniform distribution on the words `enc u`, `u ∈ Fin M`. -/
noncomputable def codeDist {ℓ M : ℕ} (enc : Fin M → (Fin ℓ → Fin 4)) (x : Fin ℓ → Fin 4) : ℝ :=
  ∑ u : Fin M, if enc u = x then 1 / (M : ℝ) else 0

lemma codeDist_nonneg {ℓ M : ℕ} (enc : Fin M → (Fin ℓ → Fin 4)) (x : Fin ℓ → Fin 4) :
    0 ≤ codeDist enc x :=
  Finset.sum_nonneg fun u _ => by split_ifs <;> positivity

lemma codeDist_sum {ℓ M : ℕ} (hM : 0 < M) (enc : Fin M → (Fin ℓ → Fin 4)) :
    ∑ x, codeDist enc x = 1 := by
  unfold codeDist
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp

/-- **Lemma 6, uniform case.** For `P` uniform on `M` words `enc u`,
`π(P) = #{ordered separated 4-tuples (u_1,…,u_4)} / M⁴`. -/
theorem piSep_codeDist {ℓ M : ℕ} (enc : Fin M → (Fin ℓ → Fin 4)) :
    piSep (codeDist enc) =
      ((Finset.univ.filter (fun u : Fin 4 → Fin M => Sep4 (fun r => enc (u r)))).card : ℝ) /
        (M : ℝ) ^ 4 := by
  classical
  unfold piSep codeDist
  have h1 : ∀ x : Fin 4 → (Fin ℓ → Fin 4),
      (∏ r, ∑ u : Fin M, if enc u = x r then 1 / (M : ℝ) else 0) =
        ∑ u : Fin 4 → Fin M, ∏ r, (if enc (u r) = x r then 1 / (M : ℝ) else 0) :=
    fun x => Fintype.prod_sum (fun r u => if enc u = x r then 1 / (M : ℝ) else 0)
  simp_rw [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h2 : ∀ u : Fin 4 → Fin M, (∑ x : Fin 4 → (Fin ℓ → Fin 4),
      (∏ r, (if enc (u r) = x r then 1 / (M : ℝ) else 0)) * (if Sep4 x then 1 else 0)) =
      (1 / (M : ℝ)) ^ 4 * (if Sep4 (fun r => enc (u r)) then 1 else 0) := by
    intro u
    rw [Finset.sum_eq_single (fun r => enc (u r))]
    · rw [Finset.prod_congr rfl fun r _ => if_pos rfl, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    · intro x _ hx
      obtain ⟨r, hr⟩ : ∃ r, enc (u r) ≠ x r := by
        by_contra h; push Not at h; exact hx (funext fun r => (h r).symm)
      rw [Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun u _ => h2 u, ← Finset.mul_sum, Finset.sum_boole]
  field_simp

/-! ### Theorem 4 -/

lemma lower_pow : 2 ^ 15374 * 6319 ^ 11185 < 2 ^ (14 * 11185) := by decide +kernel

/-- **Theorem 4.** For the code `A_{9,32}`:
(2) the 32 codewords are distinct, `S = 26840` separated 4-subsets, `24 S = 644160` ordered
separated 4-tuples, and `π(A_{9,32}) = 10065/16384`;
(3) `R₄ ≥ (1/27) log₂(16384/6319) > 0.05090812`. -/
theorem theorem4 :
    Function.Injective A932 ∧ countS = 26840 ∧
    ((Finset.univ : Finset (Fin 4 → Fin 32)).filter
      (fun u => Sep4 (fun r => A932 (u r)))).card = 24 * 26840 ∧
    piSep (codeDist A932) = 10065 / 16384 ∧
    1 / 27 * log2 (16384 / 6319) ≤ fourHashRate ∧
    (5090812 : ℝ) / 100000000 < 1 / 27 * log2 (16384 / 6319) := by
  have hπ : piSep (codeDist A932) = 10065 / 16384 := by
    rw [piSep_codeDist, ordered_sep_count]; norm_num
  refine ⟨A932_injective, countS_eq, by rw [ordered_sep_count], hπ, ?_, ?_⟩
  · have h := (lemma6 (ℓ := 9) (by norm_num) (codeDist A932) (codeDist_nonneg A932)
      (codeDist_sum (by norm_num) A932)).2
    rw [hπ] at h
    convert h using 2 <;> norm_num
  · -- `log₂(16384/6319) > 15374/11185 ≥ 27 · 0.05090812`
    have h : (15374 : ℝ) / 11185 < log2 (16384 / 6319) := by
      unfold log2
      have hl2 := Real.log_pos one_lt_two
      have hN : ((2 ^ 15374 * 6319 ^ 11185 : ℕ) : ℝ) < ((2 ^ (14 * 11185) : ℕ) : ℝ) :=
        Nat.cast_lt.mpr lower_pow
      have hlog := Real.log_lt_log (by positivity) hN
      push_cast at hlog
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_pow] at hlog
      rw [Real.log_div (by norm_num) (by norm_num), lt_div_iff₀ hl2]
      have h16 : Real.log 16384 = 14 * Real.log 2 := by
        rw [show (16384 : ℝ) = 2 ^ 14 by norm_num, Real.log_pow]; norm_num
      rw [h16]
      push_cast at hlog
      nlinarith
    have : (5090812 : ℝ) / 100000000 * 27 < 15374 / 11185 := by norm_num
    linarith

end InfoTheory.PaperProofs.PerfectHashingFourCapacity
