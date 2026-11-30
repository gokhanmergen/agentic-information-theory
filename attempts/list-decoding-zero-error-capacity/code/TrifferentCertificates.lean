import InfoTheory.Problems.ListDecodingZeroErrorCapacity

open scoped BigOperators

namespace TrifferentCertificates

open InfoTheory InfoTheory.Problems.ListDecodingZeroErrorCapacity

/-- Inputs in the code that can produce the given output on the 3/2-channel. -/
def possibleInputs {n : ℕ} (C : Finset (Fin n → Fin 3)) (output : Fin n → Fin 3) :
    Finset (Fin n → Fin 3) :=
  C.filter (fun input => ∀ i, input i ≠ output i)

private theorem exists_omitted_symbol (a b c : Fin 3)
    (h : ¬ (a ≠ b ∧ b ≠ c ∧ a ≠ c)) : ∃ d, a ≠ d ∧ b ≠ d ∧ c ≠ d := by
  revert a b c
  decide

private theorem distinct_symbols_exhaust (a b c d : Fin 3)
    (h : a ≠ b ∧ b ≠ c ∧ a ≠ c) : a = d ∨ b = d ∨ c = d := by
  revert a b c d
  decide

/-- Zero-error list size at most two is equivalent to the frozen trifference predicate. -/
theorem trifferent_iff_list_size_two {n : ℕ} {C : Finset (Fin n → Fin 3)} :
    IsTrifferentCode n C ↔ ∀ output, (possibleInputs C output).card ≤ 2 := by
  constructor
  · intro hC output
    by_contra! hcard
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hcard
    simp only [possibleInputs, Finset.mem_filter] at hx hy hz
    obtain ⟨i, hi⟩ := hC x hx.1 y hy.1 z hz.1 hxy hyz hxz
    rcases distinct_symbols_exhaust (x i) (y i) (z i) (output i) hi with h | h | h
    · exact hx.2 i h
    · exact hy.2 i h
    · exact hz.2 i h
  · intro h x hx y hy z hz hxy hyz hxz
    classical
    by_contra hbad
    choose output hout using fun i => exists_omitted_symbol (x i) (y i) (z i) (fun hi => hbad ⟨i, hi⟩)
    have hcard : 2 < (possibleInputs C output).card := Finset.two_lt_card_iff.mpr
      ⟨x, y, z, Finset.mem_filter.mpr ⟨hx, fun i => (hout i).1⟩,
        Finset.mem_filter.mpr ⟨hy, fun i => (hout i).2.1⟩,
        Finset.mem_filter.mpr ⟨hz, fun i => (hout i).2.2⟩, hxy, hxz, hyz⟩
    exact (Nat.not_lt_of_ge (h output)) hcard

private theorem card_possibleOutputs {n : ℕ} (input : Fin n → Fin 3) :
    (Finset.univ.filter (fun output : Fin n → Fin 3 => ∀ i, input i ≠ output i)).card = 2 ^ n := by
  let e : {output : Fin n → Fin 3 // ∀ i, input i ≠ output i} ≃
      (∀ i, {symbol : Fin 3 // input i ≠ symbol}) :=
    { toFun := fun output i => ⟨output.val i, output.property i⟩
      invFun := fun symbols => ⟨fun i => (symbols i).val, fun i => (symbols i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h (symbol : Fin 3) : Fintype.card {a : Fin 3 // symbol ≠ a} = 2 := by
    revert symbol
    decide
  have hc := Fintype.card_congr e
  simp only [Fintype.card_pi, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hc
  have hsub := Fintype.card_of_subtype
    (s := Finset.univ.filter (fun output : Fin n → Fin 3 => ∀ i, input i ≠ output i))
    (p := fun output : Fin n → Fin 3 => ∀ i, input i ≠ output i)
    (by simp)
  exact hsub ▸ hc

/-- Counting input/output incidences gives Elias's finite-length bound. -/
theorem trifferent_card_bound {n : ℕ} {C : Finset (Fin n → Fin 3)}
    (hC : IsTrifferentCode n C) : 2 ^ n * C.card ≤ 2 * 3 ^ n := by
  have hlist := trifferent_iff_list_size_two.mp hC
  calc
    2 ^ n * C.card =
        ∑ input ∈ C, ∑ output : Fin n → Fin 3, if ∀ i, input i ≠ output i then (1 : ℕ) else 0 := by
      simp only [Finset.sum_boole, card_possibleOutputs, Finset.sum_const, smul_eq_mul]
      exact mul_comm _ _
    _ = ∑ output : Fin n → Fin 3, ∑ input ∈ C, if ∀ i, input i ≠ output i then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = ∑ output : Fin n → Fin 3, (possibleInputs C output).card := by
      apply Finset.sum_congr rfl
      intro output _
      rw [possibleInputs, ← Finset.sum_filter]
      simp
    _ ≤ ∑ _output : Fin n → Fin 3, 2 := Finset.sum_le_sum fun output _ => hlist output
    _ = 2 * 3 ^ n := by simp [mul_comm]

private def digit (word position : ℕ) : ℕ := (word / 3 ^ position) % 3

/-- Ternary digits, in increasing order of place value. -/
def wordOfNat (n k : ℕ) (i : Fin n) : Fin 3 :=
  ⟨digit k i.val, Nat.mod_lt _ (by decide)⟩

private def codeOfList (n : ℕ) (words : List ℕ) : Finset (Fin n → Fin 3) :=
  (words.map (wordOfNat n)).toFinset

private def separatesAt (x y z i : ℕ) : Bool :=
  decide (digit x i ≠ digit y i ∧ digit y i ≠ digit z i ∧ digit x i ≠ digit z i)

private def checkCode (n : ℕ) (words : List ℕ) : Bool :=
  words.all fun x => words.all fun y => words.all fun z =>
    if x = y ∨ y = z ∨ x = z then true else (List.range n).any (separatesAt x y z)

private theorem checkedCode_isTrifferent {n : ℕ} {words : List ℕ}
    (h : checkCode n words = true) : IsTrifferentCode n (codeOfList n words) := by
  intro x hx y hy z hz hxy hyz hxz
  simp only [codeOfList, List.mem_toFinset, List.mem_map] at hx hy hz
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  obtain ⟨c, hc, rfl⟩ := hz
  have hab : a ≠ b := fun hab => hxy (congrArg (wordOfNat n) hab)
  have hbc : b ≠ c := fun hbc => hyz (congrArg (wordOfNat n) hbc)
  have hac : a ≠ c := fun hac => hxz (congrArg (wordOfNat n) hac)
  have hcheck := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h _ ha) _ hb) _ hc
  simp only [hab, hbc, hac, or_self, ite_false] at hcheck
  obtain ⟨i, hi, hsep⟩ := List.any_eq_true.mp hcheck
  refine ⟨⟨i, List.mem_range.mp hi⟩, ?_⟩
  simp only [separatesAt, decide_eq_true_eq] at hsep
  exact ⟨fun e => hsep.1 (congrArg Fin.val e), fun e => hsep.2.1 (congrArg Fin.val e),
    fun e => hsep.2.2 (congrArg Fin.val e)⟩

private theorem length_four_witness :
    ∃ C : Finset (Fin 4 → Fin 3), IsTrifferentCode 4 C ∧ C.card = 9 :=
  ⟨codeOfList 4 [0, 13, 26, 32, 42, 46, 61, 65, 75],
    checkedCode_isTrifferent (by decide +kernel), by decide +kernel⟩

private theorem card_avoiding_head_le_six {C : Finset (Fin 4 → Fin 3)}
    (hC : IsTrifferentCode 4 C) (symbol : Fin 3) :
    (C.filter (fun x => x 0 ≠ symbol)).card ≤ 6 := by
  let A := C.filter (fun x => x 0 ≠ symbol)
  change A.card ≤ 6
  by_contra! hlarge
  have sep {x y z : Fin 4 → Fin 3} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
      (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
      ∃ j : Fin 3, x j.succ ≠ y j.succ ∧ y j.succ ≠ z j.succ ∧ x j.succ ≠ z j.succ := by
    simp only [A, Finset.mem_filter] at hx hy hz
    obtain ⟨i, hi⟩ := hC x hx.1 y hy.1 z hz.1 hxy hyz hxz
    cases i using Fin.cases with
    | zero =>
      rcases distinct_symbols_exhaust (x 0) (y 0) (z 0) symbol hi with he | he | he
      · exact (hx.2 he).elim
      · exact (hy.2 he).elim
      · exact (hz.2 he).elim
    | succ j => exact ⟨j, hi⟩
  have hinj : Set.InjOn Fin.tail (A : Set (Fin 4 → Fin 3)) := by
    intro x hx y hy he
    by_contra hxy
    have hremain : 0 < ((A.erase x).erase y).card := by
      have h₁ := Finset.pred_card_le_card_erase (s := A) (a := x)
      have h₂ := Finset.pred_card_le_card_erase (s := A.erase x) (a := y)
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hremain
    obtain ⟨hzy, hzx, hz⟩ := by simpa only [Finset.mem_erase] using hz
    obtain ⟨j, hj, _, _⟩ := sep hx hy hz hxy hzy.symm hzx.symm
    exact hj (congrFun he j)
  have htail : IsTrifferentCode 3 (A.image Fin.tail) := by
    intro x hx y hy z hz hxy hyz hxz
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
    exact sep hx' hy' hz' (fun h => hxy (congrArg Fin.tail h))
      (fun h => hyz (congrArg Fin.tail h)) (fun h => hxz (congrArg Fin.tail h))
  have hsize : 8 * (A.image Fin.tail).card ≤ 54 := trifferent_card_bound htail
  rw [Finset.card_image_of_injOn hinj] at hsize
  omega

theorem length_four_exact :
    (∃ C : Finset (Fin 4 → Fin 3), IsTrifferentCode 4 C ∧ C.card = 9) ∧
      ∀ C : Finset (Fin 4 → Fin 3), IsTrifferentCode 4 C → C.card ≤ 9 := by
  refine ⟨length_four_witness, fun C hC => ?_⟩
  let avoid (a : Fin 3) := C.filter (fun x => x 0 ≠ a)
  let equal (a : Fin 3) := C.filter (fun x => x 0 = a)
  have hfib : ∑ a : Fin 3, (equal a).card = C.card :=
    (Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (x 0))).symm
  have hsplit (a : Fin 3) : (avoid a).card + (equal a).card = C.card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have hsum : (∑ a : Fin 3, (avoid a).card) + C.card = 3 * C.card := by
    rw [← hfib, ← Finset.sum_add_distrib]
    rw [hfib]
    simp only [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hbound : ∑ a : Fin 3, (avoid a).card ≤ 18 := calc
    _ ≤ ∑ _a : Fin 3, 6 := Finset.sum_le_sum fun a _ => card_avoiding_head_le_six hC a
    _ = 18 := by decide
  omega

theorem length_five_witness :
    ∃ C : Finset (Fin 5 → Fin 3), IsTrifferentCode 5 C ∧ C.card = 10 :=
  ⟨codeOfList 5 [0, 1, 41, 80, 98, 128, 140, 185, 197, 227],
    checkedCode_isTrifferent (by decide +kernel), by decide +kernel⟩

theorem length_six_witness :
    ∃ C : Finset (Fin 6 → Fin 3), IsTrifferentCode 6 C ∧ C.card = 13 :=
  ⟨codeOfList 6 [0, 13, 26, 113, 231, 285, 385, 389, 399, 410, 545, 582, 694],
    checkedCode_isTrifferent (by decide +kernel), by decide +kernel⟩

theorem length_seven_witness :
    ∃ C : Finset (Fin 7 → Fin 3), IsTrifferentCode 7 C ∧ C.card = 16 :=
  ⟨codeOfList 7 [0, 13, 110, 277, 426, 458, 797, 885, 929, 1258,
    1342, 1455, 1804, 1841, 1934, 2004], checkedCode_isTrifferent (by decide +kernel), by decide +kernel⟩

theorem length_eight_witness :
    ∃ C : Finset (Fin 8 → Fin 3), IsTrifferentCode 8 C ∧ C.card = 20 :=
  ⟨codeOfList 8 [0, 13, 110, 1006, 1202, 2047, 2184, 2502, 2560, 3418,
    3539, 3760, 3821, 3849, 5074, 5087, 5181, 5261, 6094, 6293],
    checkedCode_isTrifferent (by decide +kernel), by decide +kernel⟩

theorem length_nine_witness :
    ∃ C : Finset (Fin 9 → Fin 3), IsTrifferentCode 9 C ∧ C.card = 27 :=
  ⟨codeOfList 9 [0, 121, 242, 3164, 3282, 3394, 6325, 6437, 6555, 7821, 7915,
    7955, 10256, 10347, 10378, 11230, 11315, 11352, 14886, 14926, 15020, 15863,
    15900, 15985, 18295, 18326, 18417], checkedCode_isTrifferent (by decide +kernel), by decide +kernel⟩

/-- The all-length rate supremum that previously appeared in the prose. -/
noncomputable def finiteRateSupremum : ℝ :=
  sSup {r : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ C : Finset (Fin n → Fin 3),
    C.Nonempty ∧ IsTrifferentCode n C ∧ r = log2 (C.card : ℝ) / n}

theorem finiteRateSupremum_eq : finiteRateSupremum = log2 3 := by
  have hmem : log2 3 ∈ {r : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ C : Finset (Fin n → Fin 3),
      C.Nonempty ∧ IsTrifferentCode n C ∧ r = log2 (C.card : ℝ) / n} := by
    refine ⟨1, by decide, codeOfList 1 [0, 1, 2], by decide, checkedCode_isTrifferent (by decide +kernel), ?_⟩
    have hcard : (codeOfList 1 [0, 1, 2]).card = 3 := by decide
    simp [hcard]
  have hub : ∀ r ∈ {r : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ C : Finset (Fin n → Fin 3),
      C.Nonempty ∧ IsTrifferentCode n C ∧ r = log2 (C.card : ℝ) / n}, r ≤ log2 3 := by
    rintro r ⟨n, hn, C, hC, _, rfl⟩
    have hsize : C.card ≤ 3 ^ n := by
      simpa [Fintype.card_fun] using Finset.card_le_univ C
    have hlog : Real.log (C.card : ℝ) ≤ Real.log ((3 : ℝ) ^ n) :=
      Real.log_le_log (by exact_mod_cast hC.card_pos) (by exact_mod_cast hsize)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.log_pow] at hlog
    unfold log2
    rw [div_le_iff₀ hn', mul_comm _ (n : ℝ), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)

#print axioms trifferent_iff_list_size_two
#print axioms trifferent_card_bound
#print axioms length_four_exact
#print axioms length_five_witness
#print axioms length_six_witness
#print axioms length_seven_witness
#print axioms length_eight_witness
#print axioms length_nine_witness
#print axioms finiteRateSupremum_eq

end TrifferentCertificates

