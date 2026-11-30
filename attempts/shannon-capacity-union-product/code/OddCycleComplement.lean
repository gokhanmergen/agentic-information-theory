import ShannonCapacityTwo

namespace BohmanHolzman

open InfoTheory InfoTheory.Known

/-- Coordinates of the binary construction, doubled at each stage. -/
private def Coord : ℕ → Type
  | 0 => Unit
  | n + 1 => Coord n × Bool

private instance coordFintype (n : ℕ) : Fintype (Coord n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Coord n × Bool))

private theorem card_coord (n : ℕ) : Fintype.card (Coord n) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Coord n × Bool) = 2 ^ (n + 1)
    rw [Fintype.card_prod, ih, Fintype.card_bool, pow_succ]

private def Pair := Bool × Bool

private def pairAt (p : Pair) (b : Bool) : Bool :=
  if b then p.2 else p.1

private def pairClass (p : Pair) : Bool :=
  decide (p.1 = p.2)

private def pairs {n : ℕ} (x : Coord (n + 1) → Bool) (i : Coord n) : Pair :=
  (x (i, false), x (i, true))

private def compress {n : ℕ} (x : Coord (n + 1) → Bool) (i : Coord n) : Bool :=
  pairClass (pairs x i)

private theorem pairAt_pairs {n : ℕ} (x : Coord (n + 1) → Bool) (i : Coord n) (b : Bool) :
    pairAt (pairs x i) b = x (i, b) := by
  cases b <;> rfl

/-- The move is positive on the coordinate selected by the equality bit of each pair. -/
private def move : (n : ℕ) → (Coord n → Bool) → Coord n → ℕ
  | 0, _, _ => 0
  | n + 1, x, (i, b) =>
    if b = compress x i then move n (compress x) i + 1 else 0

private theorem move_bound (n : ℕ) (x : Coord n → Bool) (i : Coord n) : move n x i ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨j, b⟩ := i
    show (if b = compress x j then move n (compress x) j + 1 else 0) ≤ n + 1
    split_ifs
    · exact Nat.succ_le_succ (ih _ _)
    · exact Nat.zero_le _

private theorem move_attains (n : ℕ) (x : Coord n → Bool) : ∃ i, move n x i = n := by
  induction n with
  | zero => exact ⟨(), rfl⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ := ih (compress x)
    exact ⟨(i, compress x i), by simp [move, hi]⟩

private def Consecutive (a b : ℕ) : Prop :=
  a + 1 = b ∨ b + 1 = a

private def Separates (u v : Bool) (a b : ℕ) : Prop :=
  (u ≠ v ∧ a = 0 ∧ b = 0) ∨ (u = v ∧ Consecutive a b)

private theorem same_class_diff_both (p q : Pair) (hc : pairClass p = pairClass q)
    (hn : p ≠ q) : ∀ b, pairAt p b ≠ pairAt q b := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  intro e
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    simp_all [pairClass, pairAt] <;> exact hn rfl

private theorem diff_class_agree_one (p q : Pair) (hc : pairClass p ≠ pairClass q) :
    ∃ b, pairAt p b = pairAt q b := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [pairClass, pairAt]

private theorem not_bit_ne (b : Bool) : (!b) ≠ b := by cases b <;> decide

private theorem distinct_bits_cover (a b c : Bool) (h : a ≠ b) : c = a ∨ c = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem move_separates (n : ℕ) (x y : Coord n → Bool) (hxy : x ≠ y) :
    ∃ i, Separates (x i) (y i) (move n x i) (move n y i) := by
  classical
  induction n with
  | zero =>
    have h : x () ≠ y () := by
      intro hv
      exact hxy (funext fun i => by cases i; exact hv)
    exact ⟨(), Or.inl ⟨h, rfl, rfl⟩⟩
  | succ n ih =>
    have hSame (j : Coord n) (hc : compress x j = compress y j)
        (hn : pairs x j ≠ pairs y j) :
        ∃ i, Separates (x i) (y i) (move (n + 1) x i) (move (n + 1) y i) := by
      let b := !(compress x j)
      have hb : b ≠ compress x j := not_bit_ne _
      have hv := same_class_diff_both (pairs x j) (pairs y j) hc hn b
      rw [pairAt_pairs, pairAt_pairs] at hv
      exact ⟨(j, b), Or.inl ⟨hv, by simp [move, hb], by simp [move, ← hc, hb]⟩⟩
    by_cases hz : compress x = compress y
    · have hp : ∃ j, pairs x j ≠ pairs y j := by
        by_contra! h
        apply hxy
        funext i
        obtain ⟨j, b⟩ := i
        simpa only [pairAt_pairs] using congrArg (fun p => pairAt p b) (h j)
      obtain ⟨j, hj⟩ := hp
      exact hSame j (congrFun hz j) hj
    · obtain ⟨j, hj⟩ := ih (compress x) (compress y) hz
      rcases hj with ⟨hClass, hx0, hy0⟩ | ⟨hClass, hStep⟩
      · obtain ⟨b, hb⟩ := diff_class_agree_one (pairs x j) (pairs y j) hClass
        rw [pairAt_pairs, pairAt_pairs] at hb
        refine ⟨(j, b), Or.inr ⟨hb, ?_⟩⟩
        have hxne := distinct_bits_cover (compress x j) (compress y j) b hClass
        rcases hxne with he | he
        · simp [move, he, hClass, hx0, Consecutive]
        · simp [move, he, hClass.symm, hy0, Consecutive]
      · by_cases hp : pairs x j = pairs y j
        · let b := compress x j
          have hb := congrArg (fun p => pairAt p b) hp
          rw [pairAt_pairs, pairAt_pairs] at hb
          refine ⟨(j, b), Or.inr ⟨hb, ?_⟩⟩
          rcases hStep with hs | hs
          · exact Or.inl (by simpa [move, b, ← hClass] using congrArg Nat.succ hs)
          · exact Or.inr (by simpa [move, b, ← hClass] using congrArg Nat.succ hs)
        · exact hSame j hClass hp

private abbrev CycleVertex (n : ℕ) := Fin (2 * n + 3)

private def cycleNat (n d : ℕ) : CycleVertex n := Fin.ofNat (2 * n + 3) d

private theorem cycleNat_add (n a b : ℕ) : cycleNat n (a + b) = cycleNat n a + cycleNat n b := by
  apply Fin.ext
  simp only [cycleNat, Fin.val_ofNat, Fin.val_add]
  exact Nat.add_mod a b (2 * n + 3)

@[simp] private theorem cycleNat_zero (n : ℕ) : cycleNat n 0 = 0 := rfl
@[simp] private theorem cycleNat_one (n : ℕ) : cycleNat n 1 = 1 := rfl
@[simp] private theorem cycleNat_two (n : ℕ) : cycleNat n 2 = 2 := rfl

private def encode (n : ℕ) (b : Bool) (d : ℕ) : CycleVertex n :=
  if b then cycleNat n d + 1 else -cycleNat n d

private def extra (n : ℕ) : CycleVertex n := cycleNat n (n + 2)

private theorem cycle_step {n : ℕ} (v : CycleVertex n) :
    (SimpleGraph.cycleGraph (2 * n + 3)).Adj v (v + 1) := by
  apply SimpleGraph.cycleGraph_adj'.2
  right
  have hOne : (1 : CycleVertex n).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  simpa only [add_sub_cancel_left] using hOne

private theorem encode_step (n : ℕ) (b : Bool) (a : ℕ) :
    (SimpleGraph.cycleGraph (2 * n + 3)).Adj (encode n b a) (encode n b (a + 1)) := by
  cases b
  · apply (SimpleGraph.adj_comm _ _ _).mp
    have h : encode n false (a + 1) + 1 = encode n false a := by
      simp [encode, cycleNat_add, add_assoc]
    rw [← h]
    exact cycle_step (encode n false (a + 1))
  · have h : encode n true a + 1 = encode n true (a + 1) := by
      simp [encode, cycleNat_add]
    rw [← h]
    exact cycle_step (encode n true a)

private theorem encode_separates (n : ℕ) (x y : Bool) (a b : ℕ) (h : Separates x y a b) :
    (SimpleGraph.cycleGraph (2 * n + 3)).Adj (encode n x a) (encode n y b) := by
  rcases h with ⟨hxy, rfl, rfl⟩ | ⟨rfl, h | h⟩
  · cases x <;> cases y <;> simp [encode] at hxy ⊢
    · simpa using cycle_step (n := n) 0
    · apply (SimpleGraph.adj_comm _ _ _).mp
      simpa using cycle_step (n := n) 0
  · rw [← h]
    exact encode_step n x a
  · rw [← h]
    exact (SimpleGraph.adj_comm _ _ _).mp (encode_step n x b)

private theorem encode_attains_near_extra (n : ℕ) (b : Bool) :
    (SimpleGraph.cycleGraph (2 * n + 3)).Adj (encode n b n) (extra n) := by
  cases b
  · have h : encode n false n = extra n + 1 := by
      simp only [encode, Bool.false_eq_true, ite_false, extra]
      apply neg_eq_iff_add_eq_zero.mpr
      have hN : n + (n + 2) + 1 = 2 * n + 3 := by omega
      have hZero : cycleNat n (2 * n + 3) = 0 := by
        apply Fin.ext
        simp [cycleNat]
      simpa only [cycleNat_add, cycleNat_one, add_assoc, hZero] using congrArg (cycleNat n) hN
    rw [h]
    exact (SimpleGraph.adj_comm _ _ _).mp (cycle_step (extra n))
  · have h : encode n true n + 1 = extra n := by
      change cycleNat n n + 1 + 1 = cycleNat n (n + 2)
      rw [← cycleNat_one n, ← cycleNat_add, ← cycleNat_add]
    rw [← h]
    exact cycle_step (encode n true n)

private def word (n : ℕ) (x : Option (Coord n → Bool)) (i : Coord n) : CycleVertex n :=
  match x with
  | none => extra n
  | some bits => encode n (bits i) (move n bits i)

private theorem code_separates (n : ℕ) (x y : Option (Coord n → Bool)) (hne : x ≠ y) :
    ∃ i, (SimpleGraph.cycleGraph (2 * n + 3)).Adj (word n x i) (word n y i) := by
  cases x with
  | none =>
    cases y with
    | none => exact (hne rfl).elim
    | some y =>
      obtain ⟨i, hi⟩ := move_attains n y
      exact ⟨i, (SimpleGraph.adj_comm _ _ _).mp (by
        simpa [word, hi] using encode_attains_near_extra n (y i))⟩
  | some x =>
    cases y with
    | none =>
      obtain ⟨i, hi⟩ := move_attains n x
      exact ⟨i, by simpa [word, hi] using encode_attains_near_extra n (x i)⟩
    | some y =>
      obtain ⟨i, hi⟩ := move_separates n x y (fun e => hne (congrArg some e))
      exact ⟨i, encode_separates n _ _ _ _ hi⟩

/-- The Bohman–Holzman code has one more word than the binary code at block length `2^n`. -/
theorem code_cardinality_bound (n : ℕ) :
    2 ^ (2 ^ n) + 1 ≤
      indepNumber (strongPower (SimpleGraph.cycleGraph (2 * n + 3))ᶜ (2 ^ n)) := by
  classical
  let G := SimpleGraph.cycleGraph (2 * n + 3)
  let e : Coord n ≃ Fin (2 ^ n) := Fintype.equivOfCardEq (by simpa using card_coord n)
  let send (x : Option (Coord n → Bool)) (i : Fin (2 ^ n)) : CycleVertex n :=
    word n x (e.symm i)
  have hSep (x y : Option (Coord n → Bool)) (hne : x ≠ y) :
      ∃ i, G.Adj (send x i) (send y i) := by
    obtain ⟨i, hi⟩ := code_separates n x y hne
    exact ⟨e i, by simpa only [send, Equiv.symm_apply_apply] using hi⟩
  have hInjective : Function.Injective send := by
    intro x y h
    by_contra hne
    obtain ⟨i, hi⟩ := hSep x y hne
    exact hi.ne (congrFun h i)
  let S := (Finset.univ : Finset (Option (Coord n → Bool))).image send
  have hCard : S.card = 2 ^ (2 ^ n) + 1 := by
    rw [show S.card = Fintype.card (Option (Coord n → Bool)) by
      simp only [S, Finset.card_image_of_injective _ hInjective, Finset.card_univ]]
    rw [Fintype.card_option, Fintype.card_fun, Fintype.card_bool, card_coord]
  rw [← hCard]
  apply card_le_indepNumber
  intro x hx y hy hadj
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨i, hi⟩ := hSep a b (fun he => hadj.1 (congrArg send he))
  rcases hadj.2 i with he | he
  · exact hi.ne he
  · exact ((SimpleGraph.compl_adj G _ _).1 he).2 hi

private theorem capacity_gt_two_of_code {A : Type*} [Fintype A] (G : SimpleGraph A)
    {k : ℕ} (hk : 0 < k) (h : 2 ^ k + 1 ≤ indepNumber (strongPower G k)) :
    2 < shannonCapacity G := by
  have hNat : (2 : ℕ) ^ k < indepNumber (strongPower G k) := Nat.lt_of_succ_le h
  have hReal : (2 : ℝ) ^ k < (indepNumber (strongPower G k) : ℝ) := by
    exact_mod_cast hNat
  have hRoot : 2 < (indepNumber (strongPower G k) : ℝ) ^ ((1 : ℝ) / k) := by
    calc
      _ = ((2 : ℝ) ^ k) ^ ((1 : ℝ) / k) := by
        rw [one_div, Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 2) hk.ne']
      _ < _ := Real.rpow_lt_rpow (by positivity) hReal (by positivity)
  exact hRoot.trans_le (indepNumber_strongPower_rpow_le_shannonCapacity G hk)

private theorem strict_capacity_at_odd_cycle (n : ℕ) :
    2 < shannonCapacity (SimpleGraph.cycleGraph (2 * n + 3))ᶜ :=
  capacity_gt_two_of_code _ (pow_pos (by decide : 0 < (2 : ℕ)) n) (code_cardinality_bound n)

/-- Corollary 2 of Bohman and Holzman, in the catalog's definitions. -/
theorem odd_cycle_complement_bound : ShannonCapacityTwo.OddCycleComplementBound := by
  intro m hm hOdd
  obtain ⟨k, hk⟩ := hOdd
  let n := k - 1
  have hForm : m = 2 * n + 3 := by dsimp [n]; omega
  rw [hForm]
  exact strict_capacity_at_odd_cycle n

theorem capacity_le_two_iff_bipartite_compl {A : Type*} [Fintype A] (G : SimpleGraph A) :
    shannonCapacity G ≤ 2 ↔ Gᶜ.IsBipartite :=
  ShannonCapacityTwo.capacity_le_two_iff_bipartite_compl odd_cycle_complement_bound G

theorem union_bound_at_two (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (hG : shannonCapacity G ≤ 2) (hH : shannonCapacity H ≤ 2) :
    shannonCapacity (disjointUnionGraph G H) ≤ 4 :=
  ShannonCapacityTwo.union_bound_at_two odd_cycle_complement_bound m n G H hG hH

variable {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]

theorem union_capacity_of_capacity_le_two (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : shannonCapacity G ≤ 2) :
    shannonCapacity (disjointUnionGraph G H) = shannonCapacity G + shannonCapacity H :=
  ShannonCapacityTwo.union_capacity_of_capacity_le_two odd_cycle_complement_bound G H hG

omit [Nonempty W] in
theorem product_capacity_of_capacity_le_two (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : shannonCapacity G ≤ 2) :
    shannonCapacity (strongProd G H) = shannonCapacity G * shannonCapacity H :=
  ShannonCapacityTwo.product_capacity_of_capacity_le_two odd_cycle_complement_bound G H hG

end BohmanHolzman

#print axioms BohmanHolzman.code_cardinality_bound
#print axioms BohmanHolzman.odd_cycle_complement_bound
#print axioms BohmanHolzman.union_bound_at_two
#print axioms BohmanHolzman.union_capacity_of_capacity_le_two
#print axioms BohmanHolzman.product_capacity_of_capacity_le_two
#print axioms BohmanHolzman.capacity_le_two_iff_bipartite_compl
