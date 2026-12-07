import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.Capacity

/-! Disjoint-union lower bound with an independent alphabet.

The tag-and-payload argument is adapted from the capacity-two construction
in the earlier `ShannonCapacityTwo.lean` attempt.
-/

namespace InfoTheory.PaperProofs.ShannonUnionProductAntiflag

open InfoTheory.Known

variable {V W : Type*} [Fintype V] [Fintype W]

private theorem sum_capacity_pattern_weights {A : Type*} [Fintype A] [DecidableEq A] (b : ℝ) (k : ℕ) :
    (∑ a : Fin k → A ⊕ Unit, b ^ Fintype.card {i : Fin k // a i = Sum.inr ()}) =
      ((Fintype.card A : ℝ) + b) ^ k := by
  classical
  let weight : A ⊕ Unit → ℝ := Sum.elim (fun _ => 1) (fun _ => b)
  have hEach (a : Fin k → A ⊕ Unit) :
      b ^ Fintype.card {i : Fin k // a i = Sum.inr ()} = ∏ i, weight (a i) := by
    rw [Fintype.card_subtype, ← Finset.prod_const, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    cases a i <;> simp [weight]
  simp_rw [hEach]
  have h := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset (A ⊕ Unit)))
    (fun _ a => weight a)
  rw [Fintype.piFinset_univ] at h
  simpa [Fintype.sum_sum_type, weight] using h.symm

private theorem union_power_lower_sum (G : SimpleGraph V) (H : SimpleGraph W)
    [Nonempty V] [DecidableEq V]
    (S : Finset V) (hS : IsIndepSet G S) (k : ℕ) :
    (∑ a : Fin k → S ⊕ Unit,
      indepNumber (strongPower H (Fintype.card {i : Fin k // a i = Sum.inr ()}))) ≤
      indepNumber (strongPower (disjointUnionGraph G H) k) := by
  classical
  let Tags := Fin k → S ⊕ Unit
  let J (a : Tags) := {i : Fin k // a i = Sum.inr ()}
  let slots (a : Tags) : J a ≃ Fin (Fintype.card (J a)) := Fintype.equivFin (J a)
  let Payload (a : Tags) := Fin (Fintype.card (J a)) → W
  let left (a : Tags) (i : Fin k) : V :=
    Sum.elim Subtype.val (fun _ => Classical.choice ‹Nonempty V›) (a i)
  let word (a : Tags) (w : Payload a) (i : Fin k) : V ⊕ W :=
    if hi : a i = Sum.inr () then Sum.inr (w (slots a ⟨i, hi⟩))
    else Sum.inl (left a i)
  have hLeft (a : Tags) (w : Payload a) (i : Fin k) (v : S) (hi : a i = Sum.inl v) :
      word a w i = Sum.inl v.val := by simp [word, left, hi]
  have hRight (a : Tags) (w : Payload a) (i : Fin k) (hi : a i = Sum.inr ()) :
      word a w i = Sum.inr (w (slots a ⟨i, hi⟩)) := by simp [word, hi]
  have hAtSlot (a : Tags) (w : Payload a) (j : Fin (Fintype.card (J a))) :
      word a w ((slots a).symm j).val = Sum.inr (w j) := by
    simpa only [Subtype.coe_eta, Equiv.apply_symm_apply] using
      hRight a w ((slots a).symm j).val ((slots a).symm j).property
  have hSameTag (a b : Tags) (x : Payload a) (y : Payload b)
      (h : ∀ i, word a x i = word b y i ∨ (disjointUnionGraph G H).Adj (word a x i) (word b y i)) :
      a = b := by
    funext i
    have hi := h i
    cases ha : a i with
    | inl u =>
      rw [hLeft a x i u ha] at hi
      cases hb : b i with
      | inl v =>
        rw [hLeft b y i v hb] at hi
        rcases hi with he | had
        · simpa using Subtype.ext (Sum.inl.inj he)
        · exact (hS _ u.property _ v.property had).elim
      | inr v =>
        cases v
        rw [hRight b y i hb] at hi
        simp [disjointUnionGraph] at hi
    | inr u =>
      cases u
      rw [hRight a x i ha] at hi
      cases hb : b i with
      | inl v =>
        rw [hLeft b y i v hb] at hi
        simp [disjointUnionGraph] at hi
      | inr v =>
        cases v
        rfl
  have hWitness (a : Tags) := exists_indepSet_card_eq_indepNumber
    (strongPower H (Fintype.card (J a)))
  choose code hCode hSize using hWitness
  let combined := (Finset.univ : Finset Tags).sigma code
  let build (p : Sigma Payload) : Fin k → V ⊕ W := word p.1 p.2
  have hBuild : Function.Injective build := by
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    have ht := hSameTag a b x y (fun i => Or.inl (congrFun he i))
    subst b
    have hp : x = y := by
      funext j
      have hp := congrFun he ((slots a).symm j).val
      change word a x ((slots a).symm j).val = word a y ((slots a).symm j).val at hp
      rw [hAtSlot, hAtSlot] at hp
      exact Sum.inr.inj hp
    subst y
    rfl
  have hCard : combined.card = ∑ a : Tags, indepNumber (strongPower H (Fintype.card (J a))) := by
    simp [combined, Finset.card_sigma, hSize]
  change (∑ a : Tags, indepNumber (strongPower H (Fintype.card (J a)))) ≤ _
  rw [← hCard, ← Finset.card_image_of_injective _ hBuild]
  apply card_le_indepNumber
  intro u hu v hv hadj
  obtain ⟨⟨a,x⟩, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨⟨b,y⟩, hy, rfl⟩ := Finset.mem_image.mp hv
  have ht := hSameTag a b x y hadj.2
  subst b
  have hxy : x ≠ y := fun he => hadj.1 (congrArg (word a) he)
  apply hCode a _ (Finset.mem_sigma.mp hx).2 _ (Finset.mem_sigma.mp hy).2
  refine ⟨hxy, fun j => ?_⟩
  have hi := hadj.2 ((slots a).symm j).val
  change word a x ((slots a).symm j).val = word a y ((slots a).symm j).val ∨
    (disjointUnionGraph G H).Adj (word a x ((slots a).symm j).val)
      (word a y ((slots a).symm j).val) at hi
  rw [hAtSlot, hAtSlot] at hi
  simpa [disjointUnionGraph] using hi

private theorem repeated_power_le (H : SimpleGraph W) [Nonempty W] (m j : ℕ) :
    indepNumber (strongPower H m) ^ (j / m) ≤ indepNumber (strongPower H j) := by
  have hRepeat (t : ℕ) :
      indepNumber (strongPower H m) ^ t ≤ indepNumber (strongPower H (m * t)) := by
    induction t with
    | zero => simp [indepNumber_strongPower_zero]
    | succ t ht =>
      rw [pow_succ, Nat.mul_succ]
      exact (Nat.mul_le_mul_right _ ht).trans (indepNumber_strongPower_add_ge H _ _)
  have hRest : 1 ≤ indepNumber (strongPower H (j % m)) := one_le_indepNumber _
  calc
    _ ≤ indepNumber (strongPower H (m * (j / m))) := hRepeat _
    _ ≤ indepNumber (strongPower H (m * (j / m))) * indepNumber (strongPower H (j % m)) := by
      simpa using Nat.mul_le_mul_left (indepNumber (strongPower H (m * (j / m)))) hRest
    _ ≤ indepNumber (strongPower H (m * (j / m) + j % m)) :=
      indepNumber_strongPower_add_ge H _ _
    _ = _ := by rw [Nat.add_comm, Nat.mod_add_div]

/-- A maximum independent alphabet for the first factor contributes its cardinality to
the disjoint-union capacity. -/
theorem union_capacity_ge_indep_add (G : SimpleGraph V) (H : SimpleGraph W)
    [Nonempty V] [Nonempty W] :
    (indepNumber G : ℝ) + shannonCapacity H ≤ shannonCapacity (disjointUnionGraph G H) := by
  classical
  let B := shannonCapacity (disjointUnionGraph G H)
  have hB : 0 < B := zero_lt_one.trans_le (one_le_shannonCapacity _)
  suffices h : shannonCapacity H ≤ B - indepNumber G by linarith
  refine (shannonCapacity_le_iff H).2 fun m hm => ?_
  let c : ℝ := indepNumber (strongPower H m)
  let r : ℝ := c ^ ((1 : ℝ) / m)
  have hc : 1 ≤ c := by
    dsimp [c]
    exact_mod_cast one_le_indepNumber (strongPower H m)
  have hr : 1 ≤ r := by
    have hPow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hc
      (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    simpa [r] using hPow
  have hrPow : r ^ m = c := by
    change (c ^ ((1 : ℝ) / m)) ^ m = c
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (by linarith) hm.ne'
  have hRate (j : ℕ) : r ^ j ≤ c * (indepNumber (strongPower H j) : ℝ) := by
    have hd := Nat.mod_add_div j m
    have hl := Nat.mod_lt j hm
    have hLength : j ≤ m * (j / m + 1) := by rw [Nat.mul_succ]; omega
    calc
      _ ≤ r ^ (m * (j / m + 1)) := pow_le_pow_right₀ hr hLength
      _ = c * c ^ (j / m) := by rw [pow_mul, hrPow, pow_succ, mul_comm]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        dsimp [c]
        exact_mod_cast repeated_power_le H m j
  obtain ⟨S, hS, hSc⟩ := exists_indepSet_card_eq_indepNumber G
  have hPower (k : ℕ) : ((indepNumber G : ℝ) + r) ^ k ≤ c * B ^ k := by
    calc
      _ = ∑ a : Fin k → S ⊕ Unit, r ^ Fintype.card {i : Fin k // a i = Sum.inr ()} := by
        symm
        simpa [hSc] using sum_capacity_pattern_weights (A := S) r k
      _ ≤ ∑ a : Fin k → S ⊕ Unit,
          c * (indepNumber (strongPower H (Fintype.card {i : Fin k // a i = Sum.inr ()})) : ℝ) :=
        Finset.sum_le_sum (fun _ _ => hRate _)
      _ ≤ c * (indepNumber (strongPower (disjointUnionGraph G H) k) : ℝ) := by
        rw [← Finset.mul_sum, ← Nat.cast_sum]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast union_power_lower_sum G H S hS k)
          (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (indep_power_le_capacity_pow _ _) (by linarith)
  change r ≤ B - indepNumber G
  by_contra! hTooLarge
  have hRatio : 1 < ((indepNumber G : ℝ) + r) / B := (lt_div_iff₀ hB).2 (by linarith)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt c hRatio
  rw [div_pow] at hk
  exact (not_lt_of_ge ((div_le_iff₀ (pow_pos hB k)).2 (hPower k))) hk


end InfoTheory.PaperProofs.ShannonUnionProductAntiflag
