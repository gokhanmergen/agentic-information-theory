import InfoTheory.Known.CostConstrainedCoding

/-! # Random coding through a finite observation map -/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

private lemma sum_pi_prod_mul_single {γ : Type*} [Fintype γ] (Q : ProbDist γ)
    (M : ℕ) (m : Fin M) (f : γ → ℝ) :
    ∑ enc : Fin M → γ, (∏ k : Fin M, Q.pmf (enc k)) * f (enc m) =
      ∑ x : γ, Q.pmf x * f x := by
  classical
  let F : Fin M → γ → ℝ := fun k x => if k = m then Q.pmf x * f x else Q.pmf x
  have hfun : ∀ enc : Fin M → γ,
      (∏ k : Fin M, Q.pmf (enc k)) * f (enc m) = ∏ k : Fin M, F k (enc k) := by
    intro enc
    rw [← Finset.mul_prod_erase Finset.univ (fun k => Q.pmf (enc k)) (Finset.mem_univ m),
        ← Finset.mul_prod_erase Finset.univ (fun k => F k (enc k)) (Finset.mem_univ m)]
    have hrest : ∏ k ∈ Finset.univ.erase m, F k (enc k) =
        ∏ k ∈ Finset.univ.erase m, Q.pmf (enc k) :=
      Finset.prod_congr rfl fun k hk => by simp [F, (Finset.mem_erase.mp hk).1]
    rw [hrest]
    simp only [F, ↓reduceIte]
    ring
  simp_rw [hfun, ← Fintype.prod_sum F]
  rw [← Finset.mul_prod_erase Finset.univ (fun k => ∑ x : γ, F k x) (Finset.mem_univ m)]
  have hm : ∑ x : γ, F m x = ∑ x : γ, Q.pmf x * f x := by simp [F]
  have hrest : ∏ k ∈ Finset.univ.erase m, ∑ x : γ, F k x = 1 :=
    Finset.prod_eq_one fun k hk => by
      have hne : k ≠ m := (Finset.mem_erase.mp hk).1
      simp only [F, hne, ↓reduceIte]
      exact Q.sum_one
  rw [hm, hrest, mul_one]

private lemma sum_pi_prod_mul_pair {γ : Type*} [Fintype γ] (Q : ProbDist γ)
    (M : ℕ) (m m' : Fin M) (hm' : m' ≠ m) (f g : γ → ℝ) :
    ∑ enc : Fin M → γ, (∏ k : Fin M, Q.pmf (enc k)) * (f (enc m) * g (enc m')) =
      (∑ x : γ, Q.pmf x * f x) * (∑ x' : γ, Q.pmf x' * g x') := by
  classical
  let F : Fin M → γ → ℝ := fun k x =>
    if k = m then Q.pmf x * f x
    else if k = m' then Q.pmf x * g x
    else Q.pmf x
  have hm'_mem : m' ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hm', Finset.mem_univ m'⟩
  have hfun : ∀ enc : Fin M → γ,
      (∏ k : Fin M, Q.pmf (enc k)) * (f (enc m) * g (enc m')) = ∏ k : Fin M, F k (enc k) := by
    intro enc
    rw [← Finset.mul_prod_erase Finset.univ (fun k => Q.pmf (enc k)) (Finset.mem_univ m),
        ← Finset.mul_prod_erase (Finset.univ.erase m) (fun k => Q.pmf (enc k)) hm'_mem,
        ← Finset.mul_prod_erase Finset.univ (fun k => F k (enc k)) (Finset.mem_univ m),
        ← Finset.mul_prod_erase (Finset.univ.erase m) (fun k => F k (enc k)) hm'_mem]
    have hrest : ∏ k ∈ (Finset.univ.erase m).erase m', F k (enc k) =
        ∏ k ∈ (Finset.univ.erase m).erase m', Q.pmf (enc k) :=
      Finset.prod_congr rfl fun k hk => by
        have hk1 : k ≠ m' := (Finset.mem_erase.mp hk).1
        have hk2 : k ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [F, hk1, hk2]
    rw [hrest]
    simp only [F, hm', ↓reduceIte]
    ring
  simp_rw [hfun, ← Fintype.prod_sum F]
  rw [← Finset.mul_prod_erase Finset.univ (fun k => ∑ x : γ, F k x) (Finset.mem_univ m),
      ← Finset.mul_prod_erase (Finset.univ.erase m) (fun k => ∑ x : γ, F k x) hm'_mem]
  have hm_sum : ∑ x : γ, F m x = ∑ x : γ, Q.pmf x * f x := by simp [F]
  have hm'_sum : ∑ x : γ, F m' x = ∑ x : γ, Q.pmf x * g x := by simp [F, hm']
  have hrest : ∏ k ∈ (Finset.univ.erase m).erase m', ∑ x : γ, F k x = 1 :=
    Finset.prod_eq_one fun k hk => by
      have hk1 : k ≠ m' := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp only [F, hk2, hk1, ↓reduceIte]
      exact Q.sum_one
  rw [hm_sum, hm'_sum, hrest, mul_one]

private noncomputable def partitionDecoder {X Y Z : Type*} {K : ℕ} (hK : 0 < K)
    (test : X → Z → Prop) (f : Z → Y) (enc : Fin K → X) (y : Y) : Fin K := by
  classical
  exact if h : ∃! j, ∃ z, f z = y ∧ test (enc j) z then Classical.choose h else ⟨0, hK⟩

open Classical in
private theorem partition_error_indicator_le {X Y Z : Type*} {K : ℕ} (hK : 0 < K)
    (test : X → Z → Prop) (f : Z → Y) (enc : Fin K → X) (m : Fin K) (z : Z) :
    (if partitionDecoder hK test f enc (f z) ≠ m then (1 : ℝ) else 0) ≤
      (if ¬ test (enc m) z then 1 else 0) +
        ∑ j ∈ Finset.univ.erase m, if ∃ v, f v = f z ∧ test (enc j) v then 1 else 0 := by
  let good (j : Fin K) := ∃ v, f v = f z ∧ test (enc j) v
  have hn : 0 ≤ ∑ j ∈ Finset.univ.erase m, if good j then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  change _ ≤ (if ¬ test (enc m) z then 1 else 0) + ∑ j ∈ Finset.univ.erase m, if good j then 1 else 0
  by_cases herr : partitionDecoder hK test f enc (f z) ≠ m
  · by_cases ht : test (enc m) z
    · have hm : good m := ⟨z, rfl, ht⟩
      have hex : ∃ j, j ≠ m ∧ good j := by
        by_contra! hn'
        have hu : ∃! j, good j := ⟨m, hm, fun j hj => by by_contra hne; exact hn' j hne hj⟩
        have he : partitionDecoder hK test f enc (f z) = Classical.choose hu := by
          unfold partitionDecoder
          exact dite_eq_left hu
        exact herr (he.trans ((Classical.choose_spec hu).2 m hm |>.symm))
      obtain ⟨j, hj, hg⟩ := hex
      have hbound := Finset.single_le_sum (s := Finset.univ.erase m)
        (f := fun j => if good j then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
      simpa [herr, ht, hg] using hbound
    · simpa [herr, ht] using hn
  · rw [ite_eq_right herr]
    exact add_nonneg (by split_ifs <;> norm_num) hn

open Classical in
/-- Random coding for an observation with unreported tags. The decoder
accepts a message if at least one of its tagged candidates passes. -/
theorem exists_partition_codebook {X Y Z : Type*} [Fintype X] [Fintype Z] {K : ℕ} (hK : 0 < K)
    (P : ProbDist X) (W : X → ProbDist Z) (test : X → Z → Prop) (f : Z → Y)
    {α fail : ℝ}
    (hmiss : (∑ x, P.pmf x * ∑ z, if ¬test x z then (W x).pmf z else 0) ≤ α)
    (hfalse : ∀ y, (∑ x, if ∃ z, f z = y ∧ test x z then P.pmf x else 0) ≤ fail) :
    ∃ (enc : Fin K → X) (dec : Y → Fin K),
      (∑ m, ∑ z, if dec (f z) ≠ m then (W (enc m)).pmf z else 0) ≤
        (K : ℝ) * (α + (K - 1 : ℕ) * fail) := by
  classical
  let weight (b : Fin K → X) := ∏ j, P.pmf (b j)
  let dec (b : Fin K → X) := partitionDecoder hK test f b
  let bad (b : Fin K → X) (m : Fin K) := ∑ z, if dec b (f z) ≠ m then (W (b m)).pmf z else 0
  let miss (x : X) := ∑ z, if ¬test x z then (W x).pmf z else 0
  let score (y : Y) (x : X) := if ∃ z, f z = y ∧ test x z then (1 : ℝ) else 0
  let collision (b : Fin K → X) (m j : Fin K) := ∑ z, (W (b m)).pmf z * score (f z) (b j)
  have hw₀ (b) : 0 ≤ weight b := Finset.prod_nonneg fun j _ => P.nonneg _
  have hw₁ : (∑ b, weight b) = 1 := by
    dsimp [weight]
    rw [← Fintype.prod_sum (fun (_ : Fin K) x => P.pmf x)]
    simp [P.sum_one]
  have hpoint (b : Fin K → X) (m : Fin K) :
      bad b m ≤ miss (b m) + ∑ j ∈ Finset.univ.erase m, collision b m j := by
    have hr (z : Z) :
        (if dec b (f z) ≠ m then (W (b m)).pmf z else 0) ≤
          (if ¬test (b m) z then (W (b m)).pmf z else 0) +
            ∑ j ∈ Finset.univ.erase m, (W (b m)).pmf z * score (f z) (b j) := by
      have h := mul_le_mul_of_nonneg_left
        (partition_error_indicator_le hK test f b m z) ((W (b m)).nonneg z)
      simpa only [dec, score, mul_add, Finset.mul_sum, mul_ite, mul_one, mul_zero] using h
    unfold bad miss collision
    calc
      _ ≤ ∑ z, ((if ¬test (b m) z then (W (b m)).pmf z else 0) +
          ∑ j ∈ Finset.univ.erase m, (W (b m)).pmf z * score (f z) (b j)) :=
        Finset.sum_le_sum fun z _ => hr z
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ.erase m)]
  have hcol (m j : Fin K) (hj : j ≠ m) :
      (∑ b, weight b * collision b m j) ≤ fail := by
    simp only [collision, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hb (z : Z) :
        (∑ b, weight b * ((W (b m)).pmf z * score (f z) (b j))) ≤
          (∑ x, P.pmf x * (W x).pmf z) * fail := by
      change (∑ b : Fin K → X, (∏ i, P.pmf (b i)) *
        ((W (b m)).pmf z * score (f z) (b j))) ≤ _
      rw [sum_pi_prod_mul_pair P K m j hj (fun x => (W x).pmf z) (score (f z))]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) ((W x).nonneg _))
      simpa only [score, mul_ite, mul_one, mul_zero] using hfalse (f z)
    apply (Finset.sum_le_sum fun z _ => hb z).trans
    rw [← Finset.sum_mul, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ProbDist.sum_one, mul_one]
    rw [P.sum_one, one_mul]
  have heach (m : Fin K) : (∑ b, weight b * bad b m) ≤ α + (K - 1 : ℕ) * fail := by
    calc
      _ ≤ ∑ b, weight b * (miss (b m) + ∑ j ∈ Finset.univ.erase m, collision b m j) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hpoint b m) (hw₀ b)
      _ ≤ _ := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.erase m)]
        have hm : (∑ b, weight b * miss (b m)) ≤ α :=
          (sum_pi_prod_mul_single P K m miss).le.trans hmiss
        refine add_le_add hm ?_
        exact (Finset.sum_le_sum fun j hj => hcol m j (Finset.mem_erase.mp hj).1).trans_eq (by simp)
  have havg : (∑ b, weight b * ∑ m, bad b m) ≤ (K : ℝ) * (α + (K - 1 : ℕ) * fail) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun m _ => heach m).trans_eq (by simp [mul_add])
  obtain ⟨b, hb⟩ := Known.CostConstrainedCoding.exists_le_of_weighted_sum_le_cc weight (fun b => ∑ m, bad b m) _ hw₀ hw₁ havg
  exact ⟨b, dec b, hb⟩

open Classical in
/-- Expurgating a code with twice the requested message count. -/
theorem exists_partition_subcode {X Y Z : Type*} [Fintype Z] {K : ℕ} (hK : 0 < K)
    (W : X → ProbDist Z) (f : Z → Y) (enc : Fin (2 * K) → X) (dec : Y → Fin (2 * K))
    {ε : ℝ} (hε : 0 < ε)
    (herr : (∑ m, ∑ z, if dec (f z) ≠ m then (W (enc m)).pmf z else 0) ≤ K * ε) :
    ∃ (enc' : Fin K → X) (dec' : Y → Fin K), ∀ m,
      (∑ z, if dec' (f z) ≠ m then (W (enc' m)).pmf z else 0) ≤ ε := by
  classical
  let error (m : Fin (2 * K)) := ∑ z, if dec (f z) ≠ m then (W (enc m)).pmf z else 0
  let Good := Finset.univ.filter fun m => error m ≤ ε
  have hnon (m) : 0 ≤ error m := Finset.sum_nonneg fun z _ => by split_ifs <;> simp [(W (enc m)).nonneg]
  have hbad : (Goodᶜ.card : ℝ) ≤ K := by
    apply (mul_le_mul_iff_right₀ hε).mp
    calc
      _ ≤ ∑ m ∈ Goodᶜ, error m := by
        rw [mul_comm ε, ← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun m hm => by
          have he : ¬ error m ≤ ε := by simpa [Good] using hm
          exact (lt_of_not_ge he).le
      _ ≤ ∑ m, error m := Finset.sum_le_univ_sum_of_nonneg hnon
      _ ≤ _ := by simpa only [mul_comm ε] using herr
  have hg : K ≤ Good.card := by
    have ht : Good.card + Goodᶜ.card = 2 * K := by simp [Finset.card_add_card_compl]
    have hi : Goodᶜ.card ≤ K := by exact_mod_cast hbad
    omega
  let e (m : Fin K) := Good.orderEmbOfFin rfl (Fin.castLE hg m)
  have he (m : Fin K) : e m ∈ Good := Finset.orderEmbOfFin_mem Good rfl _
  have hinj : Function.Injective e := (Good.orderEmbOfFin rfl).injective.comp (Fin.castLE_injective _)
  let g (y : Y) : Fin K := if h : ∃ m, e m = dec y then Classical.choose h else ⟨0,hK⟩
  have hg' (y : Y) (m : Fin K) (h : dec y = e m) : g y = m := by
    have hex : ∃ j, e j = dec y := ⟨m, h.symm⟩
    have hc : g y = Classical.choose hex := dite_eq_left hex
    exact hc.trans (hinj ((Classical.choose_spec hex).trans h))
  refine ⟨enc ∘ e, g, fun m => ?_⟩
  apply _root_.le_trans _ (Finset.mem_filter.mp (he m)).2
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h : g (f z) ≠ m
  · have h' : dec (f z) ≠ e m := fun hh => h (hg' _ _ hh)
    simp [h, h', Function.comp_apply, error]
  · simp only [h, ite_false, Function.comp_apply]
    split_ifs <;> simp [(W (enc (e m))).nonneg]

run_cmd do
  for decl in [``exists_partition_codebook, ``exists_partition_subcode] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
