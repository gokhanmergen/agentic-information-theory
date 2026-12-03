import InfoTheory.Solutions.PerfectHashingFourCapacity

/-!
# `(b, 4)`-hash codes and Lemma 1 (Hansel) for every `b ≥ 4`

* `IsB4HashCode b n C`, `b4HashRate b` — `(b, 4)`-hash codes and `R_(b,4)` (a `limsup`, written as
  the `sInf` of eventual upper bounds, exactly as the catalog's `fourHashRate`); at `b = 4` they are
  the catalog objects by `rfl` (`isB4HashCode_four`, `b4HashRate_four`).
* `log2_le_avg_of_kraft_base` — `∑_v β^{-τ(v)} ≤ 1` implies `log₂|V| ≤ log₂ β · avg τ`.
* `lemma1` — Lemma 1 for every `b ≥ 4`: with a `(b-2)`-ary random symbol per coordinate,
  `((M-2)/M) log₂(M-2) ≤ log₂(b-2) ∑_i Pr_Z[x_i ≠ y_i ∧ Z_i ∉ {x_i, y_i}]`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.PerfectHashingFourCapacity

namespace InfoTheory.PaperProofs.PerfectHashingFourCapacity

/-- A `(b, 4)`-hash code of length `n` over `[b]`. -/
def IsB4HashCode (b n : ℕ) (C : Finset (Fin n → Fin b)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, ∀ w ∈ C,
    x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
    ∃ i : Fin n, x i ≠ y i ∧ x i ≠ z i ∧ x i ≠ w i ∧ y i ≠ z i ∧ y i ≠ w i ∧ z i ≠ w i

/-- `R_(b,4) = limsup_n (1/n) log₂ M_(b,4)(n)`, as the infimum of eventual upper bounds. -/
noncomputable def b4HashRate (b : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
    ∀ C : Finset (Fin n → Fin b), C.Nonempty → IsB4HashCode b n C →
      log2 (C.card : ℝ) / (n : ℝ) ≤ r }

theorem isB4HashCode_four : IsB4HashCode 4 = IsFourHashCode := rfl

theorem b4HashRate_four : b4HashRate 4 = fourHashRate := rfl

/-- Kraft-type Jensen bound with base `β > 1`. -/
lemma log2_le_avg_of_kraft_base {α : Type*} (V : Finset α) (hV : V.Nonempty) (τ : α → ℕ)
    {β : ℝ} (hβ : 1 < β) (hkraft : ∑ v ∈ V, (β ^ (τ v))⁻¹ ≤ 1) :
    log2 (V.card : ℝ) ≤ log2 β * ((∑ v ∈ V, (τ v : ℝ)) / (V.card : ℝ)) := by
  have hVpos : (0 : ℝ) < V.card := by exact_mod_cast hV.card_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hβ0 : 0 < β := by linarith
  set μ := (∑ v ∈ V, (τ v : ℝ)) / (V.card : ℝ)
  have hsum_diff : ∑ v ∈ V, (μ - (τ v : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp only [μ]
    field_simp [hVpos.ne']
    ring
  have hstep : ∀ v ∈ V, 1 + (μ - (τ v : ℝ)) * Real.log β ≤
      Real.exp (μ * Real.log β) * (β ^ (τ v))⁻¹ := by
    intro v _
    have h1 := Real.add_one_le_exp ((μ - (τ v : ℝ)) * Real.log β)
    have h2 : Real.exp ((μ - (τ v : ℝ)) * Real.log β) =
        Real.exp (μ * Real.log β) * (β ^ (τ v))⁻¹ := by
      rw [sub_mul, Real.exp_sub, div_eq_mul_inv]
      congr 1
      have hpow : Real.exp ((τ v : ℝ) * Real.log β) = β ^ (τ v) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
      rw [hpow]
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul,
    hsum_diff, zero_mul, add_zero, ← Finset.mul_sum] at hsum
  have hcard_le : (V.card : ℝ) ≤ Real.exp (μ * Real.log β) :=
    hsum.trans (mul_le_of_le_one_right (Real.exp_pos _).le hkraft)
  have hlog := Real.log_le_log hVpos hcard_le
  rw [Real.log_exp] at hlog
  unfold log2
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl2]
  linarith

/-- The number of symbols of `[b]` outside a pair `{a, c}` with `a ≠ c` is `b - 2`. -/
lemma card_filter_ne_ne {b : ℕ} {a c : Fin b} (hac : a ≠ c) :
    (Finset.univ.filter (fun s : Fin b => s ≠ a ∧ s ≠ c)).card = b - 2 := by
  classical
  have h : Finset.univ.filter (fun s : Fin b => s ≠ a ∧ s ≠ c) = Finset.univ \ {a, c} := by
    ext s; simp [not_or]
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_pair hac]

/-- **Lemma 1 (Hansel covering lemma) for every `b ≥ 4`.** For distinct codewords `x, y` of a
`(b, 4)`-hash code with `M = |C| ≥ 3`,
`((M-2)/M) log₂(M-2) ≤ log₂(b-2) ∑_i Pr_{Z ~ Unif(C)}[x_i ≠ y_i ∧ Z_i ∉ {x_i, y_i}]`. -/
theorem lemma1 {b n : ℕ} (hb : 4 ≤ b) {C : Finset (Fin n → Fin b)} (hC : IsB4HashCode b n C)
    (hcard : 3 ≤ C.card) {x y : Fin n → Fin b} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    ((C.card - 2 : ℝ) / C.card) * log2 (C.card - 2 : ℝ) ≤
      log2 ((b : ℝ) - 2) * ∑ i : Fin n,
        if x i ≠ y i then
          ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card
        else 0 := by
  classical
  set V := (C.erase x).erase y with hVdef
  have hy' : y ∈ C.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
  have hVcard : V.card = C.card - 2 := by
    have h1 : V.card = (C.erase x).card - 1 := Finset.card_erase_of_mem hy'
    have h2 : (C.erase x).card = C.card - 1 := Finset.card_erase_of_mem hx
    omega
  have hVne : V.Nonempty := Finset.card_pos.1 (by omega)
  -- the alphabet of the random symbol at coordinate `i`
  set allowed : Fin n → Finset (Fin b) := fun i =>
    if x i ≠ y i then Finset.univ.filter (fun s => s ≠ x i ∧ s ≠ y i) else Finset.univ
    with hallowed
  set Ω := Fintype.piFinset allowed with hΩ
  set cond : (Fin n → Fin b) → Fin n → Prop := fun v i => x i ≠ y i ∧ v i ≠ x i ∧ v i ≠ y i
    with hcond
  set S : (Fin n → Fin b) → Finset (Fin n → Fin b) := fun ρ =>
    V.filter (fun v => ∀ i, cond v i → v i = ρ i) with hSdef
  have hS_le : ∀ ρ, (S ρ).card ≤ 1 := by
    intro ρ
    refine Finset.card_le_one.2 fun u hu v hv => ?_
    by_contra huv
    simp only [hSdef, Finset.mem_filter, hVdef, Finset.mem_erase] at hu hv
    obtain ⟨i, h1, h2, h3, h4, h5, h6⟩ :=
      hC x hx y hy u hu.1.2.2 v hv.1.2.2 hxy hu.1.2.1.symm hv.1.2.1.symm hu.1.1.symm hv.1.1.symm huv
    have hu' := hu.2 i ⟨h1, h2.symm, h4.symm⟩
    have hv' := hv.2 i ⟨h1, h3.symm, h5.symm⟩
    exact h6 (hu'.trans hv'.symm)
  set τ : (Fin n → Fin b) → ℕ := fun v => (Finset.univ.filter (cond v)).card with hτ
  have hb2 : (2 : ℕ) ≤ b - 2 := by omega
  have hallowed_card : ∀ i, (allowed i).card = if x i ≠ y i then b - 2 else b := by
    intro i
    simp only [hallowed]
    split_ifs with h
    · exact card_filter_ne_ne h
    · simp
  have hcount_v : ∀ v ∈ V,
      (Ω.filter (fun ρ => v ∈ S ρ)).card * (b - 2) ^ (τ v) = Ω.card := by
    intro v hv
    set allowed' : Fin n → Finset (Fin b) := fun i =>
      if cond v i then {v i} else allowed i with hallowed'
    have hfilter : Ω.filter (fun ρ => v ∈ S ρ) = Fintype.piFinset allowed' := by
      ext ρ
      simp only [hΩ, Finset.mem_filter, Fintype.mem_piFinset, hSdef, hv, true_and, hallowed']
      constructor
      · rintro ⟨hρ, hcv⟩ i
        split_ifs with hc
        · exact Finset.mem_singleton.2 (hcv i hc).symm
        · exact hρ i
      · intro hρ
        refine ⟨fun i => ?_, fun i hc => ?_⟩
        · have := hρ i
          split_ifs at this with hc
          · rw [Finset.mem_singleton.1 this]
            simp only [hallowed, if_pos hc.1, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hc.2.1, hc.2.2⟩
          · exact this
        · have := hρ i
          rw [if_pos hc] at this
          exact (Finset.mem_singleton.1 this).symm
    rw [hfilter, hΩ, Fintype.card_piFinset, Fintype.card_piFinset]
    have hprod : (b - 2) ^ (τ v) = ∏ i : Fin n, (if cond v i then b - 2 else 1) := by
      rw [← Finset.prod_filter, Finset.prod_const]
    rw [hprod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hallowed']
    by_cases hc : cond v i
    · rw [if_pos hc, if_pos hc, Finset.card_singleton, one_mul, hallowed_card, if_pos hc.1]
    · rw [if_neg hc, if_neg hc, mul_one]
  have hΩpos : 0 < Ω.card := by
    rw [hΩ, Fintype.card_piFinset]
    refine Finset.prod_pos fun i _ => ?_
    rw [hallowed_card]; split_ifs <;> omega
  have hdouble : ∑ ρ ∈ Ω, (S ρ).card = ∑ v ∈ V, (Ω.filter (fun ρ => v ∈ S ρ)).card := by
    have h1 : ∀ ρ, (S ρ).card = ∑ v ∈ V, if v ∈ S ρ then 1 else 0 := by
      intro ρ
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext v
      simp only [Finset.mem_filter, hSdef]
      constructor
      · intro hv; exact ⟨hv.1, hv⟩
      · intro hv; exact hv.2
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
  have hsum_le : ∑ ρ ∈ Ω, (S ρ).card ≤ Ω.card := by
    calc ∑ ρ ∈ Ω, (S ρ).card ≤ ∑ _ρ ∈ Ω, 1 := Finset.sum_le_sum fun ρ _ => hS_le ρ
      _ = Ω.card := by simp
  have hβ : (1 : ℝ) < ((b - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < b - 2)
  have hkraft : ∑ v ∈ V, (((b - 2 : ℕ) : ℝ) ^ (τ v))⁻¹ ≤ 1 := by
    have hΩR : (0 : ℝ) < Ω.card := by exact_mod_cast hΩpos
    have hterm : ∀ v ∈ V, (((b - 2 : ℕ) : ℝ) ^ (τ v))⁻¹ =
        ((Ω.filter (fun ρ => v ∈ S ρ)).card : ℝ) / Ω.card := by
      intro v hv
      have hcv : ((Ω.filter (fun ρ => v ∈ S ρ)).card : ℝ) * ((b - 2 : ℕ) : ℝ) ^ (τ v) =
          Ω.card := by exact_mod_cast hcount_v v hv
      have hpow : ((b - 2 : ℕ) : ℝ) ^ (τ v) ≠ 0 := by positivity
      rw [eq_div_iff hΩR.ne', ← hcv]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_le_one hΩR]
    exact_mod_cast hdouble ▸ hsum_le
  have hmain := log2_le_avg_of_kraft_base V hVne τ hβ hkraft
  -- `∑_v τ(v) = ∑_i 1[x_i ≠ y_i] |{z ∈ C : z_i ∉ {x_i, y_i}}|`
  have hsum_tau : ∑ v ∈ V, (τ v : ℝ) = ∑ i : Fin n,
      if x i ≠ y i then ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) else 0 := by
    have hnat : ∑ v ∈ V, τ v = ∑ i : Fin n,
        if x i ≠ y i then (C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card else 0 := by
      have h1 : ∀ v ∈ V, τ v = ∑ i : Fin n, if cond v i then 1 else 0 := by
        intro v _; simp [hτ, Finset.sum_boole]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
      split_ifs with hi
      · congr 1
        ext z
        simp only [Finset.mem_filter, hVdef, Finset.mem_erase, hcond]
        constructor
        · rintro ⟨⟨_, _, hz⟩, _, h2, h3⟩; exact ⟨hz, h2, h3⟩
        · rintro ⟨hz, h2, h3⟩
          refine ⟨⟨fun he => h3 (by rw [he]), fun he => h2 (by rw [he]), hz⟩, hi, h2, h3⟩
      · rw [Finset.card_eq_zero]
        ext z; simp [hcond, hi]
    rw [show (∑ v ∈ V, (τ v : ℝ)) = ((∑ v ∈ V, τ v : ℕ) : ℝ) by push_cast; rfl, hnat]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast (show 0 < C.card by omega)
  have hVpos : (0 : ℝ) < V.card := by exact_mod_cast hVne.card_pos
  have hVcardR : (V.card : ℝ) = (C.card : ℝ) - 2 := by
    rw [hVcard]; exact Nat.cast_sub (by omega)
  have hb2R : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := Nat.cast_sub (by omega)
  rw [hsum_tau, hVcardR, hb2R] at hmain
  rw [hVcardR] at hVpos
  have hrhs : (∑ i : Fin n, if x i ≠ y i then
      ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card else 0) =
      (∑ i : Fin n, if x i ≠ y i then
        ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) else 0) / C.card := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [hrhs]
  set S := (∑ i : Fin n, if x i ≠ y i then
      ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) else 0) with hS
  set L := log2 ((b : ℝ) - 2) with hL
  set c : ℝ := (C.card : ℝ) with hc
  have hC2 : c - 2 ≠ 0 := hVpos.ne'
  have hc0 : c ≠ 0 := hCpos.ne'
  calc (c - 2) / c * log2 (c - 2) ≤ (c - 2) / c * (L * (S / (c - 2))) :=
        mul_le_mul_of_nonneg_left hmain (div_nonneg hVpos.le hCpos.le)
    _ = L * (S / c) := by field_simp

end InfoTheory.PaperProofs.PerfectHashingFourCapacity
