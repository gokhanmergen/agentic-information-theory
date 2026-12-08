import InfoTheory.Problems.MdsConjecture
import InfoTheory.Known.Certificates.MdsConjecture

/-!
# Bose's bound, MDS duality and puncturing for the frozen `IsLinearMDSCode`

All results are about the exact predicate `InfoTheory.IsLinearMDSCode` used by the frozen
`InfoTheory.Problems.MdsConjecture.Statement`.

* `bose_odd` (Bose 1947): over a field of odd order `q`, a linear `[n, 3, n - 2]` MDS code has
  `n ≤ q + 1` (no hyperovals in odd characteristic). The proof is the coding form of Bose's
  argument: at length `q + 2` every nonzero codeword with a zero has exactly two zeros
  (`tangent_free`), and the `q` codewords with `u a = u b = 1` cover each other coordinate
  exactly once, so `q = ∑ #zeros` is even.
* `dual_isLinearMDSCode`: the dual of an `[n, k]` MDS code is an `[n, n - k]` MDS code.
* `puncture_le`: an `[n, k]` MDS code punctures to an `[m, k]` MDS code for `k ≤ m ≤ n`.
* `qm1_odd`: over a field of odd order `q ≥ 3`, a linear `[n, q - 1]` MDS code has `n ≤ q + 1`.
* `statement_of_k_two_three_or_qm1_odd`: the conclusion of the frozen `Statement` holds for
  `k ∈ {2, 3}` (all `q`) and for `k = q - 1` (`q` odd).
* `statement_of_card_le_five`: the conclusion of the frozen `Statement` holds for every field of
  order `q ≤ 5`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.MdsBoseDuality

open InfoTheory InfoTheory.Known.Certificates.MdsConjecture

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem inj3 {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp_all

omit [Fintype F] in
theorem exists3 {n : ℕ} {V : Submodule F (Fin n → F)} (hdim : Module.finrank F V = 3)
    (hV : ∀ v ∈ V, v ≠ 0 → n - 3 + 1 ≤ (Finset.univ.filter (fun i : Fin n => v i ≠ 0)).card)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y z : F) :
    ∃ v ∈ V, v a = x ∧ v b = y ∧ v c = z := by
  obtain ⟨v, hv, h⟩ := restrict_surjective hdim hV ![a, b, c] (inj3 hab hac hbc) ![x, y, z]
  exact ⟨v, hv, by simpa using h 0, by simpa using h 1, by simpa using h 2⟩

omit [Fintype F] in
theorem uniq3 {n : ℕ} {V : Submodule F (Fin n → F)}
    (hV : ∀ v ∈ V, v ≠ 0 → n - 3 + 1 ≤ (Finset.univ.filter (fun i : Fin n => v i ≠ 0)).card)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {v w : Fin n → F}
    (hv : v ∈ V) (hw : w ∈ V) (ha : v a = w a) (hb : v b = w b) (hc : v c = w c) : v = w := by
  have := eq_zero_of_vanish hV (V.sub_mem hv hw) ![a, b, c] (inj3 hab hac hbc) (by
    intro i; fin_cases i <;> simp [ha, hb, hc])
  exact sub_eq_zero.mp this

omit [Fintype F] in
/-- In an `[n, 3, n-2]` code no nonzero codeword has three zeros. -/
theorem no_three_zeros {n : ℕ} {V : Submodule F (Fin n → F)}
    (hV : ∀ v ∈ V, v ≠ 0 → n - 3 + 1 ≤ (Finset.univ.filter (fun i : Fin n => v i ≠ 0)).card)
    (hn : 3 ≤ n) {v : Fin n → F} (hv : v ∈ V) (hne : v ≠ 0) {x y z : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hx : v x = 0) (hy : v y = 0) (hz : v z = 0) :
    False := by
  have h1 := hV v hv hne
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i => v i = 0)
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  have h3 : ({x, y, z} : Finset (Fin n)) ⊆ Finset.univ.filter (fun i => v i = 0) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp [hx, hy, hz]
  have h4 := Finset.card_le_card h3
  rw [Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩] at h4
  have h5 : (Finset.univ.filter (fun i : Fin n => v i ≠ 0)).card =
      (Finset.univ.filter (fun i : Fin n => ¬ v i = 0)).card := rfl
  omega

/-- **No tangents at length `q + 2`.** In an `[q+2, 3, q]` MDS code, a codeword with
one zero has a second zero. (Coding form of: through a point of a `(q+2)`-arc every line is a
secant.) -/
theorem tangent_free {n : ℕ} {V : Submodule F (Fin n → F)} (hdim : Module.finrank F V = 3)
    (hV : ∀ v ∈ V, v ≠ 0 → n - 3 + 1 ≤ (Finset.univ.filter (fun i : Fin n => v i ≠ 0)).card)
    (hn : n = Fintype.card F + 2) {v : Fin n → F} (hv : v ∈ V)
    {i : Fin n} (hi : v i = 0) : ∃ j, j ≠ i ∧ v j = 0 := by
  classical
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hn3 : 3 ≤ n := by omega
  obtain ⟨b, hbi⟩ : ∃ b : Fin n, b ≠ i := by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
  by_cases hvb : v b = 0
  · exact ⟨b, hbi, hvb⟩
  set J : Finset (Fin n) := Finset.univ \ {i, b} with hJdef
  have hJ : J.card = Fintype.card F := by
    rw [hJdef, Finset.card_univ_sdiff, Finset.card_pair hbi.symm, Fintype.card_fin]; omega
  have memJ : ∀ j, j ∈ J ↔ j ≠ i ∧ j ≠ b := by
    intro j; simp [hJdef, not_or]
  obtain ⟨c, hcJ⟩ : J.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hci, hcb⟩ := (memJ c).mp hcJ
  have hg : ∀ j : J, ∃ w ∈ V, w i = 0 ∧ w b = 1 ∧ w j = 0 := by
    intro j
    obtain ⟨hji, hjb⟩ := (memJ j).mp j.2
    exact exists3 hdim hV hbi.symm (Ne.symm hji) (Ne.symm hjb) 0 1 0
  choose g hgV hgi hgb hgj using hg
  have hgne : ∀ j, g j ≠ 0 := fun j h => by have := hgb j; rw [h] at this; simp at this
  let φ : J → F := fun j => g j c
  have hinj : Function.Injective φ := by
    intro j j' hjj
    have heq : g j = g j' := uniq3 hV hbi.symm (Ne.symm hci) (Ne.symm hcb) (hgV j) (hgV j')
      (by rw [hgi, hgi]) (by rw [hgb, hgb]) hjj
    by_contra hne'
    have hne'' : (j : Fin n) ≠ j' := fun h => hne' (Subtype.ext h)
    obtain ⟨hji, _⟩ := (memJ j).mp j.2
    obtain ⟨hj'i, _⟩ := (memJ j').mp j'.2
    exact no_three_zeros hV hn3 (hgV j) (hgne j) (Ne.symm hji) (Ne.symm hj'i) hne''
      (hgi j) (hgj j) (by rw [heq]; exact hgj j')
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, by simp [hJ]⟩
  set u : Fin n → F := (v b)⁻¹ • v with hu
  have huV : u ∈ V := V.smul_mem _ hv
  obtain ⟨j, hj⟩ := hbij.2 (u c)
  have hgu : g j = u := uniq3 hV hbi.symm (Ne.symm hci) (Ne.symm hcb) (hgV j) huV
    (by rw [hgi, hu, Pi.smul_apply, hi, smul_zero])
    (by rw [hgb, hu, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hvb]) hj
  refine ⟨j, ((memJ j).mp j.2).1, ?_⟩
  have h0 : u j = 0 := by rw [← hgu]; exact hgj j
  rw [hu, Pi.smul_apply, smul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hvb)

/-- **Bose's parity argument.** There is no `[q+2, 3, q]` MDS code over a field of odd order. -/
theorem no_hyperoval_odd {n : ℕ} {V : Submodule F (Fin n → F)}
    (hq : Fintype.card F % 2 = 1) (hdim : Module.finrank F V = 3)
    (hV : ∀ v ∈ V, v ≠ 0 → n - 3 + 1 ≤ (Finset.univ.filter (fun i : Fin n => v i ≠ 0)).card)
    (hn : n = Fintype.card F + 2) : False := by
  classical
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hn3 : 3 ≤ n := by omega
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  let W : Finset (Fin n → F) := Finset.univ.filter (fun u => u ∈ V ∧ u a = 1 ∧ u b = 1)
  have heven : ∀ u ∈ W, 2 ∣ (Finset.univ.filter (fun i => u i = 0)).card := by
    intro u hu
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨huV, hua, -⟩ := hu
    have hune : u ≠ 0 := fun h => by rw [h] at hua; simp at hua
    have hle : (Finset.univ.filter (fun i => u i = 0)).card ≤ 2 := by
      by_contra hlt
      push Not at hlt
      obtain ⟨x, y, z, hxy, hxz, hyz, hsub⟩ :
          ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({x, y, z} : Finset (Fin n)) ⊆
            Finset.univ.filter (fun i => u i = 0) := by
        obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (s := Finset.univ.filter
          (fun i => u i = 0)) (n := 3) (by omega)
        obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp htc
        exact ⟨x, y, z, hxy, hxz, hyz, hts⟩
      have mem : ∀ w ∈ ({x, y, z} : Finset (Fin n)), u w = 0 := fun w hw => by
        simpa using hsub hw
      exact no_three_zeros hV hn3 huV hune hxy hxz hyz (mem x (by simp)) (mem y (by simp))
        (mem z (by simp))
    by_cases h0 : (Finset.univ.filter (fun i => u i = 0)).card = 0
    · rw [h0]; exact dvd_zero 2
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have hi' : u i = 0 := by simpa using hi
      obtain ⟨j, hji, hj⟩ := tangent_free hdim hV hn huV hi'
      have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ.filter (fun i => u i = 0) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [hi', hj]
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hji)] at h2
      have : (Finset.univ.filter (fun i => u i = 0)).card = 2 := by omega
      rw [this]
  have hcount : ∀ j : Fin n,
      (W.filter (fun u => u j = 0)).card = if j = a ∨ j = b then 0 else 1 := by
    intro j
    split_ifs with hj
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hj with rfl | rfl
      · rw [hu.2.1]; exact one_ne_zero
      · rw [hu.2.2]; exact one_ne_zero
    · push Not at hj
      obtain ⟨u0, hu0V, hu0a, hu0b, hu0j⟩ :=
        exists3 hdim hV hab (Ne.symm hj.1) (Ne.symm hj.2) 1 1 0
      rw [Finset.card_eq_one]
      refine ⟨u0, ?_⟩
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨by simp [W, hu0V, hu0a, hu0b, hu0j], ?_⟩
      intro u hu
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact uniq3 hV hab (Ne.symm hj.1) (Ne.symm hj.2) hu.1.1 hu0V
        (by rw [hu.1.2.1, hu0a]) (by rw [hu.1.2.2, hu0b]) (by rw [hu.2, hu0j])
  have hsum : ∑ u ∈ W, (Finset.univ.filter (fun i => u i = 0)).card =
      ∑ j : Fin n, (W.filter (fun u => u j = 0)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have htot : ∑ j : Fin n, (if j = a ∨ j = b then 0 else 1) = n - 2 := by
    have h1 : ∑ j : Fin n, (if j = a ∨ j = b then 0 else 1) =
        (Finset.univ.filter (fun j : Fin n => ¬ (j = a ∨ j = b))).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp_all
    have h2 : Finset.univ.filter (fun j : Fin n => ¬ (j = a ∨ j = b)) =
        Finset.univ \ {a, b} := by
      ext j; simp
    rw [h1, h2, Finset.card_univ_sdiff, Finset.card_pair hab, Fintype.card_fin]
  have hdvd : 2 ∣ ∑ u ∈ W, (Finset.univ.filter (fun i => u i = 0)).card :=
    Finset.dvd_sum heven
  rw [hsum, Finset.sum_congr rfl (fun j _ => hcount j), htot] at hdvd
  omega

/-- **Bose (1947).** Over a field of odd order `q`, a linear `[n, 3, n-2]` MDS code has
`n ≤ q + 1`. -/
theorem bose_odd {n : ℕ} (hq : Fintype.card F % 2 = 1) (h : IsLinearMDSCode F n 3) :
    n ≤ Fintype.card F + 1 := by
  have hb := bush_bound (by norm_num) h
  by_contra hlt
  obtain ⟨V, hdim, hV⟩ := h
  exact no_hyperoval_odd hq hdim hV (by omega)

/-! ### Puncturing and duality -/

/-- **Puncturing.** An `[n+1, k]` MDS code with `k ≤ n` punctures to an `[n, k]` MDS code. -/
theorem puncture {n k : ℕ} (hkn : k ≤ n) (h : IsLinearMDSCode F (n + 1) k) :
    IsLinearMDSCode F n k := by
  classical
  obtain ⟨V, hdim, hV⟩ := h
  let f : V →ₗ[F] (Fin n → F) := (LinearMap.funLeft F F Fin.castSucc).comp V.subtype
  have hcnt : ∀ v : Fin (n + 1) → F,
      (Finset.univ.filter (fun i : Fin (n + 1) => v i ≠ 0)).card ≤
        (Finset.univ.filter (fun i : Fin n => v (Fin.castSucc i) ≠ 0)).card + 1 := by
    intro v
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    split_ifs <;> omega
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    by_contra hne
    have hw0 : (w : Fin (n + 1) → F) ≠ 0 := fun h => hne (Subtype.ext h)
    have h1 := hV w w.2 hw0
    have h2 := hcnt w
    have h3 : (Finset.univ.filter (fun i : Fin n => (w : Fin (n + 1) → F) (Fin.castSucc i) ≠ 0))
        = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _
      have := congrFun hw i
      simpa [f] using this
    rw [h3, Finset.card_empty] at h2
    omega
  refine ⟨LinearMap.range f, by rw [LinearMap.finrank_range_of_inj hinj, hdim], ?_⟩
  rintro _ ⟨w, rfl⟩ hne
  have hw0 : (w : Fin (n + 1) → F) ≠ 0 := by
    intro h; apply hne
    have : w = 0 := Subtype.ext h
    rw [this, map_zero]
  have h1 := hV w w.2 hw0
  have h2 := hcnt w
  have h3 : (Finset.univ.filter (fun i : Fin n => f w i ≠ 0)) =
      (Finset.univ.filter (fun i : Fin n => (w : Fin (n + 1) → F) (Fin.castSucc i) ≠ 0)) := rfl
  rw [h3]
  omega

/-- Iterated puncturing: an `[n, k]` MDS code yields an `[m, k]` MDS code for `k ≤ m ≤ n`. -/
theorem puncture_le {n m k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (h : IsLinearMDSCode F n k) :
    IsLinearMDSCode F m k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simpa using h
  | succ d ih => exact ih (by omega) (puncture (by omega) (by simpa [Nat.add_assoc] using h))

/-- **MDS duality.** The dual of a linear `[n, k, n-k+1]` MDS code is a linear
`[n, n-k, k+1]` MDS code (MacWilliams–Sloane, Ch. 11, Thm 2). -/
theorem dual_isLinearMDSCode {n k : ℕ} (hkn : k ≤ n) (h : IsLinearMDSCode F n k) :
    IsLinearMDSCode F n (n - k) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  obtain ⟨V, hdim, hV⟩ := h
  let e : Fin k → Fin (k + m) := Fin.castAdd m
  have he : Function.Injective e := Fin.castAdd_injective k m
  have hg : ∀ j : Fin k, ∃ v ∈ V, ∀ i, v (e i) = if i = j then 1 else 0 :=
    fun j => restrict_surjective hdim hV e he _
  choose g hgV hge using hg
  have hspan : ∀ v ∈ V, v = ∑ j, v (e j) • g j := by
    intro v hv
    have hmem : ∑ j, v (e j) • g j ∈ V := V.sum_mem (fun j _ => V.smul_mem _ (hgV j))
    have := eq_zero_of_vanish hV (V.sub_mem hv hmem) e he (fun i => by
      simp [Finset.sum_apply, hge])
    exact (sub_eq_zero.mp this)
  let L : (Fin (k + m) → F) →ₗ[F] (Fin k → F) :=
    { toFun := fun w j => ∑ i, g j i * w i
      map_add' := by
        intro w w'; ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c w; ext j; simp [Finset.mul_sum, mul_left_comm] }
  have hL : ∀ w j, L w j = ∑ i, g j i * w i := fun _ _ => rfl
  have hsurj : Function.Surjective L := by
    intro t
    refine ⟨Fin.append t 0, ?_⟩
    ext j
    rw [hL, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    have : ∀ i, g j (Fin.castAdd m i) = if j = i then 1 else 0 := by
      intro i; have := hge j i; simp only [e] at this; rw [this]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    simp [this]
  have hdual : ∀ w ∈ LinearMap.ker L, ∀ v ∈ V, ∑ i, v i * w i = 0 := by
    intro w hw v hv
    rw [LinearMap.mem_ker] at hw
    rw [hspan v hv]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := congrFun hw j
    rw [hL] at this
    simp only [Pi.zero_apply] at this
    simp only [mul_assoc, ← Finset.mul_sum, this, mul_zero]
  refine ⟨LinearMap.ker L, ?_, ?_⟩
  · have := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at this
    omega
  · intro w hw hne
    by_contra hlt
    push Not at hlt
    set S := Finset.univ.filter (fun i : Fin (k + m) => w i ≠ 0) with hS
    have hSk : S.card ≤ k := by omega
    obtain ⟨T, hST, hT⟩ := Finset.exists_superset_card_eq hSk (by simp)
    let f := T.orderEmbOfFin hT
    have hf : Function.Injective f := f.injective
    obtain ⟨i0, hi0⟩ : ∃ i0, w i0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have hi0T : i0 ∈ T := hST (by simp [hS, hi0])
    obtain ⟨j0, hj0⟩ : ∃ j0, f j0 = i0 := by
      have : i0 ∈ Set.range f := by
        rw [Finset.range_orderEmbOfFin]; exact hi0T
      exact this
    obtain ⟨v, hv, hvf⟩ := restrict_surjective hdim hV f hf (fun j => if j = j0 then 1 else 0)
    have h0 := hdual w hw v hv
    rw [Finset.sum_eq_single i0] at h0
    · rw [← hj0, hvf] at h0
      simp only [↓reduceIte, one_mul] at h0
      exact hi0 (hj0 ▸ h0)
    · intro i _ hii0
      by_cases hwi : w i = 0
      · rw [hwi, mul_zero]
      · have hiT : i ∈ T := hST (by simp [hS, hwi])
        obtain ⟨j, hj⟩ : ∃ j, f j = i := by
          have : i ∈ Set.range f := by
            rw [Finset.range_orderEmbOfFin]; exact hiT
          exact this
        have hjj0 : j ≠ j0 := by
          intro h; apply hii0; rw [← hj, ← hj0, h]
        rw [← hj, hvf]; simp [hjj0]
    · intro h; exact absurd (Finset.mem_univ i0) h

/-- Over a field of odd order `q ≥ 3`, a linear `[n, q-1, n-q+2]` MDS code has `n ≤ q + 1`
(dual of Bose's theorem). -/
theorem qm1_odd {n : ℕ} (hq : Fintype.card F % 2 = 1) (hq3 : 3 ≤ Fintype.card F)
    (h : IsLinearMDSCode F n (Fintype.card F - 1)) : n ≤ Fintype.card F + 1 := by
  by_contra hlt
  have hp := puncture_le (m := Fintype.card F + 2) (by omega) (by omega) h
  have hd := dual_isLinearMDSCode (by omega) hp
  have h3 : Fintype.card F + 2 - (Fintype.card F - 1) = 3 := by omega
  rw [h3] at hd
  have := bose_odd hq hd
  omega

/-! ### Consequences for the frozen `Statement` -/

/-- The conclusion of the frozen `Statement` holds for `k ∈ {2, 3}` over every field, and for
`k = q - 1` over every field of odd order `q`. -/
theorem statement_of_k_two_three_or_qm1_odd (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n k : ℕ) (hk2 : 2 ≤ k) (hkq : k ≤ Fintype.card F - 1)
    (hk : k = 2 ∨ k = 3 ∨ (k = Fintype.card F - 1 ∧ Fintype.card F % 2 = 1))
    (h : IsLinearMDSCode F n k) :
    if Fintype.card F % 2 = 0 ∧ (k = 3 ∨ k = Fintype.card F - 1) then
      n ≤ Fintype.card F + 2 else n ≤ Fintype.card F + 1 := by
  rcases Nat.mod_two_eq_zero_or_one (Fintype.card F) with he | ho
  · rcases hk with rfl | rfl | ⟨_, h1⟩
    · exact statement_of_k_two_or_three_even F n 2 (Or.inl rfl) h
    · exact statement_of_k_two_or_three_even F n 3 (Or.inr ⟨rfl, he⟩) h
    · omega
  · have hn : n ≤ Fintype.card F + 1 := by
      rcases hk with rfl | rfl | ⟨rfl, _⟩
      · have := bush_bound (by norm_num) h; omega
      · exact bose_odd ho h
      · exact qm1_odd ho (by omega) h
    split_ifs with hc
    · omega
    · exact hn

/-- **The frozen `Statement` holds for every field of order `q ≤ 5`.** For `q ≤ 4` this is the
Bush bound; for `q = 5` the admissible dimensions are `k = 2` (Bush), `k = 3` (Bose) and
`k = 4 = q - 1` (Bose plus duality). -/
theorem statement_of_card_le_five (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F ≤ 5) (n k : ℕ) (hk : 2 ≤ k) (hkq : k ≤ Fintype.card F - 1)
    (h : IsLinearMDSCode F n k) :
    if Fintype.card F % 2 = 0 ∧ (k = 3 ∨ k = Fintype.card F - 1) then
      n ≤ Fintype.card F + 2 else n ≤ Fintype.card F + 1 := by
  by_cases h4 : Fintype.card F ≤ 4
  · exact statement_of_k_two_or_three_even F n k (by omega) h
  · have h5 : Fintype.card F = 5 := by omega
    refine statement_of_k_two_three_or_qm1_odd F n k hk hkq ?_ h
    rw [h5] at hkq ⊢
    omega

end InfoTheory.PaperProofs.MdsBoseDuality

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.MdsBoseDuality.tangent_free,
      ``InfoTheory.PaperProofs.MdsBoseDuality.no_hyperoval_odd,
      ``InfoTheory.PaperProofs.MdsBoseDuality.bose_odd,
      ``InfoTheory.PaperProofs.MdsBoseDuality.puncture,
      ``InfoTheory.PaperProofs.MdsBoseDuality.puncture_le,
      ``InfoTheory.PaperProofs.MdsBoseDuality.dual_isLinearMDSCode,
      ``InfoTheory.PaperProofs.MdsBoseDuality.qm1_odd,
      ``InfoTheory.PaperProofs.MdsBoseDuality.statement_of_k_two_three_or_qm1_odd,
      ``InfoTheory.PaperProofs.MdsBoseDuality.statement_of_card_le_five] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
