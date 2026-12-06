import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.LocalMaps
import Mathlib.Logic.Equiv.Fintype

/-! Two-leg restrictions of perfect-hashing support tensors. -/

namespace InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier

open scoped BigOperators Classical
open InfoTheory (log2)

abbrev Word (q k : ℕ) := Fin k → Fin q

/-- A coordinate separates a tuple if its letters are all distinct. -/
def SeparatedVanishing {q k : ℕ} (T : Tensor q (Word q k) ℂ) : Prop :=
  ∀ x, (∃ c : Fin k, Function.Injective (fun i => x i c)) → T x = 0

private def binaryLetter {q : ℕ} (a : Fin 2) : Fin (q + 2) :=
  Fin.castLE (by omega) a

private theorem binaryLetter_injective {q : ℕ} : Function.Injective (@binaryLetter q) :=
  fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (q + 2) → ℕ) h)

/-- Place binary words in the selected legs and constant words in the others. -/
def hashInput {q k : ℕ} (e : Equiv.Perm (Fin (q + 2)))
    (x y : Word 2 k) (i : Fin (q + 2)) : Word (q + 2) k := fun c =>
  if i = e 0 then binaryLetter (x c)
  else if i = e 1 then binaryLetter (y c)
  else e.symm i

/-- Each pair of legs has a placement of the remaining constants for which
all of the required repeated-word coefficients are nonzero. -/
def RepeatedWordSupport {q k : ℕ} (T : Tensor (q + 2) (Word (q + 2) k) ℂ) : Prop :=
  ∀ i j : Fin (q + 2), i ≠ j → ∃ e : Equiv.Perm (Fin (q + 2)),
    e 0 = i ∧ e 1 = j ∧ ∀ x : Word 2 k, T (hashInput e x x) ≠ 0

theorem repeatedWordSupport_of_allPlacements {q k : ℕ}
    {T : Tensor (q + 2) (Word (q + 2) k) ℂ}
    (h : ∀ (e : Equiv.Perm (Fin (q + 2))) (x : Word 2 k), T (hashInput e x x) ≠ 0) :
    RepeatedWordSupport T := by
  intro i j hij
  have hinj : Function.Injective (fun a : Fin 2 => if a = 0 then i else j) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hij, hij.symm]
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair binaryLetter _ binaryLetter_injective hinj
  have e0 : e 0 = i := by simpa [binaryLetter] using he 0
  have e1 : e 1 = j := by
    have hb : binaryLetter (q := q) 1 = 1 := Fin.ext (by simp [binaryLetter])
    simpa [hb] using he 1
  exact ⟨e, e0, e1, h e⟩

private theorem hashInput_separates {q k : ℕ} (e : Equiv.Perm (Fin (q + 2)))
    {x y : Word 2 k} (hxy : x ≠ y) :
    ∃ c : Fin k, Function.Injective (fun i => hashInput e x y i c) := by
  obtain ⟨c, hc⟩ : ∃ c, x c ≠ y c := by
    by_contra! h
    exact hxy (funext h)
  have h01 : e 0 ≠ e 1 := fun h => Fin.zero_ne_one (e.injective h)
  have houtside (i : Fin (q + 2)) (h0 : i ≠ e 0) (h1 : i ≠ e 1) :
      2 ≤ (e.symm i).val := by
    by_contra! h
    interval_cases hv : (e.symm i).val
    · apply h0
      rw [← e.apply_symm_apply i]
      exact congrArg e (Fin.ext hv)
    · apply h1
      rw [← e.apply_symm_apply i]
      exact congrArg e (Fin.ext (by simpa using hv))
  refine ⟨c, fun i j hij => ?_⟩
  simp only [hashInput] at hij
  split_ifs at hij with hi hj h1 h2 <;> (subst_vars; try rfl)
  all_goals solve
    | exact (hc (binaryLetter_injective hij)).elim
    | exact (hc (binaryLetter_injective hij.symm)).elim
    | exact e.symm.injective hij
    | have hv := congrArg Fin.val hij
      simp only [binaryLetter, Fin.val_castLE] at hv
      have hb := (x c).isLt
      have hb' := (y c).isLt
      first
      | have ho := houtside i (by assumption) (by assumption); omega
      | have ho := houtside j (by assumption) (by assumption); omega

/-- The unnormalized maximally entangled state on two legs and a pure
basis state at `w₀` on every other leg. -/
noncomputable def entangledPair {q : ℕ} {W : Type*}
    (i j : Fin q) (w₀ : W) : Tensor q W ℂ :=
  fun x => if x i = x j ∧ ∀ r, r ≠ i → r ≠ j → x r = w₀ then 1 else 0

/-- A local selection followed by scaling one retained leg produces the
maximally entangled state for each placement of the repeated pair. -/
theorem hashing_entangled_restriction {q k : ℕ}
    {T : Tensor (q + 2) (Word (q + 2) k) ℂ}
    (hvanish : SeparatedVanishing T) (e : Equiv.Perm (Fin (q + 2)))
    (hsupport : ∀ x : Word 2 k, T (hashInput e x x) ≠ 0) :
    ∃ L : Fin (q + 2) → Word 2 k → Word (q + 2) k → ℂ,
      localMap L T = entangledPair (e 0) (e 1) (fun _ => 0 : Word 2 k) := by
  classical
  have h01 : e 0 ≠ e 1 := fun h => Fin.zero_ne_one (e.injective h)
  let f (i : Fin (q + 2)) (w : Word 2 k) := hashInput e w w i
  let a (i : Fin (q + 2)) (w : Word 2 k) : ℂ :=
    if i = e 0 then (T (hashInput e w w))⁻¹
    else if i = e 1 ∨ w = (fun _ => 0) then 1 else 0
  refine ⟨_, (localMap_select f a T).trans ?_⟩
  funext y
  have hf : (fun i => f i (y i)) = hashInput e (y (e 0)) (y (e 1)) := by
    funext i c
    by_cases h0 : i = e 0
    · subst i
      simp [f, hashInput]
    by_cases h1 : i = e 1
    · subst i
      simp [f, hashInput, h01.symm]
    · simp [f, hashInput, h0, h1]
  change T (fun i => f i (y i)) * (∏ i, a i (y i)) = _
  rw [hf]
  by_cases hxy : y (e 0) = y (e 1)
  · by_cases hpure : ∀ r, r ≠ e 0 → r ≠ e 1 → y r = (fun _ => 0)
    · have hprod : ∏ i, a i (y i) = a (e 0) (y (e 0)) := by
        refine Finset.prod_eq_single (e 0) (fun i _ hi => ?_) (by simp)
        by_cases hj : i = e 1
        · simp [a, hj, h01.symm]
        · simp [a, hi, hpure i hi hj]
      rw [hprod]
      have hcond : y (e 0) = y (e 1) ∧ ∀ r, r ≠ e 0 → r ≠ e 1 → y r = (fun _ => 0) :=
        ⟨hxy, hpure⟩
      rw [entangledPair, ite_eq_left hcond]
      simpa [a, hxy] using mul_inv_cancel₀ (hsupport (y (e 1)))
    · push Not at hpure
      obtain ⟨i, hi, hj, hzero⟩ := hpure
      have hz : ∏ i, a i (y i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [a, hi, hj, hzero])
      rw [hz, mul_zero]
      have hcond : ¬ (y (e 0) = y (e 1) ∧ ∀ r, r ≠ e 0 → r ≠ e 1 → y r = (fun _ => 0)) :=
        fun h => hzero (h.2 i hi hj)
      simp [entangledPair, hcond]
  · rw [hvanish _ (hashInput_separates e hxy), zero_mul]
    simp [entangledPair, hxy]

/-- Cut weights may be indexed by any finite family of nonempty proper subsets.
A complement represents the same bipartition and gives the same crossing value. -/
structure CutWeights (q : ℕ) (I : Type*) [Fintype I] where
  cut : I → Finset (Fin q)
  nonempty : ∀ t, (cut t).Nonempty
  proper : ∀ t, (cut t)ᶜ.Nonempty
  weight : I → ℝ
  nonneg : ∀ t, 0 ≤ weight t
  normalized : ∑ t, weight t = 1

noncomputable def cutIndicator {q : ℕ} (s : Finset (Fin q)) (i : Fin q) : ℝ :=
  if i ∈ s then 1 else 0

noncomputable def cutCross {q : ℕ} (s : Finset (Fin q)) (i j : Fin q) : ℝ :=
  cutIndicator s i * cutIndicator sᶜ j + cutIndicator sᶜ i * cutIndicator s j

noncomputable def CutWeights.cross {q : ℕ} {I : Type*} [Fintype I]
    (θ : CutWeights q I) (i j : Fin q) : ℝ :=
  ∑ t, θ.weight t * cutCross (θ.cut t) i j

private theorem cutIndicator_sum {q : ℕ} (s : Finset (Fin q)) :
    ∑ i, cutIndicator s i = (s.card : ℝ) := by simp [cutIndicator]

private theorem cutCross_diag {q : ℕ} (s : Finset (Fin q)) (i : Fin q) :
    cutCross s i i = 0 := by by_cases h : i ∈ s <;> simp [cutCross, cutIndicator, h]

private theorem cutCross_sum {q : ℕ} (s : Finset (Fin q)) :
    ∑ i, ∑ j, cutCross s i j = 2 * (s.card : ℝ) * ((sᶜ).card : ℝ) := by
  simp only [cutCross, Finset.sum_add_distrib, ← Finset.mul_sum, cutIndicator_sum,
    ← Finset.sum_mul]
  ring

/-- Some pair crosses at least `2/q` of the cut weight. -/
theorem exists_cross_ge {q : ℕ} {I : Type*} [Fintype I]
    (θ : CutWeights (q + 2) I) :
    ∃ i j, i ≠ j ∧ 2 / ((q + 2 : ℕ) : ℝ) ≤ θ.cross i j := by
  classical
  let N : ℝ := (q + 2 : ℕ)
  have hN : 0 < N := by positivity
  have hlower (t : I) : 2 * (N - 1) ≤ ∑ i, ∑ j, cutCross (θ.cut t) i j := by
    rw [cutCross_sum]
    have ha : (1 : ℝ) ≤ ((θ.cut t).card : ℝ) := by exact_mod_cast (θ.nonempty t).card_pos
    have hb : (1 : ℝ) ≤ (((θ.cut t)ᶜ).card : ℝ) := by exact_mod_cast (θ.proper t).card_pos
    have hc : ((θ.cut t).card : ℝ) + (((θ.cut t)ᶜ).card : ℝ) = N := by
      change ((θ.cut t).card : ℝ) + (((θ.cut t)ᶜ).card : ℝ) = ((q + 2 : ℕ) : ℝ)
      exact_mod_cast (Finset.card_add_card_compl (θ.cut t)).trans (Fintype.card_fin _)
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have hs : 2 * (N - 1) ≤ ∑ i, ∑ j, θ.cross i j := by
    calc
      _ = ∑ t, θ.weight t * (2 * (N - 1)) := by rw [← Finset.sum_mul, θ.normalized, one_mul]
      _ ≤ ∑ t, θ.weight t * ∑ i, ∑ j, cutCross (θ.cut t) i j :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hlower t) (θ.nonneg t)
      _ = _ := by
        simp only [CutWeights.cross, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
  by_contra! h
  have hdiag (i : Fin (q + 2)) : θ.cross i i = 0 := by simp [CutWeights.cross, cutCross_diag]
  have hrow (i : Fin (q + 2)) : ∑ j, θ.cross i j < (N - 1) * (2 / N) := by
    have he : ∑ j : Fin (q + 2), (if j = i then 0 else 2 / N) = (N - 1) * (2 / N) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, add_zero]
      rw [Finset.sum_congr rfl (g := fun _ => 2 / N) (fun j hj =>
        by simp [Finset.ne_of_mem_erase hj]), Finset.sum_const, nsmul_eq_mul]
      simp [Finset.card_erase_of_mem, N, show (q : ℝ) + 1 = (q : ℝ) + 2 - 1 by ring]
    rw [← he]
    refine Finset.sum_lt_sum (fun j _ => ?_) ?_
    · by_cases hj : j = i
      · simp [hj, hdiag]
      · simpa [hj, N] using (h i j (Ne.symm hj)).le
    · obtain ⟨j, hj⟩ : ∃ j : Fin (q + 2), j ≠ i := exists_ne i
      exact ⟨j, Finset.mem_univ j, by simpa [hj, N] using h i j hj.symm⟩
  have ht := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin (q + 2)))
    (fun i _ => hrow i)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at ht
  have he : N * ((N - 1) * (2 / N)) = 2 * (N - 1) := by field_simp
  rw [show ((q + 2 : ℕ) : ℝ) = N from rfl, he] at ht
  exact (not_lt_of_ge hs) ht

/-- Entangled-pair evaluation and local-map monotonicity are the properties
used from the upper quantum functional. -/
structure HashingFunctional {q : ℕ} {I : Type*} [Fintype I] (θ : CutWeights q I) where
  eval : {V : Type} → [Fintype V] → Tensor q V ℂ → ℝ
  monotone : ∀ {V W : Type} [Fintype V] [Fintype W]
    (L : Fin q → W → V → ℂ) (T : Tensor q V ℂ), eval (localMap L T) ≤ eval T
  entangled : ∀ {V : Type} [Fintype V] (i j : Fin q), i ≠ j → ∀ w₀ : V,
    eval (entangledPair i j w₀) = (Fintype.card V : ℝ) ^ θ.cross i j

theorem hashing_barrier {q k : ℕ} {I : Type*} [Fintype I]
    (θ : CutWeights (q + 2) I) (Q : HashingFunctional θ) (hk : 0 < k)
    {T : Tensor (q + 2) (Word (q + 2) k) ℂ}
    (hvanish : SeparatedVanishing T) (hsupport : RepeatedWordSupport T) :
    2 / ((q + 2 : ℕ) : ℝ) ≤ (k : ℝ)⁻¹ * log2 (Q.eval T) := by
  obtain ⟨i, j, hij, hcross⟩ := exists_cross_ge θ
  obtain ⟨e, e0, e1, hes⟩ := hsupport i j hij
  obtain ⟨L, hL⟩ := hashing_entangled_restriction hvanish e hes
  rw [e0, e1] at hL
  have hm := Q.monotone L T
  rw [hL, Q.entangled i j hij] at hm
  have hc : (Fintype.card (Word 2 k) : ℝ) = 2 ^ k := by simp [Word]
  rw [hc] at hm
  have hp : 0 < ((2 : ℝ) ^ k) ^ θ.cross i j := Real.rpow_pos_of_pos (by positivity) _
  have hlog := Real.log_le_log hp hm
  rw [Real.log_rpow (by positivity), Real.log_pow] at hlog
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hout : θ.cross i j ≤ (k : ℝ)⁻¹ * log2 (Q.eval T) := by
    rw [log2, ← div_eq_inv_mul, le_div_iff₀ hkR, le_div_iff₀ h2]
    convert hlog using 1; ring
  exact hcross.trans hout

/-- Singleton weights are cut weights supported on the cuts `{i} | {i}ᶜ`. -/
noncomputable def singletonCutWeights {q : ℕ} (w : Fin (q + 2) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    CutWeights (q + 2) (Fin (q + 2)) where
  cut := fun i => {i}
  nonempty := fun i => Finset.singleton_nonempty i
  proper := fun i => by obtain ⟨j, hj⟩ := exists_ne i; exact ⟨j, by simp [hj]⟩
  weight := w
  nonneg := hw
  normalized := hs

theorem singletonCutWeights_cross {q : ℕ} (w : Fin (q + 2) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) {i j : Fin (q + 2)} (hij : i ≠ j) :
    (singletonCutWeights w hw hs).cross i j = w i + w j := by
  have he (t : Fin (q + 2)) :
      cutCross {t} i j = (if i = t then 1 else 0) + (if j = t then 1 else 0) := by
    by_cases hi : i = t <;> by_cases hj : j = t <;> simp_all [cutCross, cutIndicator]
  simp [CutWeights.cross, singletonCutWeights, he, mul_add, Finset.sum_add_distrib]

theorem hashing_ternary_strict : log2 (3 / 2) < (2 / 3 : ℝ) := by
  have h : (3 / 2 : ℝ) ^ 3 < 2 ^ 2 := by norm_num
  have hh := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at hh
  rw [log2, div_lt_iff₀ (Real.log_pos (by norm_num))]
  linarith

theorem hashing_quaternary_strict : (6 / 19 : ℝ) < 1 / 2 := by norm_num

end InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier
