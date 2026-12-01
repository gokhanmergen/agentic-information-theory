import InfoTheory.Problems.LinearInformationInequalityDecidability
import InfoTheory.Known
import InfoTheory.Bridge.FeketeAndCopyLemma

/-!
# Certificate for `InfoTheory.Problems.LinearInformationInequalityDecidability`

The frozen statement asks for one Turing machine that, on the encoding of `n` and integer
coefficients `b : Fin (2^n) → ℤ`, halts and outputs `true` exactly when the linear information
inequality `∑_m b m · H(X_{maskSubset n m}) ≥ 0` holds for every entropic vector of `n` discrete
random variables (`IsValidLinearInequality n b`).

## Certified (about exactly these objects)
* **Machine model.** `tmRun_halted`: halting is absorbing; hence `tmOutputs_unique`: a machine
  never outputs both bits on one input. `outputs_false_iff_of_spec`: a machine meeting the
  Statement's two clauses on an instance outputs `false` exactly when the inequality is invalid.
  `constMachine_outputs`: the model is not vacuous (two-state machines that halt and output a
  fixed bit).
* **Encoding.** `encNat_append_inj`, `encInt_append_inj`, `flatten_encInt_inj`, and
  `encodeIneq_injective`: the bit string determines `n` and every coefficient, so no two
  instances share an input.
* **Coefficient indexing.** `maskSubset_bijective`: the masks `0, …, 2^n - 1` enumerate the
  subsets of `Fin n` bijectively. `isValid_iff_subsets`: every inequality
  `∑_S c_S H(X_S) ≥ 0` indexed by subsets is an instance, with the textbook meaning of validity.
* **Γ* versus its closure.** `isValid_iff_almostEntropic`: validity on entropic vectors is
  validity on the closed cone `cl(Γ*_n)` (`InAlmostEntropicCone`), by continuity of the linear
  form.
* **Both answers occur.** `valid_entropy_nonneg` (`H(X₁) ≥ 0` is valid),
  `not_valid_neg_entropy` (`-H(X₁) ≥ 0` is not: a fair bit has `H = 1`,
  `subsetEntropyVec_fairBit`), and `exists_valid_and_invalid`. So no constant machine satisfies
  the Statement.
* **A valid non-Shannon-type instance.** `zhangYeung_valid`: the Zhang–Yeung inequality
  `2I(C;D) ≤ I(A;B) + I(A;CD) + 3I(C;D|A) + I(C;D|B)` (coefficients `zyCoeff`) is a valid
  instance with `n = 4`, via `InfoTheory.Bridge.zhang_yeung_entropic`. `zhangYeung_not_shannon`:
  it fails on the polymatroid `zyPoly` (`zyPoly_isPolymatroid`), where the left side minus the
  right side is `1`. So validity is not decided by the Shannon linear program over `Γ_4`.

## Not certified
* Co-recursive enumerability of validity (Abo Khamis, Kolaitis, Ngo and Suciu, ICALP 2020,
  Thm 7): an invalid inequality is violated by some distribution with rational probabilities,
  and the violation can be checked exactly. This needs a formal model of computable search and
  is not formalized here.
* That every inequality with `n ≤ 3` is Shannon-type (`cl(Γ*_3) = Γ_3`, Zhang–Yeung 1997), so
  that the problem is decidable for each fixed `n ≤ 3` by linear programming.
* Matúš's (2007) infinite family of non-Shannon inequalities for `n = 4`.
* Li's (2023) undecidability of conditional information inequalities, the nearest settled
  relative of the Statement.

## Adversarial check (2026-11-30)
The Statement is faithful and open. It is the information-inequality problem "IIP" of Abo
Khamis–Kolaitis–Ngo–Suciu (arXiv:2004.08783, §3.2.1): integer coefficients, `n` part of the
input, validity on `Γ*_n` (equivalently on `cl(Γ*_n)`, certified above). Li (IEEE T-IT 69(6),
2023, arXiv:2205.11461, Cor. 4) proves undecidable the version with one linear antecedent,
`aᵀh ≥ 0 → bᵀh ≥ 0`; the unconditional version (`a = 0`) is not covered. Yashfe
(arXiv:2509.06302, 2025, Thm 1) proves membership of integer vectors in `cl(Γ*_n)` undecidable.
That is the dual question and does not transfer: a validity decider would only make
non-membership recursively enumerable. No 2024–2026 result settling the Statement was found.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.LinearInformationInequalityDecidability

open InfoTheory InfoTheory.Known InfoTheory.Problems.LinearInformationInequalityDecidability

/-! ### The machine model -/

theorem tmRun_succ (M : TuringMachine) (n : ℕ) (cfg : TMConfig M) :
    tmRun M (n + 1) cfg = tmStep M (tmRun M n cfg) := rfl

/-- Once halted, a machine stays in the same configuration. -/
theorem tmRun_halted (M : TuringMachine) (cfg : TMConfig M) (s : ℕ)
    (hs : (tmRun M s cfg).state.1 = 0) (k : ℕ) : tmRun M (s + k) cfg = tmRun M s cfg := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, tmRun_succ, ih]
    unfold tmStep
    simp [hs]

/-- A machine halts with at most one output bit, so "outputs `true`" and "outputs `false`" are
    exclusive. -/
theorem tmOutputs_unique (M : TuringMachine) (inp : List Bool) :
    tmOutputs M inp true → tmOutputs M inp false → False := by
  rintro ⟨s₁, h₁, t₁⟩ ⟨s₂, h₂, t₂⟩
  rcases le_total s₁ s₂ with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [tmRun_halted M _ s₁ h₁ k, t₁] at t₂
    exact Bool.noConfusion t₂
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [tmRun_halted M _ s₂ h₂ k, t₂] at t₁
    exact Bool.noConfusion t₁

/-- A machine meeting the Statement's two clauses on an instance outputs `false` exactly on the
    invalid inequalities, so the Statement asks for a genuine two-sided decision procedure. -/
theorem outputs_false_iff_of_spec (M : TuringMachine) (n : ℕ) (b : Fin (2 ^ n) → ℤ)
    (hhalt : ∃ bit : Bool, tmOutputs M (encodeIneq n b) bit)
    (hspec : tmOutputs M (encodeIneq n b) true ↔ IsValidLinearInequality n b) :
    tmOutputs M (encodeIneq n b) false ↔ ¬ IsValidLinearInequality n b := by
  constructor
  · intro hf hv
    exact tmOutputs_unique M _ (hspec.2 hv) hf
  · intro hnv
    obtain ⟨bit, hbit⟩ := hhalt
    cases bit with
    | false => exact hbit
    | true => exact absurd (hspec.1 hbit) hnv

/-- A two-state machine that writes `bit` and halts. -/
def constMachine (bit : Bool) : TuringMachine where
  numStates := 2
  hpos := by norm_num
  trans := fun _ _ => (⟨0, by norm_num⟩, bit, true)

theorem constMachine_outputs (bit : Bool) (inp : List Bool) :
    tmOutputs (constMachine bit) inp bit :=
  ⟨1, rfl, rfl⟩

/-! ### The encoding is decodable -/

theorem encNat_append_inj {a b : ℕ} {L L' : List Bool}
    (h : encNat a ++ L = encNat b ++ L') : a = b ∧ L = L' := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa [encNat] using h
    | succ b => simp [encNat, List.replicate_succ] at h
  | succ a ih =>
    cases b with
    | zero => simp [encNat, List.replicate_succ] at h
    | succ b =>
      simp only [encNat, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      have := ih (b := b) (by simpa [encNat] using h)
      exact ⟨by omega, this.2⟩

theorem encInt_eq (z : ℤ) : encInt z = decide (z < 0) :: encNat z.natAbs := by
  unfold encInt
  by_cases hz : z < 0 <;> simp [hz]

theorem encInt_append_inj {a b : ℤ} {L L' : List Bool}
    (h : encInt a ++ L = encInt b ++ L') : a = b ∧ L = L' := by
  rw [encInt_eq, encInt_eq, List.cons_append, List.cons_append, List.cons.injEq] at h
  obtain ⟨hs, h⟩ := h
  obtain ⟨hn, hL⟩ := encNat_append_inj h
  refine ⟨?_, hL⟩
  have hs' : a < 0 ↔ b < 0 := by simpa using hs
  have hn' : (a.natAbs : ℤ) = b.natAbs := by rw [hn]
  rcases Int.natAbs_eq a with ha | ha <;> rcases Int.natAbs_eq b with hb | hb <;> omega

theorem flatten_encInt_inj : ∀ (xs ys : List ℤ) {L L' : List Bool}, xs.length = ys.length →
    (xs.map encInt).flatten ++ L = (ys.map encInt).flatten ++ L' → xs = ys ∧ L = L'
  | [], [], _, _, _, h => ⟨rfl, by simpa using h⟩
  | x :: xs, y :: ys, _, _, hl, h => by
    simp only [List.map_cons, List.flatten_cons, List.append_assoc] at h
    obtain ⟨hxy, h⟩ := encInt_append_inj h
    obtain ⟨hr, hL⟩ := flatten_encInt_inj xs ys (by simpa using hl) h
    exact ⟨by rw [hxy, hr], hL⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl

/-- The encoding determines the number of variables. -/
theorem encodeIneq_inj_n {n n' : ℕ} (b : Fin (2 ^ n) → ℤ) (b' : Fin (2 ^ n') → ℤ)
    (h : encodeIneq n b = encodeIneq n' b') : n = n' :=
  (encNat_append_inj h).1

/-- For a fixed number of variables, the encoding determines the coefficients. -/
theorem encodeIneq_inj_coeffs {n : ℕ} (b b' : Fin (2 ^ n) → ℤ)
    (h : encodeIneq n b = encodeIneq n b') : b = b' := by
  have h2 := (encNat_append_inj h).2
  have hmap : ∀ c : Fin (2 ^ n) → ℤ, (List.ofFn fun m => encInt (c m)) = (List.ofFn c).map encInt :=
    fun c => by rw [List.map_ofFn]; rfl
  rw [hmap, hmap] at h2
  have := (flatten_encInt_inj (List.ofFn b) (List.ofFn b') (L := []) (L' := []) (by simp)
    (by simpa using h2)).1
  exact List.ofFn_injective this

/-- **The encoding is injective** on instances `(n, b)`. -/
theorem encodeIneq_injective :
    Function.Injective fun p : (Σ n : ℕ, Fin (2 ^ n) → ℤ) => encodeIneq p.1 p.2 := by
  rintro ⟨n, b⟩ ⟨n', b'⟩ h
  obtain rfl := encodeIneq_inj_n b b' h
  obtain rfl := encodeIneq_inj_coeffs b b' h
  rfl

/-! ### The coefficient positions enumerate all subsets exactly once -/

theorem maskSubset_injective (n : ℕ) :
    Function.Injective fun m : Fin (2 ^ n) => maskSubset n m.1 := by
  intro m m' h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have := congrArg (fun S => (⟨i, hi⟩ : Fin n) ∈ S) h
    simpa [maskSubset] using this
  · have hle : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (not_lt.1 hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le m.2 hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le m'.2 hle)]

/-- The masks `0, …, 2^n - 1` enumerate the subsets of `Fin n` bijectively. -/
theorem maskSubset_bijective (n : ℕ) :
    Function.Bijective fun m : Fin (2 ^ n) => maskSubset n m.1 :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨maskSubset_injective n, by simp [Fintype.card_finset]⟩

theorem sum_maskSubset (n : ℕ) (f : Finset (Fin n) → ℝ) :
    ∑ m : Fin (2 ^ n), f (maskSubset n m.1) = ∑ S, f S :=
  (maskSubset_bijective n).sum_comp f

/-- **Faithfulness.** Every inequality `∑_S c_S H(X_S) ≥ 0` indexed by subsets is an instance,
    and its validity is the textbook notion. -/
theorem isValid_iff_subsets (n : ℕ) (c : Finset (Fin n) → ℤ) :
    IsValidLinearInequality n (fun m => c (maskSubset n m.1)) ↔
      ∀ h : Finset (Fin n) → ℝ, IsEntropicVector n h → 0 ≤ ∑ S, (c S : ℝ) * h S := by
  unfold IsValidLinearInequality
  refine forall_congr' fun h => imp_congr_right fun _ => ?_
  rw [sum_maskSubset n (fun S => (c S : ℝ) * h S)]

/-- **Faithfulness.** Validity on `Γ*_n` is validity on the closure `cl(Γ*_n)`. -/
theorem isValid_iff_almostEntropic (n : ℕ) (b : Fin (2 ^ n) → ℤ) :
    IsValidLinearInequality n b ↔ ∀ h : Finset (Fin n) → ℝ, InAlmostEntropicCone n h →
      0 ≤ ∑ m : Fin (2 ^ n), (b m : ℝ) * h (maskSubset n m.1) := by
  constructor
  · intro hv h hae
    by_contra hneg
    push Not at hneg
    set s := ∑ m : Fin (2 ^ n), (b m : ℝ) * h (maskSubset n m.1) with hs
    set A : ℝ := ∑ m : Fin (2 ^ n), |(b m : ℝ)| with hA
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hB : 0 < A + 1 := by linarith
    obtain ⟨h', hent, hclose⟩ := hae (-s / (A + 1)) (div_pos (by linarith) hB)
    have hv' := hv h' hent
    have hdiff : ∑ m : Fin (2 ^ n), (b m : ℝ) * h' (maskSubset n m.1) - s ≤
        A * (-s / (A + 1)) := by
      rw [hs, hA, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [← mul_sub]
      calc (b m : ℝ) * (h' (maskSubset n m.1) - h (maskSubset n m.1))
          ≤ |(b m : ℝ) * (h' (maskSubset n m.1) - h (maskSubset n m.1))| := le_abs_self _
        _ = |(b m : ℝ)| * |h (maskSubset n m.1) - h' (maskSubset n m.1)| := by
          rw [abs_mul, abs_sub_comm]
        _ ≤ |(b m : ℝ)| * (-s / (A + 1)) :=
          mul_le_mul_of_nonneg_left (hclose _).le (abs_nonneg _)
    have hlt : A * (-s / (A + 1)) < -s := by
      rw [← mul_div_assoc, div_lt_iff₀ hB]
      nlinarith
    linarith
  · intro hv h hent
    exact hv h fun ε hε => ⟨h, hent, fun S => by simpa using hε⟩

/-! ### The predicate is non-trivial: `n = 1` -/

/-- Coefficient vector given by a function of the mask. -/
def coeffsOf (n : ℕ) (c : ℕ → ℤ) : Fin (2 ^ n) → ℤ := fun m => c m.1

theorem sum_coeffsOf (n : ℕ) (c : ℕ → ℤ) (h : Finset (Fin n) → ℝ) :
    ∑ m : Fin (2 ^ n), (coeffsOf n c m : ℝ) * h (maskSubset n m.1) =
      ∑ i ∈ Finset.range (2 ^ n), (c i : ℝ) * h (maskSubset n i) :=
  Fin.sum_univ_eq_sum_range (fun i => (c i : ℝ) * h (maskSubset n i)) _

theorem maskSubset_one_one : maskSubset 1 1 = {0} := by decide

/-- **`H(X₁) ≥ 0` is valid.** -/
theorem valid_entropy_nonneg :
    IsValidLinearInequality 1 (coeffsOf 1 fun i => if i = 1 then 1 else 0) := by
  intro h hent
  have hp := entropic_isPolymatroid hent
  have hmono := hp.2.1 ∅ {0} (Finset.empty_subset _)
  rw [sum_coeffsOf, show 2 ^ 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [maskSubset_one_one]
  norm_num
  exact hmono.trans' (le_of_eq hp.1.symm)

private lemma entropy_map_id {α : Type*} [Fintype α] (P : ProbDist α) :
    shannonEntropy (P.map id) = shannonEntropy P := by
  classical
  unfold shannonEntropy ProbDist.map
  simp

/-- One fair bit has entropy vector `h({0}) = 1`. -/
theorem subsetEntropyVec_fairBit :
    subsetEntropyVec (ProbDist.uniform : ProbDist (Fin 1 → Fin 2)) {0} = 1 := by
  unfold subsetEntropyVec
  rw [MapEntropy.entropy_map_eq_of_ker (f := id), entropy_map_id, shannonEntropy_uniform]
  · simp [log2]
    norm_num
  · intro x y
    simp only [id]
    constructor
    · rintro rfl; rfl
    · intro hxy
      funext i
      have : i = 0 := Subsingleton.elim _ _
      subst this
      exact congrFun hxy ⟨0, Finset.mem_singleton_self 0⟩

/-- **`-H(X₁) ≥ 0` is not valid** (a fair bit has `H = 1`). -/
theorem not_valid_neg_entropy :
    ¬ IsValidLinearInequality 1 (coeffsOf 1 fun i => if i = 1 then -1 else 0) := by
  intro hv
  have := hv _ ⟨2, ProbDist.uniform, fun _ => rfl⟩
  rw [sum_coeffsOf, show 2 ^ 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one] at this
  simp only [maskSubset_one_one, subsetEntropyVec_fairBit] at this
  norm_num at this

/-- Both answers occur, so no constant machine satisfies the Statement. -/
theorem exists_valid_and_invalid :
    (∃ n b, IsValidLinearInequality n b) ∧ (∃ n b, ¬ IsValidLinearInequality n b) :=
  ⟨⟨1, _, valid_entropy_nonneg⟩, ⟨1, _, not_valid_neg_entropy⟩⟩

/-! ### A valid non-Shannon-type instance: Zhang–Yeung (1998) -/

/-- Coefficients of the Zhang–Yeung inequality
    `I(A;B) + I(A;CD) + 3 I(C;D|A) + I(C;D|B) - 2 I(C;D) ≥ 0` with `(A, B, C, D) = (X₀, …, X₃)`,
    i.e. `-h₀ - 2h₂ - 2h₃ - h₀₁ + 3h₀₂ + 3h₀₃ + h₁₂ + h₁₃ + 3h₂₃ - 4h₀₂₃ - h₁₂₃ ≥ 0`,
    indexed by bit masks. -/
def zyCoeff : ℕ → ℤ
  | 1 => -1
  | 3 => -1
  | 4 => -2
  | 5 => 3
  | 6 => 1
  | 8 => -2
  | 9 => 3
  | 10 => 1
  | 12 => 3
  | 13 => -4
  | 14 => -1
  | _ => 0

/-- **The Zhang–Yeung inequality is a valid instance.** -/
theorem zhangYeung_valid : IsValidLinearInequality 4 (coeffsOf 4 zyCoeff) := by
  intro h hent
  have hzy := InfoTheory.Bridge.zhang_yeung_entropic hent
  dsimp only at hzy
  rw [sum_coeffsOf]
  norm_num [Finset.sum_range_succ, zyCoeff]
  have e1 : maskSubset 4 1 = {0} := by decide
  have e3 : maskSubset 4 3 = {0, 1} := by decide
  have e4 : maskSubset 4 4 = {2} := by decide
  have e5 : maskSubset 4 5 = {0, 2} := by decide
  have e6 : maskSubset 4 6 = {1, 2} := by decide
  have e8 : maskSubset 4 8 = {3} := by decide
  have e9 : maskSubset 4 9 = {0, 3} := by decide
  have e10 : maskSubset 4 10 = {1, 3} := by decide
  have e12 : maskSubset 4 12 = {2, 3} := by decide
  have e13 : maskSubset 4 13 = {0, 2, 3} := by decide
  have e14 : maskSubset 4 14 = {1, 2, 3} := by decide
  have u1 : ({2} ∪ {3} : Finset (Fin 4)) = {2, 3} := by decide
  have u2 : ({0} ∪ {1} : Finset (Fin 4)) = {0, 1} := by decide
  have u3 : ({0} ∪ {2, 3} : Finset (Fin 4)) = {0, 2, 3} := by decide
  have u4 : ({2} ∪ {0} : Finset (Fin 4)) = {0, 2} := by decide
  have u5 : ({3} ∪ {0} : Finset (Fin 4)) = {0, 3} := by decide
  have u6 : ({2} ∪ {3} ∪ {0} : Finset (Fin 4)) = {0, 2, 3} := by decide
  have u7 : ({2} ∪ {1} : Finset (Fin 4)) = {1, 2} := by decide
  have u8 : ({3} ∪ {1} : Finset (Fin 4)) = {1, 3} := by decide
  have u9 : ({2} ∪ {3} ∪ {1} : Finset (Fin 4)) = {1, 2, 3} := by decide
  rw [e1, e3, e4, e5, e6, e8, e9, e10, e12, e13, e14]
  rw [u6, u9, u1, u2, u3, u4, u5, u7, u8] at hzy
  linarith

/-- A polymatroid violating Zhang–Yeung: `h = 2` on singletons, `h(01) = 4`, `h = 3` on the
    other pairs, `h = 4` on triples and on `{0,1,2,3}`. -/
def zyPoly (S : Finset (Fin 4)) : ℕ :=
  if S.card = 0 then 0 else if S.card = 1 then 2
  else if S.card = 2 then (if S = {0, 1} then 4 else 3) else 4

theorem zyPoly_isPolymatroid : IsPolymatroid 4 fun S => (zyPoly S : ℝ) := by
  refine ⟨by simp [zyPoly], fun S T hST => ?_, fun S T => ?_⟩
  · have key : ∀ S T : Finset (Fin 4), S ⊆ T → zyPoly S ≤ zyPoly T := by decide +kernel
    show (zyPoly S : ℝ) ≤ zyPoly T
    exact_mod_cast key S T hST
  · have key : ∀ S T : Finset (Fin 4), zyPoly (S ∪ T) + zyPoly (S ∩ T) ≤ zyPoly S + zyPoly T := by
      decide +kernel
    show (zyPoly (S ∪ T) : ℝ) + zyPoly (S ∩ T) ≤ zyPoly S + zyPoly T
    exact_mod_cast key S T

/-- **Zhang–Yeung is not Shannon-type**: it fails on a polymatroid, so validity on `Γ*_4` is not
    validity on the Shannon cone `Γ_4`, and the linear program over `Γ_n` does not decide
    `IsValidLinearInequality`. -/
theorem zhangYeung_not_shannon :
    ∃ h : Finset (Fin 4) → ℝ, IsPolymatroid 4 h ∧
      ∑ m : Fin (2 ^ 4), (coeffsOf 4 zyCoeff m : ℝ) * h (maskSubset 4 m.1) < 0 := by
  refine ⟨fun S => (zyPoly S : ℝ), zyPoly_isPolymatroid, ?_⟩
  have key : ∑ i ∈ Finset.range (2 ^ 4), zyCoeff i * (zyPoly (maskSubset 4 i) : ℤ) = -1 := by
    decide +kernel
  have key' : ∑ i ∈ Finset.range (2 ^ 4), (zyCoeff i : ℝ) * (zyPoly (maskSubset 4 i) : ℝ) = -1 := by
    exact_mod_cast key
  rw [sum_coeffsOf 4 zyCoeff (fun S => (zyPoly S : ℝ))]
  simp only [key']
  norm_num

end InfoTheory.Known.Certificates.LinearInformationInequalityDecidability
