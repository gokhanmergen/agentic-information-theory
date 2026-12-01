import InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

/-!
# Certificate for `InfoTheory.Problems.VonNeumannNoisyCircuitThreshold`

The frozen statement asks whether the noise threshold `noisyCircuitThreshold 3` for
general (arbitrary fan-out) Boolean circuits of `3`-input `δ`-noisy gates equals the
tree-formula threshold `1 / 6` (von Neumann 1956; Pippenger 1988; Hajek–Weller 1991;
Evans–Schulman 1999; Polyanskiy & Wu 2024, Ch. 33, Section 33.1, Thms. 33.1–33.2).

## Certified
* `circuitOutputProb_nonneg`, `circuitOutputProb_le_one`: for every `δ ∈ [0, 1]`,
  `0 ≤ circuitOutputProb C δ x ≤ 1` (using `∑ η, ∏ g, (if η g then δ else 1 - δ) = 1`).
* `circuitOutputProb_zero`: at `δ = 0`, `circuitOutputProb C 0 x` reduces to the
  deterministic indicator of `evalWire C x (fun _ => false) C.outWire.1 C.outWire.2`.
* `exists_noiseless_circuit_three`, `isReliablyComputable_zero`: for `K = 3` and `δ = 0`,
  every Boolean function `f : (Fin n → Bool) → Bool` (`n ≥ 1`) is computed exactly via
  Shannon expansion with `3`-input multiplexer gates, proving `IsReliablyComputable 3 0`.
* `noisyCircuitThreshold_bounds`: `0 ≤ noisyCircuitThreshold 3 ∧ noisyCircuitThreshold 3 ≤ 1 / 2`,
  certifying non-vacuity (`sSup` is over a nonempty bounded set).

## Not certified
* Hajek–Weller (1991) lower bound `1 / 6 ≤ noisyCircuitThreshold 3` (via iterated noisy
  `3`-input majority multiplexing) and Evans–Schulman (1999) upper bound
  `noisyCircuitThreshold 3 ≤ 1 / 2 - 1 / (2 √3)` (via SDPI over DAGs).
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.VonNeumannNoisyCircuitThreshold

open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

/-- The independent `Bern(δ)^G` noise weights sum to `1`. -/
lemma noiseWeight_sum_one (G : ℕ) (δ : ℝ) :
    ∑ η : Fin G → Bool, (∏ g : Fin G, if η g then δ else 1 - δ) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin G) (b : Bool) => if b then δ else 1 - δ)]
  refine Finset.prod_eq_one (fun _ _ => ?_)
  simp

/-- Each noise vector weight is nonnegative for `δ ∈ [0, 1]`. -/
lemma noiseWeight_nonneg {G : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (η : Fin G → Bool) :
    0 ≤ ∏ g : Fin G, if η g then δ else 1 - δ :=
  Finset.prod_nonneg (fun g _ => by cases η g <;> simp <;> linarith)

/-- `circuitOutputProb C δ x ≥ 0` for `δ ∈ [0, 1]`. -/
theorem circuitOutputProb_nonneg {n K G : ℕ} (C : BoolCircuit n K G)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (x : Fin n → Bool) :
    0 ≤ circuitOutputProb C δ x :=
  Finset.sum_nonneg (fun η _ =>
    mul_nonneg (by split_ifs <;> norm_num) (noiseWeight_nonneg h0 h1 η))

/-- `circuitOutputProb C δ x ≤ 1` for `δ ∈ [0, 1]`. -/
theorem circuitOutputProb_le_one {n K G : ℕ} (C : BoolCircuit n K G)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (x : Fin n → Bool) :
    circuitOutputProb C δ x ≤ 1 := by
  calc circuitOutputProb C δ x
      ≤ ∑ η : Fin G → Bool, (∏ g : Fin G, if η g then δ else 1 - δ) := by
        refine Finset.sum_le_sum (fun η _ => ?_)
        have hw := noiseWeight_nonneg h0 h1 η
        split_ifs
        · linarith
        · linarith
    _ = 1 := noiseWeight_sum_one G δ

/-- At zero noise (`δ = 0`), `circuitOutputProb` equals the deterministic noiseless output. -/
theorem circuitOutputProb_zero {n K G : ℕ} (C : BoolCircuit n K G) (x : Fin n → Bool) :
    circuitOutputProb C 0 x =
      if evalWire C x (fun _ => false) C.outWire.1 C.outWire.2 then (1 : ℝ) else 0 := by
  unfold circuitOutputProb
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp
  · intro η _ hη
    have hex : ∃ g : Fin G, η g = true := by
      by_contra hall
      push Not at hall
      apply hη
      funext g
      exact Bool.eq_false_iff.mpr (hall g)
    obtain ⟨g, hg⟩ := hex
    have hprod : (∏ g' : Fin G, if η g' then (0 : ℝ) else 1 - 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ g) (by simp [hg])
    rw [hprod, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: every Boolean function on `m + 1` variables is computed exactly by a noiseless
    `3`-input circuit (via Shannon expansion using `3`-input multiplexer gates). -/
private lemma exists_noiseless_circuit_succ :
    ∀ (m : ℕ) (f : (Fin (m + 1) → Bool) → Bool),
      ∃ (G : ℕ) (C : BoolCircuit (m + 1) 3 G),
        ∀ x : Fin (m + 1) → Bool,
          evalWire C x (fun _ => false) C.outWire.1 C.outWire.2 = f x
  | 0, f => by
    let C : BoolCircuit 1 3 1 :=
      { inputs := fun _ _ => ⟨0, by omega⟩
        gateFn := fun _ v => f (fun _ => v 0)
        outWire := ⟨1, by omega⟩ }
    refine ⟨1, C, fun x => ?_⟩
    change evalWire C x (fun _ => false) 1 (by omega) = f x
    rw [evalWire]
    have hnot : ¬ (1 < 1) := by omega
    simp only [hnot, dite_false, Bool.xor_false]
    have h0 : evalWire C x (fun _ => false) 0 (by omega) = x 0 := by
      rw [evalWire]; simp
    change f (fun _ => evalWire C x (fun _ => false) 0 (by omega)) = f x
    rw [h0]
    congr 1
    funext i
    rw [Fin.fin_one_eq_zero i]
  | m + 1, f => by
    obtain ⟨G₀, C₀, hC₀⟩ :=
      exists_noiseless_circuit_succ m (fun y => f (Fin.cons false y))
    obtain ⟨G₁, C₁, hC₁⟩ :=
      exists_noiseless_circuit_succ m (fun y => f (Fin.cons true y))
    let w1 (w : ℕ) : ℕ := if w < m + 1 then w + 1 else (m + 2) + G₀ + (w - (m + 1))
    let C : BoolCircuit (m + 2) 3 (G₀ + G₁ + 1) :=
      { inputs := fun g j =>
          if h0 : g.1 < G₀ then
            ⟨(C₀.inputs ⟨g.1, h0⟩ j).1 + 1, by
              have hlt := (C₀.inputs ⟨g.1, h0⟩ j).2
              dsimp only at hlt
              omega⟩
          else if h1 : g.1 < G₀ + G₁ then
            let w := C₁.inputs ⟨g.1 - G₀, by omega⟩ j
            ⟨w1 w.1, by
              have hlt := w.2
              dsimp only at hlt
              dsimp only [w1]
              split_ifs <;> omega⟩
          else
            match j with
            | ⟨0, _⟩ => ⟨0, by omega⟩
            | ⟨1, _⟩ => ⟨w1 C₁.outWire.1, by
                have hlt := C₁.outWire.2
                dsimp only [w1]
                split_ifs <;> omega⟩
            | ⟨2, _⟩ => ⟨C₀.outWire.1 + 1, by have := C₀.outWire.2; omega⟩
        gateFn := fun g v =>
          if h0 : g.1 < G₀ then C₀.gateFn ⟨g.1, h0⟩ v
          else if h1 : g.1 < G₀ + G₁ then C₁.gateFn ⟨g.1 - G₀, by omega⟩ v
          else if v 0 then v 1 else v 2
        outWire := ⟨(m + 2) + (G₀ + G₁), by omega⟩ }
    refine ⟨G₀ + G₁ + 1, C, fun x => ?_⟩
    have heval₀ : ∀ (w : ℕ) (hw : w < (m + 1) + G₀),
        evalWire C x (fun _ => false) (w + 1) (by omega) =
          evalWire C₀ (x ∘ Fin.succ) (fun _ => false) w hw := by
      intro w
      induction w using Nat.strong_induction_on with
      | _ w ih =>
        intro hw
        rw [evalWire, evalWire]
        by_cases hlt : w < m + 1
        · have hlt' : w + 1 < m + 2 := by omega
          simp only [hlt, hlt', dite_true, Function.comp_apply, Fin.succ]
        · have hlt' : ¬ (w + 1 < m + 2) := by omega
          have hg0 : (w + 1) - (m + 2) < G₀ := by omega
          have hsub : (w + 1) - (m + 2) = w - (m + 1) := by omega
          simp only [hlt, hlt', dite_false, Bool.xor_false]
          change C.gateFn ⟨(w + 1) - (m + 2), _⟩ _ = C₀.gateFn ⟨w - (m + 1), _⟩ _
          simp only [C, hg0, dite_true]
          have hfin : (⟨(w + 1) - (m + 2), hg0⟩ : Fin G₀) = ⟨w - (m + 1), by omega⟩ := by
            ext; exact hsub
          rw [congrArg C₀.gateFn hfin]
          congr 1
          funext j
          have hidx : (C₀.inputs ⟨(w + 1) - (m + 2), hg0⟩ j).1 =
              (C₀.inputs ⟨w - (m + 1), by omega⟩ j).1 := by
            have : ∀ (a b : Fin G₀), a = b → (C₀.inputs a j).1 = (C₀.inputs b j).1 := by
              rintro a _ rfl; rfl
            exact this _ _ hfin
          have hltw : (C₀.inputs ⟨w - (m + 1), by omega⟩ j).1 < w := by
            have := (C₀.inputs ⟨w - (m + 1), by omega⟩ j).2
            dsimp only at this
            omega
          have hcong : ∀ {u v : ℕ} (hu : u < (m + 2) + (G₀ + G₁ + 1))
              (hv : v < (m + 2) + (G₀ + G₁ + 1)), u = v →
              evalWire C x (fun _ => false) u hu = evalWire C x (fun _ => false) v hv := by
            rintro u _ hu hv rfl; rfl
          refine (hcong _ (by omega) (congrArg (· + 1) hidx)).trans ?_
          exact ih _ hltw (by have := (C₀.inputs ⟨w - (m + 1), by omega⟩ j).2; dsimp only at this; omega)
    have heval₁ : ∀ (w : ℕ) (hw : w < (m + 1) + G₁),
        evalWire C x (fun _ => false) (w1 w) (by dsimp only [w1]; split_ifs <;> omega) =
          evalWire C₁ (x ∘ Fin.succ) (fun _ => false) w hw := by
      intro w
      induction w using Nat.strong_induction_on with
      | _ w ih =>
        intro hw
        by_cases hlt : w < m + 1
        · have hw1 : w1 w = w + 1 := by simp only [w1, hlt, ite_true]
          have hlt' : w1 w < m + 2 := by omega
          rw [evalWire, evalWire]
          simp only [hlt, hlt', dite_true, Function.comp_apply, Fin.succ]
          congr 1; ext; exact hw1
        · have hw1 : w1 w = (m + 2) + G₀ + (w - (m + 1)) := by simp only [w1, hlt, ite_false]
          have hlt' : ¬ (w1 w < m + 2) := by omega
          have hng0 : ¬ (w1 w - (m + 2) < G₀) := by omega
          have hg1 : w1 w - (m + 2) < G₀ + G₁ := by omega
          have hsub : w1 w - (m + 2) - G₀ = w - (m + 1) := by omega
          rw [evalWire, evalWire]
          simp only [hlt, hlt', dite_false, Bool.xor_false]
          change C.gateFn ⟨w1 w - (m + 2), _⟩ _ = C₁.gateFn ⟨w - (m + 1), _⟩ _
          simp only [C, hng0, hg1, dite_false, dite_true]
          have hfin : (⟨w1 w - (m + 2) - G₀, by omega⟩ : Fin G₁) = ⟨w - (m + 1), by omega⟩ := by
            ext; exact hsub
          rw [congrArg C₁.gateFn hfin]
          congr 1
          funext j
          have hidx : (C₁.inputs ⟨w1 w - (m + 2) - G₀, by omega⟩ j).1 =
              (C₁.inputs ⟨w - (m + 1), by omega⟩ j).1 := by
            have : ∀ (a b : Fin G₁), a = b → (C₁.inputs a j).1 = (C₁.inputs b j).1 := by
              rintro a _ rfl; rfl
            exact this _ _ hfin
          have hltw : (C₁.inputs ⟨w - (m + 1), by omega⟩ j).1 < w := by
            have := (C₁.inputs ⟨w - (m + 1), by omega⟩ j).2
            dsimp only at this
            omega
          have hcong : ∀ {u v : ℕ} (hu : u < (m + 2) + (G₀ + G₁ + 1))
              (hv : v < (m + 2) + (G₀ + G₁ + 1)), u = v →
              evalWire C x (fun _ => false) u hu = evalWire C x (fun _ => false) v hv := by
            rintro u _ hu hv rfl; rfl
          refine (hcong _ (by dsimp only [w1]; split_ifs <;> omega) (congrArg w1 hidx)).trans ?_
          exact ih _ hltw (by have := (C₁.inputs ⟨w - (m + 1), by omega⟩ j).2; dsimp only at this; omega)
    -- Evaluate the final MUX gate
    change evalWire C x (fun _ => false) ((m + 2) + (G₀ + G₁)) (by omega) = f x
    rw [evalWire]
    have hnot : ¬ ((m + 2) + (G₀ + G₁) < m + 2) := by omega
    have hng0 : ¬ ((m + 2) + (G₀ + G₁) - (m + 2) < G₀) := by omega
    have hng1 : ¬ ((m + 2) + (G₀ + G₁) - (m + 2) < G₀ + G₁) := by omega
    simp only [hnot, dite_false, Bool.xor_false]
    change C.gateFn ⟨(m + 2) + (G₀ + G₁) - (m + 2), _⟩ _ = f x
    simp only [C, hng0, hng1, dite_false]
    have hv0 : evalWire C x (fun _ => false) 0 (by omega) = x 0 := by
      rw [evalWire]; simp
    have hv1 : evalWire C x (fun _ => false) (w1 C₁.outWire.1)
        (by dsimp only [w1]; have := C₁.outWire.2; split_ifs <;> omega) =
        f (Fin.cons true (x ∘ Fin.succ)) := by
      rw [heval₁ C₁.outWire.1 C₁.outWire.2, hC₁]
    have hv2 : evalWire C x (fun _ => false) (C₀.outWire.1 + 1)
        (by have := C₀.outWire.2; omega) =
        f (Fin.cons false (x ∘ Fin.succ)) := by
      rw [heval₀ C₀.outWire.1 C₀.outWire.2, hC₀]
    change (if evalWire C x (fun _ => false) 0 (by omega) then
        evalWire C x (fun _ => false) (w1 C₁.outWire.1) _
      else
        evalWire C x (fun _ => false) (C₀.outWire.1 + 1) _) = f x
    rw [hv0, hv1, hv2]
    cases hx0 : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      rw [← hx0]
      exact Fin.cons_self_tail x
    · simp only [↓reduceIte]
      congr 1
      rw [← hx0]
      exact Fin.cons_self_tail x

/-- Every Boolean function on `n ≥ 1` variables is computed exactly by a noiseless
    `3`-input circuit. -/
theorem exists_noiseless_circuit_three {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → Bool) → Bool) :
    ∃ (G : ℕ) (C : BoolCircuit n 3 G),
      ∀ x : Fin n → Bool,
        evalWire C x (fun _ => false) C.outWire.1 C.outWire.2 = f x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact exists_noiseless_circuit_succ m f

/-- **Zero-noise achievability**: `δ = 0` admits reliable computation by `3`-input circuits. -/
theorem isReliablyComputable_zero : IsReliablyComputable 3 0 := by
  refine ⟨le_rfl, by norm_num, 1 / 2, by norm_num, fun n hn f => ?_⟩
  obtain ⟨G, C, hC⟩ := exists_noiseless_circuit_three hn f
  refine ⟨G, C, fun x => ?_⟩
  rw [circuitOutputProb_zero, hC x, sub_self, abs_zero]
  norm_num

/-- **Basic threshold bounds**: `0 ≤ noisyCircuitThreshold 3 ≤ 1 / 2`, certifying that
    `noisyCircuitThreshold 3` is a genuine supremum over a nonempty bounded set. -/
theorem noisyCircuitThreshold_bounds :
    0 ≤ noisyCircuitThreshold 3 ∧ noisyCircuitThreshold 3 ≤ 1 / 2 := by
  have hmem : (0 : ℝ) ∈ { δ : ℝ | IsReliablyComputable 3 δ } := isReliablyComputable_zero
  have hbdd : BddAbove { δ : ℝ | IsReliablyComputable 3 δ } :=
    ⟨1 / 2, fun δ hδ => le_of_lt hδ.2.1⟩
  exact ⟨le_csSup hbdd hmem, csSup_le ⟨0, hmem⟩ (fun δ hδ => le_of_lt hδ.2.1)⟩

end InfoTheory.Known.Certificates.VonNeumannNoisyCircuitThreshold
