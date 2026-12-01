import InfoTheory.Problems.FourSourceEntropyCharacterization
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.FourSourceEntropyCharacterization`

The frozen statement asks whether the support function `fourSourceSupport P w` of the asymptotic
4-source entropy region `fourSourceEntropyRegion P ⊆ ℝ⁴` is algorithmically computable from
rational descriptions of `P` and signed rational weight vectors `w ∈ ℚ⁴`.

## Certified (about exactly these objects)
* `id_point_mem_fourSourceEntropyRegion` — taking `n = 1` and a bijection `f : (Fin 1 → X) ≃ Fin |X|`
  places `(0, H(Y₁ | X), H(Y₂ | X), H(Y₃ | X))` in `fourSourceEntropySet P ⊆ fourSourceEntropyRegion P`.
* `const_point_mem_fourSourceEntropyRegion` — taking `n = 1, K = 1`, constant `f`, places
  `(H(X), H(Y₁), H(Y₂), H(Y₃))` in `fourSourceEntropySet P ⊆ fourSourceEntropyRegion P`.
* `fourSourceEntropyRegion_bounded` — every `v ∈ fourSourceEntropyRegion P` satisfies
  `0 ≤ v.1 ≤ log₂ |X|`, `0 ≤ v.2.1 ≤ log₂ |Y₁|`, `0 ≤ v.2.2.1 ≤ log₂ |Y₂|`, `0 ≤ v.2.2.2 ≤ log₂ |Y₃|`.
* `fourSourceSupport_bdd` — `fourSourceSupport P w` is bounded below by the inner product with
  `(H(X), H(Y₁), H(Y₂), H(Y₃))` and bounded above by
  `|w.1| log₂|X| + |w.2.1| log₂|Y₁| + |w.2.2.1| log₂|Y₂| + |w.2.2.2| log₂|Y₃|`, certifying that
  the supremum is non-vacuous and finite for every signed weight vector `w ∈ ℝ⁴`.
* `instance_bounds` — explicit non-vacuity and finiteness bounds for every rational 4-source
  instance quantified in `Statement`.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.FourSourceEntropyCharacterization

open InfoTheory InfoTheory.Problems.FourSourceEntropyCharacterization

private lemma nonempty_of_probDist {α : Type*} [Fintype α] (P : ProbDist α) : Nonempty α := by
  by_contra h
  have _ : IsEmpty α := not_nonempty_iff.mp h
  have h1 := P.sum_one
  rw [Fintype.sum_empty] at h1
  norm_num at h1

private lemma shannonEntropy_map_injective {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (hf : Function.Injective f) (P : ProbDist α) :
    shannonEntropy (P.map f) = shannonEntropy P := by
  have ⟨a₀⟩ := nonempty_of_probDist P
  classical
  let g : β → α := fun b => if h : ∃ a, f a = b then Classical.choose h else a₀
  have hgf : ∀ a, g (f a) = a := fun a => by
    have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
    have hch : f (Classical.choose hex) = f a := Classical.choose_spec hex
    dsimp only [g]
    simp only [hex, ↓reduceDIte]
    exact hf hch
  have h1 : shannonEntropy (P.map f) ≤ shannonEntropy P :=
    InfoTheory.Bridge.shannonEntropy_map_le f P
  have h2 : shannonEntropy P ≤ shannonEntropy (P.map f) := by
    have hcomp : (P.map f).map g = P := by
      rw [InfoTheory.Bridge.map_comp_eq]
      have hgf_eq : g ∘ f = id := funext hgf
      rw [hgf_eq]
      unfold ProbDist.map
      congr
      funext a
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [← hcomp]
    exact InfoTheory.Bridge.shannonEntropy_map_le g (P.map f)
  exact le_antisymm h1 h2

private lemma map_pair_snd {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (Q : ProbDist Ω) (g₁ : Ω → α) (g₂ : Ω → β) :
    (Q.map (fun ω => (g₁ ω, g₂ ω))).snd = Q.map g₂ := by
  classical
  unfold ProbDist.snd ProbDist.map
  congr
  funext b
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (g₁ ω)]
  · by_cases h : g₂ ω = b <;> simp [h]
  · intro a _ hne
    simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma prodDist_one_map_eval {α : Type*} [Fintype α] (P : ProbDist α) :
    (prodDist P 1).map (fun z : Fin 1 → α => z 0) = P := by
  classical
  unfold ProbDist.map prodDist
  congr
  funext a
  rw [Finset.sum_eq_single (fun _ : Fin 1 => a)]
  · simp
  · intro z _ hne
    have h0 : z 0 ≠ a := by
      intro hz0
      apply hne
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      rw [hi, hz0]
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma condEntropy_map_prodCongr {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (Q : ProbDist (α₁ × β₁)) (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂) :
    condEntropy (Q.map (fun ab => (e₁ ab.1, e₂ ab.2))) = condEntropy Q := by
  unfold condEntropy
  have h1 : shannonEntropy (Q.map (fun ab => (e₁ ab.1, e₂ ab.2))) = shannonEntropy Q :=
    InfoTheory.Bridge.shannonEntropy_map_equiv (Equiv.prodCongr e₁ e₂) Q
  have h2 : (Q.map (fun ab => (e₁ ab.1, e₂ ab.2))).snd = Q.snd.map e₂ := by
    rw [map_pair_snd]
    have hQ : Q.snd = Q.map Prod.snd := by
      classical
      unfold ProbDist.snd ProbDist.map
      congr
      funext b
      symm
      rw [Fintype.sum_prod_type_right (fun ab : α₁ × β₁ => if ab.2 = b then Q.pmf ab else 0)]
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hQ, InfoTheory.Bridge.map_comp_eq]
    rfl
  rw [h1, h2, InfoTheory.Bridge.shannonEntropy_map_equiv e₂ Q.snd]

private lemma condEntropy_map_const_fin1 {Ω α : Type*} [Fintype Ω] [Fintype α]
    (Q : ProbDist Ω) (g : Ω → α) :
    condEntropy (Q.map (fun ω => (g ω, (⟨0, Nat.zero_lt_one⟩ : Fin 1)))) =
      shannonEntropy (Q.map g) := by
  unfold condEntropy
  have hjoint : shannonEntropy (Q.map (fun ω => (g ω, (⟨0, Nat.zero_lt_one⟩ : Fin 1)))) =
      shannonEntropy (Q.map g) := by
    have hcomp : Q.map (fun ω => (g ω, (⟨0, Nat.zero_lt_one⟩ : Fin 1))) =
        (Q.map g).map (fun a => (a, (⟨0, Nat.zero_lt_one⟩ : Fin 1))) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hcomp]
    exact shannonEntropy_map_injective
      (fun a => (a, (⟨0, Nat.zero_lt_one⟩ : Fin 1)))
      (fun _ _ h => (Prod.mk.inj h).1) (Q.map g)
  have hsnd : shannonEntropy (Q.map (fun ω => (g ω, (⟨0, Nat.zero_lt_one⟩ : Fin 1)))).snd = 0 := by
    have hle := InfoTheory.Bridge.shannonEntropy_le_log2_card
      (Q.map (fun ω => (g ω, (⟨0, Nat.zero_lt_one⟩ : Fin 1)))).snd
    have hge := InfoTheory.Bridge.shannonEntropy_nonneg
      (Q.map (fun ω => (g ω, (⟨0, Nat.zero_lt_one⟩ : Fin 1)))).snd
    have hcard : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
    rw [hcard] at hle
    simp only [Nat.cast_one, log2, Real.log_one, zero_div] at hle
    linarith
  rw [hjoint, hsnd, sub_zero]

private lemma prodDist_one_condEntropy_equiv {Ω α β γ : Type*}
    [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (g : Ω → α) (h : Ω → β) (e : β ≃ γ) :
    condEntropy ((prodDist P 1).map (fun z : Fin 1 → Ω => (fun i => g (z i), e (h (z 0))))) =
      condEntropy (P.map (fun ω => (g ω, h ω))) := by
  let e1 : α ≃ (Fin 1 → α) := (Equiv.funUnique (Fin 1) α).symm
  have hcomp :
      (prodDist P 1).map (fun z : Fin 1 → Ω => (fun i => g (z i), e (h (z 0)))) =
      (P.map (fun ω => (g ω, h ω))).map (fun ab => (e1 ab.1, e ab.2)) := by
    conv_rhs => rw [← prodDist_one_map_eval P]
    rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
    congr 1
    funext z
    ext i
    · have hi : i = 0 := Subsingleton.elim i 0
      simp [e1, hi]
    · rfl
  rw [hcomp]
  exact condEntropy_map_prodCongr (P.map (fun ω => (g ω, h ω))) e1 e

private lemma prodDist_one_const_condEntropy {Ω α : Type*} [Fintype Ω] [Fintype α]
    (P : ProbDist Ω) (g : Ω → α) :
    condEntropy ((prodDist P 1).map
      (fun z : Fin 1 → Ω => (fun i => g (z i), (⟨0, Nat.zero_lt_one⟩ : Fin 1)))) =
      shannonEntropy (P.map g) := by
  rw [condEntropy_map_const_fin1]
  let e1 : α ≃ (Fin 1 → α) := (Equiv.funUnique (Fin 1) α).symm
  have hcomp : (prodDist P 1).map (fun z => fun i : Fin 1 => g (z i)) = (P.map g).map e1 := by
    conv_rhs => rw [← prodDist_one_map_eval P]
    rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
    congr 1
    funext z i
    have hi : i = 0 := Subsingleton.elim i 0
    simp [e1, hi]
  rw [hcomp]
  exact InfoTheory.Bridge.shannonEntropy_map_equiv e1 (P.map g)

variable {X Y₁ Y₂ Y₃ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]

/-- Taking `n = 1` and a bijection `f : (Fin 1 → X) ≃ Fin |X|` yields the point
    `(0, H(Y₁ | X), H(Y₂ | X), H(Y₃ | X))` in `fourSourceEntropySet P ⊆ fourSourceEntropyRegion P`. -/
theorem id_point_mem_fourSourceEntropyRegion (P : ProbDist (X × Y₁ × Y₂ × Y₃)) :
    (0,
     condEntropy (P.map (fun t => (t.2.1, t.1))),
     condEntropy (P.map (fun t => (t.2.2.1, t.1))),
     condEntropy (P.map (fun t => (t.2.2.2, t.1)))) ∈ fourSourceEntropyRegion P := by
  apply subset_closure
  have ⟨t₀⟩ := nonempty_of_probDist P
  have _ : Nonempty X := ⟨t₀.1⟩
  let eX : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let f : (Fin 1 → X) → Fin (Fintype.card X) := fun x => eX (x 0)
  refine ⟨1, Fintype.card X, f, le_rfl, Fintype.card_pos, ?_⟩
  unfold fourSourceEntropyTuple
  dsimp only
  simp only [Nat.cast_one, div_one]
  have hX0 : condEntropy ((prodDist P 1).map
      (fun z => (fun i : Fin 1 => (z i).1, f (fun i => (z i).1)))) = 0 := by
    unfold condEntropy
    have hmap : (prodDist P 1).map (fun z => (fun i : Fin 1 => (z i).1, f (fun i => (z i).1))) =
        ((prodDist P 1).map (fun z => f (fun i => (z i).1))).map
          (fun k => (fun _ : Fin 1 => eX.symm k, k)) := by
      rw [InfoTheory.Bridge.map_comp_eq]
      congr 1
      funext z
      ext i
      · have hi : i = 0 := Subsingleton.elim i 0
        simp [f, hi]
      · rfl
    have hinj : Function.Injective (fun k : Fin (Fintype.card X) => (fun _ : Fin 1 => eX.symm k, k)) :=
      fun _ _ h => (Prod.mk.inj h).2
    have hjoint : shannonEntropy ((prodDist P 1).map
        (fun z => (fun i : Fin 1 => (z i).1, f (fun i => (z i).1)))) =
        shannonEntropy ((prodDist P 1).map (fun z => f (fun i => (z i).1))) := by
      rw [hmap]
      exact shannonEntropy_map_injective _ hinj _
    rw [hjoint, map_pair_snd, sub_self]
  have hY1 : condEntropy ((prodDist P 1).map
      (fun z => (fun i : Fin 1 => (z i).2.1, f (fun i => (z i).1)))) =
      condEntropy (P.map (fun t => (t.2.1, t.1))) :=
    prodDist_one_condEntropy_equiv P (fun t => t.2.1) (fun t => t.1) eX
  have hY2 : condEntropy ((prodDist P 1).map
      (fun z => (fun i : Fin 1 => (z i).2.2.1, f (fun i => (z i).1)))) =
      condEntropy (P.map (fun t => (t.2.2.1, t.1))) :=
    prodDist_one_condEntropy_equiv P (fun t => t.2.2.1) (fun t => t.1) eX
  have hY3 : condEntropy ((prodDist P 1).map
      (fun z => (fun i : Fin 1 => (z i).2.2.2, f (fun i => (z i).1)))) =
      condEntropy (P.map (fun t => (t.2.2.2, t.1))) :=
    prodDist_one_condEntropy_equiv P (fun t => t.2.2.2) (fun t => t.1) eX
  rw [hX0, hY1, hY2, hY3]

/-- Taking `n = 1, K = 1` and the constant function `f = 0` yields the marginal entropy point
    `(H(X), H(Y₁), H(Y₂), H(Y₃))` in `fourSourceEntropySet P ⊆ fourSourceEntropyRegion P`. -/
theorem const_point_mem_fourSourceEntropyRegion (P : ProbDist (X × Y₁ × Y₂ × Y₃)) :
    (shannonEntropy (P.map (fun t => t.1)),
     shannonEntropy (P.map (fun t => t.2.1)),
     shannonEntropy (P.map (fun t => t.2.2.1)),
     shannonEntropy (P.map (fun t => t.2.2.2))) ∈ fourSourceEntropyRegion P := by
  apply subset_closure
  refine ⟨1, 1, fun _ => ⟨0, Nat.zero_lt_one⟩, le_rfl, le_rfl, ?_⟩
  unfold fourSourceEntropyTuple
  dsimp only
  simp only [Nat.cast_one, div_one]
  rw [prodDist_one_const_condEntropy P (fun t => t.1),
      prodDist_one_const_condEntropy P (fun t => t.2.1),
      prodDist_one_const_condEntropy P (fun t => t.2.2.1),
      prodDist_one_const_condEntropy P (fun t => t.2.2.2)]

private lemma norm_condEntropy_le_log2_card {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    {n : ℕ} (hn : 1 ≤ n) (Q : ProbDist ((Fin n → α) × β)) :
    0 ≤ condEntropy Q / (n : ℝ) ∧ condEntropy Q / (n : ℝ) ≤ log2 (Fintype.card α : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine ⟨div_nonneg (InfoTheory.Bridge.condEntropy_nonneg Q) hnpos.le, ?_⟩
  rw [div_le_iff₀ hnpos]
  have hle := InfoTheory.Bridge.condEntropy_le_log2_card Q
  have hcard : (Fintype.card (Fin n → α) : ℝ) = (Fintype.card α : ℝ) ^ n := by
    simp
  rw [hcard] at hle
  have hlog : log2 ((Fintype.card α : ℝ) ^ n) = (n : ℝ) * log2 (Fintype.card α : ℝ) := by
    unfold log2
    rw [Real.log_pow, mul_div_assoc]
  rw [hlog] at hle
  linarith

/-- **Compactness / box bound.** Every vector `v ∈ fourSourceEntropyRegion P` lies in the box
    `[0, log₂|X|] × [0, log₂|Y₁|] × [0, log₂|Y₂|] × [0, log₂|Y₃|]`. -/
theorem fourSourceEntropyRegion_bounded (P : ProbDist (X × Y₁ × Y₂ × Y₃))
    {v : ℝ × ℝ × ℝ × ℝ} (hv : v ∈ fourSourceEntropyRegion P) :
    (0 ≤ v.1 ∧ v.1 ≤ log2 (Fintype.card X : ℝ)) ∧
    (0 ≤ v.2.1 ∧ v.2.1 ≤ log2 (Fintype.card Y₁ : ℝ)) ∧
    (0 ≤ v.2.2.1 ∧ v.2.2.1 ≤ log2 (Fintype.card Y₂ : ℝ)) ∧
    (0 ≤ v.2.2.2 ∧ v.2.2.2 ≤ log2 (Fintype.card Y₃ : ℝ)) := by
  have ⟨t₀⟩ := nonempty_of_probDist P
  have _ : Nonempty X := ⟨t₀.1⟩
  have _ : Nonempty Y₁ := ⟨t₀.2.1⟩
  have _ : Nonempty Y₂ := ⟨t₀.2.2.1⟩
  have _ : Nonempty Y₃ := ⟨t₀.2.2.2⟩
  let box : Set (ℝ × ℝ × ℝ × ℝ) :=
    Set.Icc 0 (log2 (Fintype.card X : ℝ)) ×ˢ
    (Set.Icc 0 (log2 (Fintype.card Y₁ : ℝ)) ×ˢ
    (Set.Icc 0 (log2 (Fintype.card Y₂ : ℝ)) ×ˢ
     Set.Icc 0 (log2 (Fintype.card Y₃ : ℝ))))
  have hclosed : IsClosed box :=
    isClosed_Icc.prod (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc))
  have hsub : fourSourceEntropySet P ⊆ box := by
    rintro u ⟨n, K, f, hn, _, rfl⟩
    unfold fourSourceEntropyTuple
    exact ⟨norm_condEntropy_le_log2_card hn _,
      norm_condEntropy_le_log2_card hn _,
      norm_condEntropy_le_log2_card hn _,
      norm_condEntropy_le_log2_card hn _⟩
  exact closure_minimal hsub hclosed hv

/-- **Finiteness and non-vacuity of the support function.** For any 4-source `P` and any signed
    weight vector `w ∈ ℝ⁴`, `fourSourceSupport P w` is bounded below by the inner product with
    `(H(X), H(Y₁), H(Y₂), H(Y₃))` and bounded above by
    `|w.1| log₂|X| + |w.2.1| log₂|Y₁| + |w.2.2.1| log₂|Y₂| + |w.2.2.2| log₂|Y₃|`. -/
theorem fourSourceSupport_bdd (P : ProbDist (X × Y₁ × Y₂ × Y₃)) (w : ℝ × ℝ × ℝ × ℝ) :
    w.1 * shannonEntropy (P.map (fun t => t.1)) +
      w.2.1 * shannonEntropy (P.map (fun t => t.2.1)) +
      w.2.2.1 * shannonEntropy (P.map (fun t => t.2.2.1)) +
      w.2.2.2 * shannonEntropy (P.map (fun t => t.2.2.2)) ≤ fourSourceSupport P w ∧
    fourSourceSupport P w ≤
      |w.1| * log2 (Fintype.card X : ℝ) +
      |w.2.1| * log2 (Fintype.card Y₁ : ℝ) +
      |w.2.2.1| * log2 (Fintype.card Y₂ : ℝ) +
      |w.2.2.2| * log2 (Fintype.card Y₃ : ℝ) := by
  let S : Set ℝ := { val : ℝ | ∃ v ∈ fourSourceEntropyRegion P,
    val = w.1 * v.1 + w.2.1 * v.2.1 + w.2.2.1 * v.2.2.1 + w.2.2.2 * v.2.2.2 }
  have hterm : ∀ (a : ℝ) {x b : ℝ}, 0 ≤ x → x ≤ b → a * x ≤ |a| * b := fun a {x b} hx hxb =>
    calc a * x ≤ |a * x| := le_abs_self _
      _ = |a| * |x| := abs_mul a x
      _ = |a| * x := by rw [abs_of_nonneg hx]
      _ ≤ |a| * b := mul_le_mul_of_nonneg_left hxb (abs_nonneg a)
  have hup : ∀ val ∈ S, val ≤
      |w.1| * log2 (Fintype.card X : ℝ) +
      |w.2.1| * log2 (Fintype.card Y₁ : ℝ) +
      |w.2.2.1| * log2 (Fintype.card Y₂ : ℝ) +
      |w.2.2.2| * log2 (Fintype.card Y₃ : ℝ) := by
    rintro val ⟨v, hv, rfl⟩
    have hb := fourSourceEntropyRegion_bounded P hv
    linarith [hterm w.1 hb.1.1 hb.1.2, hterm w.2.1 hb.2.1.1 hb.2.1.2,
      hterm w.2.2.1 hb.2.2.1.1 hb.2.2.1.2, hterm w.2.2.2 hb.2.2.2.1 hb.2.2.2.2]
  have hmem :
      w.1 * shannonEntropy (P.map (fun t => t.1)) +
      w.2.1 * shannonEntropy (P.map (fun t => t.2.1)) +
      w.2.2.1 * shannonEntropy (P.map (fun t => t.2.2.1)) +
      w.2.2.2 * shannonEntropy (P.map (fun t => t.2.2.2)) ∈ S :=
    ⟨_, const_point_mem_fourSourceEntropyRegion P, rfl⟩
  refine ⟨le_csSup ⟨_, hup⟩ hmem, csSup_le ⟨_, hmem⟩ hup⟩

/-- Bounds for every rational 4-source instance quantified in `Statement`. -/
theorem instance_bounds {kX k1 k2 k3 : ℕ}
    (v : Fin kX → Fin k1 → Fin k2 → Fin k3 → ℕ)
    (wX w1 w2 w3 : ℤ) (wDen : ℕ)
    (hv : 0 < ∑ x : Fin kX, ∑ y1 : Fin k1, ∑ y2 : Fin k2, ∑ y3 : Fin k3, v x y1 y2 y3) :
    let P := dist4OfWeights v hv
    let w : ℝ × ℝ × ℝ × ℝ :=
      ((wX : ℝ) / (wDen : ℝ), (w1 : ℝ) / (wDen : ℝ),
       (w2 : ℝ) / (wDen : ℝ), (w3 : ℝ) / (wDen : ℝ))
    w.1 * shannonEntropy (P.map (fun t => t.1)) +
      w.2.1 * shannonEntropy (P.map (fun t => t.2.1)) +
      w.2.2.1 * shannonEntropy (P.map (fun t => t.2.2.1)) +
      w.2.2.2 * shannonEntropy (P.map (fun t => t.2.2.2)) ≤ fourSourceSupport P w ∧
    fourSourceSupport P w ≤
      |w.1| * log2 (kX : ℝ) + |w.2.1| * log2 (k1 : ℝ) +
      |w.2.2.1| * log2 (k2 : ℝ) + |w.2.2.2| * log2 (k3 : ℝ) := by
  simpa using fourSourceSupport_bdd (dist4OfWeights v hv)
    ((wX : ℝ) / (wDen : ℝ), (w1 : ℝ) / (wDen : ℝ),
     (w2 : ℝ) / (wDen : ℝ), (w3 : ℝ) / (wDen : ℝ))

end InfoTheory.Known.Certificates.FourSourceEntropyCharacterization
