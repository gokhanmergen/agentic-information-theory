import InfoTheory.PaperProofs.CascadeRateDistortionSupport.FiniteInformation

/-!
# The law of one source coordinate and its complement

Splitting off a coordinate of an iid word gives a product measure.
This identifies the independence needed for conditional entropy in the
tensorization argument.
-/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- The coordinates other than the specified index, with their original labels. -/
abbrev CascadeOther {n : ℕ} (i : Fin n) := {j : Fin n // j ≠ i}

noncomputable instance {n : ℕ} (i : Fin n) : Fintype (CascadeOther i) :=
  Fintype.ofFinite _

def cascadeSplitCoordinate {A : Type*} {n : ℕ} (i : Fin n) :
    (Fin n → A) ≃ A × (CascadeOther i → A) where
  toFun w := (w i,fun j => w j)
  invFun z j := if h : j = i then z.1 else z.2 ⟨j,h⟩
  left_inv w := by
    funext j
    dsimp only
    split
    · subst j; rfl
    · rfl
  right_inv z := by
    apply Prod.ext
    · simp
    · funext j
      simp [j.property]

/-- The iid product over an arbitrary finite index set. -/
def cascadeIndexedIid {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] (P : ProbDist A) :
    ProbDist (I → A) where
  pmf w := ∏ j, P.pmf (w j)
  nonneg _ := Finset.prod_nonneg fun _ _ => P.nonneg _
  sum_one := by
    classical
    rw [← Fintype.prod_sum]
    simp [P.sum_one]

/-- One selected source coordinate is independent of the word on its complement. -/
theorem cascade_iid_split_coordinate {A : Type*} [Fintype A] {n : ℕ}
    (P : ProbDist A) (i : Fin n) :
    (iidDist P n).map (cascadeSplitCoordinate i) =
      P.prod (cascadeIndexedIid (I := CascadeOther i) P) := by
  classical
  apply cascade_probDist_ext
  intro z
  let e : (Fin n → A) ≃ A × (CascadeOther i → A) := cascadeSplitCoordinate i
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single (e.symm z)]
  · have hh : cascadeSplitCoordinate i (e.symm z) = z := e.apply_symm_apply z
    rw [if_pos hh]
    let w := e.symm z
    have h := Finset.mul_prod_erase Finset.univ (fun j => P.pmf (w j)) (Finset.mem_univ i)
    have hp := Finset.prod_subtype (p := fun j : Fin n => j ≠ i)
      (F := inferInstanceAs (Fintype (CascadeOther i))) (Finset.univ.erase i) (by simp) (fun j => P.pmf (w j))
    change (∏ j, P.pmf (w j)) = _
    have hw₁ : w i = z.1 := congrArg Prod.fst hh
    have hw₂ (j : CascadeOther i) : w j = z.2 j := congrFun (congrArg Prod.snd hh) j
    rw [← h, hp, hw₁]
    simp only [hw₂, ProbDist.prod, cascadeIndexedIid]
  · intro w _ hw
    exact if_neg fun he => hw (e.injective (he.trans (e.apply_symm_apply z).symm))
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Pushforward of independent variables by separate deterministic maps. -/
theorem cascade_map_product {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (P : ProbDist A) (Q : ProbDist B) (f : A → C) (g : B → D) :
    (P.prod Q).map (Prod.map f g) = (P.map f).prod (Q.map g) := by
  classical
  apply cascade_probDist_ext
  rintro ⟨c,d⟩
  simp only [ProbDist.map, ProbDist.prod, Prod.map_apply, Prod.mk.injEq]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : f a = c <;> by_cases hb : g b = d <;> simp [ha,hb]

theorem cascadeEntropy_product {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (P : ProbDist A) (Q : ProbDist B) (f : A → C) (g : B → D) :
    cascadeEntropy (P.prod Q) (fun z => (f z.1,g z.2)) =
      cascadeEntropy P f + cascadeEntropy Q g := by
  simp only [cascadeEntropy]
  rw [show (fun z : A × B => (f z.1,g z.2)) = Prod.map f g from rfl, cascade_map_product,
    shannonEntropy_prod]

/-- A function of an independent variable contributes no information when
appended to the conditioning tuple. -/
theorem cascade_condEntropy_independent {A B C D E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (P : ProbDist A) (Q : ProbDist B) (f : A → C) (g : A → D) (h : B → E) :
    cascadeConditionalEntropy (P.prod Q) (fun z => f z.1) (fun z => (g z.1,h z.2)) =
      cascadeConditionalEntropy P f g := by
  have he := cascadeEntropy_reorder (P.prod Q) (fun z => (f z.1,g z.1,h z.2))
    (Equiv.prodAssoc C D E).symm
  change cascadeEntropy (P.prod Q) (fun z => ((f z.1,g z.1),h z.2)) =
    cascadeEntropy (P.prod Q) (fun z => (f z.1,g z.1,h z.2)) at he
  unfold cascadeConditionalEntropy
  rw [← he, cascadeEntropy_product P Q (fun z => (f z,g z)) h, cascadeEntropy_product P Q g h]
  ring

theorem cascade_entropy_iid {A : Type*} [Fintype A] (Q : ProbDist A) (n : ℕ) :
    shannonEntropy (iidDist Q n) = (n : ℝ) * shannonEntropy Q := by
  change shannonEntropy (piProdDist (fun _ : Fin n => Q)) = _
  rw [shannonEntropy_piProdDist]
  simp

/-- Conditional entropy of the two iid coordinate words, with no independence
assumption between the two letters at each coordinate. -/
theorem cascade_iid_condEntropy {X Y : Type*} [Fintype X] [Fintype Y]
    (P : ProbDist (X × Y)) (n : ℕ) :
    cascadeConditionalEntropy (iidDist P n) (fun w i => (w i).1) (fun w i => (w i).2) =
      (n : ℝ) * condEntropy P := by
  rw [cascadeConditionalEntropy_eq]
  change condEntropy ((iidDist P n).map (zipEquiv X Y n).symm) = _
  rw [cascade_iid_unzip]
  have hJ := shannonEntropy_map_equiv (zipEquiv X Y n).symm (iidDist P n)
  rw [cascade_iid_unzip] at hJ
  rw [condEntropy, hJ, jointIidDist_snd, condEntropy]
  rw [cascade_entropy_iid, cascade_entropy_iid]
  ring

/-- Every coordinate of an iid word has the original marginal. -/
theorem cascade_iid_coord {A : Type*} [Fintype A] {n : ℕ} (P : ProbDist A) (i : Fin n) :
    (iidDist P n).map (fun w => w i) = P := by
  classical
  apply cascade_probDist_ext
  intro a
  simp only [ProbDist.map]
  have h := iidDist_sum_coord P (fun z => if z = a then (1 : ℝ) else 0) i
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h

/-- Conditioning on the remaining source coordinates and side-information
coordinates leaves the conditional law of the selected side information unchanged. -/
theorem cascade_iid_condEntropy_coordinate {X Y : Type*} [Fintype X] [Fintype Y]
    {n : ℕ} (P : ProbDist (X × Y)) (i : Fin n) :
    cascadeConditionalEntropy (iidDist P n) (fun w => (w i).2)
      (fun w => ((fun j => (w j).1), (fun j : CascadeOther i => (w j).2))) =
        condEntropy (P.map Prod.swap) := by
  let B := CascadeOther i → Y
  let e : (Fin n → X) × B ≃ X × (CascadeOther i → X) × B :=
    ((cascadeSplitCoordinate i).prodCongr (Equiv.refl B)).trans
      (Equiv.prodAssoc X (CascadeOther i → X) B)
  have hR := cascadeConditionalEntropy_condition_reorder (iidDist P n) (fun w => (w i).2)
    (fun w => ((fun j => (w j).1), (fun j : CascadeOther i => (w j).2))) e
  have hS := cascadeConditionalEntropy_map_source (iidDist P n)
    (cascadeSplitCoordinate (A := X × Y) i) (fun z => z.1.2)
    (fun z => (z.1.1, (fun j => (z.2 j).1), (fun j => (z.2 j).2)))
  rw [cascade_iid_split_coordinate,
    cascade_condEntropy_independent P (cascadeIndexedIid (I := CascadeOther i) P) Prod.snd Prod.fst
      (fun w => ((fun j => (w j).1),(fun j => (w j).2)))] at hS
  have hP : cascadeConditionalEntropy P Prod.snd Prod.fst = condEntropy (P.map Prod.swap) :=
    cascadeConditionalEntropy_eq P Prod.snd Prod.fst
  refine hR.symm.trans ?_
  simpa [e,cascadeSplitCoordinate,Function.comp_def] using hS.symm.trans hP

end InfoTheory.PaperProofs.CascadeRateDistortion
