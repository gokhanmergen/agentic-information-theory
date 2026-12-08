import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.InwardGrid
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.RationalMembership
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.FiniteSemidecision
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.IntegerCompiler

/-! Strict validity is semidecidable from rational non-membership and the inward lattice
approximation. The finite marked sets are determined by exact signed integer dot products. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Finset InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped BigOperators

def digitRows (d l : ℕ) : List (List ℕ) :=
  Nat.rec [[]] (fun _ rows =>
    (List.range (d + 1)).flatMap (fun i => rows.map (List.cons i))) l

theorem digitRows_spec (d l : ℕ) (xs : List ℕ) :
    xs ∈ digitRows d l ↔ xs.length = l ∧ ∀ x ∈ xs, x ≤ d := by
  induction l generalizing xs with
  | zero => cases xs <;> simp [digitRows]
  | succ l ih =>
    cases xs with
    | nil => simp [digitRows, List.mem_flatMap, List.mem_map]
    | cons a xs =>
      change a :: xs ∈ (List.range (d + 1)).flatMap (fun i => (digitRows d l).map (List.cons i)) ↔ _
      simp [List.mem_flatMap, List.mem_map, ih xs, and_left_comm, and_assoc, forall_eq_or_imp]

theorem prim_pow2 : Primrec (fun n : ℕ => 2 ^ n) :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id

theorem prim_digitRows : Primrec₂ digitRows := by
  have hAppend : Primrec₂ (fun d : ℕ => fun p : ℕ × List (List ℕ) =>
      (List.range (d + 1)).flatMap (fun i => p.2.map (List.cons i))) := by
    let A := ℕ × ℕ × List (List ℕ)
    have hr : Primrec (fun x : A => List.range (x.1 + 1)) :=
      Primrec.list_range.comp (Primrec.succ.comp Primrec.fst)
    have hm : Primrec₂ (fun (x : A) (i : ℕ) => x.2.2.map (List.cons i)) :=
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)).to₂
    exact (Primrec.list_flatMap hr hm).to₂
  exact Primrec.nat_rec (Primrec.const [[]]) hAppend

theorem prim_gridDenominator : Primrec₂ gridDenominator := by
  have hs : Primrec (fun n : ℕ => entropySliceDimension n) :=
    Primrec.nat_sub.comp prim_pow2 (Primrec.const 1)
  exact (Primrec.nat_mul.comp₂ (Primrec.succ.comp₂ Primrec₂.right)
    (Primrec.nat_mul.comp₂ (hs.comp₂ Primrec₂.left) (hs.comp₂ Primrec₂.left))).of_eq
    fun n k => by simp [gridDenominator, pow_two]

def coefficientMagnitude (c : IneqCode) : ℕ :=
  ((termsOf c).map (fun term => term.2.1 + term.2.2)).sum

theorem prim_coefficientMagnitude : Primrec coefficientMagnitude :=
  Primrec.list_sum (Primrec.list_map prim_termsOf
    (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂)

theorem coeffL1_le_coefficientMagnitude (c : IneqCode) : coeffL1 c.vector ≤ (coefficientMagnitude c : ℝ) := by
  have hRange : (List.finRange (2 ^ c.arity)).map Fin.val = List.range (2 ^ c.arity) := by
    apply List.ext_getElem
    · simp
    · simp
  let e := Equiv.ofBijective _
    (InfoTheory.Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective c.arity)
  rw [coeffL1, ← e.sum_comp (fun S => |c.vector S|)]
  unfold coefficientMagnitude termsOf
  rw [← hRange, List.map_map, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  change |(c.coefficients (e.symm (e i)) : ℝ)| ≤ ((c.atMask i.1).1 + (c.atMask i.1).2 : ℕ)
  rw [e.symm_apply_apply]
  simp only [IneqCode.coefficients, SignedCode.value, Int.cast_sub, Int.cast_natCast, Nat.cast_add, abs_le]
  have hp : 0 ≤ ((c.atMask i.1).1 : ℝ) := Nat.cast_nonneg _
  have hn : 0 ≤ ((c.atMask i.1).2 : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith

abbrev gridRow (c : IneqCode) (k : ℕ) (xs : List ℕ) : RationalEntropyCode :=
  let d := gridDenominator c.arity k
  (IneqCode.table c.1 (fun m => if m = 0 then (0, 0) else
    if m = 2 ^ c.arity - 1 then (d, 0) else (xs.getD m 0, 0)), d - 1)

theorem prim_gridRow :
    Primrec (fun p : (IneqCode × ℕ) × List ℕ => gridRow p.1.1 p.1.2 p.2) := by
  let A := (IneqCode × ℕ) × List ℕ
  have ha : Primrec (fun x : A => x.1.1.arity) :=
    IneqCode.prim_arity.comp (Primrec.fst.comp Primrec.fst)
  have hd : Primrec (fun x : A => gridDenominator x.1.1.arity x.1.2) :=
    prim_gridDenominator.comp ha (Primrec.snd.comp Primrec.fst)
  have ht : Primrec (fun x : A => 2 ^ x.1.1.arity - 1) :=
    Primrec.nat_sub.comp (prim_pow2.comp ha) (Primrec.const 1)
  refine (IneqCode.prim_table (α := A) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) ?_).pair
    (Primrec.pred.comp hd)
  have hentry : Primrec₂ (fun (x : A) (m : ℕ) => (x.2.getD m 0, (0 : ℕ))) :=
    (((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).pair
      (Primrec.const 0)).to₂
  exact (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const (0, 0))
    (Primrec.ite (Primrec.eq.comp Primrec.snd (ht.comp Primrec.fst))
      ((hd.comp Primrec.fst).pair (Primrec.const 0)) hentry)).to₂

private def marked (c : IneqCode) (k : ℕ) (xs : List ℕ) : Bool :=
  let v := gridRow c k xs
  let dot := dotSigned c v.1
  decide ((k + 1) * dot.1 ≤ (k + 1) * dot.2 + 2 * coefficientMagnitude c * (v.2 + 1))

private theorem prim_marked :
    Primrec₂ (fun (p : IneqCode × ℕ) (xs : List ℕ) => marked p.1 p.2 xs) := by
  let A := (IneqCode × ℕ) × List ℕ
  have hc : Primrec (fun x : A => x.1.1) := Primrec.fst.comp Primrec.fst
  have ht : Primrec (fun x : A => x.1.2 + 1) := Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
  have hd : Primrec (fun x : A => dotSigned x.1.1 (gridRow x.1.1 x.1.2 x.2).1) :=
    prim_dotSigned.comp hc (Primrec.fst.comp prim_gridRow)
  have hmag : Primrec (fun x : A => 2 * coefficientMagnitude x.1.1 * ((gridRow x.1.1 x.1.2 x.2).2 + 1)) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) (prim_coefficientMagnitude.comp hc))
      (Primrec.succ.comp (Primrec.snd.comp prim_gridRow))
  exact (Primrec.nat_le.decide.comp (Primrec.nat_mul.comp ht (Primrec.fst.comp hd))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp ht (Primrec.snd.comp hd)) hmag)).to₂

private def markedGrid (c : IneqCode) (k : ℕ) : List RationalEntropyCode :=
  (digitRows (gridDenominator c.arity k) (2 ^ c.arity)).filterMap fun xs =>
    if marked c k xs then some (gridRow c k xs) else none

private theorem prim_markedGrid : Primrec₂ markedGrid := by
  have ha : Primrec (fun c : IneqCode × ℕ => c.1.arity) :=
    IneqCode.prim_arity.comp Primrec.fst
  have hr : Primrec (fun c : IneqCode × ℕ => digitRows (gridDenominator c.1.arity c.2) (2 ^ c.1.arity)) :=
    prim_digitRows.comp (prim_gridDenominator.comp ha Primrec.snd) (prim_pow2.comp ha)
  have hf : Primrec₂ (fun (p : IneqCode × ℕ) (xs : List ℕ) =>
      if marked p.1 p.2 xs then some (gridRow p.1 p.2 xs) else none) :=
    ((Primrec.cond (show Primrec (fun p : (IneqCode × ℕ) × List ℕ => marked p.1.1 p.1.2 p.2) from
        prim_marked) (Primrec.option_some.comp prim_gridRow)
        (Primrec.const none)).of_eq fun _ => by rw [Bool.cond_eq_ite]).to₂
  exact Primrec.listFilterMap hr hf

theorem denom_pos (c : IneqCode) (k : ℕ) : 0 < gridDenominator c.arity k := by
  unfold gridDenominator entropySliceDimension
  have : 0 < c.arity := Nat.succ_pos _
  have hd : 0 < 2 ^ c.arity - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow this.ne')
  positivity

noncomputable def rowPoint (c : IneqCode) (k : ℕ) (xs : List ℕ) : Vector c.arity :=
  let v := gridRow c k xs
  (((v.2 + 1 : ℕ) : ℝ)⁻¹ • v.1.vector)

theorem rowPoint_atMask (c : IneqCode) (k : ℕ) (xs : List ℕ)
    (i : Fin (2 ^ c.arity)) :
    rowPoint c k xs (maskSubset c.arity i.1) =
      (if i.1 = 0 then 0 else if i.1 = 2 ^ c.arity - 1 then 1 else
        (xs.getD i.1 0 : ℝ) / gridDenominator c.arity k) := by
  have hp : 0 < gridDenominator c.arity k := denom_pos c k
  have hD : (0 : ℝ) < gridDenominator c.arity k := by exact_mod_cast hp
  have hk : gridDenominator c.arity k - 1 + 1 = gridDenominator c.arity k := by omega
  let e := Equiv.ofBijective _
    (InfoTheory.Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective c.arity)
  change ((gridDenominator c.arity k - 1 + 1 : ℕ) : ℝ)⁻¹ *
    ((gridRow c k xs).1.coefficients (e.symm (e i)) : ℝ) = _
  rw [e.symm_apply_apply, hk]
  simp only [IneqCode.coefficients, gridRow, IneqCode.atMask_table _ i.2]
  split_ifs <;> simp [SignedCode.value, hD.ne', div_eq_inv_mul]

theorem rowPoint_endpoints (c : IneqCode) (k : ℕ) (xs : List ℕ) :
    rowPoint c k xs ∅ = 0 ∧ rowPoint c k xs univ = 1 := by
  have hfull : 1 < 2 ^ c.arity := Nat.one_lt_two_pow (Nat.succ_ne_zero _)
  have h0 : maskSubset c.arity 0 = ∅ := by ext; simp [maskSubset]
  constructor
  · simpa [h0] using rowPoint_atMask c k xs ⟨0, Nat.two_pow_pos _⟩
  · simpa [maskSubset_top, Nat.sub_ne_zero_of_lt hfull] using
      rowPoint_atMask c k xs ⟨2 ^ c.arity - 1, by omega⟩

private theorem marked_spec (c : IneqCode) (k : ℕ) (xs : List ℕ) :
    marked c k xs = true ↔
      pairing c.vector (rowPoint c k xs) ≤ (2 * (coefficientMagnitude c : ℝ)) / (k + 1 : ℕ) := by
  let v := gridRow c k xs
  have hD : 0 < ((v.2 + 1 : ℕ) : ℝ) := by positivity
  have hk : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have he := evaluate_dotSigned c v.1 rfl
  have he' : ((dotSigned c v.1).value : ℝ) = pairing c.vector v.1.vector := by
    rw [IneqCode.pairing_vector]
    simpa only [finCongr_refl, Equiv.refl_toEmbedding, Finset.map_refl] using he
  let p := (dotSigned c v.1).1
  let q := (dotSigned c v.1).2
  change decide ((k + 1) * p ≤ (k + 1) * q + 2 * coefficientMagnitude c * (v.2 + 1)) = true ↔ _
  rw [decide_eq_true_eq]
  have hc :
      (k + 1) * p ≤ (k + 1) * q + 2 * coefficientMagnitude c * (v.2 + 1) ↔
      ((k + 1 : ℕ) : ℝ) * p ≤ ((k + 1 : ℕ) : ℝ) * q +
        2 * (coefficientMagnitude c : ℝ) * ((v.2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Iff.rfl :
      (k + 1) * p ≤ (k + 1) * q + 2 * coefficientMagnitude c * (v.2 + 1) ↔ _)
  rw [hc]
  change _ ↔ pairing c.vector ((((v.2 + 1 : ℕ) : ℝ)⁻¹) • v.1.vector) ≤ _
  rw [pairing_smul_right, ← he', ← div_eq_inv_mul, le_div_iff₀ hk,
    div_mul_eq_mul_div, div_le_iff₀ hD]
  simp only [SignedCode.value, Int.cast_sub, Int.cast_natCast]
  change _ ↔ ((p : ℝ) - q) * ((k + 1 : ℕ) : ℝ) ≤ _
  constructor <;> intro h <;> nlinarith only [h]

theorem re_strict_of_core_amem (hm : CoREPred AMEM) : REPred SIIP := by
  have hTest : REPred (fun p : IneqCode × ℕ => ∀ v ∈ markedGrid p.1 p.2, ¬ AMEM v) :=
    re_preimage (re_forall_mem_list hm) prim_markedGrid.to_comp
  apply (re_exists_nat hTest).of_eq
  intro c
  have hn : 0 < c.arity := Nat.succ_pos _
  constructor
  · rintro ⟨k, hk⟩
    by_contra hc
    obtain ⟨h, hh, hμ, _⟩ := exists_support_eq hn c.vector
    have hneg : pairing c.vector h ≤ 0 := by
      rw [← hμ]
      exact not_lt.mp hc
    obtain ⟨g, hgb, hg₀, hg₁, hg, herr⟩ := slice_inward_grid hn k h hh
    let xs := (List.finRange (2 ^ c.arity)).map fun i => g (maskSubset c.arity i.1)
    have hxs : xs ∈ digitRows (gridDenominator c.arity k) (2 ^ c.arity) := by
      rw [digitRows_spec]
      refine ⟨by simp [xs], ?_⟩
      intro y hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      exact hgb _
    have he : rowPoint c k xs = fun S => (g S : ℝ) / gridDenominator c.arity k := by
      ext S
      obtain ⟨i, rfl⟩ :=
        (InfoTheory.Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective
          c.arity).2 S
      rw [rowPoint_atMask]
      split_ifs with h0 h1
      · simp [h0, maskSubset, hg₀]
      · simp [h1, maskSubset_top, hg₁, (show (gridDenominator c.arity k : ℝ) ≠ 0 by
          exact_mod_cast (denom_pos c k).ne')]
      · simp [xs, List.getD_eq_getElem?_getD, i.2]
    have hr : pairing c.vector (rowPoint c k xs) ≤ 2 * (coefficientMagnitude c : ℝ) / (k + 1 : ℕ) := by
      have hbound := abs_pairing_le c.vector (rowPoint c k xs - h)
      rw [pairing_sub_right] at hbound
      calc
        pairing c.vector (rowPoint c k xs) ≤ (coeffL1 c.vector) * ‖rowPoint c k xs - h‖ :=
          by linarith [(le_abs_self _).trans hbound]
        _ ≤ (coefficientMagnitude c : ℝ) * (2 / (k + 1 : ℕ)) :=
          mul_le_mul (coeffL1_le_coefficientMagnitude c) (by rw [he]; exact herr)
            (norm_nonneg _) (Nat.cast_nonneg _)
        _ = _ := by ring
    have hv : gridRow c k xs ∈ markedGrid c k :=
      List.mem_filterMap.mpr ⟨xs, hxs, by simp [(marked_spec c k xs).mpr hr]⟩
    have hRow : rowPoint c k xs ∈ slice c.arity := by rwa [he]
    exact hk _ hv hRow.1
  · intro hc
    have hpos : 0 < support c.vector := hc
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * (coefficientMagnitude c : ℝ) / support c.vector)
    have hmargin : 2 * (coefficientMagnitude c : ℝ) / (k + 1 : ℕ) < support c.vector := by
      have he := (div_lt_iff₀ hpos).mp hk
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k + 1 : ℕ))]
      push_cast
      nlinarith
    refine ⟨k, fun v hv hvIn => ?_⟩
    obtain ⟨xs, _, hout⟩ := List.mem_filterMap.mp hv
    by_cases hm' : marked c k xs = true
    · have he : gridRow c k xs = v := by simpa [hm'] using hout
      subst v
      have hvSlice : rowPoint c k xs ∈ slice c.arity := ⟨hvIn, (rowPoint_endpoints c k xs).2⟩
      have hμ := support_le hn hvSlice (c := c.vector)
      exact (hμ.trans ((marked_spec c k xs).1 hm')).not_gt hmargin
    · simp [hm'] at hout

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for axiomName in ← Lean.collectAxioms
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.re_strict_of_core_amem do
    unless allowed.contains axiomName do
      throwError "Non-standard axiom {axiomName} in re_strict_of_core_amem"
