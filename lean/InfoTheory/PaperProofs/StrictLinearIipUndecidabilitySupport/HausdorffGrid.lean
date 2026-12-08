import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.EffectiveHausdorff
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.HausdorffSeparator
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.MarkedGrid

/-! Construct a rational Hausdorff approximation by screening a lattice with
all bounded integer objectives. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Finset InfoTheory.Problems.LinearInformationInequalityDecidability

private abbrev Index := ℕ × ℕ
private abbrev Scored := IneqCode × SignedCode

private theorem computable_list_map {X Y Z : Type*} [Primcodable X] [Primcodable Y]
    [Primcodable Z] (fallback : Y) {L : X → List Y} {g : X → Y → Z}
    (hL : Computable L) (hg : Computable₂ g) :
    Computable fun x => (L x).map (g x) := by
  have hs : Computable₂ (fun x (p : ℕ × List Z) => p.2 ++ [g x ((L x).getD p.1 fallback)]) :=
    ((Primrec.list_append).to_comp.comp (Computable.snd.comp Computable.snd)
      (Primrec.list_cons.to_comp.comp (hg.comp Computable.fst
        ((Primrec.list_getD fallback).to_comp.comp (hL.comp Computable.fst)
          (Computable.fst.comp Computable.snd))) (Computable.const []))).to₂
  refine (Computable.nat_rec (Primrec.list_length.to_comp.comp hL)
    (Computable.const []) hs).of_eq fun x => ?_
  generalize (L x) = xs at *
  have hr (j : ℕ) (hj : j ≤ xs.length) :
      Nat.rec [] (fun i acc => acc ++ [g x (xs.getD i fallback)]) j =
        (xs.take j).map (g x) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j < xs.length := by omega
      change Nat.rec [] (fun i acc => acc ++ [g x (xs.getD i fallback)]) j ++
        [g x (xs.getD j fallback)] = _
      rw [ih (by omega)]
      simp only [List.take_succ_eq_append_getElem hj', List.map_append,
        List.map_cons, List.map_nil, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj',
        Option.getD_some]
  simpa using hr xs.length le_rfl

private def dualScale (a k : ℕ) : ℕ := 16 * 2 ^ (a + 1) * (k + 1) ^ 2

private theorem prim_dualScale : Primrec₂ dualScale := by
  unfold dualScale
  simp only [pow_two]
  exact (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.const 16)
      (prim_pow2.comp (Primrec.succ.comp Primrec.fst)))
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd)
      (Primrec.succ.comp Primrec.snd))).to₂

private def primalPrecision (_a k : ℕ) : ℕ := 2 * k + 1

private theorem prim_primalPrecision : Primrec₂ primalPrecision :=
  (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂

private def dualDigits (a k : ℕ) : List (List ℕ) :=
  digitRows (2 * dualScale a k) (2 ^ (a + 1))

private theorem prim_dualDigits : Primrec₂ dualDigits :=
  (prim_digitRows.comp (Primrec.nat_mul.comp (Primrec.const 2) prim_dualScale)
    (prim_pow2.comp (Primrec.succ.comp Primrec.fst))).to₂

private def direction (a k : ℕ) (xs : List ℕ) : IneqCode :=
  IneqCode.table a fun m => (xs.getD m 0, dualScale a k)

private theorem prim_direction :
    Primrec₂ (fun (p : Index) (xs : List ℕ) => direction p.1 p.2 xs) := by
  let A := Index × List ℕ
  have hs : Primrec (fun x : A => dualScale x.1.1 x.1.2) :=
    prim_dualScale.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  have hrow : Primrec₂ (fun (x : A) (m : ℕ) => (x.2.getD m 0, dualScale x.1.1 x.1.2)) :=
    (((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).pair
      (hs.comp Primrec.fst)).to₂
  exact (IneqCode.prim_table (α := A) (Primrec.fst.comp Primrec.fst) hrow).to₂

private def scored (approx : IneqCode × ℕ → SignedCode) (p : Index) : List Scored :=
  (dualDigits p.1 p.2).map fun xs =>
    let c := direction p.1 p.2 xs
    (c, approx (c, 0))

private theorem computable_scored {approx : IneqCode × ℕ → SignedCode}
    (h : Computable approx) : Computable (scored approx) :=
  computable_list_map [] prim_dualDigits.to_comp
    (prim_direction.to_comp.pair
      (h.comp (prim_direction.to_comp.pair (Computable.const 0)))).to₂

private abbrev blankCode (a : ℕ) : IneqCode := (a, [])

private def candidateCode (p : Index) (xs : List ℕ) : RationalEntropyCode :=
  gridRow (blankCode p.1) (primalPrecision p.1 p.2) xs

private theorem prim_candidateCode : Primrec₂ candidateCode := by
  let A := Index × List ℕ
  have hblank : Primrec (fun x : A => blankCode x.1.1) :=
    (Primrec.fst.comp Primrec.fst).pair (Primrec.const [])
  have hp : Primrec (fun x : A => primalPrecision x.1.1 x.1.2) :=
    prim_primalPrecision.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  exact (prim_gridRow.comp ((hblank.pair hp).pair Primrec.snd)).to₂

private def meets (v : RationalEntropyCode) (q : Scored) : Bool :=
  let t := dotSigned q.1 v.1
  decide (t.2 + (v.2 + 1) * q.2.1 ≤ t.1 + (v.2 + 1) * (q.2.2 + 3))

private theorem prim_meets : Primrec₂ meets := by
  let W := RationalEntropyCode × Scored
  have ht : Primrec (fun x : W => dotSigned x.2.1 x.1.1) :=
    prim_dotSigned.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  have hd : Primrec (fun x : W => x.1.2 + 1) := Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
  have hq : Primrec (fun x : W => x.2.2) := Primrec.snd.comp Primrec.snd
  exact (Primrec.nat_le.decide.comp
    (Primrec.nat_add.comp (Primrec.snd.comp ht)
      (Primrec.nat_mul.comp hd (Primrec.fst.comp hq)))
    (Primrec.nat_add.comp (Primrec.fst.comp ht)
      (Primrec.nat_mul.comp hd (Primrec.nat_add.comp (Primrec.snd.comp hq) (Primrec.const 3))))).to₂

private def candidateDigits (p : Index) : List (List ℕ) :=
  digitRows (gridDenominator (p.1 + 1) (primalPrecision p.1 p.2)) (2 ^ (p.1 + 1))

private theorem prim_candidateDigits : Primrec candidateDigits :=
  prim_digitRows.comp (prim_gridDenominator.comp (Primrec.succ.comp Primrec.fst) prim_primalPrecision)
    (prim_pow2.comp (Primrec.succ.comp Primrec.fst))

private def keep (p : Index × List Scored) : List RationalEntropyCode :=
  (candidateDigits p.1).filterMap fun xs =>
    let v := candidateCode p.1 xs
    if p.2.all (meets v) then some v else none

private theorem prim_keep : Primrec keep := by
  let W := (Index × List Scored) × List ℕ
  have hv : Primrec (fun x : W => candidateCode x.1.1 x.2) :=
    prim_candidateCode.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have ht : Primrec (fun x : W => x.1.2.all (meets (candidateCode x.1.1 x.2))) :=
    Primrec.list_all (Primrec.snd.comp Primrec.fst)
      (prim_meets.comp₂ (hv.comp Primrec.fst).to₂ Primrec₂.right)
  have hf : Primrec (fun x : W =>
      if x.1.2.all (meets (candidateCode x.1.1 x.2)) then some (candidateCode x.1.1 x.2) else none) :=
    (Primrec.cond ht (Primrec.option_some.comp hv) (Primrec.const none)).of_eq
      fun x => Bool.cond_eq_ite _ _ _
  exact Primrec.listFilterMap (prim_candidateDigits.comp Primrec.fst) hf.to₂

private def finiteOutput (approx : IneqCode × ℕ → SignedCode) (p : Index) :
    List RationalEntropyCode := keep (p, scored approx p)

private theorem computable_finiteOutput {approx : IneqCode × ℕ → SignedCode}
    (h : Computable approx) : Computable (finiteOutput approx) :=
  prim_keep.to_comp.comp (Computable.id.pair (computable_scored h))

private theorem output_spec (approx : IneqCode × ℕ → SignedCode) (p : Index)
    (v : RationalEntropyCode) :
    v ∈ finiteOutput approx p ↔ ∃ xs ∈ candidateDigits p,
      candidateCode p xs = v ∧ ∀ q ∈ scored approx p, meets v q = true := by
  simp only [finiteOutput, keep, List.mem_filterMap]
  constructor
  · rintro ⟨xs, hxs, hout⟩
    split_ifs at hout with hall
    · have he := Option.some.inj hout
      refine ⟨xs, hxs, he, ?_⟩
      simpa only [he, List.all_eq_true] using hall
  · rintro ⟨xs, hxs, rfl, h⟩
    exact ⟨xs, hxs, if_pos (List.all_eq_true.mpr h)⟩

private theorem direction_atMask (a k : ℕ) (xs : List ℕ) (i : Fin (2 ^ (a + 1))) :
    (direction a k xs).vector (maskSubset (a + 1) i.1) =
      (xs.getD i.1 0 : ℝ) - dualScale a k := by
  let e := Equiv.ofBijective _ (InfoTheory.Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective (a + 1))
  change ((direction a k xs).coefficients (e.symm (e i)) : ℝ) = _
  rw [e.symm_apply_apply]
  simp [direction, IneqCode.coefficients, IneqCode.atMask_table _ i.2, SignedCode.value]

private theorem direction_complete (a k : ℕ) (c : Finset (Fin (a+1)) → ℤ)
    (hc : ∀ S, |c S| ≤ (dualScale a k : ℤ)) :
    ∃ xs ∈ dualDigits a k, (direction a k xs).vector = fun S => (c S : ℝ) := by
  let f (i : Fin (2 ^ (a+1))) := (c (maskSubset (a+1) i.val) + dualScale a k).toNat
  let xs := List.ofFn f
  have hz (S : Finset (Fin (a+1))) : 0 ≤ c S + (dualScale a k : ℤ) := by
    have h := (abs_le.mp (hc S)).1
    omega
  refine ⟨xs, ?_, ?_⟩
  · apply (digitRows_spec _ _ _).2
    refine ⟨by simp [xs], ?_⟩
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have h := (abs_le.mp (hc (maskSubset (a+1) i.val))).2
    dsimp [f]
    omega
  · ext S
    obtain ⟨i, rfl⟩ :=
      (InfoTheory.Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective (a+1)).2 S
    have hi : i.val < xs.length := by simpa [xs] using i.2
    rw [direction_atMask, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    simp only [xs, f, List.getElem_ofFn]
    have he := Int.toNat_of_nonneg (hz (maskSubset (a+1) i.val))
    rw [← Int.cast_natCast, he, Int.cast_add, Int.cast_natCast, add_sub_cancel_right]

private theorem meets_spec {a : ℕ} {c : IneqCode} (hc : c.arity = a+1)
    (v : RationalEntropyCode) (hv : v.1.arity = a+1) (z : SignedCode) :
    meets v (c,z) = true ↔
      (z.value : ℝ) - 3 ≤ pairing (IneqCode.vector (a,c.2)) (codePoint a v) := by
  obtain ⟨⟨a', C⟩, D⟩ := v
  obtain ⟨a'', C'⟩ := c
  have e' : a' = a := Nat.succ.inj hv
  have e'' : a'' = a := Nat.succ.inj hc
  subst a' a''
  let c : IneqCode := (a,C')
  let v : IneqCode := (a,C)
  let p := (dotSigned c v).1
  let q := (dotSigned c v).2
  have hdot : ((dotSigned c v).value : ℝ) = pairing c.vector v.vector := by
    rw [IneqCode.pairing_vector]
    simpa only [finCongr_refl, Equiv.refl_toEmbedding, Finset.map_refl]
      using evaluate_dotSigned c v rfl
  have hD : 0 < ((D+1 : ℕ) : ℝ) := by positivity
  change decide (q + (D+1) * z.1 ≤ p + (D+1) * (z.2+3)) = true ↔
    (z.value : ℝ) - 3 ≤ pairing c.vector (((D+1 : ℕ) : ℝ)⁻¹ • v.vector)
  rw [decide_eq_true_eq, pairing_smul_right, ← hdot, inv_mul_eq_div, le_div_iff₀ hD]
  simp only [SignedCode.value, Int.cast_sub, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
  constructor
  · intro h
    have hh : (q : ℝ) + (D+1) * z.1 ≤ (p : ℝ) + (D+1) * ((z.2 : ℝ)+3) := by exact_mod_cast h
    nlinarith only [hh]
  · intro h
    have hh : (q : ℝ) + (D+1) * z.1 ≤ (p : ℝ) + (D+1) * ((z.2 : ℝ)+3) := by nlinarith only [h]
    exact_mod_cast hh

private theorem candidate_point (a k : ℕ) (xs : List ℕ) :
    codePoint a (candidateCode (a,k) xs) =
      rowPoint (blankCode a) (primalPrecision a k) xs := rfl

private theorem candidate_in_box {a k : ℕ} {xs : List ℕ}
    (hx : xs ∈ candidateDigits (a,k)) (S : Finset (Fin (a+1))) :
    0 ≤ codePoint a (candidateCode (a,k) xs) S ∧ codePoint a (candidateCode (a,k) xs) S ≤ 1 := by
  rw [candidate_point]
  obtain ⟨i, rfl⟩ :=
    (InfoTheory.Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective (a+1)).2 S
  rw [rowPoint_atMask]
  split_ifs
  · norm_num
  · norm_num
  · have hu := (digitRows_spec _ _ _).1 hx
    have hi : i.1 < xs.length := by rw [hu.1]; exact i.2
    have hdgt := hu.2 xs[i.1] (List.getElem_mem hi)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hpos : (0 : ℝ) < gridDenominator (a+1) (primalPrecision a k) := by
      exact_mod_cast denom_pos (blankCode a) (primalPrecision a k)
    exact ⟨by positivity, (div_le_one hpos).2 (by exact_mod_cast hdgt)⟩

private theorem net_near {a k : ℕ} (x : Vector (a+1)) (hx : x ∈ slice (a+1)) :
    ∃ xs ∈ candidateDigits (a,k),
      codePoint a (candidateCode (a,k) xs) ∈ slice (a+1) ∧
      dist x (codePoint a (candidateCode (a,k) xs)) ≤ 1 / (k + 1 : ℕ) := by
  let j := primalPrecision a k
  let D := gridDenominator (a+1) j
  obtain ⟨g, hgb, hg₀, hg₁, hg, herr⟩ := slice_inward_grid (Nat.succ_pos a) j x hx
  let xs := (List.finRange (2 ^ (a+1))).map fun i => g (maskSubset (a+1) i.1)
  have hxs : xs ∈ candidateDigits (a,k) := by
    apply (digitRows_spec _ _ _).2
    refine ⟨by simp [xs], ?_⟩
    intro y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    exact hgb _
  have he : codePoint a (candidateCode (a,k) xs) = fun S => (g S : ℝ) / D := by
    rw [candidate_point]
    ext S
    obtain ⟨i, rfl⟩ :=
      (InfoTheory.Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective (a+1)).2 S
    rw [rowPoint_atMask]
    split_ifs with h0 h1
    · simp [h0, maskSubset, hg₀]
    · simp [h1, maskSubset_top, hg₁, D, j, (show (D : ℝ) ≠ 0 by
        exact_mod_cast (denom_pos (blankCode a) j).ne')]
    · simp [xs, List.getD_eq_getElem?_getD, i.2, D, j]
  refine ⟨xs, hxs, he.symm ▸ hg, ?_⟩
  rw [he, dist_comm, dist_eq_norm]
  refine herr.trans (le_of_eq ?_)
  push_cast
  simp only [j, primalPrecision, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  field_simp
  ring

/-- A computable support margin yields finite rational Hausdorff approximations
uniformly in the arity and precision. -/
theorem hausdorff_of_uniform_support (h : UniformSupportApproximation) :
    UniformHausdorffApproximation := by
  obtain ⟨approx, hApprox, hError⟩ := h
  refine ⟨finiteOutput approx, computable_finiteOutput hApprox, fun a k => ?_⟩
  let F : Set (Vector (a+1)) := codePoint a '' {v | v ∈ finiteOutput approx (a,k)}
  have hn := Nat.succ_pos a
  have hnear (x : Vector (a+1)) (hx : x ∈ slice (a+1)) :
      ∃ y ∈ F, dist x y ≤ 1 / (k+1 : ℕ) := by
    obtain ⟨xs, hxs, hyn, hyd⟩ := net_near x hx (k := k)
    let v := candidateCode (a,k) xs
    have hv : v ∈ finiteOutput approx (a,k) := (output_spec _ _ _).2 ⟨xs,hxs,rfl, by
      intro q hq
      obtain ⟨cs, _, rfl⟩ := List.mem_map.mp hq
      let c := direction a k cs
      have hErr := (abs_lt.mp (hError c 0)).2
      have hle := support_le hn (c := c.vector) hyn
      apply (meets_spec (a := a) (c := c) rfl v rfl _).2
      change ((approx (c,0)).value : ℝ) - 3 ≤ pairing c.vector (codePoint a v)
      change support c.vector ≤ pairing c.vector (codePoint a v) at hle
      norm_num at hErr
      linarith only [hle, hErr]⟩
    exact ⟨codePoint a v, ⟨v, hv, rfl⟩, hyd⟩
  have hback (x : Vector (a+1)) (hx : x ∈ F) :
      ∃ y ∈ slice (a+1), dist x y ≤ 1 / (k+1 : ℕ) := by
    obtain ⟨v,hv,rfl⟩ := hx
    have hv' : v.1.arity = a+1 := by
      obtain ⟨xs,_,rfl,_⟩ := (output_spec _ _ _).1 hv
      rfl
    have hb : ∀ S, 0 ≤ codePoint a v S ∧ codePoint a v S ≤ 1 := by
      obtain ⟨xs, hxs, rfl, _⟩ := (output_spec _ _ _).1 hv
      exact candidate_in_box hxs
    have hd : Metric.infDist (codePoint a v) (slice (a+1)) ≤ 1 / (k+1 : ℕ) := by
      by_contra! hfar
      have hfar' : 1 / ((k : ℝ) + 1) < Metric.infDist (codePoint a v) (slice (a+1)) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hfar
      obtain ⟨C, hC, hCmargin⟩ := exists_bounded_grid_separator (k := k) hn hb hfar'
      have hm (S : Finset (Fin (a+1))) : |C S| ≤ (dualScale a k : ℤ) := by
        apply abs_le.mpr
        simpa [dualScale, Fintype.card_finset, Fintype.card_fin] using hC S
      obtain ⟨cs,hcs,he⟩ := direction_complete a k C hm
      let c := direction a k cs
      have hmem : (c, approx (c,0)) ∈ scored approx (a,k) := List.mem_map.mpr ⟨cs,hcs,rfl⟩
      obtain ⟨xs,hxs,hxv,hpasses⟩ := (output_spec _ _ _).1 hv
      have ha := (meets_spec (a := a) (c := c) rfl v hv' _).1 (hpasses _ hmem)
      change ((approx (c,0)).value : ℝ) - 3 ≤ pairing c.vector (codePoint a v) at ha
      have herr := (abs_lt.mp (hError c 0)).1
      norm_num at herr
      change c.vector = _ at he
      rw [← he] at hCmargin
      let D : ℝ := Fintype.card (Finset (Fin (a+1)))
      let E : ℝ := pairing c.vector (codePoint a v)
      have hD : 1 ≤ D :=
        Nat.cast_le.mpr (Fintype.card_pos (α := Finset (Fin (a+1))))
      have hM : E + 15 * D ≤ support c.vector := hCmargin
      have hA : ((approx (c,0)).value : ℝ) - 3 ≤ E := ha
      have hbad : E + 15 * D < E + 4 :=
        (hM.trans_lt herr).trans_le (by linarith only [hA])
      linarith only [hbad, hD]
    obtain ⟨y,hy,he⟩ := (isCompact_slice (a+1)).exists_infDist_eq_dist (slice_nonempty hn) (codePoint a v)
    exact ⟨y,hy,he ▸ hd⟩
  refine ⟨?_, ?_, Metric.hausdorffDist_le_of_mem_dist (by positivity) hnear hback⟩
  · intro v hv
    obtain ⟨xs,_,rfl,_⟩ := (output_spec _ _ _).1 hv
    rfl
  · obtain ⟨x,hx⟩ := slice_nonempty hn
    obtain ⟨y,hy,_⟩ := hnear x hx
    exact ⟨y,hy⟩

/-- The six uniform conditions are equivalent under the co-enumerability of weak validity. -/
theorem strict_hierarchy_six_way (hIIP : CoREPred IIP) :
    (REPred SIIP ↔ CoREPred AMEM) ∧
    (REPred SIIP ↔ CompleteRESystem) ∧
    (REPred SIIP ↔ UniformRationalSupportApproximation) ∧
    (REPred SIIP ↔ UniformHausdorffApproximation) ∧
    (REPred SIIP ↔ OffBoundaryDecision) := by
  obtain ⟨h₂,h₃,h₄,h₆⟩ := strict_hierarchy_effective_equivalences hIIP
  exact ⟨h₂,h₃,h₄,
    ⟨fun h => hausdorff_of_uniform_support (approximate_support_of_re_strict hIIP h),
      re_strict_of_hausdorff_approximation⟩, h₆⟩

/-- Decidability in the frozen machine model implies all six conditions. -/
theorem six_way_collapse_of_frozen_statement (h : Statement) :
    REPred SIIP ∧ CoREPred AMEM ∧ CompleteRESystem ∧ UniformRationalSupportApproximation ∧
      UniformHausdorffApproximation ∧ OffBoundaryDecision := by
  obtain ⟨h₁,h₂,h₃,h₄,h₆⟩ := collapse_of_frozen_statement h
  exact ⟨h₁,h₂,h₃,uniform_support_iff_rational.1 h₄,hausdorff_of_uniform_support h₄,h₆⟩

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.StrictLinearIipUndecidability.hausdorff_of_uniform_support,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.strict_hierarchy_six_way,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.six_way_collapse_of_frozen_statement] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on nonstandard axiom {dependency}"
