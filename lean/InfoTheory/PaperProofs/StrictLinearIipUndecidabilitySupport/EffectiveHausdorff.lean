import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.HausdorffSupport
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.CollapseConsequences

/-! A computable finite rational Hausdorff approximation semidecides positive support.
The exact test clears the denominator of each rational point in the finite output list. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

private abbrev SampleCode := ℕ × List (List SignedCode)

private noncomputable def samplePoint (a : ℕ) (denPred : ℕ) (row : List SignedCode) :
    Vector (a + 1) := ((denPred + 1 : ℕ) : ℝ)⁻¹ • IneqCode.vector (a, row)

/-- Decode a rational point in a specified arity using its numerator table. -/
noncomputable def codePoint (a : ℕ) (v : RationalEntropyCode) : Vector (a + 1) :=
  samplePoint a v.2 v.1.2

/-- Uniform computable finite rational approximations of positive-arity entropy slices.
The output has the requested arity and is nonempty. -/
def UniformHausdorffApproximation : Prop :=
  ∃ output : ℕ × ℕ → List RationalEntropyCode, Computable output ∧ ∀ a k,
    let F := codePoint a '' {v | v ∈ output (a, k)}
    (∀ v ∈ output (a, k), v.1.arity = a + 1) ∧ F.Nonempty ∧
      Metric.hausdorffDist (slice (a + 1)) F ≤ 1 / (k + 1 : ℕ)

private def testRow (c : IneqCode) (k d : ℕ) (row : List SignedCode) : Bool :=
  let z := dotSigned c (c.1, row)
  decide ((k + 1) * z.2 + coefficientMagnitude c * (d + 1) < (k + 1) * z.1)

private theorem prim_testRow :
    Primrec₂ (fun (x : IneqCode × ℕ × SampleCode) row => testRow x.1 x.2.1 x.2.2.1 row) := by
  let A := (IneqCode × ℕ × SampleCode) × List SignedCode
  have hc : Primrec (fun p : A => p.1.1) := Primrec.fst.comp Primrec.fst
  have hright : Primrec (fun p : A => p.1.2) := Primrec.snd.comp Primrec.fst
  have hk : Primrec (fun p : A => p.1.2.1 + 1) := Primrec.succ.comp (Primrec.fst.comp hright)
  have hden : Primrec (fun p : A => p.1.2.2.1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp hright))
  have hz : Primrec (fun p : A => dotSigned p.1.1 (p.1.1.1, p.2)) :=
    prim_dotSigned.comp hc ((Primrec.fst.comp hc).pair Primrec.snd)
  exact (Primrec.nat_lt.decide.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hk (Primrec.snd.comp hz))
      (Primrec.nat_mul.comp (prim_coefficientMagnitude.comp hc) hden))
    (Primrec.nat_mul.comp hk (Primrec.fst.comp hz))).to₂

private theorem testRow_spec (c : IneqCode) (k d : ℕ) (row : List SignedCode) :
    testRow c k d row = true ↔
      (coefficientMagnitude c : ℝ) / (k + 1 : ℕ) <
        pairing c.vector (samplePoint c.1 d row) := by
  have hD : 0 < ((d + 1 : ℕ) : ℝ) := by positivity
  have hk : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  let y : IneqCode := (c.1, row)
  have he := evaluate_dotSigned c y rfl
  have he' : ((dotSigned c y).value : ℝ) = pairing c.vector y.vector := by
    rw [IneqCode.pairing_vector]
    simpa only [finCongr_refl, Equiv.refl_toEmbedding, Finset.map_refl] using he
  let p := (dotSigned c y).1
  let q := (dotSigned c y).2
  change decide ((k + 1) * q + coefficientMagnitude c * (d + 1) < (k + 1) * p) = true ↔ _
  rw [decide_eq_true_eq]
  have hc :
      (k + 1) * q + coefficientMagnitude c * (d + 1) < (k + 1) * p ↔
      ((k + 1 : ℕ) : ℝ) * q + (coefficientMagnitude c : ℝ) * ((d + 1 : ℕ) : ℝ) <
        ((k + 1 : ℕ) : ℝ) * p := by
    exact_mod_cast (Iff.rfl : (k + 1) * q + coefficientMagnitude c * (d + 1) < (k + 1) * p ↔ _)
  rw [hc]
  change _ ↔ _ < pairing c.vector ((((d + 1 : ℕ) : ℝ)⁻¹) • y.vector)
  rw [pairing_smul_right, ← he', ← div_eq_inv_mul, div_lt_iff₀ hk, div_mul_eq_mul_div,
    lt_div_iff₀ hD]
  simp only [SignedCode.value, Int.cast_sub, Int.cast_natCast]
  change _ ↔ _ < ((p : ℝ) - q) * ((k + 1 : ℕ) : ℝ)
  constructor <;> intro h <;> nlinarith only [h]

private theorem pairing_distance_le (c : IneqCode) (x y : Vector c.arity)
    (d : ℝ) (h : dist x y ≤ d) :
    |pairing c.vector x - pairing c.vector y| ≤ (coefficientMagnitude c : ℝ) * d := by
  rw [dist_eq_norm] at h
  rw [← pairing_sub_right]
  exact (abs_pairing_le _ _).trans
    (mul_le_mul (coeffL1_le_coefficientMagnitude c) h (norm_nonneg _) (Nat.cast_nonneg _))

/-- Computable Hausdorff approximation implies strict semidecidability, using only the supplied finite
approximations and the exact arithmetic of the frozen coefficient encoding. -/
theorem re_strict_of_hausdorff_approximation (h : UniformHausdorffApproximation) :
    REPred SIIP := by
  obtain ⟨samples, hSamples, hSpec⟩ := h
  let stage (c : IneqCode) (k : ℕ) : Bool :=
    (samples (c.1, k + 1)).all (fun v => testRow c k v.2 v.1.2)
  let A := IneqCode × ℕ × List RationalEntropyCode
  let B := A × RationalEntropyCode
  have hDen : Primrec (fun p : B => p.2.2) := Primrec.snd.comp Primrec.snd
  have hRow : Primrec (fun p : B => p.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hC : Primrec (fun p : B => p.1.1) := Primrec.fst.comp Primrec.fst
  have hK : Primrec (fun p : B => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hArgs : Primrec (fun p : B => (p.1.1, p.1.2.1, (p.2.2, ([] : List (List SignedCode))))) :=
    hC.pair (hK.pair (hDen.pair (Primrec.const [])))
  have hTest : Primrec₂ (fun (p : A) (v : RationalEntropyCode) => testRow p.1 p.2.1 v.2 v.1.2) :=
    (prim_testRow.comp hArgs hRow).to₂
  have hPrim : Primrec (fun x : A => x.2.2.all (fun v => testRow x.1 x.2.1 v.2 v.1.2)) :=
    Primrec.list_all (Primrec.snd.comp Primrec.snd) hTest
  have hstage : Computable₂ stage :=
    hPrim.to_comp.comp (Computable.fst.pair (Computable.snd.pair
      (hSamples.comp ((Computable.fst.comp Computable.fst).pair
        (Computable.succ.comp Computable.snd)))))
  refine re_iff_stage.2 ⟨stage, hstage, fun c => ?_⟩
  have hn : 0 < c.arity := Nat.succ_pos _
  have hDist (k : ℕ) :
      Metric.hausdorffDist (slice c.arity)
        (codePoint c.1 '' {v | v ∈ samples (c.1, k + 1)}) < 1 / (k + 1 : ℕ) := by
    refine ((hSpec c.1 (k + 1)).2.2).trans_lt ?_
    exact div_lt_div_of_pos_left zero_lt_one (by positivity) (by exact_mod_cast Nat.lt_succ_self (k + 1))
  have hFinite (k : ℕ) :
      Metric.hausdorffEDist (slice c.arity)
        (codePoint c.1 '' {v | v ∈ samples (c.1, k + 1)}) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (slice_nonempty hn) (hSpec c.1 (k + 1)).2.1
      (isCompact_slice c.arity).isBounded
      (((samples (c.1, k + 1)).finite_toSet.image (codePoint c.1)).isCompact.isBounded)
  constructor
  · intro hs
    have hpos : 0 < support c.vector := hs
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * (coefficientMagnitude c : ℝ) / support c.vector)
    have he : (2 * (coefficientMagnitude c : ℝ)) / (k + 1 : ℕ) < support c.vector := by
      have hmul := (div_lt_iff₀ hpos).1 hk
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k + 1 : ℕ))]
      push_cast
      nlinarith
    refine ⟨k, List.all_eq_true.mpr fun y hy => (testRow_spec c k y.2 y.1.2).2 ?_⟩
    have hF : codePoint c.1 y ∈ codePoint c.1 '' {v | v ∈ samples (c.1, k + 1)} := ⟨y, hy, rfl⟩
    have hDist' := hDist k
    rw [Metric.hausdorffDist_comm] at hDist'
    have hFinite' := hFinite k
    rw [Metric.hausdorffEDist_comm] at hFinite'
    obtain ⟨x, hx, hd⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hF hDist' hFinite'
    change (coefficientMagnitude c : ℝ) / (k + 1 : ℕ) < pairing c.vector (codePoint c.1 y)
    have hbound := (neg_abs_le _).trans' (neg_le_neg (pairing_distance_le c _ _ _ hd.le))
    have hmin := support_le hn hx (c := c.vector)
    rw [div_eq_mul_inv] at hbound he ⊢
    nlinarith only [hbound, he, hmin]
  · rintro ⟨k, hk⟩
    obtain ⟨x, hx, he, _⟩ := exists_support_eq hn c.vector
    obtain ⟨_, ⟨y, hy, rfl⟩, hd⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx (hDist k) (hFinite k)
    have htest : (coefficientMagnitude c : ℝ) / (k + 1 : ℕ) < pairing c.vector (codePoint c.1 y) :=
      (testRow_spec c k y.2 y.1.2).1 (List.all_eq_true.mp hk y hy)
    have hbound := (neg_abs_le _).trans' (neg_le_neg (pairing_distance_le c _ _ _ hd.le))
    unfold SIIP
    rw [he]
    rw [div_eq_mul_inv] at htest hbound
    nlinarith only [htest, hbound]

theorem approximate_support_of_hausdorff_approximation
    (hIIP : CoREPred IIP) (h : UniformHausdorffApproximation) :
    UniformRationalSupportApproximation :=
  uniform_support_iff_rational.1
    (approximate_support_of_re_strict hIIP (re_strict_of_hausdorff_approximation h))

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.re_strict_of_hausdorff_approximation,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.approximate_support_of_hausdorff_approximation] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
