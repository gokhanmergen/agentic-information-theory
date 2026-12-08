import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Cone
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Input
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Penalization
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Recursion
import InfoTheory.Known.Certificates.LinearInformationInequalityDecidability

/-!
# Weak, strict, and conditional validity

All tests below use the frozen mask indexing. The strict and tight tests are on positive
arities and ignore the empty coordinate in their semantics.
-/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Set InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped BigOperators

private theorem code_arity_pos (c : IneqCode) : 0 < c.arity := Nat.succ_pos _

/-- Pass from the frozen bit-mask indexing to subset coordinates. -/
noncomputable def IneqCode.vector (c : IneqCode) : Vector c.arity :=
  fun S => (c.coefficients
    ((Equiv.ofBijective _
      (InfoTheory.Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective
        c.arity)).symm S) : ℝ)

theorem IneqCode.pairing_vector (c : IneqCode) (h : Vector c.arity) :
    pairing c.vector h = c.evaluate h := by
  let e : Fin (2 ^ c.arity) ≃ Finset (Fin c.arity) := Equiv.ofBijective _
    (InfoTheory.Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective c.arity)
  unfold pairing IneqCode.evaluate
  rw [← e.sum_comp (fun S => c.vector S * h S)]
  exact Finset.sum_congr rfl fun m _ => by
    change (c.coefficients (e.symm (e m)) : ℝ) * h (e m) = _
    rw [e.symm_apply_apply]
    rfl

theorem weak_iff_dual (c : IneqCode) : IIP c ↔ c.vector ∈ dual c.arity := by
  unfold IIP
  rw [InfoTheory.Known.Certificates.LinearInformationInequalityDecidability.isValid_iff_almostEntropic]
  exact forall_congr' fun h => imp_congr_right fun _ => by rw [IneqCode.pairing_vector]; rfl

theorem IIP_iff_weakOn (c : IneqCode) : IIP c ↔ WeakOn (slice c.arity) c.evaluate := by
  rw [weak_iff_dual, mem_dual_iff_slice]
  simp only [WeakOn, IneqCode.pairing_vector]

/-- Strict linear inequality problem. -/
def SIIP (c : IneqCode) : Prop := 0 < support c.vector

/-- The promised Shannon-type family. -/
def IsShannonCode (c : IneqCode) : Prop := c.vector ∈ shannonDual c.arity

def SIIPSh (c : IneqCode) : Prop := IsShannonCode c ∧ SIIP c

def UPP (c : IneqCode) : Prop := IsShannonCode c ∧ ∃ k, IIP (c.shift k false)

def TightSh (c : IneqCode) : Prop := IsShannonCode c ∧ support c.vector = 0

def OnDualBoundary (c : IneqCode) : Prop := c.vector ∈ frontier (dual c.arity)

theorem SIIP_iff_strictOn (c : IneqCode) : SIIP c ↔ StrictOn (slice c.arity) c.evaluate := by
  constructor
  · intro h
    exact ⟨support c.vector, h, fun x hx => by
      rw [← IneqCode.pairing_vector]
      exact support_le (code_arity_pos c) hx⟩
  · rintro ⟨ε, hε, h⟩
    exact hε.trans_le ((le_support_iff (code_arity_pos c)).2 fun x hx => by
      rw [IneqCode.pairing_vector]
      exact h x hx)

theorem SIIP_iff_interior (c : IneqCode) : SIIP c ↔ c.vector ∈ interior (dual c.arity) :=
  (interior_iff_support_pos (code_arity_pos c)).symm

theorem strict_shift (c : IneqCode) : SIIP c ↔ ∃ k, IIP (c.shift k false) := by
  rw [SIIP_iff_strictOn, strictOn_iff_exists_penalty (slice_nonempty (code_arity_pos c))]
  apply exists_congr
  intro k
  rw [IIP_iff_weakOn]
  unfold WeakOn
  refine forall_congr' fun x => imp_congr_right fun hx => ?_
  rw [IneqCode.evaluate_shift]
  simp [hx.2, sub_eq_add_neg]

theorem SIIPSh_eq_UPP : SIIPSh = UPP :=
  funext fun c => propext (and_congr_right fun _ => strict_shift c)

theorem IIP_iff_every_positive_shift (c : IneqCode) :
    IIP c ↔ ∀ k : ℕ, SIIP (c.shift (k + 1) true) := by
  rw [IIP_iff_weakOn, weakOn_iff_forall_shift]
  have h (k : ℕ) : SIIP (c.shift k true) ↔
      StrictOn (slice c.arity) (fun x => (k : ℝ) * c.evaluate x + 1) := by
    rw [SIIP_iff_strictOn]
    unfold StrictOn
    apply exists_congr
    intro a
    apply and_congr_right
    intro _
    refine forall_congr' fun x => imp_congr_right fun hx => ?_
    rw [IneqCode.evaluate_shift]
    simp [hx.2]
  constructor
  · exact fun g k => (h _).2 (g (k + 1) (Nat.succ_pos k))
  · intro g k hk
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = i + 1 := ⟨k - 1, by omega⟩
    exact (h _).1 (g i)

theorem tight_iff_boundary {c : IneqCode} (hc : IsShannonCode c) :
    TightSh c ↔ OnDualBoundary c :=
  (and_iff_right hc).trans (frontier_iff_support_zero (code_arity_pos c)).symm

theorem boundary_iff_not_SIIP {c : IneqCode} (hc : IsShannonCode c) :
    OnDualBoundary c ↔ ¬ SIIP c := by
  have hn : 0 ≤ support c.vector :=
    (mem_dual_iff_support_nonneg (code_arity_pos c)).1 (shannonDual_subset_dual _ hc)
  rw [OnDualBoundary, frontier_iff_support_zero (code_arity_pos c), SIIP, not_lt]
  exact ⟨fun h => le_of_eq h, fun h => le_antisymm h hn⟩

theorem shift_mono_of_shannon {c : IneqCode} (hc : IsShannonCode c)
    {i j : ℕ} (hij : i ≤ j) (hi : IIP (c.shift i false)) : IIP (c.shift j false) := by
  have hweak := mem_dual_iff_slice.1 (shannonDual_subset_dual _ hc)
  rw [IIP_iff_weakOn] at hi ⊢
  intro x hx
  have hP : 0 ≤ c.evaluate x := by simpa only [IneqCode.pairing_vector] using hweak x hx
  have hi' := hi x hx
  rw [IneqCode.evaluate_shift] at hi' ⊢
  have h := mul_le_mul_of_nonneg_right (show (i : ℝ) ≤ j by exact_mod_cast hij) hP
  linarith

/-- The conditional inputs store the arity once, since both coefficient tables share it. -/
abbrev ConditionalCode := IneqCode × List SignedCode

abbrev ConditionalCode.antecedent (c : ConditionalCode) : IneqCode := c.1

abbrev ConditionalCode.consequent (c : ConditionalCode) : IneqCode := (c.1.1, c.2)

/-- The actual shifted table `m Q + k P + H([n])`. -/
abbrev ConditionalCode.combine (c : ConditionalCode) (m k : ℕ) : IneqCode :=
  IneqCode.table c.1.1 fun i =>
    ((c.consequent.atMask i).scale m).add (((c.antecedent.atMask i).scale k).add
      (if i = 2 ^ c.1.arity - 1 then (1, 0) else (0, 0)))

theorem ConditionalCode.prim_combine : Primrec
    (fun x : ConditionalCode × ℕ × ℕ => x.1.combine x.2.1 x.2.2) := by
  let α := ConditionalCode × ℕ × ℕ
  have hp : Primrec (fun n : ℕ => 2 ^ n) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id
  have hlast : Primrec (fun x : α => 2 ^ x.1.1.arity - 1) :=
    Primrec.nat_sub.comp (hp.comp (IneqCode.prim_arity.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.const 1)
  have hA : Primrec (fun x : α => x.1.antecedent) := Primrec.fst.comp Primrec.fst
  have hQ : Primrec (fun x : α => x.1.consequent) :=
    (Primrec.fst.comp hA).pair (Primrec.snd.comp Primrec.fst)
  unfold ConditionalCode.combine
  apply IneqCode.prim_table (α := α) (Primrec.fst.comp hA)
  apply SignedCode.prim_add.comp₂
  · exact SignedCode.prim_scale.comp₂ (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).to₂
      (IneqCode.prim_atMask.comp₂ (hQ.comp₂ Primrec₂.left) Primrec₂.right)
  · apply SignedCode.prim_add.comp₂
    · exact SignedCode.prim_scale.comp₂ (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).to₂
        (IneqCode.prim_atMask.comp₂ (hA.comp₂ Primrec₂.left) Primrec₂.right)
    · exact (Primrec.ite (Primrec.eq.comp Primrec.snd (hlast.comp Primrec.fst))
        (Primrec.const (1, 0)) (Primrec.const (0, 0))).to₂

theorem ConditionalCode.evaluate_combine (c : ConditionalCode) (m k : ℕ)
    (h : Vector c.1.arity) :
    (c.combine m k).evaluate h =
      (m : ℝ) * c.consequent.evaluate h + (k : ℝ) * c.antecedent.evaluate h + h Finset.univ := by
  classical
  have hpos : 0 < 2 ^ c.1.arity := pow_pos (by decide) _
  let t : Fin (2 ^ c.1.arity) := ⟨2 ^ c.1.arity - 1, by omega⟩
  have hval (i : Fin (2 ^ c.1.arity)) :
      (c.combine m k).coefficients i = (m : ℤ) * c.consequent.coefficients i +
        ((k : ℤ) * c.antecedent.coefficients i + if i = t then 1 else 0) := by
    have ht : i.1 = 2 ^ c.1.arity - 1 ↔ i = t := (Fin.ext_iff (a := i) (b := t)).symm
    simp only [IneqCode.coefficients, ConditionalCode.combine, IneqCode.atMask_table _ i.2,
      SignedCode.value_add, SignedCode.value_scale, ht]
    split_ifs <;> rfl
  change (∑ i : Fin (2 ^ c.1.arity), ((c.combine m k).coefficients i : ℝ) *
    h (maskSubset c.1.arity i.1)) = _
  simp only [hval, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, IneqCode.evaluate]
  have htop : (∑ i : Fin (2 ^ c.1.arity), (Int.cast (if i = t then (1 : ℤ) else 0) : ℝ) *
      h (maskSubset c.1.arity i.1)) = h Finset.univ := by
    rw [Finset.sum_eq_single t]
    · simp [t, maskSubset_top]
    · intro i _ hi
      simp [hi]
    · simp
  rw [htop]
  ring

/-- Conditional validity on the entire almost-entropic cone. -/
def ACIIConclusion (c : ConditionalCode) : Prop :=
  ∀ h : Vector c.1.arity, InAlmostEntropicCone c.1.arity h →
    c.antecedent.evaluate h = 0 → 0 ≤ c.consequent.evaluate h

def ACII (c : ConditionalCode) : Prop := IsShannonCode c.antecedent ∧ ACIIConclusion c

theorem ACIIConclusion_iff_slice (c : ConditionalCode) :
    ACIIConclusion c ↔ ∀ h ∈ slice c.1.arity,
      c.antecedent.evaluate h = 0 → 0 ≤ c.consequent.evaluate h := by
  refine ⟨fun g h hh hp => g h hh.1 hp, fun g h hh hp => ?_⟩
  have hpoly := InfoTheory.Known.almostEntropic_isPolymatroid hh
  rcases (InfoTheory.Known.polymatroid_nonneg hpoly Finset.univ).eq_or_lt with ht | ht
  · have hz := polymatroid_zero_of_top_zero hpoly ht.symm
    simp [hz, ← IneqCode.pairing_vector]
  · let a := h Finset.univ
    have hs : a⁻¹ • h ∈ slice c.1.arity :=
      ⟨almostEntropic_smul hh (inv_nonneg.mpr ht.le), inv_mul_cancel₀ ht.ne'⟩
    simp only [← IneqCode.pairing_vector] at g hp ⊢
    have hz : pairing c.antecedent.vector (a⁻¹ • h) = 0 := by
      simp [hp]
    have hg := g _ hs hz
    rw [pairing_smul_right] at hg
    exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr ht)).mp hg

/-- The two penalty characterizations of ACII, for every valid antecedent. -/
theorem ACIIConclusion_iff_penalties (c : ConditionalCode) (hP : IIP c.antecedent) :
    (ACIIConclusion c ↔ ∀ m : ℕ, ∃ k, IIP (c.combine (m + 1) k)) ∧
    (ACIIConclusion c ↔ ∀ m : ℕ, ∃ k, SIIP (c.combine (m + 1) k)) := by
  rw [ACIIConclusion_iff_slice]
  have hcont (d : IneqCode) : Continuous d.evaluate := by
    exact (continuous_pairing_right d.vector).congr fun x => IneqCode.pairing_vector d x
  have hh := conditionalOn_iff_penalty (isCompact_slice c.1.arity)
    c.antecedent.evaluate c.consequent.evaluate (hcont _) (hcont _) ((IIP_iff_weakOn _).1 hP)
  have eqWeak (m k : ℕ) :
      IIP (c.combine m k) ↔ WeakOn (slice c.1.arity)
        (fun x => (m : ℝ) * c.consequent.evaluate x +
          (k : ℝ) * c.antecedent.evaluate x + 1) := by
    rw [IIP_iff_weakOn]
    exact forall_congr' fun x => imp_congr_right fun (hx : x ∈ slice c.1.arity) => by
      rw [ConditionalCode.evaluate_combine, hx.2]
  have eqStrict (m k : ℕ) :
      SIIP (c.combine m k) ↔ StrictOn (slice c.1.arity)
        (fun x => (m : ℝ) * c.consequent.evaluate x +
          (k : ℝ) * c.antecedent.evaluate x + 1) := by
    rw [SIIP_iff_strictOn]
    apply exists_congr
    intro ε
    apply and_congr_right
    intro _
    exact forall_congr' fun x => imp_congr_right fun (hx : x ∈ slice c.1.arity) => by
      rw [ConditionalCode.evaluate_combine, hx.2]
  have shiftQuant (X : ℕ → Prop) :
      (∀ m : ℕ, 0 < m → X m) ↔ ∀ m : ℕ, X (m + 1) := by
    constructor
    · exact fun h m => h (m + 1) (Nat.succ_pos m)
    · intro h m hm
      obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
      exact h l
  simp only [eqWeak, eqStrict]
  exact ⟨hh.1.trans (shiftQuant _), hh.2.trans (shiftQuant _)⟩

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.weak_iff_dual,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.SIIPSh_eq_UPP,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.SIIP_iff_interior,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.IIP_iff_every_positive_shift,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.boundary_iff_not_SIIP,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.shift_mono_of_shannon,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.ConditionalCode.prim_combine,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.ACIIConclusion_iff_penalties] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
