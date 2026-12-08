import Mathlib.Computability.Reduce
import Lean.Util.CollectAxioms

/-!
# Effective witness searches

The arithmetical hierarchy is expressed using Mathlib's partial-recursive predicates.
A stage witness is a bounded computation of the corresponding partial-recursive code.
-/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

/-- The complements of recursively enumerable predicates. -/
def CoREPred {α : Type*} [Primcodable α] (p : α → Prop) : Prop :=
  REPred fun a => ¬p a

variable {α β : Type*} [Primcodable α] [Primcodable β]

theorem re_preimage {p : β → Prop} (hp : REPred p) {f : α → β} (hf : Computable f) :
    REPred fun a => p (f a) :=
  (show Partrec (fun b : β => Part.assert (p b) fun _ => Part.some ()) from hp).comp hf

theorem not_core_of_re_of_not_computable {p : α → Prop}
    (hp : REPred p) (hn : ¬ ComputablePred p) : ¬ CoREPred p :=
  fun hc => hn (ComputablePred.computable_iff_re_compl_re'.2 ⟨hp, hc⟩)

theorem not_core_of_reduction {p : α → Prop} {q : β → Prop}
    (hr : p ≤₀ q) (hp : ¬ CoREPred p) : ¬ CoREPred q := by
  rintro hq
  obtain ⟨f, hf, hiff⟩ := hr
  exact hp ((re_preimage hq hf).of_eq fun a => (not_congr (hiff a)).symm)

theorem re_iff_stage {p : α → Prop} :
    REPred p ↔ ∃ stage : α → ℕ → Bool, Computable₂ stage ∧
      ∀ a, p a ↔ ∃ k, stage a k = true := by
  constructor
  · intro hp
    let F (a : α) : Part Unit := Part.assert (p a) fun _ => Part.some ()
    have hF : Partrec F := hp
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.bind_decode₂_iff.1 hF)
    let stage (a : α) (k : ℕ) := (c.evaln k (Encodable.encode a)).isSome
    refine ⟨stage, ?_, fun a => ?_⟩
    · exact (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
        ((Primrec.snd.pair (Primrec.const c)).pair (Primrec.encode.comp Primrec.fst)))).to_comp
    · have heval : c.eval (Encodable.encode a) = (F a).map Encodable.encode := by
        rw [hc]
        simp
      have hdom : (c.eval (Encodable.encode a)).Dom ↔ p a := by
        rw [heval]
        simp [F, Part.dom_iff_mem]
      rw [← hdom]
      simp only [Part.dom_iff_mem, Nat.Partrec.Code.evaln_complete]
      constructor
      · rintro ⟨x, k, hk⟩
        exact ⟨k, by simp [stage, Option.mem_def.mp hk]⟩
      · rintro ⟨k, hk⟩
        rcases e : c.evaln k (Encodable.encode a) with - | x
        · simp [stage, e] at hk
        · exact ⟨x, k, e⟩
  · rintro ⟨stage, hc, hs⟩
    have hfind : Partrec (fun a => Nat.rfind fun k => Part.some (stage a k)) :=
      Partrec.rfind hc.partrec
    refine hfind.dom_re.of_eq fun a => ?_
    rw [hs a]
    have hdom := @Nat.rfind_dom (fun k => Part.some (stage a k))
    constructor
    · intro h
      obtain ⟨k, hk, _⟩ := hdom.mp h
      exact ⟨k, (Part.mem_some_iff.mp hk).symm⟩
    · rintro ⟨k, hk⟩
      exact hdom.mpr ⟨k, Part.mem_some_iff.mpr hk.symm, fun {_} _ => Part.some_dom _⟩

/-- Unbounded existential quantification preserves recursive enumerability. -/
theorem re_exists_nat {p : α × ℕ → Prop} (hp : REPred p) :
    REPred fun a => ∃ k, p (a, k) := by
  obtain ⟨stage, hs, he⟩ := re_iff_stage.1 hp
  have hf : Computable₂ (fun (a : α) (n : ℕ) => stage (a, n.unpair.1) n.unpair.2) := by
    exact hs.comp₂ (Computable.fst.pair (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
      (Computable.snd.comp (Computable.unpair.comp Computable.snd))
  apply re_iff_stage.2
  refine ⟨_, hf, fun a => ?_⟩
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨t, ht⟩ := (he (a, k)).1 hk
    exact ⟨Nat.pair k t, by simpa using ht⟩
  · rintro ⟨n, hn⟩
    exact ⟨n.unpair.1, (he (a, n.unpair.1)).2 ⟨n.unpair.2, hn⟩⟩

/-- A finite list admits an effective dovetailing of a uniform semidecision procedure. -/
theorem re_exists_mem_list {p : α → Prop} (hp : REPred p) :
    REPred fun xs : List α => ∃ a ∈ xs, p a := by
  obtain ⟨stage, hs, he⟩ := re_iff_stage.1 hp
  let step (xs : List α) (n : ℕ) : Bool :=
    ((xs[n.unpair.1]?).map (fun a => stage a n.unpair.2)).getD false
  have hstep : Computable₂ step := by
    apply Computable.option_getD _ (.const false)
    apply Computable.option_map
    · exact Computable.list_getElem?.comp Computable.fst
        (Computable.fst.comp (Computable.unpair.comp Computable.snd))
    · exact hs.comp Computable.snd
        (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst)))
  refine re_iff_stage.2 ⟨step, hstep, fun xs => ?_⟩
  constructor
  · rintro ⟨a, ha, hp⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
    obtain ⟨k, hk⟩ := (he a).1 hp
    exact ⟨Nat.pair i k, by simp [step, hi, hk]⟩
  · rintro ⟨n, hn⟩
    rcases h : xs[n.unpair.1]? with - | a
    · simp [step, h] at hn
    · exact ⟨a, List.mem_of_getElem? h, (he a).2 ⟨n.unpair.2, by simpa [step, h] using hn⟩⟩

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.re_preimage,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.not_core_of_re_of_not_computable,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.not_core_of_reduction,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.re_iff_stage,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.re_exists_nat,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.re_exists_mem_list] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
