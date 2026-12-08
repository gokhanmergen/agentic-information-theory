import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Recursion

/-! A finite family of semidecision procedures can be required to all succeed. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

theorem re_forall_mem_list {α : Type*} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    REPred fun xs : List α => ∀ a ∈ xs, p a := by
  let recognize (a : α) : Part Unit := Part.assert (p a) fun _ => Part.some ()
  have hRecognize : Partrec recognize := hp
  let step (xs : List α) (i : ℕ) : Part Unit :=
    (Part.ofOption xs[i]?).bind recognize
  have hStep : Partrec₂ step :=
    (Computable.ofOption Computable.list_getElem?).bind (hRecognize.comp Computable.snd).to₂
  let check (xs : List α) (l : ℕ) : Part Unit :=
    Nat.rec (Part.some ()) (fun i acc => acc.bind (fun _ => step xs i)) l
  have hCheck : Partrec (fun xs : List α => check xs xs.length) := by
    have hs : Partrec₂ (fun (xs : List α) (q : ℕ × Unit) => step xs q.1) :=
      hStep.comp₂ (Computable.fst.to₂) (Computable.fst.comp₂ Computable.snd.to₂)
    exact Partrec.nat_rec Computable.list_length (Partrec.const' (Part.some ())) hs
  refine hCheck.dom_re.of_eq fun xs => ?_
  have hall (l : ℕ) : (check xs l).Dom ↔ ∀ i < l, ∃ a, xs[i]? = some a ∧ p a := by
    induction l with
    | zero => simp [check]
    | succ l ih =>
      have hstep (i : ℕ) : (step xs i).Dom ↔ ∃ a, xs[i]? = some a ∧ p a := by
        change ((Part.ofOption xs[i]?).bind recognize).Dom ↔ _
        simp [Part.dom_iff_mem, Part.mem_bind_iff, Part.mem_ofOption, recognize]
      change ((check xs l).bind (fun _ => step xs l)).Dom ↔ _
      rw [Part.bind_dom, exists_prop, ih, hstep]
      constructor
      · rintro ⟨h₁, h₂⟩ i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact h₁ _ hlt
        · exact h₂
      · intro h
        exact ⟨fun i hi => h i (Nat.lt.step hi), h l (Nat.lt_succ_self l)⟩
  rw [hall]
  constructor
  · intro h a ha
    obtain ⟨i, he⟩ := List.mem_iff_getElem?.mp ha
    have hi := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨b, hb, hp⟩ := h i hi
    have heq : a = b := Option.some.inj (he.symm.trans hb)
    exact heq.symm ▸ hp
  · intro h i hi
    refine ⟨xs[i], List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩, ?_⟩
    exact h _ (List.getElem_mem _)

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for axiomName in ← Lean.collectAxioms
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.re_forall_mem_list do
    unless allowed.contains axiomName do
      throwError "Non-standard axiom {axiomName} in re_forall_mem_list"
