import HLL40.CertSound
import HLL40.TableCheck

/-!
# Assembling a chunked certificate

A job certificate is split into many small *chunks*, each checked in its own declaration.
A chunk is a subtree of the branch-and-bound tree. It is addressed by a path of left/right
steps (`walk`) from a *batch root*, whose box is a literal verified once per batch by kernel
evaluation of the walk from the job root.

`CoveredAt M Tn Td r q` says that every simplex point of the box at path `q` below the box `r`
satisfies `G_M < Tn/Td`. Chunks give `CoveredAt` at their paths (`coveredAt_of_chunk`).
`coveredAt_split` combines two children, and `coveredAt_append` moves between batch roots and
the job root. `jobBound_of_coveredAt` turns `CoveredAt` at the job root into the bound on the
whole simplex. The log table is discharged by `tableOK`, so no hypothesis remains.
-/

namespace InfoTheory.HLL40

open Real

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 10000

/-- One step down the tree, with the split rule of `checkCert`: `false` = left, `true` = right. -/
def childBox (c : Bool) (b : List Int × List Int) : Option (List Int × List Int) :=
  let ax := longest b.1 b.2
  let mid := (b.1.getD ax 0 + b.2.getD ax 0) / 2
  if c then tighten (b.1.set ax mid) b.2 else tighten b.1 (b.2.set ax mid)

/-- The box at a path below `b` (`none` if some step is empty). -/
def walk : List Bool → List Int × List Int → Option (List Int × List Int)
  | [], b => some b
  | c :: cs, b =>
    match childBox c b with
    | none => none
    | some b' => walk cs b'

theorem walk_append : ∀ (q1 q2 : List Bool) (b : List Int × List Int),
    walk (q1 ++ q2) b = (walk q1 b).bind (walk q2)
  | [], q2, b => by simp [walk]
  | c :: cs, q2, b => by
    simp only [List.cons_append, walk]
    cases childBox c b with
    | none => rfl
    | some b' => exact walk_append cs q2 b'

theorem walk_snoc (q : List Bool) (c : Bool) (b : List Int × List Int) :
    walk (q ++ [c]) b = (walk q b).bind (childBox c) := by
  rw [walk_append]
  cases walk q b with
  | none => rfl
  | some b' =>
    simp only [Option.bind_some, walk]
    cases childBox c b' <;> rfl

/-- Every simplex point of the box at path `q` below `r` has `G_M < Tn/Td`. -/
def CoveredAt (M : Model) (Tn Td : Int) (r : List Int × List Int) (q : List Bool) : Prop :=
  ∀ b, walk q r = some b → ∀ p : List ℝ, M.WF p.length → Dom b.1 b.2 p → Gval M p < (Tn : ℝ) / Td

theorem coveredAt_split {M : Model} {Tn Td : Int} {r : List Int × List Int} (q : List Bool)
    (hl : CoveredAt M Tn Td r (q ++ [false])) (hr : CoveredAt M Tn Td r (q ++ [true])) :
    CoveredAt M Tn Td r q := by
  intro b hb p hM hp
  rcases inBox_split b.1 b.2 p (longest b.1 b.2)
      ((b.1.getD (longest b.1 b.2) 0 + b.2.getD (longest b.1 b.2) 0) / 2) hp.1 with hs | hs
  · obtain ⟨nlo, nhi, ht, hd⟩ := tighten_sound (p := p) ⟨hs, hp.2⟩
    refine hl (nlo, nhi) ?_ p hM hd
    rw [walk_snoc, hb]
    show childBox false b = some (nlo, nhi)
    simp only [childBox, Bool.false_eq_true, if_false]
    exact ht
  · obtain ⟨nlo, nhi, ht, hd⟩ := tighten_sound (p := p) ⟨hs, hp.2⟩
    refine hr (nlo, nhi) ?_ p hM hd
    rw [walk_snoc, hb]
    show childBox true b = some (nlo, nhi)
    simp only [childBox, if_true]
    exact ht

theorem coveredAt_append {M : Model} {Tn Td : Int} {r r' : List Int × List Int} {q1 q2 : List Bool}
    (hw : walk q1 r = some r') (h : CoveredAt M Tn Td r' q2) : CoveredAt M Tn Td r (q1 ++ q2) := by
  intro b hb p hM hp
  rw [walk_append, hw, Option.bind_some] at hb
  exact h b hb p hM hp

/-- A chunk: the certificate `c` checks at the box of path `q` below `r` (vacuous if empty). -/
def chunkOK (M : Model) (Tn Td : Int) (r : List Int × List Int) (q : List Bool) (c : Cert) : Bool :=
  match walk q r with
  | none => true
  | some b => checkCert M Tn Td c b.1 b.2

theorem coveredAt_of_chunk {M : Model} {Tn Td : Int} (hTd : 0 < Td) {r : List Int × List Int}
    {q : List Bool} {c : Cert} (h : chunkOK M Tn Td r q c = true) : CoveredAt M Tn Td r q := by
  intro b hb p hM hp
  unfold chunkOK at h
  rw [hb] at h
  exact checkCert_sound tableOK hTd hM c b.1 b.2 h hp

theorem dom_rootBox {p : List ℝ} (hs : p.sum = 1) (hnn : ∀ x ∈ p, 0 ≤ x) :
    Dom (rootBox p.length).1 (rootBox p.length).2 p := by
  have hb : InBox (List.replicate p.length 0) (List.replicate p.length ONE) p := by
    have key : ∀ q : List ℝ, (∀ x ∈ q, 0 ≤ x ∧ x ≤ 1) →
        InBox (List.replicate q.length 0) (List.replicate q.length ONE) q := by
      intro q
      induction q with
      | nil => intro _; simp [InBox]
      | cons x xs ih =>
        intro hq
        simp only [List.length_cons, List.replicate_succ, InBox]
        obtain ⟨h0, h1⟩ := hq x (by simp)
        refine ⟨⟨by simp only [Int.cast_zero]; exact mul_nonneg h0 (by positivity),
          by rw [ONE_eq]; exact mul_le_of_le_one_left (by positivity) h1⟩,
          ih fun y hy => hq y (by simp [hy])⟩
    refine key p fun x hx => ⟨hnn x hx, ?_⟩
    have := List.single_le_sum (fun y hy => hnn y hy) x hx
    linarith
  obtain ⟨nlo, nhi, ht, hd⟩ := tighten_sound (p := p) ⟨hb, hs, hnn⟩
  have : rootBox p.length = (nlo, nhi) := by
    unfold rootBox; rw [ht]; rfl
  rw [this]
  exact hd

/-- The bound for one job: every point of the `n`-simplex has `G_M < Tn/Td`. -/
def JobBound (M : Model) (Tn Td : Int) (n : Nat) : Prop :=
  ∀ p : List ℝ, p.length = n → M.WF n → p.sum = 1 → (∀ x ∈ p, 0 ≤ x) → Gval M p < (Tn : ℝ) / Td

theorem jobBound_of_coveredAt {M : Model} {Tn Td : Int} {n : Nat}
    (h : CoveredAt M Tn Td (rootBox n) []) : JobBound M Tn Td n := by
  intro p hn hM hs hnn
  subst hn
  exact h _ rfl p hM (dom_rootBox hs hnn)

end InfoTheory.HLL40
