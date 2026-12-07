import InfoTheory.Bridge.CoverThomas
import InfoTheory.Known.Entropy

/-!
# Entropy of deterministic functions of a finite random variable

A small Shannon toolkit used by `InfoTheory.PaperProofs.MdsPir4222Converse`.
For `P : ProbDist Ω` and `f : Ω → α`, `ent P f` is the Shannon entropy (bits) of the
pushforward `P.map f`. All statements are phrased through *functional determination*
(`ent_le_of_det`, `ent_eq_of_det`), so that tuple re-associations and functional
dependences are discharged by pointwise reasoning, plus submodularity (`ent_submod`),
subadditivity, the cardinality bound and the entropy of the uniform law.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.MdsPir4222ConverseSupport

open InfoTheory InfoTheory.Bridge InfoTheory.Known

variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]

/-- Shannon entropy (bits) of the random variable `f` under `P`. -/
noncomputable def ent (P : ProbDist Ω) (f : Ω → α) : ℝ :=
  shannonEntropy (P.map f)

theorem ent_comp_le (P : ProbDist Ω) (g : Ω → β) (h : β → α) :
    ent P (h ∘ g) ≤ ent P g := by
  unfold ent
  rw [← map_comp_eq P g h]
  exact shannonEntropy_map_le h (P.map g)

theorem probDist_nonempty (P : ProbDist Ω) : Nonempty Ω := by
  by_contra hΩ
  have h1 := P.sum_one
  rw [not_nonempty_iff] at hΩ
  simp at h1

/-- If `g` determines `f` pointwise, then `H(f) ≤ H(g)`. -/
theorem ent_le_of_det (P : ProbDist Ω) (f : Ω → α) (g : Ω → β)
    (hdet : ∀ ω ω', g ω = g ω' → f ω = f ω') : ent P f ≤ ent P g := by
  classical
  obtain ⟨ω₀⟩ := probDist_nonempty P
  let h : β → α := fun b => if hb : ∃ ω, g ω = b then f hb.choose else f ω₀
  have hf : f = h ∘ g := by
    funext ω
    have hb : ∃ ω', g ω' = g ω := ⟨ω, rfl⟩
    simp only [Function.comp, h, hb, ↓reduceDIte]
    exact hdet ω hb.choose hb.choose_spec.symm
  rw [hf]
  exact ent_comp_le P g h

/-- Mutually determined random variables have equal entropy. -/
theorem ent_eq_of_det (P : ProbDist Ω) (f : Ω → α) (g : Ω → β)
    (h₁ : ∀ ω ω', g ω = g ω' → f ω = f ω') (h₂ : ∀ ω ω', f ω = f ω' → g ω = g ω') :
    ent P f = ent P g :=
  le_antisymm (ent_le_of_det P f g h₁) (ent_le_of_det P g f h₂)

theorem ent_nonneg (P : ProbDist Ω) (f : Ω → α) : 0 ≤ ent P f :=
  shannonEntropy_nonneg _

theorem ent_le_card [Nonempty α] (P : ProbDist Ω) (f : Ω → α) :
    ent P f ≤ log2 (Fintype.card α : ℝ) :=
  shannonEntropy_le_log2_card _

/-- Entropy of the identity under the uniform law. -/
theorem ent_id_uniform [Nonempty Ω] :
    ent (ProbDist.uniform : ProbDist Ω) (fun ω => ω) = log2 (Fintype.card Ω : ℝ) := by
  unfold ent
  rw [← shannonEntropy_uniform (α := Ω)]
  exact shannonEntropy_map_equiv (Equiv.refl Ω) _

/-- **Submodularity** `H(X,Y,Z) + H(Z) ≤ H(X,Z) + H(Y,Z)`, i.e. `I(X;Y|Z) ≥ 0`. -/
theorem ent_submod (P : ProbDist Ω) (x : Ω → α) (y : Ω → β) (z : Ω → γ) :
    ent P (fun ω => (x ω, y ω, z ω)) + ent P z ≤
      ent P (fun ω => (x ω, z ω)) + ent P (fun ω => (y ω, z ω)) := by
  let Q : ProbDist (α × β × γ) := P.map (fun ω => (x ω, y ω, z ω))
  have hmi : 0 ≤ condMutualInfo Q := condMutualInfo_nonneg Q
  unfold condMutualInfo at hmi
  dsimp only at hmi
  have h1 : Q.map (fun t => (t.1, t.2.2)) = P.map (fun ω => (x ω, z ω)) :=
    map_comp_eq P (fun ω => (x ω, y ω, z ω)) (fun t => (t.1, t.2.2))
  have h2 : Q.map (fun t => (t.2.1, t.2.2)) = P.map (fun ω => (y ω, z ω)) :=
    map_comp_eq P (fun ω => (x ω, y ω, z ω)) (fun t => (t.2.1, t.2.2))
  have h3 : Q.map (fun t => t.2.2) = P.map z :=
    map_comp_eq P (fun ω => (x ω, y ω, z ω)) (fun t => t.2.2)
  rw [h1, h2, h3] at hmi
  unfold ent
  linarith

/-- The entropy of a constant is zero. -/
theorem ent_const (P : ProbDist Ω) : ent P (fun _ : Ω => ()) = 0 := by
  apply le_antisymm _ (ent_nonneg P _)
  have := ent_le_card P (fun _ : Ω => ())
  simpa [log2] using this

/-- **Subadditivity** `H(X,Y) ≤ H(X) + H(Y)`. -/
theorem ent_pair_le (P : ProbDist Ω) (x : Ω → α) (y : Ω → β) :
    ent P (fun ω => (x ω, y ω)) ≤ ent P x + ent P y := by
  have h := ent_submod P x y (fun _ => ())
  have e1 : ent P (fun ω => (x ω, y ω, ())) = ent P (fun ω => (x ω, y ω)) :=
    ent_eq_of_det P _ _ (fun ω ω' h => by simp_all) (fun ω ω' h => by simp_all)
  have e2 : ent P (fun ω => (x ω, ())) = ent P x :=
    ent_eq_of_det P _ _ (fun ω ω' h => by simp_all) (fun ω ω' h => by simp_all)
  have e3 : ent P (fun ω => (y ω, ())) = ent P y :=
    ent_eq_of_det P _ _ (fun ω ω' h => by simp_all) (fun ω ω' h => by simp_all)
  rw [e1, e2, e3, ent_const] at h
  linarith

end InfoTheory.PaperProofs.MdsPir4222ConverseSupport

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.MdsPir4222ConverseSupport.ent_le_of_det,
      ``InfoTheory.PaperProofs.MdsPir4222ConverseSupport.ent_eq_of_det,
      ``InfoTheory.PaperProofs.MdsPir4222ConverseSupport.ent_id_uniform,
      ``InfoTheory.PaperProofs.MdsPir4222ConverseSupport.ent_submod,
      ``InfoTheory.PaperProofs.MdsPir4222ConverseSupport.ent_pair_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
