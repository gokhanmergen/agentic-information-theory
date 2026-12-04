import InfoTheory.PaperProofs.CascadeRateDistortionSupport.FiniteBlockLaws
import InfoTheory.Bridge.RateDistortion
import InfoTheory.Known.Operational

/-!
# Finite information identities for projections of a common source

These forms keep the source law fixed and apply the finite Shannon identities
to different tuples of functions of that law.
-/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational

namespace InfoTheory.PaperProofs.CascadeRateDistortion

variable {S A B C D A' B' : Type*}
  [Fintype S] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype A'] [Fintype B']

noncomputable def cascadeEntropy (P : ProbDist S) (a : S → A) : ℝ :=
  shannonEntropy (P.map a)

noncomputable def cascadeConditionalEntropy (P : ProbDist S) (a : S → A) (b : S → B) : ℝ :=
  cascadeEntropy P (fun x => (a x,b x)) - cascadeEntropy P b

noncomputable def cascadeConditionalInformation (P : ProbDist S)
    (a : S → A) (b : S → B) (c : S → C) : ℝ :=
  cascadeConditionalEntropy P a c - cascadeConditionalEntropy P a (fun x => (b x,c x))

theorem cascadeEntropy_embed (P : ProbDist S) (a : S → A) (e : A → B)
    (he : Function.Injective e) : cascadeEntropy P (e ∘ a) = cascadeEntropy P a := by
  unfold cascadeEntropy
  rw [← map_comp_eq, shannonEntropy_map_of_injective _ he]

theorem cascadeEntropy_reorder (P : ProbDist S) (a : S → A) (e : A ≃ B) :
    cascadeEntropy P (fun x => e (a x)) = cascadeEntropy P a :=
  cascadeEntropy_embed P a e e.injective

theorem cascadeConditionalEntropy_eq (P : ProbDist S) (a : S → A) (b : S → B) :
    cascadeConditionalEntropy P a b = condEntropy (P.map fun x => (a x,b x)) := by
  unfold cascadeConditionalEntropy cascadeEntropy condEntropy
  rw [← map_snd_eq_snd, map_comp_eq]
  rfl

theorem cascadeConditionalInformation_eq (P : ProbDist S)
    (a : S → A) (b : S → B) (c : S → C) :
    cascadeConditionalInformation P a b c = condMutualInfo (P.map fun x => (a x,b x,c x)) := by
  simp only [cascadeConditionalInformation, cascadeConditionalEntropy, cascadeEntropy, condMutualInfo,
    map_comp_eq, Function.comp_def]
  ring

theorem cascadeConditionalInformation_nonneg (P : ProbDist S)
    (a : S → A) (b : S → B) (c : S → C) :
    0 ≤ cascadeConditionalInformation P a b c := by
  rw [cascadeConditionalInformation_eq]
  exact condMutualInfo_nonneg _

theorem cascadeConditionalInformation_swap (P : ProbDist S)
    (a : S → A) (b : S → B) (c : S → C) :
    cascadeConditionalInformation P a b c = cascadeConditionalInformation P b a c := by
  have he := cascadeEntropy_reorder P (fun x => (a x,b x,c x))
    (Equiv.prodAssoc A B C |>.symm.trans <|
      (Equiv.prodCongr (Equiv.prodComm A B) (Equiv.refl C)).trans (Equiv.prodAssoc B A C))
  change cascadeEntropy P (fun x => (b x,a x,c x)) = _ at he
  unfold cascadeConditionalInformation cascadeConditionalEntropy
  rw [he]
  ring

/-- Entropic conditioning by a deterministic coarsening can only raise entropy. -/
theorem cascadeConditionalEntropy_coarsen (P : ProbDist S) (a : S → A)
    (b : S → B) (e : B → C) :
    cascadeConditionalEntropy P a b ≤ cascadeConditionalEntropy P a (e ∘ b) := by
  let Q := P.map fun x => (a x,b x)
  have hmi := mutualInfo_map_right_le Q e
  have hfst : (Q.map (Prod.map id e)).fst = Q.fst := by
    rw [← map_fst_eq_fst, map_comp_eq, ← map_fst_eq_fst]
    rfl
  have hQ : Q.map (Prod.map id e) = P.map (fun x => (a x,(e ∘ b) x)) := by
    rw [show Q = P.map (fun x => (a x,b x)) from rfl, map_comp_eq]
    rfl
  unfold mutualInfo at hmi
  rw [hfst] at hmi
  rw [cascadeConditionalEntropy_eq, cascadeConditionalEntropy_eq, ← hQ]
  unfold condEntropy
  linarith

theorem cascadeConditionalEntropy_condition_reorder (P : ProbDist S) (a : S → A)
    (b : S → B) (e : B ≃ C) :
    cascadeConditionalEntropy P a (e ∘ b) = cascadeConditionalEntropy P a b := by
  have h := cascadeEntropy_reorder P (fun x => (a x,b x)) (Equiv.refl A |>.prodCongr e)
  unfold cascadeConditionalEntropy
  rw [cascadeEntropy_embed P b e e.injective]
  exact congrArg (fun t => t - cascadeEntropy P b) h

theorem cascadeConditionalEntropy_variable_reorder (P : ProbDist S) (a : S → A)
    (b : S → B) (e : A ≃ C) :
    cascadeConditionalEntropy P (e ∘ a) b = cascadeConditionalEntropy P a b := by
  have h := cascadeEntropy_reorder P (fun x => (a x,b x)) (e.prodCongr (Equiv.refl B))
  exact congrArg (fun t => t - cascadeEntropy P b) h

/-- Conditional information cannot increase on applying two deterministic
maps to the two observed variables. -/
theorem cascadeConditionalInformation_processing (P : ProbDist S) (a : S → A)
    (b : S → B) (c : S → C) (f : A → A') (g : B → B') :
    cascadeConditionalInformation P (f ∘ a) (g ∘ b) c ≤
      cascadeConditionalInformation P a b c := by
  have hright (u : S → A) :
      cascadeConditionalInformation P u (g ∘ b) c ≤ cascadeConditionalInformation P u b c := by
    unfold cascadeConditionalInformation
    exact sub_le_sub_left
      (cascadeConditionalEntropy_coarsen P u (fun x => (b x,c x)) (Prod.map g id)) _
  have hleft :
      cascadeConditionalInformation P (f ∘ a) (g ∘ b) c ≤
        cascadeConditionalInformation P a (g ∘ b) c := by
    rw [cascadeConditionalInformation_swap P (f ∘ a) _,
      cascadeConditionalInformation_swap P a _]
    unfold cascadeConditionalInformation
    exact sub_le_sub_left
      (cascadeConditionalEntropy_coarsen P (g ∘ b) (fun x => (a x,c x)) (Prod.map f id)) _
  exact hleft.trans (hright a)

/-- Conditional chain rule with the second coordinate exposed last. -/
theorem cascadeConditionalInformation_pair_chain (P : ProbDist S)
    (a : S → A) (b : S → B) (c : S → C) (d : S → D) :
    cascadeConditionalInformation P a (fun x => (b x,c x)) d =
      cascadeConditionalInformation P a b d +
        cascadeConditionalInformation P a c (fun x => (b x,d x)) := by
  let e : (B × C) × D ≃ C × B × D :=
    (Equiv.prodCongr (Equiv.prodComm B C) (Equiv.refl D)).trans (Equiv.prodAssoc C B D)
  have h := cascadeConditionalEntropy_condition_reorder P a (fun x => ((b x,c x),d x)) e
  have hfun : e ∘ (fun x => ((b x,c x),d x)) = (fun x => (c x,b x,d x)) := by
    funext x
    rfl
  rw [hfun] at h
  unfold cascadeConditionalInformation
  rw [h]
  ring

/-- Subadditivity of conditional entropy across block coordinates. -/
theorem cascadeConditionalEntropy_pi_le (P : ProbDist S) {n : ℕ}
    (a : S → Fin n → A) (b : S → B) :
    cascadeConditionalEntropy P a b ≤
      ∑ i, cascadeConditionalEntropy P (fun x => a x i) b := by
  simp_rw [cascadeConditionalEntropy_eq]
  simpa only [map_comp_eq, Function.comp_def] using
    condEntropy_pi_le_sum n (P.map (fun x => (a x,b x)))

theorem cascadeEntropy_map_source (P : ProbDist S) (f : S → A) (g : A → B) :
    cascadeEntropy (P.map f) g = cascadeEntropy P (g ∘ f) := by
  unfold cascadeEntropy
  rw [map_comp_eq]

theorem cascadeConditionalEntropy_map_source (P : ProbDist S) (f : S → A)
    (g : A → B) (h : A → C) :
    cascadeConditionalEntropy (P.map f) g h = cascadeConditionalEntropy P (g ∘ f) (h ∘ f) := by
  unfold cascadeConditionalEntropy
  rw [cascadeEntropy_map_source, cascadeEntropy_map_source]
  rfl

theorem cascadeConditionalInformation_condition_reorder (P : ProbDist S) (a : S → A)
    (b : S → B) (c : S → C) (e : C ≃ D) :
    cascadeConditionalInformation P a b (e ∘ c) = cascadeConditionalInformation P a b c := by
  unfold cascadeConditionalInformation
  rw [cascadeConditionalEntropy_condition_reorder P a c e]
  exact congrArg (fun x => cascadeConditionalEntropy P a c - x)
    (cascadeConditionalEntropy_condition_reorder P a (fun x => (b x,c x))
      ((Equiv.refl B).prodCongr e))

theorem cascadeConditionalInformation_right_reorder (P : ProbDist S) (a : S → A)
    (b : S → B) (c : S → C) (e : B ≃ D) :
    cascadeConditionalInformation P a (e ∘ b) c = cascadeConditionalInformation P a b c := by
  rw [cascadeConditionalInformation_swap P a (e ∘ b) c, cascadeConditionalInformation_swap P a b c]
  unfold cascadeConditionalInformation
  rw [cascadeConditionalEntropy_variable_reorder P b c e,
    cascadeConditionalEntropy_variable_reorder P b (fun x => (a x,c x)) e]

noncomputable def cascadeInformation (P : ProbDist S) (a : S → A) (b : S → B) : ℝ :=
  cascadeEntropy P a - cascadeConditionalEntropy P a b

theorem cascadeInformation_eq (P : ProbDist S) (a : S → A) (b : S → B) :
    cascadeInformation P a b = mutualInfo (P.map fun x => (a x,b x)) := by
  simp only [cascadeInformation, cascadeEntropy, cascadeConditionalEntropy_eq, condEntropy, mutualInfo]
  rw [← map_fst_eq_fst, map_comp_eq]
  simp only [Function.comp_def]
  ring

theorem cascadeInformation_nonneg (P : ProbDist S) (a : S → A) (b : S → B) :
    0 ≤ cascadeInformation P a b := by
  rw [cascadeInformation_eq]
  exact mutualInfo_nonneg _

theorem cascadeInformation_coarsen (P : ProbDist S) (a : S → A) (b : S → B)
    (e : B → C) : cascadeInformation P a (e ∘ b) ≤ cascadeInformation P a b := by
  exact sub_le_sub_left (cascadeConditionalEntropy_coarsen P a b e) _

theorem cascadeInformation_variable_reorder (P : ProbDist S)
    (a : S → A) (b : S → B) (e : A ≃ C) :
    cascadeInformation P (e ∘ a) b = cascadeInformation P a b := by
  unfold cascadeInformation
  rw [cascadeEntropy_embed P a e e.injective, cascadeConditionalEntropy_variable_reorder P a b e]

theorem cascadeConditionalEntropy_determined (P : ProbDist S) (b : S → B) (f : B → A) :
    cascadeConditionalEntropy P (f ∘ b) b = 0 := by
  have h := cascadeEntropy_embed P b (fun x => (f x,x)) (fun _ _ he => congrArg Prod.snd he)
  exact sub_eq_zero.mpr h

theorem cascadeConditionalInformation_determined_right (P : ProbDist S)
    (a : S → A) (c : S → C) (f : C → B) :
    cascadeConditionalInformation P a (f ∘ c) c = 0 := by
  unfold cascadeConditionalInformation
  apply sub_eq_zero.mpr
  exact le_antisymm (cascadeConditionalEntropy_coarsen P a c (fun x => (f x,x)))
    (cascadeConditionalEntropy_coarsen P a (fun x => (f (c x),c x)) Prod.snd)

theorem cascadeInformation_determined_left (P : ProbDist S) (b : S → B) (f : B → A) :
    cascadeInformation P (f ∘ b) b = cascadeEntropy P (f ∘ b) := by
  rw [cascadeInformation, cascadeConditionalEntropy_determined, sub_zero]

theorem cascadeConditionalEntropy_condition_embed (P : ProbDist S)
    (a : S → A) (b : S → B) (f : B → C) (hf : Function.Injective f) :
    cascadeConditionalEntropy P a (f ∘ b) = cascadeConditionalEntropy P a b := by
  have h : Function.Injective (Prod.map (id : A → A) f) := fun _ _ he =>
    Prod.ext (congrArg (fun z : A × C => z.1) he) (hf (congrArg (fun z : A × C => z.2) he))
  have he := cascadeEntropy_embed P (fun s => (a s,b s)) (Prod.map id f) h
  unfold cascadeConditionalEntropy
  rw [cascadeEntropy_embed P b f hf]
  exact congrArg (fun t => t - cascadeEntropy P b) he

theorem cascadeConditionalInformation_condition_embed (P : ProbDist S) (a : S → A)
    (b : S → B) (c : S → C) (f : C → D) (hf : Function.Injective f) :
    cascadeConditionalInformation P a b (f ∘ c) = cascadeConditionalInformation P a b c := by
  have hi : Function.Injective (Prod.map (id : B → B) f) := fun _ _ he =>
    Prod.ext (congrArg (fun z : B × D => z.1) he) (hf (congrArg (fun z : B × D => z.2) he))
  unfold cascadeConditionalInformation
  rw [cascadeConditionalEntropy_condition_embed P a c f hf]
  exact congrArg (fun t => cascadeConditionalEntropy P a c - t)
    (cascadeConditionalEntropy_condition_embed P a (fun s => (b s,c s)) (Prod.map id f) hi)

theorem cascadeConditionalInformation_right_embed (P : ProbDist S) (a : S → A)
    (b : S → B) (c : S → C) (f : B → D) (hf : Function.Injective f) :
    cascadeConditionalInformation P a (f ∘ b) c = cascadeConditionalInformation P a b c := by
  have hi : Function.Injective (Prod.map f (id : C → C)) := fun _ _ he =>
    Prod.ext (hf (congrArg (fun z : D × C => z.1) he)) (congrArg (fun z : D × C => z.2) he)
  unfold cascadeConditionalInformation
  exact congrArg (fun t => cascadeConditionalEntropy P a c - t)
    (cascadeConditionalEntropy_condition_embed P a (fun s => (b s,c s)) (Prod.map f id) hi)

end InfoTheory.PaperProofs.CascadeRateDistortion
