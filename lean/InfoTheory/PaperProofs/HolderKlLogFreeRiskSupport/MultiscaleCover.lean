import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.FiniteDimensionalCover
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Set Metric Module
open scoped BigOperators

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem refine_properNet (F : Set E) (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (P : F → V) {s : Finset E} (hs : ↑s ⊆ F)
    {A R r : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hr : 0 < r)
    (hP : ∀ f : F, ‖(f : E)-(P f : E)‖ ≤ A)
    (hNet : ∀ f ∈ F, ∃ g ∈ s, dist f g ≤ R) :
    ∃ t : Finset E, (↑t ⊆ F) ∧ (∀ f ∈ F, ∃ g ∈ t, dist f g ≤ 2*A+r) ∧
      (t.card : ℝ) ≤ (s.card : ℝ) * (1+2*(R+2*A)/r)^finrank ℝ V := by
  classical
  let B (g : s) : Set F := {f | dist (f : E) (g : E) ≤ R}
  let Q (g : s) (f : F) : V := P f - P ⟨g,hs g.property⟩
  have hbnd (g : s) : ∀ x ∈ Q g '' B g, ‖x‖ ≤ R+2*A := by
    rintro _ ⟨f,hf,rfl⟩
    have hF := hP f
    have hG := hP ⟨g,hs g.property⟩
    have hfg : ‖(f : E)-(g : E)‖ ≤ R := by simpa [B,dist_eq_norm] using hf
    change ‖(P f : E) - (P ⟨g,hs g.property⟩ : E)‖ ≤ _
    have he : (P f : E) - (P ⟨g,hs g.property⟩ : E) =
        (((P f : E) - (f : E)) + ((f : E)-(g : E))) +
          ((g : E)-(P ⟨g,hs g.property⟩ : E)) := by abel
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    have hf' : ‖(P f : E) - (f : E)‖ ≤ A := by simpa only [norm_sub_rev] using hF
    linarith only [hf',hfg,hG]
  have H (g : s) := finiteDimensional_properNet (Q g '' B g) (by positivity : 0 ≤ R+2*A)
    hr (hbnd g)
  choose u hu hcover hcard using H
  have hPre (g : s) (z : u g) : ∃ f : F, f ∈ B g ∧ Q g f = z := hu g z.property
  choose repr hcl hQ using hPre
  let reps (g : s) : Finset E := (u g).attach.image (fun z => (repr g z : E))
  let t := s.attach.biUnion reps
  refine ⟨t, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨g,_,hg⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hg
    exact (repr g z).property
  · intro f hf
    obtain ⟨g,hg,hfg⟩ := hNet f hf
    let G : s := ⟨g,hg⟩
    obtain ⟨z,hz,hDist⟩ := hcover G (Q G ⟨f,hf⟩) ⟨⟨f,hf⟩,hfg,rfl⟩
    let Z : u G := ⟨z,hz⟩
    let G' := repr G Z
    have hpdist : ‖(P ⟨f,hf⟩ : E)-(P G' : E)‖ ≤ r := by
      change dist (Q G ⟨f,hf⟩) (Z : V) ≤ r at hDist
      rw [← hQ G Z, dist_eq_norm] at hDist
      change ‖((P ⟨f,hf⟩ : E)-(P ⟨G,hs G.property⟩ : E)) -
        ((P G' : E)-(P ⟨G,hs G.property⟩ : E))‖ ≤ r at hDist
      simpa only [sub_sub_sub_cancel_right] using hDist
    refine ⟨G', Finset.mem_biUnion.mpr ⟨G,Finset.mem_attach _ _,
      Finset.mem_image.mpr ⟨Z,Finset.mem_attach _ _,rfl⟩⟩, ?_⟩
    rw [dist_eq_norm, show f-(G' : E) = ((f-(P ⟨f,hf⟩ : E))+
      ((P ⟨f,hf⟩ : E)-(P G' : E)))+((P G' : E)-(G' : E)) by abel]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    have hG' : ‖(P G' : E)-(G' : E)‖ ≤ A := by simpa only [norm_sub_rev] using hP G'
    linarith only [hP ⟨f,hf⟩,hpdist,hG']
  · calc
      _ ≤ ∑ g ∈ s.attach, ((reps g).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le (s := s.attach) (t := reps)
      _ ≤ ∑ _g ∈ s.attach, ((1+2*(R+2*A)/r)^finrank ℝ V) := by
        apply Finset.sum_le_sum
        intro g _
        have h := Finset.card_image_le (s := (u g).attach) (f := fun z => (repr g z : E))
        rw [Finset.card_attach] at h
        exact (Nat.cast_le.mpr h).trans (hcard g)
      _ = _ := by simp [nsmul_eq_mul]

/-- Approximation by subspaces of geometrically growing dimension gives proper
covers at the approximation scales. The constants do not depend on the scale. -/
theorem geometric_properNets (F : Set E) (hF : F.Nonempty) {A t : ℝ}
    (hA : 0 < A) (ht : 0 < t) (ht₁ : t < 1)
    (hB : ∀ f ∈ F, ∀ g ∈ F, dist f g ≤ 4*A)
    (V : ℕ → Submodule ℝ E) [∀ j, FiniteDimensional ℝ (V j)]
    (P : (j : ℕ) → F → V j) (hP : ∀ j (f : F), ‖(f : E)-(P j f : E)‖ ≤ A*t^j)
    {D b : ℕ} (hb : 2 ≤ b) (hD : ∀ j, finrank ℝ (V j) ≤ D*b^j) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ j : ℕ, ∃ s : Finset E, (↑s ⊆ F) ∧
      (∀ f ∈ F, ∃ g ∈ s, dist f g ≤ 4*A*t^j) ∧ (s.card : ℝ) ≤ K^(2*D*b^j) := by
  classical
  let K := 1+2*(4/t+2)
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K,hK,?_⟩
  intro j
  induction j with
  | zero =>
    obtain ⟨f,hf⟩ := hF
    refine ⟨{f},by simpa,?_,?_⟩
    · intro g hg
      exact ⟨f,by simp,by simpa using hB g hg f hf⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      exact one_le_pow₀ hK
  | succ j ih =>
    obtain ⟨s,hs,hNet,hCard⟩ := ih
    let a := A*t^(j+1)
    let R := 4*A*t^j
    have ha : 0 < a := mul_pos hA (pow_pos ht _)
    have hR : 0 ≤ R := by dsimp [R]; positivity
    obtain ⟨u,hu,huNet,huCard⟩ := refine_properNet F (V (j+1)) (P (j+1)) hs ha.le hR ha
      (hP (j+1)) hNet
    have h_eq : 1+2*(R+2*a)/a = K := by
      dsimp [R,a,K]
      rw [pow_succ]
      field_simp [hA.ne',ht.ne']
      <;> ring
    rw [h_eq] at huCard
    refine ⟨u,hu,fun f hf => ?_,?_⟩
    · obtain ⟨g,hg,hDist⟩ := huNet f hf
      exact ⟨g,hg,hDist.trans (calc
        2*a+a ≤ 4*a := by linarith
        _ = _ := by dsimp [a]; ring)⟩
    · have hpow := pow_le_pow_right₀ hK (hD (j+1))
      have hUB := huCard.trans (mul_le_mul hCard hpow (by positivity) (by positivity))
      rw [← pow_add] at hUB
      refine hUB.trans (pow_le_pow_right₀ hK ?_)
      rw [pow_succ]
      have h := Nat.mul_le_mul_left (D*b^j) hb
      nlinarith only [h]

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
