import InfoTheory.PaperProofs.CascadeRateDistortionSupport.ErasureConditionalBounds
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.ErasureWitnessRates

open InfoTheory InfoTheory.Bridge
open scoped BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

noncomputable section

variable {A B C D U V : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype U] [Fintype V]

private theorem map_id_dist (P : ProbDist A) : P.map id = P :=
  probability_dist_ext (map_pmf_apply_of_injective P Function.injective_id)

theorem cmi_swap_projections (P : ProbDist A)
    (f : A → B) (g : A → C) (h : A → D) :
    condMutualInfo (P.map (fun a => (f a,g a,h a))) =
      condMutualInfo (P.map (fun a => (g a,f a,h a))) := by
  let e : (B × C × D) ≃ (C × B × D) :=
    ⟨fun t => (t.2.1,t.1,t.2.2), fun t => (t.2.1,t.1,t.2.2), fun _ => rfl, fun _ => rfl⟩
  have he := shannonEntropy_map_equiv e (P.map (fun a => (f a,g a,h a)))
  rw [map_comp_eq] at he
  change shannonEntropy (P.map (fun a => (g a,f a,h a))) =
    shannonEntropy (P.map (fun a => (f a,g a,h a))) at he
  simp only [condMutualInfo, map_comp_eq, Function.comp_def, he]
  ring

theorem conditional_entropy_relabel (P : ProbDist A)
    (f : A → B) (g : A → C) (e : C → D) (he : Function.Injective e) :
    condEntropy (P.map (fun a => (f a,e (g a)))) =
      condEntropy (P.map (fun a => (f a,g a))) := by
  unfold condEntropy
  simp only [← project_snd, map_comp_eq, Function.comp_def]
  rw [show P.map (fun a => (f a,e (g a))) = (P.map (fun a => (f a,g a))).map
      (fun t => (t.1,e t.2)) from
        (map_comp_eq P (fun a => (f a,g a)) (fun t : B × C => (t.1,e t.2))).symm,
    show P.map (fun a => e (g a)) = (P.map g).map e from (map_comp_eq P g e).symm,
    entropy_injective_projection _ _ he]
  have hi : Function.Injective (fun t : B × C => (t.1,e t.2)) := by
    intro x y h
    have h' : x.1 = y.1 ∧ e x.2 = e y.2 := Prod.mk.inj h
    exact Prod.ext h'.1 (he h'.2)
  rw [entropy_injective_projection _ _ hi]

private theorem mi_eq_source_entropy_sub (P : ProbDist A) (f : A → B) (g : A → C) :
    mutualInfo (P.map (fun a => (f a,g a))) =
      shannonEntropy (P.map f) - condEntropy (P.map (fun a => (f a,g a))) := by
  unfold mutualInfo condEntropy
  simp only [← project_fst, ← project_snd, map_comp_eq, Function.comp_def]
  ring

/-- The reverse BSC factorization on the complete erased branch,
derived from the saturated first rate, Hamming error, and forward
Markov identity. -/
theorem bec_erased_reverse_bsc_at_saturation
    (P : ProbDist (Bool × U × V × Bool))
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hError : estErrorProb (P.map (fun a => (a.1,a.2.2.2))) id = q)
    (hSource : shannonEntropy (P.map Prod.fst) = 1)
    (hForward : condMutualInfo (P.map (fun a => (a.1,a.2.2.2,(a.2.1,a.2.2.1)))) = 0)
    (hAux : mutualInfo (P.map (fun a => (a.1,(a.2.1,a.2.2.1)))) = 1-binaryEntropy q) :
    ∀ x u v z, P.pmf (x,u,v,z) = P.snd.pmf (u,v,z) * (bsc q hq₀.le hq₁.le).trans z x := by
  let x : Bool × U × V × Bool → Bool := Prod.fst
  let uv : Bool × U × V × Bool → U × V := fun a => (a.2.1,a.2.2.1)
  let z : Bool × U × V × Bool → Bool := fun a => a.2.2.2
  have hH : condEntropy (P.map (fun a => (x a,uv a))) = binaryEntropy q := by
    have hh := mi_eq_source_entropy_sub P x uv
    change shannonEntropy (P.map x) = 1 at hSource
    rw [hSource] at hh
    change mutualInfo (P.map (fun a => (x a,uv a))) = _ at hAux
    linarith only [hh,hAux]
  have hf : condMutualInfo (P.map (fun a => (z a,x a,uv a))) = 0 := by
    rw [cmi_swap_projections P z x uv]
    exact hForward
  rw [corner_condMutualInfo_eq_entropies P z x uv, hH] at hf
  have hrelab := conditional_entropy_relabel P x Prod.snd
    (fun t : U × V × Bool => (t.2.2,(t.1,t.2.1)))
    (show Function.Injective (fun t : U × V × Bool => (t.2.2,(t.1,t.2.1))) from
      (show Function.LeftInverse (fun t : Bool × U × V => (t.2.1,t.2.2,t.1)) _
        from fun _ => rfl).injective)
  change condEntropy (P.map (fun a => (x a,(z a,uv a)))) = condEntropy (P.map id) at hrelab
  rw [map_id_dist] at hrelab
  have hEntropy : condEntropy P = binaryEntropy q := by linarith only [hf,hrelab]
  rw [hamming_error_of_projection] at hError
  have he : estErrorProb P (fun a => a.2.2) = q := by
    rw [← hError, estErrorProb]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a.2.2.2 ≠ a.1 <;> simp [h]
  intro a u v b
  exact bec_reverse_bsc_factor_of_entropy_eq P (fun t => t.2.2) hq₀ hq₁ he hEntropy a (u,v,b)

private theorem residual_information_chain
    (P : ProbDist (Bool × U × V × Bool))
    (hRev : condMutualInfo (P.map (fun a => (a.1,a.2.1,(a.2.2.2,a.2.2.1)))) = 0) :
    condMutualInfo (P.map (fun a => (a.2.2.2,a.2.1,a.2.2.1))) =
      condMutualInfo (P.map (fun a => (a.1,a.2.1,a.2.2.1))) +
        condMutualInfo (P.map (fun a => (a.2.1,a.2.2.2,(a.1,a.2.2.1)))) := by
  let x : Bool × U × V × Bool → Bool := Prod.fst
  let u : Bool × U × V × Bool → U := fun a => a.2.1
  let v : Bool × U × V × Bool → V := fun a => a.2.2.1
  let z : Bool × U × V × Bool → Bool := fun a => a.2.2.2
  change condMutualInfo (P.map (fun a => (z a,u a,v a))) =
    condMutualInfo (P.map (fun a => (x a,u a,v a))) +
      condMutualInfo (P.map (fun a => (u a,z a,(x a,v a))))
  change condMutualInfo (P.map (fun a => (x a,u a,(z a,v a)))) = 0 at hRev
  rw [cmi_swap_projections P u z (fun a => (x a,v a)),
    corner_condMutualInfo_eq_entropies P z u v,
    corner_condMutualInfo_eq_entropies P x u v,
    corner_condMutualInfo_eq_entropies P z u (fun a => (x a,v a))]
  rw [corner_condMutualInfo_eq_entropies P x u (fun a => (z a,v a))] at hRev
  have h := conditional_entropy_relabel P u (fun a => (x a,z a,v a))
    (fun t => (t.2.1,t.1,t.2.2))
    (show Function.Injective (fun t : Bool × Bool × V => (t.2.1,t.1,t.2.2)) from
      (show Function.LeftInverse (fun t : Bool × Bool × V => (t.2.1,t.1,t.2.2)) _
        from fun _ => rfl).injective)
  change condEntropy (P.map (fun a => (u a,(z a,x a,v a)))) =
    condEntropy (P.map (fun a => (u a,(x a,z a,v a)))) at h
  linarith only [hRev,h]

/-- The second component of the separation inequality for an erased
branch with the reverse BSC identified. The right side is the
recompression information conditioned on the original sample and the
forwarded auxiliary, as in Eq. bec-term2 of the manuscript. -/
theorem bec_erased_residual_lower
    (P : ProbDist (Bool × U × V × Bool))
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1/2)
    (hFactor : ∀ x u v z, P.pmf (x,u,v,z) = P.snd.pmf (u,v,z) *
      (bsc q hq₀.le (by linarith)).trans z x) :
    (4*q*(1-q)/(1-2*q)^2) * condMutualInfo (P.map (fun a => (a.1,a.2.1,a.2.2.1))) ≤
      condMutualInfo (P.map (fun a => (a.2.1,a.2.2.2,(a.1,a.2.2.1)))) := by
  let x : Bool × U × V × Bool → Bool := Prod.fst
  let u : Bool × U × V × Bool → U := fun a => a.2.1
  let v : Bool × U × V × Bool → V := fun a => a.2.2.1
  let z : Bool × U × V × Bool → Bool := fun a => a.2.2.2
  let PX := P.map (fun a => (x a,u a,v a))
  let PZ := P.map (fun a => (z a,u a,v a))
  have hPost := (bec_posterior_map_of_reverse_bsc P (fun a => a.2.2)
    (fun a => (a.1,a.2.1)) hq₀.le (by linarith)
    (fun a ⟨b,c,d⟩ => hFactor a b c d)).2
  change ∀ b, 0 < PX.snd.pmf b →
    cornerTrueProbability PX b = becNoise q (cornerTrueProbability PZ b) at hPost
  have hCommon : PX.map Prod.snd = PZ.map Prod.snd := by
    rw [map_comp_eq, map_comp_eq]
    rfl
  have hContraction := bec_bsc_contraction_of_conditional_laws PX PZ hq₀ hq₁ hCommon
    (fun b c h => by
      change cornerTrueProbability (PX.map id) (b,c) =
        becNoise q (cornerTrueProbability (PZ.map id) (b,c))
      rw [map_id_dist, map_id_dist]
      rw [project_snd] at h
      exact hPost (b,c) h)
  rw [map_comp_eq, map_comp_eq] at hContraction
  change condMutualInfo (P.map (fun a => (u a,x a,v a))) ≤
    (1-2*q)^2 * condMutualInfo (P.map (fun a => (u a,z a,v a))) at hContraction
  rw [cmi_swap_projections P u x v, cmi_swap_projections P u z v] at hContraction
  have hRev : condMutualInfo (P.map (fun a => (x a,u a,(z a,v a)))) = 0 := by
    let f : Bool × U × V × Bool → Bool × U × Bool × V :=
      fun a => (x a,u a,z a,v a)
    have hi : Function.Injective f := by
      rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
      simp only [f,x,u,v,z,Prod.mk.injEq] at h ⊢
      tauto
    change condMutualInfo (P.map f) = 0
    apply condMutualInfo_eq_zero_of_factor _
      (fun a zv => (bsc q hq₀.le (by linarith)).trans zv.1 a)
      (fun b zv => P.snd.pmf (b,zv.2,zv.1))
    rintro a b ⟨d,c⟩
    rw [show (P.map f).pmf (a,b,d,c) = P.pmf (a,b,c,d) from
      map_pmf_apply_of_injective P hi (a,b,c,d), hFactor]
    exact mul_comm _ _
  rw [residual_information_chain P hRev] at hContraction
  have hh : 0 < (1-2*q)^2 := by
    have : 0 < 1-2*q := by linarith
    positivity
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hh).mpr
  let I := condMutualInfo (P.map (fun a => (x a,u a,v a)))
  let T := condMutualInfo (P.map (fun a => (u a,z a,(x a,v a))))
  change 4*q*(1-q)*I ≤ T*(1-2*q)^2
  change I ≤ (1-2*q)^2 * (I+T) at hContraction
  nlinarith only [hContraction]

private theorem flagged_projection (P Q : ProbDist A) (f : A → B) (g : A → C)
    {ε : ℝ} (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) :
    (flaggedMixture P Q ε he₀ he₁).map (fun t => (t.2,f t.1,g t.1)) =
      (flaggedMixture (P.map (fun t => (f t,g t))) (Q.map (fun t => (f t,g t))) ε he₀ he₁).map
        (fun t => (t.2,t.1.1,t.1.2)) := by
  have h := flagged_map P Q (fun a => (f a,g a)) (fun a => (f a,g a)) ε he₀ he₁
  simp only [ite_self] at h
  rw [← h, map_comp_eq]
  rfl

/-- Theorem 4(3), pointwise strict separation for the entire finite
product-law family, including arbitrary stochastic reconstruction. -/
theorem bec_product_corner_gap
    (W : Bool → ProbDist (U × V)) (K : U × V → Option Bool → ProbDist Bool)
    {ε q : ℝ} (he₀ : 0 < ε) (he₁ : ε < 1) (hq₀ : 0 < q) (hq₁ : q < 1/2)
    (hfirst : condMutualInfo ((flaggedMixture (productErasureBranch W K false)
      (productErasureBranch W K true) ε he₀.le he₁.le).map
        (fun t => (t.1.1,(t.1.2.1,t.1.2.2.1),cornerObservation t))) ≤ ε*(1-binaryEntropy q))
    (hdist : estErrorProb ((flaggedMixture (productErasureBranch W K false)
      (productErasureBranch W K true) ε he₀.le he₁.le).map
        (fun t => (t.1.1,t.1.2.2.2))) id ≤ ε*q) :
    let J := flaggedMixture (productErasureBranch W K false)
      (productErasureBranch W K true) ε he₀.le he₁.le
    0 < becGapCoefficient ε q * (1 - binaryEntropy q) ∧
    becGapCoefficient ε q * (1 - binaryEntropy q) ≤
      mutualInfo (J.map (fun t => (t.1.1,t.1.2.2.1))) +
      condMutualInfo (J.map (fun t => ((t.1.2.1,cornerObservation t),t.1.2.2.2,t.1.2.2.1))) -
      becOuterRate ε q := by
  let P₀ := productErasureBranch W K false
  let P := productErasureBranch W K true
  let J := flaggedMixture P₀ P ε he₀.le he₁.le
  let x : Bool × U × V × Bool → Bool := Prod.fst
  let u : Bool × U × V × Bool → U := fun a => a.2.1
  let v : Bool × U × V × Bool → V := fun a => a.2.2.1
  let z : Bool × U × V × Bool → Bool := fun a => a.2.2.2
  let uv : Bool × U × V × Bool → U × V := fun a => (u a,v a)
  let A := mutualInfo (P.map (fun a => (x a,v a)))
  let B := condMutualInfo (P.map (fun a => (x a,u a,v a)))
  let T₁ := condMutualInfo (J.map (fun t => (t.2,z t.1,v t.1)))
  let T₂ := condMutualInfo (P.map (fun a => (u a,z a,(x a,v a))))
  obtain ⟨hnonErased, hError, hSource, hForward, hAux⟩ :=
    erasure_corner_product_saturation W K he₀ he₁ hq₀ hq₁ hfirst hdist
  have hFactor := bec_erased_reverse_bsc_at_saturation P hq₀ (by linarith)
    hError hSource hForward hAux
  obtain ⟨hCommon, hPost⟩ := bec_posterior_map_of_reverse_bsc P (fun a => a.2.2)
    (fun a => a.2.1) hq₀.le (by linarith) (fun a ⟨b,c,d⟩ => hFactor a b c d)
  have h₁ := bec_flag_information_of_conditional_laws
    (P.map (fun a => (x a,v a))) (P.map (fun a => (z a,v a))) he₀ he₁ hq₀ hq₁ hCommon hPost
  change P₀.map (fun a => (z a,v a)) = P.map (fun a => (x a,v a)) at hnonErased
  rw [← hnonErased, ← flagged_projection P₀ P z v he₀.le he₁.le, hnonErased] at h₁
  have hA := mi_eq_source_entropy_sub P x v
  rw [show shannonEntropy (P.map x) = 1 from hSource] at hA
  change A = _ at hA
  rw [← hA] at h₁
  have h₂ := bec_erased_residual_lower P hq₀ hq₁ hFactor
  have hB := cmi_swap_projections P x u v
  rw [corner_condMutualInfo_eq_entropies P u x v] at hB
  change B = condEntropy (P.map (fun a => (x a,v a))) -
    condEntropy (P.map (fun a => (x a,uv a))) at hB
  have hTotal := mi_eq_source_entropy_sub P x uv
  change mutualInfo (P.map (fun a => (x a,uv a))) = _ at hAux
  rw [hAux, show shannonEntropy (P.map x) = 1 from hSource] at hTotal
  have hbits : A+B = 1-binaryEntropy q := by linarith only [hA,hB,hTotal]
  have hgap := erasure_corner_information_gap_of_product_form W K he₀ he₁ hq₀ hq₁ hfirst hdist
  change _ = T₁ + ε*T₂ at hgap
  exact bec_gap_from_component_bounds he₀ he₁ hq₀ hq₁ (condMutualInfo_nonneg _) hbits hgap h₁ h₂

end

end InfoTheory.PaperProofs.CascadeRateDistortion
