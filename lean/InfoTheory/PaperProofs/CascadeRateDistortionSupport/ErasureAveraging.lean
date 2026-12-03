import InfoTheory.PaperProofs.CascadeRateDistortionSupport.ErasureInformation

open InfoTheory InfoTheory.Bridge
open scoped BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/- The finite slice argument follows the private entropy decomposition in
   Bridge.WiretapCoding. Here the normalized slices are exposed for the
   per-forwarded-letter bounds at the erasure corner. -/

/-- Conditional slice distribution `P_{X | Z = c}` for `c` with `P_Z(c) > 0`. -/
noncomputable def cornerConditionalSlice (P : ProbDist (α × γ)) (c : γ)
    (hc : 0 < P.snd.pmf c) : ProbDist α where
  pmf := fun a => P.pmf (a, c) / P.snd.pmf c
  nonneg := fun a => div_nonneg (P.nonneg (a, c)) (le_of_lt hc)
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hc)

private lemma corner_conditional_slice_map {P : ProbDist (α × γ)} {Q : ProbDist (β × γ)}
    (f : α → β) (hQ : Q = P.map (fun ac => (f ac.1, ac.2))) (c : γ)
    (hc : 0 < P.snd.pmf c) (hc' : 0 < Q.snd.pmf c) :
    (cornerConditionalSlice P c hc).map f = cornerConditionalSlice Q c hc' := by
  classical
  subst hQ
  have hsnd : (P.map (fun ac => (f ac.1, ac.2))).snd = P.snd := by
    rw [← project_snd, ← project_snd, map_comp_eq]; rfl
  apply probability_dist_ext; intro b
  change (∑ a : α, if f a = b then P.pmf (a, c) / P.snd.pmf c else 0) =
    (P.map (fun ac => (f ac.1, ac.2))).pmf (b, c) / (P.map (fun ac => (f ac.1, ac.2))).snd.pmf c
  rw [hsnd]
  have hpmf : (P.map (fun ac => (f ac.1, ac.2))).pmf (b, c) =
      ∑ a : α, if f a = b then P.pmf (a, c) else 0 := by
    unfold ProbDist.map; dsimp only
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single c]
    · refine Finset.sum_congr rfl fun a _ => by simp
    · intro c' _ hne; exact Finset.sum_eq_zero fun a _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hpmf, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp

/-- Conditioning decomposition of conditional entropy:
    `H(X | Z) = ∑_{c : P_Z(c) > 0} P_Z(c) H(X | Z = c)`. -/
theorem corner_condEntropy_eq_slice_sum (P : ProbDist (α × γ)) :
    condEntropy P =
      ∑ c : γ, if hc : 0 < P.snd.pmf c then P.snd.pmf c * shannonEntropy (cornerConditionalSlice P c hc) else 0 := by
  unfold condEntropy shannonEntropy
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : 0 < P.snd.pmf c
  · simp only [hc, ↓reduceDIte]
    have hmul : ∀ a : α, negPLogP (P.pmf (a, c)) =
        P.snd.pmf c * negPLogP (P.pmf (a, c) / P.snd.pmf c) +
          (P.pmf (a, c) / P.snd.pmf c) * negPLogP (P.snd.pmf c) := by
      intro a
      have heq : P.pmf (a, c) = P.snd.pmf c * (P.pmf (a, c) / P.snd.pmf c) := by
        field_simp [ne_of_gt hc]
      conv_lhs => rw [heq]
      exact negPLogP_mul (le_of_lt hc) (div_nonneg (P.nonneg (a, c)) (le_of_lt hc))
    simp_rw [hmul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
    have hdiv : (∑ a : α, P.pmf (a, c)) / P.snd.pmf c = 1 := div_self (ne_of_gt hc)
    rw [hdiv, one_mul]
    unfold cornerConditionalSlice; dsimp only
    ring
  · simp only [hc, ↓reduceDIte]
    have hc0 : P.snd.pmf c = 0 := le_antisymm (not_lt.mp hc) (P.snd.nonneg c)
    have hall : ∀ a : α, P.pmf (a, c) = 0 := fun a => by
      have hle : P.pmf (a, c) ≤ P.snd.pmf c :=
        Finset.single_le_sum (fun a' _ => P.nonneg (a', c)) (Finset.mem_univ a)
      linarith [P.nonneg (a, c)]
    simp [hc0, hall, negPLogP]

/-- Conditioning decomposition of conditional mutual information:
    `I(X; Y | Z) = ∑_{c : P_Z(c) > 0} P_Z(c) I(X; Y | Z = c)`. -/
theorem corner_condMutualInfo_eq_slice_sum (P : ProbDist (α × β × γ)) :
    let Q : ProbDist ((α × β) × γ) := P.map (fun t => ((t.1, t.2.1), t.2.2))
    condMutualInfo P =
      ∑ c : γ, if hc : 0 < Q.snd.pmf c then Q.snd.pmf c * mutualInfo (cornerConditionalSlice Q c hc) else 0 := by
  dsimp only
  set Q : ProbDist ((α × β) × γ) := P.map (fun t => ((t.1, t.2.1), t.2.2))
  let Pxz : ProbDist (α × γ) := Q.map (fun ab_c => (ab_c.1.1, ab_c.2))
  let Pyz : ProbDist (β × γ) := Q.map (fun ab_c => (ab_c.1.2, ab_c.2))
  have hPxz_eq : P.map (fun t => (t.1, t.2.2)) = Pxz := by
    dsimp only [Pxz, Q]; rw [map_comp_eq]; rfl
  have hPyz_eq : P.map (fun t => (t.2.1, t.2.2)) = Pyz := by
    dsimp only [Pyz, Q]; rw [map_comp_eq]; rfl
  have hPz_eq : P.map (fun t => t.2.2) = Q.snd := by
    rw [← project_snd]; dsimp only [Q]; rw [map_comp_eq]; rfl
  have hPxz_snd : Pxz.snd = Q.snd := by
    rw [← project_snd, ← project_snd]; dsimp only [Pxz]; rw [map_comp_eq]; rfl
  have hPyz_snd : Pyz.snd = Q.snd := by
    rw [← project_snd, ← project_snd]; dsimp only [Pyz]; rw [map_comp_eq]; rfl
  have hQ_ent : shannonEntropy Q = shannonEntropy P := by
    let e : (α × β × γ) ≃ ((α × β) × γ) := (Equiv.prodAssoc α β γ).symm
    exact shannonEntropy_map_equiv e P
  have hcmi_ce : condMutualInfo P = condEntropy Pxz + condEntropy Pyz - condEntropy Q := by
    unfold condMutualInfo condEntropy; dsimp only
    rw [hPxz_eq, hPyz_eq, hPz_eq, hPxz_snd, hPyz_snd, hQ_ent]
    ring
  rw [hcmi_ce, corner_condEntropy_eq_slice_sum Pxz, corner_condEntropy_eq_slice_sum Pyz,
    corner_condEntropy_eq_slice_sum Q, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : 0 < Q.snd.pmf c
  · have hc_xz : 0 < Pxz.snd.pmf c := hPxz_snd ▸ hc
    have hc_yz : 0 < Pyz.snd.pmf c := hPyz_snd ▸ hc
    simp only [hc, hc_xz, hc_yz, ↓reduceDIte]
    have h1 : cornerConditionalSlice Pxz c hc_xz = (cornerConditionalSlice Q c hc).fst := by
      rw [← project_fst]
      exact (corner_conditional_slice_map Prod.fst rfl c hc hc_xz).symm
    have h2 : cornerConditionalSlice Pyz c hc_yz = (cornerConditionalSlice Q c hc).snd := by
      rw [← project_snd]
      exact (corner_conditional_slice_map Prod.snd rfl c hc hc_yz).symm
    rw [h1, h2, hPxz_snd, hPyz_snd]
    unfold mutualInfo
    ring
  · have hc_xz : ¬ (0 < Pxz.snd.pmf c) := hPxz_snd ▸ hc
    have hc_yz : ¬ (0 < Pyz.snd.pmf c) := hPyz_snd ▸ hc
    simp [hc, hc_xz, hc_yz]

/-- A bit has entropy \(h_2(p)\) where \(p\) is its mass at true. -/
theorem corner_bool_entropy (P : ProbDist Bool) :
    shannonEntropy P = binaryEntropy (P.pmf true) := by
  have h := P.sum_one
  rw [Fintype.sum_bool] at h
  unfold shannonEntropy binaryEntropy
  rw [Fintype.sum_bool, show 1 - P.pmf true = P.pmf false by linarith]

/-- Conditional binary entropy as an average of entropy of positive-mass
posteriors. The displayed quotient has value zero on null fibers. -/
theorem corner_condEntropy_bool (P : ProbDist (Bool × γ)) :
    condEntropy P =
      ∑ c, P.snd.pmf c * binaryEntropy (P.pmf (true,c) / P.snd.pmf c) := by
  rw [corner_condEntropy_eq_slice_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : 0 < P.snd.pmf c
  · rw [dite_eq_left hc, corner_bool_entropy]
    rfl
  · rw [dite_eq_right hc, le_antisymm (le_of_not_gt hc) (P.snd.nonneg c), zero_mul]

/-- Conditional mutual information as the difference of two conditional
entropies, using the same underlying law for all projections. -/
theorem corner_condMutualInfo_eq_entropies {A : Type*} [Fintype A]
    (P : ProbDist A) (f : A → α) (g : A → β) (h : A → γ) :
    condMutualInfo (P.map (fun a => (f a,g a,h a))) =
      condEntropy (P.map (fun a => (g a,h a))) -
      condEntropy (P.map (fun a => (g a,(f a,h a)))) := by
  have hjoint :
      shannonEntropy (P.map (fun a => (f a,g a,h a))) =
        shannonEntropy (P.map (fun a => (g a,(f a,h a)))) := by
    let e : (β × α × γ) ≃ (α × β × γ) :=
      ⟨fun t => (t.2.1,t.1,t.2.2), fun t => (t.2.1,t.1,t.2.2),
        fun _ => rfl, fun _ => rfl⟩
    rw [show P.map (fun a => (f a,g a,h a)) =
        (P.map (fun a => (g a,(f a,h a)))).map e from
      (map_comp_eq P (fun a => (g a,f a,h a)) e).symm]
    exact shannonEntropy_map_equiv _ _
  unfold condMutualInfo condEntropy
  simp only [← project_snd, map_comp_eq, Function.comp_def, hjoint]
  ring

/-- Mutual information in the orientation \(I(F;G)=H(G)-H(G|F)\). -/
theorem corner_mutualInfo_eq_entropies {A : Type*} [Fintype A]
    (P : ProbDist A) (f : A → α) (g : A → β) :
    mutualInfo (P.map (fun a => (f a,g a))) =
      shannonEntropy (P.map g) - condEntropy (P.map (fun a => (g a,f a))) := by
  have hjoint := shannonEntropy_map_equiv (Equiv.prodComm α β) (P.map (fun a => (f a,g a)))
  rw [map_comp_eq] at hjoint
  unfold mutualInfo condEntropy
  simp only [← project_fst, ← project_snd,
    map_comp_eq, Function.comp_def]
  change shannonEntropy (P.map f) + shannonEntropy (P.map g) -
    shannonEntropy (P.map (fun a => (f a,g a))) =
    shannonEntropy (P.map g) -
      (shannonEntropy (P.map (fun a => (g a,f a))) - shannonEntropy (P.map f))
  change shannonEntropy (P.map (fun a => (g a,f a))) =
    shannonEntropy (P.map (fun a => (f a,g a))) at hjoint
  rw [hjoint]
  ring

/-- A deterministic function has zero conditional entropy given its input. -/
theorem corner_condEntropy_deterministic {A : Type*} [Fintype A]
    (P : ProbDist A) (f : A → α) (g : α → β) :
    condEntropy (P.map (fun a => (g (f a),f a))) = 0 := by
  unfold condEntropy
  rw [← project_snd, map_comp_eq]
  change shannonEntropy (P.map (fun a => (g (f a),f a))) - shannonEntropy (P.map f) = 0
  rw [show P.map (fun a => (g (f a),f a)) = (P.map f).map (fun b => (g b,b)) from
    (map_comp_eq P f (fun b => (g b,b))).symm]
  rw [entropy_injective_projection _ _ (fun _ _ h => congrArg Prod.snd h),
    sub_self]

end InfoTheory.PaperProofs.CascadeRateDistortion
