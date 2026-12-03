import InfoTheory.PaperProofs.CascadeRateDistortionSupport.FiniteWitness
import InfoTheory.Bridge.ChannelCoding


open InfoTheory InfoTheory.Bridge
open scoped BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

noncomputable section

variable {A B C X W : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype W]

private theorem probability_dist_ext {U V : ProbDist A}
    (h : ∀ t, U.pmf t = V.pmf t) : U = V := by
  cases U
  cases V
  congr
  exact funext h

/-- Apply an independent erasure to a deterministic observation of a finite
sample, retaining another deterministic projection of the sample. -/
def erasureProjection (P : ProbDist A) (f : A → B) (g : A → C)
    (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) : ProbDist (B × Option C) where
  pmf := fun t =>
    match t.2 with
    | none => ε * (P.map f).pmf t.1
    | some y => (1 - ε) * (P.map (fun a => (f a, g a))).pmf (t.1, y)
  nonneg := by
    rintro ⟨b, _ | y⟩
    · exact mul_nonneg he₀ ((P.map f).nonneg b)
    · exact mul_nonneg (sub_nonneg.mpr he₁) ((P.map (fun a => (f a, g a))).nonneg (b, y))
  sum_one := by
    simp only [Fintype.sum_prod_type, Fintype.sum_option]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, (P.map f).sum_one]
    have hs :
        ∑ b, ∑ y, (1 - ε) * (P.map (fun a => (f a, g a))).pmf (b,y) = 1 - ε := by
      rw [← Fintype.sum_prod_type', ← Finset.mul_sum, (P.map (fun a => (f a, g a))).sum_one, mul_one]
    rw [hs, mul_one]
    ring

private theorem split_entropy {α : Type*} [Fintype α] (Q : ProbDist α) {s : ℝ} (hs : 0 ≤ s) :
    ∑ a, negPLogP (s * Q.pmf a) = negPLogP s + s * shannonEntropy Q := by
  simp_rw [InfoTheory.Bridge.negPLogP_mul hs (Q.nonneg _), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, Q.sum_one, one_mul]
  rw [shannonEntropy, add_comm]

/-- The flag contributes its entropy and each branch contributes the
weighted entropy of the corresponding projection. -/
theorem erasure_projection_entropy (P : ProbDist A) (f : A → B) (g : A → C)
    (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) :
    shannonEntropy (erasureProjection P f g ε he₀ he₁) =
      binaryEntropy ε + ε * shannonEntropy (P.map f) +
        (1 - ε) * shannonEntropy (P.map (fun a => (f a, g a))) := by
  have hsplit : shannonEntropy (erasureProjection P f g ε he₀ he₁) =
      (∑ b, negPLogP (ε * (P.map f).pmf b)) +
      ∑ z, negPLogP ((1 - ε) * (P.map (fun a => (f a, g a))).pmf z) := by
    unfold shannonEntropy
    simp only [Fintype.sum_prod_type, Fintype.sum_option, erasureProjection, Finset.sum_add_distrib]
  rw [hsplit, split_entropy _ he₀, split_entropy _ (sub_nonneg.mpr he₁)]
  unfold binaryEntropy
  ring

private theorem projection_map_pmf (P : ProbDist A) (g : A → C)
    (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1)
    (f : A → B) (y : B × Option C) :
    ((erasureProjection P id g ε he₀ he₁).map (fun a => (f a.1, a.2))).pmf y =
      (erasureProjection P f g ε he₀ he₁).pmf y := by
  classical
  rcases y with ⟨b, _ | z⟩
  · change _ = ε * (P.map f).pmf b
    rw [map_pmf_apply, map_pmf_apply, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_option]
    have ha : (P.map id).pmf a = P.pmf a := map_pmf_apply_of_injective P Function.injective_id a
    simp [erasureProjection, ha, mul_ite]
  · change _ = (1 - ε) * (P.map (fun a => (f a, g a))).pmf (b,z)
    rw [map_pmf_apply, map_pmf_apply, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_option]
    simp only [Prod.mk.injEq, Option.some.injEq, reduceCtorEq, and_false, ite_false, zero_add]
    have ha (x : C) :
        (P.map (fun a => (a, g a))).pmf (a,x) = if g a = x then P.pmf a else 0 := by
      rw [map_pmf_apply, Finset.sum_eq_single a]
      · simp
      · intro a' _ hn
        simp [hn]
      · simp
    simp only [erasureProjection]
    by_cases h : f a = b
    · simp only [h, true_and]
      rw [Finset.sum_eq_single z]
      · simp [ha, mul_ite]
      · intro x _ hn
        simp [hn]
      · simp
    · simp [h]

/-- The joint law of `(X,W,Y)` when `Y` independently erases `X`. -/
def erasureJoint (P : ProbDist (X × W)) (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) :
    ProbDist (X × W × Option X) :=
  (erasureProjection P id Prod.fst ε he₀ he₁).map (Equiv.prodAssoc X W (Option X))

private theorem erasure_joint_project (P : ProbDist (X × W)) (f : X × W → B)
    (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) :
    (erasureJoint P ε he₀ he₁).map (fun t => (f (t.1, t.2.1), t.2.2)) =
      erasureProjection P f Prod.fst ε he₀ he₁ := by
  rw [erasureJoint, map_comp_eq]
  apply probability_dist_ext
  exact projection_map_pmf P Prod.fst ε he₀ he₁ f


private theorem entropy_injective_projection (P : ProbDist A) (f : A → B)
    (hf : Function.Injective f) : shannonEntropy (P.map f) = shannonEntropy P := by
  classical
  unfold shannonEntropy
  calc
    _ = ∑ b ∈ Finset.univ.image f, negPLogP ((P.map f).pmf b) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      have hn : (P.map f).pmf b = 0 := by
        rw [map_pmf_apply]
        apply Finset.sum_eq_zero
        intro a _
        exact ite_eq_right (fun he => hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, he⟩))
      rw [hn, negPLogP_zero]
    _ = _ := by
      rw [Finset.sum_image hf.injOn]
      simp only [map_pmf_apply_of_injective P hf]

private theorem project_fst (P : ProbDist (X × W)) : P.map Prod.fst = P.fst := by
  classical
  have h (x : X) : (P.map Prod.fst).pmf x = P.fst.pmf x := by
    rw [map_pmf_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp [ProbDist.fst]
    · intro y _ hy
      simp [hy]
    · simp
  exact probability_dist_ext h

private theorem project_snd (P : ProbDist (X × W)) : P.map Prod.snd = P.snd := by
  classical
  have h (w : W) : (P.map Prod.snd).pmf w = P.snd.pmf w := by
    rw [map_pmf_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single w]
    · simp [ProbDist.snd]
    · intro y _ hy
      simp [hy]
    · simp
  exact probability_dist_ext h

private theorem entropy_map_via_injection (P : ProbDist A) (f : A → B)
    (g : B → C) (hg : Function.Injective g) :
    shannonEntropy (P.map (g ∘ f)) = shannonEntropy (P.map f) := by
  rw [← map_comp_eq]
  exact entropy_injective_projection (P.map f) g hg

/-- The first-rate identity for the erasure source, for every finite auxiliary.
The erasure flag is independent of the source–auxiliary pair. -/
theorem erasure_conditional_mutualInfo (P : ProbDist (X × W))
    (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) :
    condMutualInfo (erasureJoint P ε he₀ he₁) = ε * mutualInfo P := by
  classical
  let T := erasureJoint P ε he₀ he₁
  have hY : shannonEntropy (T.map (fun t => t.2.2)) =
      shannonEntropy (erasureProjection P (fun _ => ()) Prod.fst ε he₀ he₁) := by
    rw [← erasure_joint_project P (fun _ => ()) ε he₀ he₁]
    symm
    exact entropy_map_via_injection T (fun t => t.2.2) (fun y => ((), y))
      (fun _ _ h => congrArg Prod.snd h)
  have hT : shannonEntropy T =
      shannonEntropy (erasureProjection P id Prod.fst ε he₀ he₁) :=
    shannonEntropy_map_equiv (Equiv.prodAssoc X W (Option X)) _
  have hDiag : shannonEntropy (P.map (fun a => (a.1, a.1))) = shannonEntropy P.fst := by
    rw [← project_fst]
    exact entropy_map_via_injection P Prod.fst (fun x => (x,x))
      (fun _ _ h => congrArg Prod.fst h)
  have hSwap : shannonEntropy (P.map (fun a => (a.2, a.1))) = shannonEntropy P :=
    shannonEntropy_map_equiv (Equiv.prodComm X W) P
  have hWithX : shannonEntropy (P.map (fun a => (a, a.1))) = shannonEntropy P :=
    entropy_injective_projection P _ (fun _ _ h => congrArg Prod.fst h)
  have hid : shannonEntropy (P.map id) = shannonEntropy P :=
    entropy_injective_projection P _ Function.injective_id
  have hunit : shannonEntropy (P.map (fun _ => ())) = 0 := by
    have hmass : (P.map (fun _ => ())).pmf () = 1 := by
      simpa only [Fintype.sum_unique] using (P.map (fun _ => ())).sum_one
    simp [shannonEntropy, hmass, negPLogP, log2]
  have hunitX : shannonEntropy (P.map (fun a => ((), a.1))) = shannonEntropy P.fst := by
    rw [← project_fst]
    exact entropy_map_via_injection P Prod.fst (fun x => ((), x))
      (fun _ _ h => congrArg Prod.snd h)
  change shannonEntropy (T.map (fun t => (t.1,t.2.2))) +
    shannonEntropy (T.map (fun t => (t.2.1,t.2.2))) -
    shannonEntropy T - shannonEntropy (T.map (fun t => t.2.2)) = _
  rw [show T.map (fun t => (t.1,t.2.2)) = _ from erasure_joint_project P Prod.fst ε he₀ he₁,
      show T.map (fun t => (t.2.1,t.2.2)) = _ from erasure_joint_project P Prod.snd ε he₀ he₁,
      hT, hY]
  simp only [erasure_projection_entropy, id_eq, hDiag, hSwap, hWithX, hid, hunit, hunitX,
    project_fst, project_snd]
  unfold mutualInfo
  ring

end

end InfoTheory.PaperProofs.CascadeRateDistortion
