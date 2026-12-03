import InfoTheory.PaperProofs.CascadeRateDistortionSupport.FiniteWitness
import InfoTheory.Bridge.ChannelCoding
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.ErasureCorner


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

/-! Conditional information bookkeeping at the binary-erasure corner. -/

namespace InfoTheory.PaperProofs.CascadeRateDistortion

noncomputable section

variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- A flagged mixture, with probability ε of the second branch. -/
def flaggedMixture (P Q : ProbDist A) (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) :
    ProbDist (A × Bool) where
  pmf a := if a.2 then ε * Q.pmf a.1 else (1 - ε) * P.pmf a.1
  nonneg := by
    rintro ⟨a, _ | _⟩
    · exact mul_nonneg (sub_nonneg.mpr he₁) (P.nonneg a)
    · exact mul_nonneg he₀ (Q.nonneg a)
  sum_one := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true,
      Finset.sum_add_distrib, ← Finset.mul_sum, P.sum_one, Q.sum_one, mul_one]
    ring

private theorem flagged_entropy (P Q : ProbDist A) (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) :
    shannonEntropy (flaggedMixture P Q ε he₀ he₁) =
      binaryEntropy ε + (1-ε) * shannonEntropy P + ε * shannonEntropy Q := by
  unfold shannonEntropy at ⊢
  change ∑ a, negPLogP ((flaggedMixture P Q ε he₀ he₁).pmf a) = _
  have hsplit : (∑ a, negPLogP ((flaggedMixture P Q ε he₀ he₁).pmf a)) =
    (∑ a, negPLogP ((1-ε) * P.pmf a)) + ∑ a, negPLogP (ε * Q.pmf a) := by
    simp only [flaggedMixture, Fintype.sum_prod_type, Fintype.sum_bool,
      Bool.false_eq_true, ite_false, ite_true, Finset.sum_add_distrib, add_comm]
  rw [hsplit, split_entropy _ (sub_nonneg.mpr he₁), split_entropy _ he₀]
  unfold binaryEntropy shannonEntropy
  ring

private theorem flagged_map (P Q : ProbDist A) (f₀ f₁ : A → B)
    (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) :
    (flaggedMixture P Q ε he₀ he₁).map (fun a => ((if a.2 then f₁ a.1 else f₀ a.1), a.2)) =
      flaggedMixture (P.map f₀) (Q.map f₁) ε he₀ he₁ := by
  classical
  apply probability_dist_ext
  rintro ⟨b, _ | _⟩ <;>
    simp [map_pmf_apply, Fintype.sum_prod_type, Fintype.sum_bool, flaggedMixture,
      mul_ite, Finset.mul_sum]

private theorem projection_entropy (P : ProbDist A) (f : A → B) (g : B → C)
    (hg : Function.Injective g) :
    shannonEntropy (P.map (fun a => g (f a))) = shannonEntropy (P.map f) := by
  exact entropy_map_via_injection P f g hg

private theorem tagged_projection_entropy (P Q : ProbDist A) (ε : ℝ)
    (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) (f : A × Bool → B) (flag : B → Bool)
    (hf : ∀ t, flag (f t) = t.2) :
    shannonEntropy ((flaggedMixture P Q ε he₀ he₁).map f) =
      binaryEntropy ε + (1-ε) * shannonEntropy (P.map (fun a => f (a,false))) +
        ε * shannonEntropy (Q.map (fun a => f (a,true))) := by
  have h := projection_entropy (flaggedMixture P Q ε he₀ he₁) f (fun b => (b,flag b))
    (fun _ _ e => congrArg Prod.fst e)
  rw [← h]
  have htag : (fun t => (f t, flag (f t))) =
      fun t : A × Bool => ((if t.2 then f (t.1,true) else f (t.1,false)), t.2) := by
    funext t
    rcases t with ⟨a, _ | _⟩ <;> simp [hf]
  rw [htag, flagged_map P Q (fun a => f (a,false)) (fun a => f (a,true)) ε he₀ he₁,
    flagged_entropy]

private theorem tagged_map_cmi (P : ProbDist A) (f : A → B) (g : A → C) (h : A → D) :
    condMutualInfo (P.map (fun a => (f a,g a,h a))) =
      shannonEntropy (P.map (fun a => (f a,h a))) +
      shannonEntropy (P.map (fun a => (g a,h a))) -
      shannonEntropy (P.map (fun a => (f a,g a,h a))) -
      shannonEntropy (P.map h) := by
  simp only [condMutualInfo, map_comp_eq, Function.comp_def]

/-- Chain rule at an erasure flag recovered from the first observation. The
weighted conditional informations come from the two exact conditional laws. -/
theorem flagged_conditional_information (P Q : ProbDist A) (ε : ℝ)
    (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) (f : A × Bool → B) (g : A × Bool → C)
    (h : A × Bool → D) (flag : B → Bool) (hf : ∀ t, flag (f t) = t.2) :
    let J := flaggedMixture P Q ε he₀ he₁
    condMutualInfo (J.map (fun t => (f t,g t,h t))) -
      condMutualInfo (J.map (fun t => (t.2,g t,h t))) =
        (1-ε) * condMutualInfo (P.map (fun a => (f (a,false),g (a,false),h (a,false)))) +
          ε * condMutualInfo (Q.map (fun a => (f (a,true),g (a,true),h (a,true)))) := by
  dsimp only
  simp only [tagged_map_cmi]
  rw [tagged_projection_entropy P Q ε he₀ he₁ (fun t => (f t,h t)) (flag ∘ Prod.fst) hf,
    tagged_projection_entropy P Q ε he₀ he₁ (fun t => (f t,g t,h t)) (flag ∘ Prod.fst) hf,
    tagged_projection_entropy P Q ε he₀ he₁ (fun t => (t.2,h t)) Prod.fst (fun _ => rfl),
    tagged_projection_entropy P Q ε he₀ he₁ (fun t => (t.2,g t,h t)) Prod.fst (fun _ => rfl)]
  rw [projection_entropy P (fun a => h (a,false)) (fun v => (false,v))
        (fun _ _ e => congrArg Prod.snd e),
    projection_entropy Q (fun a => h (a,true)) (fun v => (true,v))
        (fun _ _ e => congrArg Prod.snd e),
    projection_entropy P (fun a => (g (a,false),h (a,false))) (fun v => (false,v))
        (fun _ _ e => congrArg Prod.snd e),
    projection_entropy Q (fun a => (g (a,true),h (a,true))) (fun v => (true,v))
        (fun _ _ e => congrArg Prod.snd e)]
  ring

private theorem flagged_same_marginal (P : ProbDist A) (f : A → B)
    (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) :
    (flaggedMixture P P ε he₀ he₁).map (fun t => f t.1) = P.map f := by
  classical
  apply probability_dist_ext
  intro b
  rw [map_pmf_apply, map_pmf_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hb : f a = b
  · simp [flaggedMixture, Fintype.sum_bool, hb] <;> ring
  · simp [flaggedMixture, Fintype.sum_bool, hb]

private theorem map_mutualInfo_entropy (P : ProbDist A) (f : A → B) (g : A → C) :
    mutualInfo (P.map (fun a => (f a,g a))) =
      shannonEntropy (P.map f) + shannonEntropy (P.map g) -
        shannonEntropy (P.map (fun a => (f a,g a))) := by
  unfold mutualInfo
  rw [← project_fst, ← project_snd, map_comp_eq, map_comp_eq]
  rfl

variable {U V : Type*} [Fintype U] [Fintype V]

/-- The observation in a flagged corner sample `((X,U,V,Xhat₁),E)`. -/
def cornerObservation (t : (Bool × U × V × Bool) × Bool) : Option Bool :=
  if t.2 then none else some t.1.1

/-- The corner reconstruction uses X in the nonerased branch and the
erased-branch reconstruction Xhat₁ in the erased branch. -/
def cornerReconstruction (t : (Bool × U × V × Bool) × Bool) : Bool :=
  if t.2 then t.1.2.2.2 else t.1.1

private theorem corner_flag_decomposition (P : ProbDist (Bool × U × V × Bool))
    (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) :
    let J := flaggedMixture P P ε he₀ he₁
    condMutualInfo (J.map (fun t => ((t.1.2.1, cornerObservation t),
      cornerReconstruction t, t.1.2.2.1))) -
      condMutualInfo (J.map (fun t => (t.2,cornerReconstruction t,t.1.2.2.1))) =
        (1-ε) * (shannonEntropy (P.map (fun a => (a.1,a.2.2.1))) -
          shannonEntropy (P.map (fun a => a.2.2.1))) +
          ε * condMutualInfo (P.map (fun a => (a.2.1,a.2.2.2,a.2.2.1))) := by
  let f (t : (Bool × U × V × Bool) × Bool) := (t.1.2.1, cornerObservation t)
  let g (t : (Bool × U × V × Bool) × Bool) := cornerReconstruction t
  let h (t : (Bool × U × V × Bool) × Bool) := t.1.2.2.1
  let flag (t : U × Option Bool) := t.2.isNone
  have hf (t) : flag (f t) = t.2 := by
    rcases t with ⟨a,_ | _⟩ <;> rfl
  have hsplit := flagged_conditional_information P P ε he₀ he₁ f g h flag hf
  have hleft : condMutualInfo (P.map (fun a => (f (a,false),g (a,false),h (a,false)))) =
      shannonEntropy (P.map (fun a => (a.1,a.2.2.1))) -
        shannonEntropy (P.map (fun a => a.2.2.1)) := by
    rw [tagged_map_cmi]
    change shannonEntropy (P.map (fun a => ((a.2.1,some a.1),a.2.2.1))) +
        shannonEntropy (P.map (fun a => (a.1,a.2.2.1))) -
        shannonEntropy (P.map (fun a => ((a.2.1,some a.1),a.1,a.2.2.1))) -
        shannonEntropy (P.map (fun a => a.2.2.1)) = _
    let base (a : Bool × U × V × Bool) := (a.1,a.2.1,a.2.2.1)
    let i₁ (a : Bool × U × V) : (U × Option Bool) × V := ((a.2.1,some a.1),a.2.2)
    let i₂ (a : Bool × U × V) : (U × Option Bool) × Bool × V :=
      ((a.2.1,some a.1),a.1,a.2.2)
    have hi₁ : Function.Injective i₁ :=
      (show Function.LeftInverse (fun b : (U × Option Bool) × V =>
          (b.1.2.getD false,b.1.1,b.2)) i₁ from fun _ => rfl).injective
    have hi₂ : Function.Injective i₂ :=
      (show Function.LeftInverse (fun b : (U × Option Bool) × Bool × V =>
          (b.2.1,b.1.1,b.2.2)) i₂ from fun _ => rfl).injective
    rw [show shannonEntropy (P.map (fun a => ((a.2.1,some a.1),a.2.2.1))) = _ from
        projection_entropy P base i₁ hi₁,
      show shannonEntropy (P.map (fun a => ((a.2.1,some a.1),a.1,a.2.2.1))) = _ from
        projection_entropy P base i₂ hi₂]
    ring
  have hright : condMutualInfo (P.map (fun a => (f (a,true),g (a,true),h (a,true)))) =
      condMutualInfo (P.map (fun a => (a.2.1,a.2.2.2,a.2.2.1))) := by
    simp only [tagged_map_cmi]
    let i (a : U × V) : (U × Option Bool) × V := ((a.1,none),a.2)
    let j (a : U × Bool × V) : (U × Option Bool) × Bool × V := ((a.1,none),a.2)
    have hi : Function.Injective i :=
      (show Function.LeftInverse (fun b : (U × Option Bool) × V =>
        (b.1.1,b.2)) i from fun _ => rfl).injective
    have hj : Function.Injective j :=
      (show Function.LeftInverse (fun b : (U × Option Bool) × Bool × V =>
        (b.1.1,b.2)) j from fun _ => rfl).injective
    change shannonEntropy (P.map (fun a => i (a.2.1,a.2.2.1))) + _ -
      shannonEntropy (P.map (fun a => j (a.2.1,a.2.2.2,a.2.2.1))) - _ = _
    rw [projection_entropy P _ i hi, projection_entropy P _ j hj]
    simp only [g, h, cornerReconstruction, ite_true]
  rw [hleft, hright] at hsplit
  exact hsplit

/-- The exact second-rate gap in the saturated corner law. Here P is the erased
conditional law; the nonerased branch keeps the same source–auxiliary marginal
and reconstructs X. The hypotheses state the two erased-branch Markov
equalities, the saturated conditional entropy, and the fair source entropy. -/
theorem erasure_corner_information_gap (P : ProbDist (Bool × U × V × Bool))
    (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) (q : ℝ)
    (hsource : shannonEntropy (P.map (fun a => a.1)) = 1)
    (hforward : condMutualInfo (P.map (fun a => (a.1,a.2.2.2,(a.2.1,a.2.2.1)))) = 0)
    (hreverse : condMutualInfo (P.map (fun a => (a.1,a.2.2.1,a.2.2.2))) = 0)
    (hentropy : condEntropy (P.map (fun a => (a.1,a.2.2.2))) = binaryEntropy q) :
    let J := flaggedMixture P P ε he₀ he₁
    mutualInfo (J.map (fun t => (t.1.1,t.1.2.2.1))) +
      condMutualInfo (J.map (fun t => ((t.1.2.1,cornerObservation t),
        cornerReconstruction t,t.1.2.2.1))) - becOuterRate ε q =
      condMutualInfo (J.map (fun t => (t.2,cornerReconstruction t,t.1.2.2.1))) +
        ε * condMutualInfo (P.map (fun a => (a.2.1,a.2.2.2,(a.1,a.2.2.1)))) := by
  dsimp only
  let x (a : Bool × U × V × Bool) := a.1
  let u (a : Bool × U × V × Bool) := a.2.1
  let v (a : Bool × U × V × Bool) := a.2.2.1
  let z (a : Bool × U × V × Bool) := a.2.2.2
  let Hxv := shannonEntropy (P.map (fun a => (x a,v a)))
  let Hv := shannonEntropy (P.map v)
  let K := condMutualInfo (P.map (fun a => (u a,z a,(x a,v a))))
  have hflag := corner_flag_decomposition P ε he₀ he₁
  dsimp only at hflag
  have hmi : mutualInfo ((flaggedMixture P P ε he₀ he₁).map
      (fun t => (t.1.1,t.1.2.2.1))) = 1 + Hv - Hxv := by
    rw [flagged_same_marginal P (fun a => (x a,v a)), map_mutualInfo_entropy]
    rw [show shannonEntropy (P.map x) = 1 from hsource]
  have hright : condMutualInfo (P.map (fun a => (u a,z a,v a))) =
      Hxv - Hv - binaryEntropy q + K := by
    change condMutualInfo (P.map (fun a => (x a,z a,(u a,v a)))) = 0 at hforward
    change condMutualInfo (P.map (fun a => (x a,v a,z a))) = 0 at hreverse
    simp only [tagged_map_cmi] at hforward hreverse ⊢
    have hsnd : (P.map (fun a => (x a,z a))).snd = P.map z := by
      rw [← project_snd, map_comp_eq]
      rfl
    unfold condEntropy at hentropy
    rw [hsnd] at hentropy
    change shannonEntropy (P.map (fun a => (x a,z a))) -
      shannonEntropy (P.map z) = binaryEntropy q at hentropy
    have hVU : shannonEntropy (P.map (fun a => (u a,x a,v a))) =
        shannonEntropy (P.map (fun a => (x a,u a,v a))) :=
      projection_entropy P (fun a => (x a,u a,v a)) (fun a => (a.2.1,a.1,a.2.2))
        (show Function.Injective (fun a : Bool × U × V => (a.2.1,a.1,a.2.2)) from
          (show Function.LeftInverse (fun b : U × Bool × V => (b.2.1,b.1,b.2.2)) _
            from fun _ => rfl).injective)
    have hZXV : shannonEntropy (P.map (fun a => (z a,x a,v a))) =
        shannonEntropy (P.map (fun a => (x a,v a,z a))) :=
      projection_entropy P (fun a => (x a,v a,z a)) (fun a => (a.2.2,a.1,a.2.1))
        (show Function.Injective (fun a : Bool × V × Bool => (a.2.2,a.1,a.2.1)) from
          (show Function.LeftInverse (fun b : Bool × Bool × V => (b.2.1,b.2.2,b.1)) _
            from fun _ => rfl).injective)
    have hUZ : shannonEntropy (P.map (fun a => (u a,z a,x a,v a))) =
        shannonEntropy (P.map (fun a => (x a,z a,u a,v a))) :=
      projection_entropy P (fun a => (x a,z a,u a,v a)) (fun a => (a.2.2.1,a.2.1,a.1,a.2.2.2))
        (show Function.Injective (fun a : Bool × Bool × U × V =>
          (a.2.2.1,a.2.1,a.1,a.2.2.2)) from
          (show Function.LeftInverse (fun b : U × Bool × Bool × V =>
            (b.2.2.1,b.2.1,b.1,b.2.2.2)) _ from fun _ => rfl).injective)
    have hZUV : shannonEntropy (P.map (fun a => (u a,z a,v a))) =
        shannonEntropy (P.map (fun a => (z a,u a,v a))) :=
      projection_entropy P (fun a => (z a,u a,v a)) (fun a => (a.2.1,a.1,a.2.2))
        (show Function.Injective (fun a : Bool × U × V => (a.2.1,a.1,a.2.2)) from
          (show Function.LeftInverse (fun b : U × Bool × V => (b.2.1,b.1,b.2.2)) _
            from fun _ => rfl).injective)
    have hZV : shannonEntropy (P.map (fun a => (z a,v a))) =
        shannonEntropy (P.map (fun a => (v a,z a))) :=
      projection_entropy P (fun a => (v a,z a)) Prod.swap Prod.swap_injective
    unfold K
    rw [tagged_map_cmi, hVU, hZXV, hUZ, hZUV, hZV]
    dsimp only [Hxv, Hv]
    linarith only [hforward, hreverse, hentropy]
  change _ = _ + ε*K
  rw [hmi, becOuterRate]
  change _ - _ = (1-ε)*(Hxv-Hv) + ε * condMutualInfo (P.map (fun a => (u a,z a,v a))) at hflag
  rw [hright] at hflag
  linear_combination hflag


private theorem corner_erased_information_loss (P : ProbDist (Bool × U × V × Bool)) :
    mutualInfo (P.map (fun a => (a.1,(a.2.1,a.2.2.1)))) -
      mutualInfo (P.map (fun a => (a.1,a.2.2.2))) =
        condMutualInfo (P.map (fun a => (a.1,a.2.2.1,a.2.2.2))) +
        condMutualInfo (P.map (fun a => (a.1,a.2.1,(a.2.2.1,a.2.2.2)))) -
        condMutualInfo (P.map (fun a => (a.1,a.2.2.2,(a.2.1,a.2.2.1)))) := by
  let x (a : Bool × U × V × Bool) := a.1
  let u (a : Bool × U × V × Bool) := a.2.1
  let v (a : Bool × U × V × Bool) := a.2.2.1
  let z (a : Bool × U × V × Bool) := a.2.2.2
  change
      mutualInfo (P.map (fun a => (x a,(u a,v a)))) -
        mutualInfo (P.map (fun a => (x a,z a))) =
      condMutualInfo (P.map (fun a => (x a,v a,z a))) +
        condMutualInfo (P.map (fun a => (x a,u a,(v a,z a)))) -
        condMutualInfo (P.map (fun a => (x a,z a,(u a,v a))))
  simp only [map_mutualInfo_entropy, tagged_map_cmi]
  have hUVZ : shannonEntropy (P.map (fun a => (u a,v a,z a))) =
      shannonEntropy (P.map (fun a => (z a,u a,v a))) :=
    projection_entropy P (fun a => (z a,u a,v a)) (fun a => (a.2.1,a.2.2,a.1))
      (show Function.Injective (fun a : Bool × U × V => (a.2.1,a.2.2,a.1)) from
        (show Function.LeftInverse (fun b : U × V × Bool => (b.2.2,b.1,b.2.1)) _
          from fun _ => rfl).injective)
  have hXUVZ : shannonEntropy (P.map (fun a => (x a,u a,v a,z a))) =
      shannonEntropy (P.map (fun a => (x a,z a,u a,v a))) :=
    projection_entropy P (fun a => (x a,z a,u a,v a)) (fun a => (a.1,a.2.2.1,a.2.2.2,a.2.1))
      (show Function.Injective (fun a : Bool × Bool × U × V =>
        (a.1,a.2.2.1,a.2.2.2,a.2.1)) from
        (show Function.LeftInverse (fun b : Bool × U × V × Bool =>
          (b.1,b.2.2.2,b.2.1,b.2.2.1)) _ from fun _ => rfl).injective)
  rw [hUVZ, hXUVZ]
  ring

/-- The conditional-information gap from the two saturated erased-branch
information values. The reverse Markov equality follows from the information
equalities and the forward Markov property. -/
theorem erasure_corner_information_gap_of_saturated_rates
    (P : ProbDist (Bool × U × V × Bool))
    (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) (q : ℝ)
    (hsource : shannonEntropy (P.map (fun a => a.1)) = 1)
    (hforward : condMutualInfo (P.map (fun a => (a.1,a.2.2.2,(a.2.1,a.2.2.1)))) = 0)
    (haux : mutualInfo (P.map (fun a => (a.1,(a.2.1,a.2.2.1)))) = 1-binaryEntropy q)
    (hrec : mutualInfo (P.map (fun a => (a.1,a.2.2.2))) = 1-binaryEntropy q) :
    let J := flaggedMixture P P ε he₀ he₁
    mutualInfo (J.map (fun t => (t.1.1,t.1.2.2.1))) +
      condMutualInfo (J.map (fun t => ((t.1.2.1,cornerObservation t),
        cornerReconstruction t,t.1.2.2.1))) - becOuterRate ε q =
      condMutualInfo (J.map (fun t => (t.2,cornerReconstruction t,t.1.2.2.1))) +
        ε * condMutualInfo (P.map (fun a => (a.2.1,a.2.2.2,(a.1,a.2.2.1)))) := by
  let x (a : Bool × U × V × Bool) := a.1
  let u (a : Bool × U × V × Bool) := a.2.1
  let v (a : Bool × U × V × Bool) := a.2.2.1
  let z (a : Bool × U × V × Bool) := a.2.2.2
  have hrev₀ : 0 ≤ condMutualInfo (P.map (fun a => (x a,v a,z a))) :=
    condMutualInfo_nonneg _
  have hrev₁ : 0 ≤ condMutualInfo (P.map (fun a => (x a,u a,(v a,z a)))) :=
    condMutualInfo_nonneg _
  have hloss := corner_erased_information_loss P
  change mutualInfo (P.map (fun a => (x a,(u a,v a)))) -
      mutualInfo (P.map (fun a => (x a,z a))) =
      condMutualInfo (P.map (fun a => (x a,v a,z a))) +
        condMutualInfo (P.map (fun a => (x a,u a,(v a,z a)))) -
        condMutualInfo (P.map (fun a => (x a,z a,(u a,v a)))) at hloss
  change mutualInfo (P.map (fun a => (x a,(u a,v a)))) = _ at haux
  change mutualInfo (P.map (fun a => (x a,z a))) = _ at hrec
  change condMutualInfo (P.map (fun a => (x a,z a,(u a,v a)))) = 0 at hforward
  have hreverse : condMutualInfo (P.map (fun a => (x a,v a,z a))) = 0 := by
    rw [haux, hrec, hforward] at hloss
    linarith only [hloss, hrev₀, hrev₁]
  have hentropy : condEntropy (P.map (fun a => (x a,z a))) = binaryEntropy q := by
    unfold condEntropy
    rw [← project_snd, map_comp_eq]
    change shannonEntropy (P.map (fun a => (x a,z a))) - shannonEntropy (P.map z) = _
    rw [map_mutualInfo_entropy] at hrec
    change shannonEntropy (P.map x) = 1 at hsource
    linarith only [hrec, hsource]
  exact erasure_corner_information_gap P ε he₀ he₁ q hsource hforward hreverse hentropy


/-- Once the nonerased branch is exact, the first-rate and distortion inequalities
force saturation and give the erasure-corner gap for arbitrary (including
randomized) erased reconstruction laws with the forward Markov property. -/
theorem erasure_corner_information_gap_of_bounds
    (P : ProbDist (Bool × U × V × Bool))
    {ε q : ℝ} (he₀ : 0 < ε) (he₁ : ε < 1) (hq₀ : 0 < q) (hq₁ : q < 1/2)
    (hsource : shannonEntropy (P.map (fun a => a.1)) = 1)
    (hforward : condMutualInfo (P.map (fun a => (a.1,a.2.2.2,(a.2.1,a.2.2.1)))) = 0)
    (hfirst : condMutualInfo (erasureJoint (P.map (fun a => (a.1,(a.2.1,a.2.2.1))))
      ε he₀.le he₁.le) ≤ ε*(1-binaryEntropy q))
    (hdist : estErrorProb (P.map (fun a => (a.1,a.2.2.2))) id ≤ q) :
    let J := flaggedMixture P P ε he₀.le he₁.le
    mutualInfo (J.map (fun t => (t.1.1,t.1.2.2.1))) +
      condMutualInfo (J.map (fun t => ((t.1.2.1,cornerObservation t),
        cornerReconstruction t,t.1.2.2.1))) - becOuterRate ε q =
      condMutualInfo (J.map (fun t => (t.2,cornerReconstruction t,t.1.2.2.1))) +
        ε * condMutualInfo (P.map (fun a => (a.2.1,a.2.2.2,(a.1,a.2.2.1)))) := by
  let PXUV := P.map (fun a => (a.1,(a.2.1,a.2.2.1)))
  let PXZ := P.map (fun a => (a.1,a.2.2.2))
  let d := estErrorProb PXZ id
  have hfull : mutualInfo PXUV ≤ 1-binaryEntropy q := by
    rw [erasure_conditional_mutualInfo] at hfirst
    exact (mul_le_mul_iff_right₀ he₀).mp hfirst
  have hX : shannonEntropy PXZ.fst = 1 := by
    rw [← project_fst]
    unfold PXZ
    rw [map_comp_eq]
    exact hsource
  have hfano : condEntropy PXZ ≤ binaryEntropy d := by
    have h := fano_inequality PXZ id (by simp)
    simpa [d, log2, show (2:ℝ)-1 = 1 by norm_num] using h
  have hrec : 1-binaryEntropy d ≤ mutualInfo PXZ := by
    unfold condEntropy at hfano
    unfold mutualInfo
    rw [hX]
    linarith only [hfano]
  have hdata : mutualInfo PXZ ≤ mutualInfo PXUV := by
    have hloss := corner_erased_information_loss P
    rw [hforward, sub_zero] at hloss
    have ha : 0 ≤ condMutualInfo (P.map (fun a => (a.1,a.2.2.1,a.2.2.2))) :=
      condMutualInfo_nonneg _
    have hb : 0 ≤ condMutualInfo (P.map (fun a => (a.1,a.2.1,(a.2.2.1,a.2.2.2)))) :=
      condMutualInfo_nonneg _
    change mutualInfo PXUV - mutualInfo PXZ = _ at hloss
    linarith only [hloss, ha, hb]
  have hD : (1-ε)*0 + ε*d ≤ ε*q := by
    simpa only [mul_zero, zero_add] using mul_le_mul_of_nonneg_left hdist he₀.le
  obtain ⟨_, _, ha, hb⟩ := bec_corner_distortion_and_information_eq he₀ he₁ hq₀ hq₁
    (show (0:ℝ) ≤ 0 from le_rfl) (estErrorProb_nonneg PXZ id) hD hfull hdata hrec
  exact erasure_corner_information_gap_of_saturated_rates P ε he₀.le he₁.le q
    hsource hforward ha hb

end

end InfoTheory.PaperProofs.CascadeRateDistortion
