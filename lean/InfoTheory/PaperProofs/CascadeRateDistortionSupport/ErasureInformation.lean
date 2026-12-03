import InfoTheory.PaperProofs.CascadeRateDistortionSupport.FiniteWitness
import InfoTheory.Bridge.ChannelCoding
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.ErasureCorner


open InfoTheory InfoTheory.Bridge
open scoped BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

noncomputable section

variable {A B C X W : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype W]

theorem probability_dist_ext {U V : ProbDist A}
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


theorem entropy_injective_projection (P : ProbDist A) (f : A → B)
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

theorem project_fst (P : ProbDist (X × W)) : P.map Prod.fst = P.fst := by
  classical
  have h (x : X) : (P.map Prod.fst).pmf x = P.fst.pmf x := by
    rw [map_pmf_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp [ProbDist.fst]
    · intro y _ hy
      simp [hy]
    · simp
  exact probability_dist_ext h

theorem project_snd (P : ProbDist (X × W)) : P.map Prod.snd = P.snd := by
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

theorem flagged_map (P Q : ProbDist A) (f₀ f₁ : A → B)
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


private theorem corner_erased_information_comparison
    (P : ProbDist (Bool × U × V × Bool))
    (hsource : shannonEntropy (P.map (fun a => a.1)) = 1)
    (hforward : condMutualInfo (P.map (fun a => (a.1,a.2.2.2,(a.2.1,a.2.2.1)))) = 0) :
    let PXUV := P.map (fun a => (a.1,(a.2.1,a.2.2.1)))
    let PXZ := P.map (fun a => (a.1,a.2.2.2))
    mutualInfo PXZ ≤ mutualInfo PXUV ∧
      1 - binaryEntropy (estErrorProb PXZ id) ≤ mutualInfo PXZ := by
  let PXUV := P.map (fun a => (a.1,(a.2.1,a.2.2.1)))
  let PXZ := P.map (fun a => (a.1,a.2.2.2))
  let d := estErrorProb PXZ id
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
  exact ⟨hdata, hrec⟩

private theorem corner_erased_saturation
    (P : ProbDist (Bool × U × V × Bool))
    {ε q d₀ : ℝ} (he₀ : 0 < ε) (he₁ : ε < 1) (hq₀ : 0 < q) (hq₁ : q < 1/2)
    (hsource : shannonEntropy (P.map (fun a => a.1)) = 1)
    (hforward : condMutualInfo (P.map (fun a => (a.1,a.2.2.2,(a.2.1,a.2.2.1)))) = 0)
    (hfirst : condMutualInfo (erasureJoint (P.map (fun a => (a.1,(a.2.1,a.2.2.1))))
      ε he₀.le he₁.le) ≤ ε*(1-binaryEntropy q))
    (hd₀ : 0 ≤ d₀)
    (hdist : (1-ε)*d₀ + ε*estErrorProb (P.map (fun a => (a.1,a.2.2.2))) id ≤ ε*q) :
    d₀ = 0 ∧ estErrorProb (P.map (fun a => (a.1,a.2.2.2))) id = q ∧
      mutualInfo (P.map (fun a => (a.1,(a.2.1,a.2.2.1)))) = 1-binaryEntropy q ∧
      mutualInfo (P.map (fun a => (a.1,a.2.2.2))) = 1-binaryEntropy q := by
  let PXUV := P.map (fun a => (a.1,(a.2.1,a.2.2.1)))
  let PXZ := P.map (fun a => (a.1,a.2.2.2))
  let d := estErrorProb PXZ id
  have hfull : mutualInfo PXUV ≤ 1-binaryEntropy q := by
    rw [erasure_conditional_mutualInfo] at hfirst
    exact (mul_le_mul_iff_right₀ he₀).mp hfirst
  obtain ⟨hdata, hrec⟩ := corner_erased_information_comparison P hsource hforward
  exact bec_corner_distortion_and_information_eq he₀ he₁ hq₀ hq₁ hd₀
    (estErrorProb_nonneg PXZ id) hdist hfull hdata hrec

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
  have hD : (1-ε)*0 + ε*estErrorProb (P.map (fun a => (a.1,a.2.2.2))) id ≤ ε*q := by
    simpa only [mul_zero, zero_add] using mul_le_mul_of_nonneg_left hdist he₀.le
  obtain ⟨_, _, ha, hb⟩ := corner_erased_saturation P he₀ he₁ hq₀ hq₁
    hsource hforward hfirst le_rfl hD
  exact erasure_corner_information_gap_of_saturated_rates P ε he₀.le he₁.le q
    hsource hforward ha hb


theorem hamming_error_of_projection (P : ProbDist A) (x z : A → Bool) :
    estErrorProb (P.map (fun a => (x a,z a))) id =
      ∑ a, if z a ≠ x a then P.pmf a else 0 := by
  classical
  let f (a : A) := (x a,z a)
  let g (a : Bool × Bool) : ℝ := if a.2 ≠ a.1 then 1 else 0
  unfold estErrorProb
  calc
    _ = ∑ b, (P.map f).pmf b * g b := by
      apply Finset.sum_congr rfl
      intro b _
      dsimp only [id_eq, g, f]
      split_ifs <;> ring
    _ = ∑ a, P.pmf a * g (f a) := (sum_pmf_mul_comp P f g).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      dsimp only [f, g]
      split_ifs <;> ring

private theorem corner_estimation_error (P : ProbDist (Bool × U × V × Bool)) :
    estErrorProb (P.map (fun a => (a.1,a.2.2.2))) id =
      ∑ a, if a.2.2.2 ≠ a.1 then P.pmf a else 0 :=
  hamming_error_of_projection P Prod.fst (fun a => a.2.2.2)

def retainSource (a : Bool × U × V × Bool) : Bool × (U × V) :=
  (a.1,a.2.1,a.2.2.1)

private def perfectReconstruction (a : Bool × U × V) : Bool × U × V × Bool :=
  (a.1,a.2.1,a.2.2,a.1)

private theorem perfect_reconstruction_marginal (P₀ P₁ : ProbDist (Bool × U × V × Bool))
    (hCommon : P₀.map retainSource = P₁.map retainSource)
    (hzero : estErrorProb (P₀.map (fun a => (a.1,a.2.2.2))) id = 0) :
    P₀ = P₁.map (perfectReconstruction ∘ retainSource) := by
  classical
  rw [corner_estimation_error] at hzero
  let restore := (perfectReconstruction ∘ retainSource : (Bool × U × V × Bool) → _)
  have hbad (a : Bool × U × V × Bool) (h : a.2.2.2 ≠ a.1) : P₀.pmf a = 0 := by
    have hle := Finset.single_le_sum
      (f := fun a => if a.2.2.2 ≠ a.1 then P₀.pmf a else 0)
      (fun a _ => by
        split_ifs
        · exact P₀.nonneg a
        · exact le_rfl) (Finset.mem_univ a)
    rw [hzero, ite_eq_left h] at hle
    exact le_antisymm hle (P₀.nonneg a)
  have hgood (a : Bool × U × V × Bool) (h : a.2.2.2 = a.1) : restore a = a := by
    rcases a with ⟨x,u,v,z⟩
    change z = x at h
    change (x,u,v,x) = (x,u,v,z)
    rw [h]
  have hfixed : P₀.map restore = P₀ := by
    apply probability_dist_ext
    intro b
    rw [map_pmf_apply]
    calc
      _ = ∑ a, if a = b then P₀.pmf a else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases h : a.2.2.2 = a.1
        · rw [hgood a h]
        · simp [hbad a h]
      _ = _ := by simp
  calc
    P₀ = P₀.map restore := hfixed.symm
    _ = (P₀.map retainSource).map perfectReconstruction :=
      (map_comp_eq P₀ retainSource perfectReconstruction).symm
    _ = (P₁.map retainSource).map perfectReconstruction := by rw [hCommon]
    _ = _ := map_comp_eq P₁ retainSource perfectReconstruction

private theorem corner_first_rate (P₀ P₁ : ProbDist (Bool × U × V × Bool))
    (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hCommon : P₀.map retainSource = P₁.map retainSource) :
    (flaggedMixture P₀ P₁ ε he₀ he₁).map
        (fun t => (t.1.1,(t.1.2.1,t.1.2.2.1),cornerObservation t)) =
      erasureJoint (P₁.map retainSource) ε he₀ he₁ := by
  classical
  let P := P₁.map retainSource
  let obs (t : (Bool × U × V) × Bool) :
      (Bool × U × V) × Option Bool :=
    (t.1, if t.2 then none else some t.1.1)
  have htag : (flaggedMixture P₀ P₁ ε he₀ he₁).map
      (fun t => (retainSource t.1,t.2)) = flaggedMixture P P ε he₀ he₁ := by
    have h := flagged_map P₀ P₁ retainSource retainSource ε he₀ he₁
    have hf : (fun t : (Bool × U × V × Bool) × Bool =>
        ((if t.2 then retainSource t.1 else retainSource t.1),t.2)) =
        fun t => (retainSource t.1,t.2) := by
      funext t
      simp
    rw [hf, hCommon] at h
    exact h
  have ho : (flaggedMixture P P ε he₀ he₁).map obs =
      erasureProjection P id Prod.fst ε he₀ he₁ := by
    apply probability_dist_ext
    rintro ⟨b, _ | x⟩ <;>
      simp [obs, map_pmf_apply, Fintype.sum_prod_type, Fintype.sum_bool,
        flaggedMixture, erasureProjection, mul_ite, Finset.mul_sum, mul_add]
  unfold erasureJoint
  rw [← ho, ← htag, map_comp_eq, map_comp_eq]
  rfl

/-- The conditional-information gap for arbitrary two-branch corner witnesses.
The conditional laws share the source–auxiliary marginal because the erasure is
independent of those variables. The nonerased branch is relabeled to the
canonical law only after the distortion and first-rate bounds force zero error. -/
theorem erasure_corner_information_gap_of_arbitrary_branches
    (P₀ P₁ : ProbDist (Bool × U × V × Bool))
    {ε q : ℝ} (he₀ : 0 < ε) (he₁ : ε < 1) (hq₀ : 0 < q) (hq₁ : q < 1/2)
    (hCommon : P₀.map (fun a => (a.1,a.2.1,a.2.2.1)) =
       P₁.map (fun a => (a.1,a.2.1,a.2.2.1)))
    (hsource : shannonEntropy (P₁.map (fun a => a.1)) = 1)
    (hforward : condMutualInfo (P₁.map (fun a => (a.1,a.2.2.2,(a.2.1,a.2.2.1)))) = 0)
    (hfirst : condMutualInfo ((flaggedMixture P₀ P₁ ε he₀.le he₁.le).map
        (fun t => (t.1.1,(t.1.2.1,t.1.2.2.1),cornerObservation t))) ≤ ε*(1-binaryEntropy q))
    (hdist : (1-ε)*estErrorProb (P₀.map (fun a => (a.1,a.2.2.2))) id +
      ε*estErrorProb (P₁.map (fun a => (a.1,a.2.2.2))) id ≤ ε*q) :
    let J := flaggedMixture P₀ P₁ ε he₀.le he₁.le
    mutualInfo (J.map (fun t => (t.1.1,t.1.2.2.1))) +
      condMutualInfo (J.map (fun t => ((t.1.2.1,cornerObservation t),
        t.1.2.2.2,t.1.2.2.1))) - becOuterRate ε q =
      condMutualInfo (J.map (fun t => (t.2,t.1.2.2.2,t.1.2.2.1))) +
        ε * condMutualInfo (P₁.map (fun a => (a.2.1,a.2.2.2,(a.1,a.2.2.1)))) := by
  change P₀.map retainSource = P₁.map retainSource at hCommon
  rw [corner_first_rate P₀ P₁ ε he₀.le he₁.le hCommon] at hfirst
  obtain ⟨hzero, _, haux, hrec⟩ := corner_erased_saturation P₁ he₀ he₁ hq₀ hq₁
    hsource hforward hfirst (estErrorProb_nonneg _ _) hdist
  let J₀ := flaggedMixture P₀ P₁ ε he₀.le he₁.le
  let J₁ := flaggedMixture P₁ P₁ ε he₀.le he₁.le
  let restore := (perfectReconstruction ∘ retainSource : (Bool × U × V × Bool) → _)
  let lift (t : (Bool × U × V × Bool) × Bool) :=
    ((if t.2 then t.1 else restore t.1),t.2)
  have hrest : P₀ = P₁.map restore := perfect_reconstruction_marginal P₀ P₁ hCommon hzero
  have hPid : P₁.map id = P₁ :=
    probability_dist_ext (map_pmf_apply_of_injective P₁ Function.injective_id)
  have hlift : J₁.map lift = J₀ := by
    change (flaggedMixture P₁ P₁ ε he₀.le he₁.le).map _
      = flaggedMixture P₀ P₁ ε he₀.le he₁.le
    change (flaggedMixture P₁ P₁ ε he₀.le he₁.le).map
      (fun t => ((if t.2 then id t.1 else restore t.1),t.2)) = _
    rw [flagged_map P₁ P₁ restore id ε he₀.le he₁.le, ← hrest, hPid]
  have hXV : J₀.map (fun t => (t.1.1,t.1.2.2.1)) =
      J₁.map (fun t => (t.1.1,t.1.2.2.1)) := by
    rw [← hlift, map_comp_eq]
    congr 1
    funext t
    rcases t with ⟨a, _ | _⟩ <;> rfl
  have hUZ : J₀.map (fun t => ((t.1.2.1,cornerObservation t),t.1.2.2.2,t.1.2.2.1)) =
      J₁.map (fun t => ((t.1.2.1,cornerObservation t),cornerReconstruction t,t.1.2.2.1)) := by
    rw [← hlift, map_comp_eq]
    congr 1
    funext t
    rcases t with ⟨a, _ | _⟩ <;> rfl
  have hEZ : J₀.map (fun t => (t.2,t.1.2.2.2,t.1.2.2.1)) =
      J₁.map (fun t => (t.2,cornerReconstruction t,t.1.2.2.1)) := by
    rw [← hlift, map_comp_eq]
    congr 1
    funext t
    rcases t with ⟨a, _ | _⟩ <;> rfl
  change mutualInfo (J₀.map (fun t => (t.1.1,t.1.2.2.1))) +
      condMutualInfo (J₀.map (fun t => ((t.1.2.1,cornerObservation t),
        t.1.2.2.2,t.1.2.2.1))) - becOuterRate ε q =
      condMutualInfo (J₀.map (fun t => (t.2,t.1.2.2.2,t.1.2.2.1))) + _
  rw [hXV, hUZ, hEZ]
  exact erasure_corner_information_gap_of_saturated_rates P₁ ε he₀.le he₁.le q
    hsource hforward haux hrec

/-- The conditional branch of the binary erasure source under the product
of a joint auxiliary kernel and a reconstruction kernel. The flag
selects whether the reconstruction kernel sees the source bit or an erasure. -/
def productErasureBranch (W : Bool → ProbDist (U × V))
    (K : U × V → Option Bool → ProbDist Bool) (erased : Bool) :
    ProbDist (Bool × U × V × Bool) where
  pmf a := (1/2 : ℝ) * (W a.1).pmf (a.2.1,a.2.2.1) *
    (K (a.2.1,a.2.2.1) (if erased then none else some a.1)).pmf a.2.2.2
  nonneg a := mul_nonneg (mul_nonneg (by norm_num) ((W _).nonneg _)) ((K _ _).nonneg _)
  sum_one := by
    have hz (x : Bool) (u : U) (v : V) :
        ∑ z, (1/2 : ℝ) * (W x).pmf (u,v) *
          (K (u,v) (if erased then none else some x)).pmf z = (1/2 : ℝ) * (W x).pmf (u,v) := by
      rw [← Finset.mul_sum, (K _ _).sum_one, mul_one]
    have hs (x : Bool) : ∑ u : U, ∑ v : V, (W x).pmf (u,v) = 1 := by
      rw [← Fintype.sum_prod_type', (W x).sum_one]
    simp only [Fintype.sum_prod_type]
    simp_rw [hz]
    calc
      _ = ∑ x : Bool, (1/2 : ℝ) * ∑ u : U, ∑ v : V, (W x).pmf (u,v) := by
        apply Finset.sum_congr rfl
        intro x _
        simp_rw [Finset.mul_sum]
      _ = 1 := by norm_num [hs, Fintype.sum_bool]

theorem productErasureBranch_pmf (W : Bool → ProbDist (U × V))
    (K : U × V → Option Bool → ProbDist Bool) (erased : Bool)
    (x : Bool) (u : U) (v : V) (z : Bool) :
    (productErasureBranch W K erased).pmf (x,u,v,z) =
      (1/2 : ℝ) * (W x).pmf (u,v) *
        (K (u,v) (if erased then none else some x)).pmf z := rfl

private theorem productErasureBranch_source_aux (W : Bool → ProbDist (U × V))
    (K : U × V → Option Bool → ProbDist Bool) (e : Bool) (a : Bool × U × V) :
    ((productErasureBranch W K e).map retainSource).pmf a = (1/2 : ℝ) * (W a.1).pmf a.2 := by
  classical
  obtain ⟨x,u,v⟩ := a
  rw [map_pmf_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
      · simp only [retainSource, ite_true, productErasureBranch_pmf,
          ← Finset.mul_sum, (K _ _).sum_one, mul_one]
      · intro v' _ hne
        simp [retainSource, hne]
      · simp
    · intro u' _ hne
      apply Finset.sum_eq_zero
      intro vz _
      simp [retainSource, hne]
    · simp
  · intro x' _ hne
    apply Finset.sum_eq_zero
    intro uvz _
    simp [retainSource, hne]
  · simp

private theorem productErasureBranch_uniform (W : Bool → ProbDist (U × V))
    (K : U × V → Option Bool → ProbDist Bool) :
    shannonEntropy ((productErasureBranch W K true).map Prod.fst) = 1 := by
  classical
  have hp (x : Bool) : ((productErasureBranch W K true).map Prod.fst).pmf x = 1/2 := by
    rw [show (productErasureBranch W K true).map Prod.fst =
        ((productErasureBranch W K true).map retainSource).map Prod.fst from
      (map_comp_eq _ retainSource Prod.fst).symm]
    rw [map_pmf_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp only [productErasureBranch_source_aux, ite_true, ← Finset.mul_sum,
        (W x).sum_one, mul_one]
    · intro x' _ hne
      apply Finset.sum_eq_zero
      intro uv _
      simp [hne]
    · simp
  rw [← InfoTheory.Known.binaryEntropy_half]
  simp only [shannonEntropy, hp, Fintype.sum_bool, binaryEntropy,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]

private theorem productErasureBranch_forward (W : Bool → ProbDist (U × V))
    (K : U × V → Option Bool → ProbDist Bool) :
    condMutualInfo ((productErasureBranch W K true).map
      (fun a => (a.1,a.2.2.2,(a.2.1,a.2.2.1)))) = 0 := by
  let f (a : Bool × U × V × Bool) := (a.1,a.2.2.2,(a.2.1,a.2.2.1))
  have hinj : Function.Injective f := by
    rintro ⟨x,u,v,z⟩ ⟨x',u',v',z'⟩ h
    simp only [f, Prod.mk.injEq] at h ⊢
    tauto
  change condMutualInfo ((productErasureBranch W K true).map f) = 0
  refine condMutualInfo_eq_zero_of_factor _
    (fun x uv => (1/2 : ℝ) * (W x).pmf uv) (fun z uv => (K uv none).pmf z) ?_
  rintro x z ⟨u,v⟩
  exact map_pmf_apply_of_injective _ hinj (x,u,v,z)

/-- The Hamming distortion of any two-branch erasure law is the weighted
sum of the branch distortions, using the same reconstruction coordinate. -/
theorem flagged_corner_distortion (P₀ P₁ : ProbDist (Bool × U × V × Bool))
    (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) :
    estErrorProb ((flaggedMixture P₀ P₁ ε he₀ he₁).map
      (fun t => (t.1.1,t.1.2.2.2))) id =
      (1 - ε) * estErrorProb (P₀.map (fun a => (a.1,a.2.2.2))) id +
        ε * estErrorProb (P₁.map (fun a => (a.1,a.2.2.2))) id := by
  classical
  rw [hamming_error_of_projection, corner_estimation_error, corner_estimation_error]
  rw [Fintype.sum_prod_type]
  have hflag (a : Bool × U × V × Bool) :
      (∑ e : Bool, if a.2.2.2 ≠ a.1 then
          (flaggedMixture P₀ P₁ ε he₀ he₁).pmf (a,e) else 0) =
        (1-ε) * (if a.2.2.2 ≠ a.1 then P₀.pmf a else 0) +
          ε * (if a.2.2.2 ≠ a.1 then P₁.pmf a else 0) := by
    by_cases h : a.2.2.2 = a.1 <;>
      simp [flaggedMixture, h, add_comm]
  simp_rw [hflag]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- The erasure bit is independent of the source and both auxiliaries. -/
theorem productErasureBranch_common (W : Bool → ProbDist (U × V))
    (K : U × V → Option Bool → ProbDist Bool) :
    (productErasureBranch W K false).map retainSource =
      (productErasureBranch W K true).map retainSource := by
  apply probability_dist_ext
  intro a
  rw [productErasureBranch_source_aux, productErasureBranch_source_aux]

/-- The exact information gap for the product of an arbitrary auxiliary
kernel and an arbitrary randomized reconstruction kernel at the binary-erasure
Wyner–Ziv corner. This is the objective of Cuff, Su, and El Gamal, IEEE ISIT
2009, p. 1201, Eq. (3) and Theorem 3.1, with the forwarded auxiliary named `V`.
The proof is a finite information identity and uses no achievability hypothesis. -/
theorem erasure_corner_information_gap_of_product_form
    (W : Bool → ProbDist (U × V)) (K : U × V → Option Bool → ProbDist Bool)
    {ε q : ℝ} (he₀ : 0 < ε) (he₁ : ε < 1) (hq₀ : 0 < q) (hq₁ : q < 1/2)
    (hfirst : condMutualInfo ((flaggedMixture (productErasureBranch W K false)
      (productErasureBranch W K true) ε he₀.le he₁.le).map
        (fun t => (t.1.1,(t.1.2.1,t.1.2.2.1),cornerObservation t))) ≤ ε*(1-binaryEntropy q))
    (hdist : estErrorProb ((flaggedMixture (productErasureBranch W K false)
      (productErasureBranch W K true) ε he₀.le he₁.le).map
        (fun t => (t.1.1,t.1.2.2.2))) id ≤ ε*q) :
    let P₀ := productErasureBranch W K false
    let P₁ := productErasureBranch W K true
    let J := flaggedMixture P₀ P₁ ε he₀.le he₁.le
    mutualInfo (J.map (fun t => (t.1.1,t.1.2.2.1))) +
      condMutualInfo (J.map (fun t => ((t.1.2.1,cornerObservation t),
        t.1.2.2.2,t.1.2.2.1))) - becOuterRate ε q =
      condMutualInfo (J.map (fun t => (t.2,t.1.2.2.2,t.1.2.2.1))) +
        ε * condMutualInfo (P₁.map (fun a => (a.2.1,a.2.2.2,(a.1,a.2.2.1)))) := by
  rw [flagged_corner_distortion] at hdist
  exact erasure_corner_information_gap_of_arbitrary_branches _ _ he₀ he₁ hq₀ hq₁
    (productErasureBranch_common W K) (productErasureBranch_uniform W K) (productErasureBranch_forward W K) hfirst hdist

/-- Equality at the corner for the conventional product law. The true
conditional reconstruction error, first mutual information and Markov
condition are the inputs to the reverse-channel identification. -/
theorem erasure_corner_product_saturation
    (W : Bool → ProbDist (U × V)) (K : U × V → Option Bool → ProbDist Bool)
    {ε q : ℝ} (he₀ : 0 < ε) (he₁ : ε < 1) (hq₀ : 0 < q) (hq₁ : q < 1/2)
    (hfirst : condMutualInfo ((flaggedMixture (productErasureBranch W K false)
      (productErasureBranch W K true) ε he₀.le he₁.le).map
        (fun t => (t.1.1,(t.1.2.1,t.1.2.2.1),cornerObservation t))) ≤ ε*(1-binaryEntropy q))
    (hdist : estErrorProb ((flaggedMixture (productErasureBranch W K false)
      (productErasureBranch W K true) ε he₀.le he₁.le).map
        (fun t => (t.1.1,t.1.2.2.2))) id ≤ ε*q) :
    let P₀ := productErasureBranch W K false
    let P₁ := productErasureBranch W K true
    P₀.map (fun a => (a.2.2.2,a.2.2.1)) = P₁.map (fun a => (a.1,a.2.2.1)) ∧
    estErrorProb (P₁.map (fun a => (a.1,a.2.2.2))) id = q ∧
    shannonEntropy (P₁.map Prod.fst) = 1 ∧
    condMutualInfo (P₁.map (fun a => (a.1,a.2.2.2,(a.2.1,a.2.2.1)))) = 0 ∧
    mutualInfo (P₁.map (fun a => (a.1,(a.2.1,a.2.2.1)))) = 1-binaryEntropy q := by
  let P₀ := productErasureBranch W K false
  let P₁ := productErasureBranch W K true
  have hcommon := productErasureBranch_common W K
  have hSource := productErasureBranch_uniform W K
  have hForward := productErasureBranch_forward W K
  rw [flagged_corner_distortion] at hdist
  rw [corner_first_rate P₀ P₁ ε he₀.le he₁.le hcommon] at hfirst
  obtain ⟨hNoError, hErasedError, hAux, _⟩ := corner_erased_saturation P₁ he₀ he₁ hq₀ hq₁
    hSource hForward hfirst (estErrorProb_nonneg _ _) hdist
  have hProj : P₀.map (fun a => (a.2.2.2,a.2.2.1)) =
      P₁.map (fun a => (a.1,a.2.2.1)) := by
    rw [perfect_reconstruction_marginal P₀ P₁ hcommon hNoError, map_comp_eq]
    rfl
  exact ⟨hProj, hErasedError, hSource, hForward, hAux⟩

/-- The Wyner--Ziv first-rate lower bound for the product law at any
distortion, including randomized reconstruction and the flat zero-rate
part of the distortion curve. -/
theorem bec_product_first_rate_ge
    (W : Bool → ProbDist (U × V)) (K : U × V → Option Bool → ProbDist Bool)
    {ε D : ℝ} (he₀ : 0 < ε) (he₁ : ε ≤ 1)
    (hdist : estErrorProb ((flaggedMixture (productErasureBranch W K false)
      (productErasureBranch W K true) ε he₀.le he₁).map
        (fun t => (t.1.1,t.1.2.2.2))) id ≤ D) :
    becWzRate ε D ≤ condMutualInfo ((flaggedMixture (productErasureBranch W K false)
      (productErasureBranch W K true) ε he₀.le he₁).map
        (fun t => (t.1.1,(t.1.2.1,t.1.2.2.1),cornerObservation t))) := by
  let P₀ := productErasureBranch W K false
  let P₁ := productErasureBranch W K true
  let d₁ := estErrorProb (P₁.map (fun a => (a.1,a.2.2.2))) id
  by_cases hd : D/ε ≤ 1/2
  · rw [flagged_corner_distortion] at hdist
    have hd₁ : d₁ ≤ D/ε := by
      apply (le_div_iff₀ he₀).mpr
      have hnonneg := mul_nonneg (sub_nonneg.mpr he₁)
        (estErrorProb_nonneg (P₀.map (fun a => (a.1,a.2.2.2))) id)
      change (1-ε)*estErrorProb (P₀.map (fun a => (a.1,a.2.2.2))) id + ε*d₁ ≤ D at hdist
      linarith only [hdist, hnonneg]
    have h₀ : 0 ≤ d₁ := estErrorProb_nonneg _ _
    have hEntropy : binaryEntropy d₁ ≤ binaryEntropy (D/ε) :=
      binaryEntropy_strictMonoOn.monotoneOn ⟨h₀,hd₁.trans hd⟩
        ⟨h₀.trans hd₁,hd⟩ hd₁
    obtain ⟨hdata, hrec⟩ :=
      corner_erased_information_comparison P₁ (productErasureBranch_uniform W K)
        (productErasureBranch_forward W K)
    rw [corner_first_rate P₀ P₁ ε he₀.le he₁ (productErasureBranch_common W K),
      erasure_conditional_mutualInfo, becWzRate, min_eq_left hd]
    apply mul_le_mul_of_nonneg_left _ he₀.le
    exact (sub_le_sub_left hEntropy _).trans (hrec.trans hdata)
  · rw [becWzRate, min_eq_right (le_of_not_ge hd), InfoTheory.Known.binaryEntropy_half,
      sub_self, mul_zero]
    exact condMutualInfo_nonneg _

end

end InfoTheory.PaperProofs.CascadeRateDistortion
