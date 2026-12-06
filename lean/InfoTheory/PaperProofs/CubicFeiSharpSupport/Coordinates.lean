import InfoTheory.PaperProofs.CubicFeiSharpSupport.Fourier

open scoped BigOperators

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (p : ι → Prop) [DecidablePred p]

abbrev Left := {i : ι // p i}
abbrev Right := {i : ι // ¬p i}

/-- Split a cube into two complementary collections of coordinates. -/
def splitCube : Cube ι ≃ Cube (Left p) × Cube (Right p) :=
  ((Equiv.sumCompl p).symm.arrowCongr (Equiv.refl Bit)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

@[simp] lemma splitCube_fst (x : Cube ι) (i : Left p) : (splitCube p x).1 i = x i := rfl
@[simp] lemma splitCube_snd (x : Cube ι) (i : Right p) : (splitCube p x).2 i = x i := rfl

abbrev merge (x : Cube (Left p)) (y : Cube (Right p)) : Cube ι := (splitCube p).symm (x,y)

@[simp] lemma merge_left (x : Cube (Left p)) (y : Cube (Right p)) (i : Left p) :
    merge p x y i = x i := by
  have h := congrArg (fun z => z.1 i) ((splitCube p).apply_symm_apply (x,y))
  exact h

@[simp] lemma merge_right (x : Cube (Left p)) (y : Cube (Right p)) (i : Right p) :
    merge p x y i = y i := by
  have h := congrArg (fun z => z.2 i) ((splitCube p).apply_symm_apply (x,y))
  exact h

lemma merge_at_left (x : Cube (Left p)) (y : Cube (Right p)) {i : ι} (hi : p i) :
    merge p x y i = x ⟨i,hi⟩ := merge_left p x y ⟨i,hi⟩

lemma merge_at_right (x : Cube (Left p)) (y : Cube (Right p)) {i : ι} (hi : ¬p i) :
    merge p x y i = y ⟨i,hi⟩ := merge_right p x y ⟨i,hi⟩

lemma merge_add (x x' : Cube (Left p)) (y y' : Cube (Right p)) :
    merge p (x+x') (y+y') = merge p x y + merge p x' y' := by
  funext i
  by_cases hi : p i
  · simp [merge_at_left p _ _ hi]
  · simp [merge_at_right p _ _ hi]

def restrict (F : Cube ι → Bit) (y : Cube (Right p)) (x : Cube (Left p)) : Bit :=
  F (merge p x y)

lemma sum_split (f : ι → Bit) :
    (∑ i, f i) = (∑ i : Left p, f i) + ∑ i : Right p, f i := by
  rw [← (Equiv.sumCompl p).sum_comp f,Fintype.sum_sum_type]
  rfl

lemma dot_merge (a x : Cube (Left p)) (b y : Cube (Right p)) :
    dot (merge p a b) (merge p x y) = dot a x+dot b y := by
  unfold dot
  rw [sum_split p]
  simp only [merge_left,merge_right]

lemma avg_split (f : Cube ι → ℝ) :
    avg f = avg (fun y : Cube (Right p) => avg (fun x : Cube (Left p) => f (merge p x y))) := by
  rw [← avg_comm (fun x y => f (merge p x y)), ← avg_prod (fun z => f (merge p z.1 z.2))]
  exact (avg_equiv (splitCube p).symm f).symm

lemma walsh_partial (F : Cube ι → Bit) (a : Cube (Left p)) (b : Cube (Right p)) :
    walsh F (merge p a b) = realWalsh (fun y => walsh (restrict p F y) a) b := by
  unfold walsh realWalsh
  rw [avg_split p]
  simp only [dot_merge, ← add_assoc, sign_add (_ + _)]
  congr 1
  funext y
  rw [mul_comm, ← avg_const_mul]
  congr 1
  funext x
  rw [mul_comm]
  rfl

/-- Partial Parseval identifies the spectral marginal with the average of the
squared Walsh laws of the restrictions. -/
lemma weight_marginal (F : Cube ι → Bit) (a : Cube (Left p)) :
    (∑ b : Cube (Right p), weight F (merge p a b)) =
      avg (fun y => weight (restrict p F y) a) := by
  simp_rw [weight, walsh_partial, pow_two]
  exact realWalsh_inner _ _

lemma walsh_separated (G : Cube (Left p) → Bit) (H : Cube (Right p) → Bit)
    (a : Cube (Left p)) (b : Cube (Right p)) :
    walsh (fun x => G (splitCube p x).1 + H (splitCube p x).2) (merge p a b) =
      walsh G a * walsh H b := by
  rw [walsh, avg_split p]
  simp only [Equiv.apply_symm_apply,dot_merge]
  have he (x : Cube (Left p)) (y : Cube (Right p)) :
      G x+H y+(dot a x+dot b y) = (G x+dot a x)+(H y+dot b y) := by abel
  simp_rw [he, sign_add]
  let g := fun x => sign (G x) * sign (dot a x)
  let h := fun y => sign (H y) * sign (dot b y)
  change avg (fun y => avg (fun x => g x*h y)) = _
  rw [← avg_comm (fun x y => g x*h y), ← avg_prod (fun z => g z.1*h z.2), ← avg_mul_avg]
  simp [g,h,walsh,sign_add]

lemma weight_separated (G : Cube (Left p) → Bit) (H : Cube (Right p) → Bit)
    (a : Cube (Left p)) (b : Cube (Right p)) :
    weight (fun x => G (splitCube p x).1 + H (splitCube p x).2) (merge p a b) =
      weight G a * weight H b := by
  unfold weight
  rw [walsh_separated, mul_pow]

end InfoTheory.PaperProofs.CubicFeiSharp
