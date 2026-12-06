import InfoTheory.PaperProofs.CubicFeiSharpSupport.CubicFaces
import InfoTheory.Bridge.ChannelCoding

open InfoTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A sign times a product of point phases on disjoint sets of three
coordinates. Coordinates outside the injection can be unused. -/
def IsTripleProduct (F : Cube ι → Bit) : Prop :=
  ∃ (r : ℕ) (p : Fin r × Fin 3 ↪ ι) (b : Bit) (a : Fin r → Cube (Fin 3)),
    ∀ x, F x = b + ∑ j, pointPhase (a j) (fun k => x (p (j,k)))

private def productPhase {r : ℕ} (a : Fin r → Cube (Fin 3)) (x : Cube (Fin r × Fin 3)) :
    Bit := ∑ j, pointPhase (a j) (fun k => x (j,k))

private abbrev block (r : ℕ) (x : Cube (Fin r × Fin 3)) (j : Fin r) : Cube (Fin 3) :=
  fun k => x (j,k)

private def curryCube (r : ℕ) : Cube (Fin r × Fin 3) ≃ (Fin r → Cube (Fin 3)) where
  toFun := block r
  invFun x p := x p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

private lemma avg_pi_product {r : ℕ} {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    (g : Fin r → X → ℝ) :
    avg (fun x : Fin r → X => ∏ j, g j (x j)) = ∏ j, avg (g j) := by
  classical
  unfold avg
  rw [← Fintype.prod_sum,Finset.prod_div_distrib,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  simp

private lemma walsh_productPhase {r : ℕ} (a : Fin r → Cube (Fin 3))
    (t : Cube (Fin r × Fin 3)) :
    walsh (productPhase a) t = ∏ j, walsh (pointPhase (a j)) (block r t j) := by
  unfold walsh
  let e := curryCube r
  have he := avg_equiv e.symm (fun x => sign (productPhase a x + dot t x))
  have h (x : Fin r → Cube (Fin 3)) :
      sign (productPhase a (e.symm x) + dot t (e.symm x)) =
        ∏ j, sign (pointPhase (a j) (x j) + dot (block r t j) (x j)) := by
    unfold dot productPhase
    rw [Fintype.sum_prod_type,← Finset.sum_add_distrib,sign_sum]
    rfl
  exact he.symm.trans ((congrArg (avg (X := Fin r → Cube (Fin 3))) (funext h)).trans
    (avg_pi_product (fun j x => sign (pointPhase (a j) x + dot (block r t j) x))))

private lemma spectrum_productPhase {r : ℕ} (a : Fin r → Cube (Fin 3)) :
    reindex (curryCube r) (spectrum (productPhase a)) =
      InfoTheory.Bridge.piProdDist (fun j => spectrum (pointPhase (a j))) := by
  apply probDist_eq_of_pmf
  intro t
  change weight (productPhase a) ((curryCube r).symm t) =
    ∏ j, weight (pointPhase (a j)) (t j)
  unfold weight
  rw [walsh_productPhase,Finset.prod_pow]
  rfl

private lemma entropy_productPhase {r : ℕ} (a : Fin r → Cube (Fin 3)) :
    spectralEntropy (productPhase a) = r*(3*quarterCost) := by
  unfold spectralEntropy
  rw [← entropy_reindex (curryCube r),spectrum_productPhase,InfoTheory.Bridge.shannonEntropy_piProdDist]
  have h (j : Fin r) : shannonEntropy (spectrum (pointPhase (a j))) = 3*quarterCost :=
    pointPhase_three_entropy (a j)
  simp [h,nsmul_eq_mul]

private lemma influence_productPhase {r : ℕ} (a : Fin r → Cube (Fin 3))
    (j : Fin r) (k : Fin 3) : influence (productPhase a) (j,k) = 1/4 := by
  have he (x : Cube (Fin r × Fin 3)) :
      derivative (productPhase a) (j,k) x =
        derivative (pointPhase (a j)) k (block r x j) := by
    unfold derivative productPhase
    rw [← Finset.sum_add_distrib,Finset.sum_eq_single j]
    · have hFlip : block r (flip x (j,k)) j = flip (block r x j) k := by
        funext l
        change flip x (j,k) (j,l) = flip (block r x j) k l
        by_cases h : l=k
        · subst l
          rw [flip_apply_self,flip_apply_self]
        · rw [flip_apply_of_ne,flip_apply_of_ne _ h]
          exact fun he => h (congrArg Prod.snd he)
      change pointPhase (a j) (block r (flip x (j,k)) j) + pointPhase (a j) (block r x j) =
        pointPhase (a j) (flip (block r x j) k) + pointPhase (a j) (block r x j)
      rw [hFlip]
    · intro v _ hv
      have hSame : block r (flip x (j,k)) v = block r x v := by
        funext l
        exact flip_apply_of_ne x (fun h => hv (congrArg Prod.fst h))
      change pointPhase (a v) (block r (flip x (j,k)) v) + pointPhase (a v) (block r x v) = 0
      rw [hSame,bit_add_self]
    · simp
  rw [influence_eq_density,density]
  let f : Cube (Fin 3) → ℝ :=
    fun x => if derivative (pointPhase (a j)) k x = 1 then 1 else 0
  have hAvg : (avg fun x : Fin r → Cube (Fin 3) => f (x j)) = avg f := by
    have h := avg_pi_product (fun v (x : Cube (Fin 3)) => if v=j then f x else 1)
    have hL (x : Fin r → Cube (Fin 3)) :
        (∏ v, if v=j then f (x v) else 1) = f (x j) := by simp
    have hR (v : Fin r) : (avg fun x => if v=j then f x else 1) = if v=j then avg f else 1 := by
      by_cases hv : v=j <;> simp [hv]
    simp_rw [hL,hR] at h
    simpa using h
  have hEval : (avg fun x : Cube (Fin r × Fin 3) => if derivative (productPhase a) (j,k) x=1
      then (1:ℝ) else 0) = avg (fun x => f ((curryCube r) x j)) := by
    apply congrArg (avg (X := Cube (Fin r × Fin 3)))
    funext x
    change (if derivative (productPhase a) (j,k) x=1 then (1:ℝ) else 0) = f (block r x j)
    rw [he]
  change (avg fun x : Cube (Fin r × Fin 3) => if derivative (productPhase a) (j,k) x=1
    then (1:ℝ) else 0) = _
  rw [hEval]
  have h := avg_equiv (curryCube r) (fun x => f (x j))
  rw [h,hAvg]
  change density (derivative (pointPhase (a j)) k) = _
  refine (influence_eq_density (pointPhase (a j)) k).symm.trans ?_
  rw [pointPhase_influence,card_cube,Fintype.card_fin]
  norm_num

/-- Disjoint triple point phases attain the sharp coefficient including when
the product is empty. -/
theorem tripleProduct_exact {F : Cube ι → Bit} (h : IsTripleProduct F) :
    spectralEntropy F = sharpConstant*(∑ i, influence F i) := by
  classical
  obtain ⟨r,p,b,a,hF⟩ := h
  let rows (v : Fin r × Fin 3) := bitUnit (p v)
  have hp (u v : Fin r × Fin 3) : rows u (p v) = if u=v then 1 else 0 := by
    by_cases h : u=v
    · subst v
      simp [rows,bitUnit]
    · simp [rows,bitUnit,h,Ne.symm (p.injective.ne h)]
  have hinj := dual_injective_of_pivots p hp
  have hPhase : F = fun x => b + (productPhase a ∘ affinePull rows 0) x := by
    funext x
    rw [hF]
    simp only [Function.comp_apply,productPhase,affinePull,Pi.zero_apply,zero_add,rows,
      dot_bitUnit_left]
  have hT : spectrum F = (spectrum (productPhase a)).map (dual rows) := by
    rw [hPhase,spectrum_add_bit]
    exact weight_affinePull_of_injective _ hinj 0
  have hEnt : spectralEntropy F = (r:ℝ)*(3*quarterCost) := by
    unfold spectralEntropy at ⊢
    rw [hT,entropy_map_injective _ hinj,entropy_productPhase]
  have hDual (t : Cube (Fin r × Fin 3)) (v : Fin r × Fin 3) : dual rows t (p v) = t v := by
    simp [dual,hp,mul_ite]
  have hZero (t : Cube (Fin r × Fin 3)) (i : ι) (hi : i ∉ Set.range p) :
      dual rows t i = 0 := by
    have hne (v : Fin r × Fin 3) : i ≠ p v := fun he => hi ⟨v,he.symm⟩
    simp [dual,rows,bitUnit,hne]
  have hI (i : ι) : influence F i = if i ∈ Set.range p then 1/4 else 0 := by
    have hMass := sum_map_mul (spectrum (productPhase a)) (dual rows)
      (fun t : Cube ι => if t i=1 then 1 else 0)
    have he (G : Cube ι → Bit) :
        (∑ t, (spectrum G).pmf t * (if t i=1 then 1 else 0)) = influence G i := by
      unfold influence
      simp only [spectrum,mul_ite,mul_one,mul_zero]
    rw [← hT,he] at hMass
    by_cases hh : i ∈ Set.range p
    · obtain ⟨⟨j,k⟩,rfl⟩ := hh
      simp only [hDual,spectrum,mul_ite,mul_one,mul_zero] at hMass
      rw [hMass]
      change influence (productPhase a) (j,k) = _
      rw [influence_productPhase,if_pos ⟨(j,k),rfl⟩]
    · have hSum : (∑ t, (spectrum (productPhase a)).pmf t *
          (if dual rows t i = 1 then 1 else 0)) = 0 := by
        simp [fun t => hZero t i hh,show (0:Bit)≠1 by decide]
      rw [hMass,hSum,if_neg hh]
  have hSum : (∑ i, influence F i) = (r:ℝ)*3/4 := by
    simp_rw [hI,← Finset.sum_filter]
    rw [Finset.sum_const,nsmul_eq_mul]
    have hRange : (Finset.univ.filter fun i => i ∈ Set.range p) = Finset.univ.image p := by
      ext i
      simp
    rw [hRange,Finset.card_image_of_injective _ p.injective,Finset.card_univ,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
    push_cast
    ring
  rw [hEnt,hSum]
  unfold quarterCost
  ring

end InfoTheory.PaperProofs.CubicFeiSharp
