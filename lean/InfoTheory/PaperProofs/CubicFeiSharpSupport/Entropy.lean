import InfoTheory.PaperProofs.CubicFeiSharpSupport.Coordinates
import InfoTheory.PaperProofs.CubicFeiSharpSupport.Frozen
import InfoTheory.PaperProofs.CubicFeiSharpSupport.Scalars
import InfoTheory.Known.Entropy

open InfoTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {X Y : Type*} [Fintype X] [Fintype Y]

lemma probDist_eq_of_pmf {P Q : ProbDist X} (h : ∀ x, P.pmf x = Q.pmf x) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

noncomputable def reindex (e : X ≃ Y) (P : ProbDist X) : ProbDist Y where
  pmf y := P.pmf (e.symm y)
  nonneg y := P.nonneg _
  sum_one := (e.symm.sum_comp P.pmf).trans P.sum_one

lemma entropy_reindex (e : X ≃ Y) (P : ProbDist X) :
    shannonEntropy (reindex e P) = shannonEntropy P :=
  e.symm.sum_comp (fun x => negPLogP (P.pmf x))

lemma negPLogP_mul {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    negPLogP (p*q) = p*negPLogP q + q*negPLogP p := by
  rcases hp.eq_or_lt with he | hp
  · simp [← he,negPLogP_zero]
  rcases hq.eq_or_lt with he | hq
  · simp [← he,negPLogP_zero]
  simp only [negPLogP_of_pos hp,negPLogP_of_pos hq,negPLogP_of_pos (mul_pos hp hq),log2]
  rw [Real.log_mul hp.ne' hq.ne',add_div]
  ring

lemma entropy_le_log_card [Nonempty X] (P : ProbDist X) :
    shannonEntropy P ≤ log2 (Fintype.card X) := by
  let c := (Fintype.card X : ℝ)
  have hc : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset X)) (fun x _ =>
    negPLogP_le_cross (P.nonneg x) (inv_pos.mpr hc))
  simp only [Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.sum_mul,← Finset.sum_div,
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,P.sum_one] at h
  rw [show (Fintype.card X : ℝ) = c from rfl, mul_inv_cancel₀ hc.ne',sub_self,zero_div,add_zero,
    one_mul] at h
  unfold log2 at *
  rw [Real.log_inv,neg_div,neg_neg] at h
  exact h

/-- Joint distribution from first drawing a uniform parameter and then
using the corresponding finite law. -/
noncomputable def uniformJoint [Nonempty Y] (P : Y → ProbDist X) : ProbDist (X × Y) where
  pmf z := (P z.2).pmf z.1 / Fintype.card Y
  nonneg z := div_nonneg ((P z.2).nonneg z.1) (Nat.cast_nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type_right]
    simp_rw [← Finset.sum_div,ProbDist.sum_one]
    exact avg_const (X := Y) 1

noncomputable def averageDist [Nonempty Y] (P : Y → ProbDist X) : ProbDist X :=
  (uniformJoint P).fst

@[simp] lemma averageDist_pmf [Nonempty Y] (P : Y → ProbDist X) (x : X) :
    (averageDist P).pmf x = avg fun y => (P y).pmf x := by
  simp [averageDist,uniformJoint,ProbDist.fst,avg,Finset.sum_div]

lemma entropy_uniformJoint [Nonempty Y] (P : Y → ProbDist X) :
    shannonEntropy (uniformJoint P) = log2 (Fintype.card Y) +
      avg (fun y => shannonEntropy (P y)) := by
  unfold shannonEntropy
  rw [Fintype.sum_prod_type_right]
  let q := (Fintype.card Y : ℝ)⁻¹
  have hq : 0 < q := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  change (∑ y, ∑ x, negPLogP ((P y).pmf x / Fintype.card Y)) = _
  have he (y : Y) (x : X) : negPLogP ((P y).pmf x / Fintype.card Y) =
      (P y).pmf x * negPLogP q + q * negPLogP ((P y).pmf x) :=
    negPLogP_mul ((P y).nonneg x) hq.le
  have hY (y : Y) :
      (∑ x, negPLogP ((P y).pmf x / Fintype.card Y)) =
        negPLogP q + q * (∑ x, negPLogP ((P y).pmf x)) := by
    simp_rw [he,Finset.sum_add_distrib, ← Finset.sum_mul, ProbDist.sum_one, one_mul, ← Finset.mul_sum]
  simp_rw [hY]
  rw [Finset.sum_add_distrib,Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hu : (Fintype.card Y : ℝ) * negPLogP q = log2 (Fintype.card Y) := by
    have h := InfoTheory.Known.shannonEntropy_uniform (α := Y)
    simpa [shannonEntropy,ProbDist.uniform,nsmul_eq_mul,one_div,q] using h
  rw [hu]
  congr 1
  unfold avg q
  rw [← Finset.mul_sum,div_eq_mul_inv,mul_comm]

lemma entropy_averageDist_le [Nonempty Y] (P : Y → ProbDist X) :
    shannonEntropy (averageDist P) ≤ log2 (Fintype.card Y) +
      avg (fun y => shannonEntropy (P y)) :=
  (InfoTheory.Known.shannonEntropy_fst_le (uniformJoint P)).trans_eq (entropy_uniformJoint P)

lemma sum_map_mul (P : ProbDist X) (f : X → Y) (g : Y → ℝ) :
    (∑ y, (P.map f).pmf y * g y) = ∑ x, P.pmf x * g (f x) := by
  classical
  unfold ProbDist.map
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [ite_mul,zero_mul]
  rw [Finset.sum_ite_eq Finset.univ (f x)]
  simp

/-- Subadditivity for a product with an arbitrary finite family of alphabets. -/
lemma entropy_subadd_pi {κ : Type*} [Fintype κ] [DecidableEq κ] {A : κ → Type*}
    [∀ i, Fintype (A i)] (P : ProbDist (∀ i, A i)) :
    shannonEntropy P ≤ ∑ i, shannonEntropy (P.map (fun x => x i)) := by
  classical
  let M (i : κ) := P.map (fun x => x i)
  let Q : ProbDist (∀ i, A i) := {
    pmf := fun x => ∏ i, (M i).pmf (x i)
    nonneg := fun x => Finset.prod_nonneg (fun i _ => (M i).nonneg _)
    sum_one := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun i _ => (M i).sum_one }
  have hp (x : ∀ i, A i) (i : κ) (h : 0 < P.pmf x) : 0 < (M i).pmf (x i) := by
    refine h.trans_le ?_
    unfold M ProbDist.map
    have hS := Finset.single_le_sum (s := Finset.univ)
      (f := fun y => if y i = x i then P.pmf y else 0)
      (fun y _ => by split; exact P.nonneg y; exact le_rfl) (Finset.mem_univ x)
    simpa using hS
  have hQ (x : ∀ i, A i) (h : 0 < P.pmf x) : 0 < Q.pmf x :=
    Finset.prod_pos (fun i _ => hp x i h)
  have hAC : AbsCont P Q := fun x hx => by
    by_contra hn
    exact (hQ x (lt_of_le_of_ne (P.nonneg x) (Ne.symm hn))).ne' hx
  have hKL := InfoTheory.Bridge.klDivergence_nonneg P Q hAC
  have hterm (x : ∀ i, A i) :
      (if P.pmf x ≤ 0 then 0 else P.pmf x * log2 (P.pmf x / Q.pmf x)) =
        -(negPLogP (P.pmf x)) - P.pmf x * ∑ i, log2 ((M i).pmf (x i)) := by
    rcases (P.nonneg x).eq_or_lt with hz | h
    · simp [← hz,negPLogP_zero]
    · simp only [if_neg h.not_ge,negPLogP_of_pos h,neg_neg,log2_div h.ne' (hQ x h).ne']
      have he : log2 (Q.pmf x) = ∑ i, log2 ((M i).pmf (x i)) := by
        unfold log2 Q
        rw [Real.log_prod (fun i _ => (hp x i h).ne'), Finset.sum_div]
      rw [he]
      ring
  simp only [klDivergence,hterm,Finset.sum_sub_distrib,Finset.sum_neg_distrib,Finset.mul_sum] at hKL
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)] at hKL
  have hExp (i : κ) : (∑ x, P.pmf x * log2 ((M i).pmf (x i))) =
        ∑ a, (M i).pmf a * log2 ((M i).pmf a) :=
    (sum_map_mul P (fun x => x i) (fun a => log2 ((M i).pmf a))).symm
  simp_rw [hExp] at hKL
  have he (i : κ) :
      -(∑ a, (M i).pmf a * log2 ((M i).pmf a)) = shannonEntropy (M i) := by
    unfold shannonEntropy
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rcases ((M i).nonneg a).eq_or_lt with hz | h
    · simp [← hz,negPLogP_zero]
    · rw [negPLogP_of_pos h]
  have hsum : (∑ i, -(∑ a, (M i).pmf a * log2 ((M i).pmf a))) =
      ∑ i, shannonEntropy (M i) := by simp only [he]
  rw [Finset.sum_neg_distrib] at hsum
  change (∑ x, negPLogP (P.pmf x)) ≤ ∑ i, shannonEntropy (M i)
  linarith only [hsum,hKL]

section Walsh

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def spectrum (F : Cube ι → Bit) : ProbDist (Cube ι) :=
  ⟨weight F,weight_nonneg F,sum_weight F⟩

noncomputable def spectralEntropy (F : Cube ι → Bit) : ℝ := shannonEntropy (spectrum F)

lemma spectralEntropy_le_card (F : Cube ι → Bit) :
    spectralEntropy F ≤ Fintype.card ι := by
  refine (entropy_le_log_card (spectrum F)).trans_eq ?_
  rw [card_cube,Nat.cast_pow,Nat.cast_ofNat,log2_natPow_two]

lemma spectrum_restrict_average (p : ι → Prop) [DecidablePred p] (F : Cube ι → Bit) :
    (reindex (splitCube p) (spectrum F)).fst = averageDist (fun y => spectrum (restrict p F y)) := by
  apply probDist_eq_of_pmf
  intro a
  simpa only [ProbDist.fst,reindex,spectrum,averageDist_pmf] using weight_marginal p F a

lemma spectrum_separated (p : ι → Prop) [DecidablePred p]
    (G : Cube (Left p) → Bit) (H : Cube (Right p) → Bit) :
    reindex (splitCube p) (spectrum fun x => G (splitCube p x).1 + H (splitCube p x).2) =
      (spectrum G).prod (spectrum H) := by
  apply probDist_eq_of_pmf
  intro t
  exact weight_separated p G H t.1 t.2

end Walsh
end InfoTheory.PaperProofs.CubicFeiSharp
