import InfoTheory.Known.Entropy
import Mathlib.Tactic.Ring

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

open scoped BigOperators

variable {U V : Type*} [Fintype U] [Fintype V]

open Classical in
/-- Sum of products of marginal densities to power `c`, restricted to the edge set. -/
noncomputable def edgeAffinity (G : Finset (U × V)) (P : ProbDist (U × V)) (c : ℝ) : ℝ :=
  ∑ z ∈ G, (P.fst.pmf z.1) ^ c * (P.snd.pmf z.2) ^ c

private theorem entropy_sum {A : Type*} [Fintype A] (R : ProbDist A) :
    ∑ x, R.pmf x * log2 (R.pmf x) = -shannonEntropy R := by
  rw [InfoTheory.Known.shannonEntropy_eq_sum_negMulLog, ← neg_div,
    ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold log2 Real.negMulLog
  ring

/-- Jensen's step for a joint law supported on a bipartite graph. -/
theorem entropy_deficit_le_log_edgeAffinity (G : Finset (U × V)) (P : ProbDist (U × V))
    (c : ℝ) (hG : ∀ z, 0 < P.pmf z → z ∈ G) :
    shannonEntropy P - c * (shannonEntropy P.fst + shannonEntropy P.snd) ≤
      log2 (edgeAffinity G P c) := by
  classical
  let w (z : U × V) := if z ∈ G then (P.fst.pmf z.1) ^ c * (P.snd.pmf z.2) ^ c else 0
  let Z := edgeAffinity G P c
  have hw₀ (z) : 0 ≤ w z := by
    dsimp [w]
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (P.fst.nonneg _) _) (Real.rpow_nonneg (P.snd.nonneg _) _)
    · exact le_rfl
  have hfst (z : U × V) (hz : 0 < P.pmf z) : 0 < P.fst.pmf z.1 := by
    exact hz.trans_le (Finset.single_le_sum (fun v _ => P.nonneg (z.1, v)) (Finset.mem_univ z.2))
  have hsnd (z : U × V) (hz : 0 < P.pmf z) : 0 < P.snd.pmf z.2 := by
    exact hz.trans_le (Finset.single_le_sum (fun u _ => P.nonneg (u, z.2)) (Finset.mem_univ z.1))
  have hw (z : U × V) (hz : 0 < P.pmf z) : 0 < w z := by
    simp only [w, ite_eq_left (hG z hz)]
    exact mul_pos (Real.rpow_pos_of_pos (hfst z hz) _) (Real.rpow_pos_of_pos (hsnd z hz) _)
  have hsum : ∑ z, w z = Z := by
    change _ = ∑ z ∈ G, (P.fst.pmf z.1) ^ c * (P.snd.pmf z.2) ^ c
    rw [← Finset.sum_filter]
    simp
  have hZ : 0 < Z := by
    by_contra! h
    have hz (z : U × V) : P.pmf z = 0 := by
      by_contra hne
      have hpos := hw z (lt_of_le_of_ne (P.nonneg z) (Ne.symm hne))
      exact (not_lt_of_ge h) (hpos.trans_le (hsum ▸
        Finset.single_le_sum (fun z _ => hw₀ z) (Finset.mem_univ z)))
    have := P.sum_one
    simp [hz] at this
  let Q : ProbDist (U × V) :=
    ⟨fun z => w z / Z, fun z => div_nonneg (hw₀ z) hZ.le,
      by rw [← Finset.sum_div, hsum, div_self hZ.ne']⟩
  have hAC : AbsCont P Q := by
    intro z hQ
    by_contra hz
    exact (div_pos (hw z (lt_of_le_of_ne (P.nonneg z) (Ne.symm hz))) hZ).ne' hQ
  have hkl := InfoTheory.Bridge.klDivergence_nonneg P Q hAC
  have hlog (z : U × V) :
      (if P.pmf z ≤ 0 then 0 else P.pmf z * log2 (P.pmf z / Q.pmf z)) =
      P.pmf z * log2 (P.pmf z) -
      c * (P.pmf z * log2 (P.fst.pmf z.1) + P.pmf z * log2 (P.snd.pmf z.2)) +
      P.pmf z * log2 Z := by
    by_cases hz : 0 < P.pmf z
    · have hw' := hw z hz
      have hfst' := hfst z hz
      have hsnd' := hsnd z hz
      have hQ : 0 < Q.pmf z := div_pos hw' hZ
      simp only [ite_eq_right hz.not_ge, log2]
      rw [Real.log_div hz.ne' hQ.ne']
      change P.pmf z * ((Real.log (P.pmf z) - Real.log (w z / Z)) / Real.log 2) = _
      rw [Real.log_div hw'.ne' hZ.ne']
      simp only [w, ite_eq_left (hG z hz)]
      rw [Real.log_mul (Real.rpow_pos_of_pos hfst' _).ne' (Real.rpow_pos_of_pos hsnd' _).ne',
        Real.log_rpow hfst', Real.log_rpow hsnd']
      ring
    · have he : P.pmf z = 0 := le_antisymm (not_lt.mp hz) (P.nonneg z)
      simp [he]
  have hfstsum :
      ∑ z : U × V, P.pmf z * log2 (P.fst.pmf z.1) = -shannonEntropy P.fst := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_mul]
    exact entropy_sum P.fst
  have hsndsum :
      ∑ z : U × V, P.pmf z * log2 (P.snd.pmf z.2) = -shannonEntropy P.snd := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [← Finset.sum_mul]
    exact entropy_sum P.snd
  have hPsum := entropy_sum P
  unfold klDivergence at hkl
  simp only [hlog, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, P.sum_one, one_mul, hfstsum, hsndsum, hPsum] at hkl
  change _ ≤ log2 Z
  linarith

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
