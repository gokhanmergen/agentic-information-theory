import InfoTheory.Bridge.ChannelCoding
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventBasics
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Finite conditional likelihood, resolvability, and false-alarm estimates for the rare-event decoder. -/

open InfoTheory InfoTheory.Bridge InfoTheory.Known
open scoped BigOperators

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

/-- Condition on the selected codeword being x. Other codewords have their
original law, so Jensen gives the one-codeword likelihood ratio plus one. -/
theorem conditionalCodebook_log_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (P : ProbDist X) {M : ℕ} (m : Fin M) (x : X) (y : Y)
    (hx : 0 < P.pmf x) (hxy : 0 < W.trans x y) :
    let ν := (W.joint P).snd.pmf y
    let T := by classical exact Finset.univ.filter (fun C : Fin M → X => C m = x)
    (∑ C ∈ T, ((iidDist P M).pmf C / P.pmf x) *
        log2 ((∑ i : Fin M, W.trans (C i) y) / ((M:ℝ)*ν))) ≤
      log2 (1 + W.trans x y / ((M:ℝ)*ν)) := by
  classical
  dsimp only
  let ν := (W.joint P).snd.pmf y
  have hν : 0 < ν := by
    change 0 < ∑ a : X, P.pmf a * W.trans a y
    have hh : P.pmf x * W.trans x y ≤ ∑ a : X, P.pmf a * W.trans a y :=
      Finset.single_le_sum (fun a _ => mul_nonneg (P.nonneg a) (W.nonneg a y))
        (Finset.mem_univ x)
    exact (mul_pos hx hxy).trans_le hh
  have hM : 0 < (M:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt m.isLt)
  let T := Finset.univ.filter (fun C : Fin M → X => C m = x)
  let w (C : Fin M → X) := (iidDist P M).pmf C / P.pmf x
  let a (C : Fin M → X) := (∑ i : Fin M, W.trans (C i) y) / ((M:ℝ)*ν)
  have hwmass : ∑ C ∈ T, w C = 1 := by
    have h : (∑ C ∈ T, (iidDist P M).pmf C) = P.pmf x := by
      dsimp only [T]
      rw [Finset.sum_filter]
      have h := iidDist_sum_coord P (fun q => if q = x then (1:ℝ) else 0) m
      simpa [mul_ite] using h
    change (∑ C ∈ T, (iidDist P M).pmf C / P.pmf x) = 1
    rw [← Finset.sum_div, h, div_self hx.ne']
  have hother (i : Fin M) (hi : i ≠ m) :
      (∑ C ∈ T, w C * W.trans (C i) y) = ν := by
    have h := iidDist_sum_two_coords P (fun a => if a = x then (1:ℝ) else 0)
      (fun a => W.trans a y) hi.symm
    simp [ite_mul, mul_ite] at h
    change (∑ C ∈ T, (iidDist P M).pmf C / P.pmf x * W.trans (C i) y) = ν
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    have hraw : (∑ C ∈ T, (iidDist P M).pmf C * W.trans (C i) y) =
        P.pmf x * ν := by
      dsimp only [T]
      rw [Finset.sum_filter]
      exact h
    rw [hraw]
    exact mul_div_cancel_left₀ ν hx.ne'
  have hselected : (∑ C ∈ T, w C * W.trans (C m) y) = W.trans x y := by
    calc
      _ = ∑ C ∈ T, w C * W.trans x y :=
        Finset.sum_congr rfl fun C hC => by
          rw [(Finset.mem_filter.mp hC).2]
      _ = _ := by rw [← Finset.sum_mul, hwmass, one_mul]
  have ha (C : Fin M → X) (hC : C ∈ T) : 0 < a C := by
    have hcs : C m = x := (Finset.mem_filter.mp hC).2
    dsimp [a]
    apply div_pos _ (mul_pos hM hν)
    have hpos : 0 < W.trans (C m) y := hcs.symm ▸ hxy
    exact hpos.trans_le
      (Finset.single_le_sum (fun j _ => W.nonneg (C j) y) (Finset.mem_univ m))
  have havg : (∑ C ∈ T, w C * a C) ≤ 1 + W.trans x y / ((M:ℝ)*ν) := by
    dsimp only [a]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    rw [show (∑ C ∈ T, w C * ∑ i : Fin M, W.trans (C i) y) =
        ∑ i : Fin M, ∑ C ∈ T, w C * W.trans (C i) y by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ m), hselected]
    have hrest : (∑ i ∈ Finset.univ.erase m, ∑ C ∈ T, w C * W.trans (C i) y) =
        ((M:ℝ)-1)*ν := by
      rw [Finset.sum_congr rfl fun i hi => hother i (Finset.mem_erase.mp hi).1]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ m),
        Finset.card_univ, Fintype.card_fin, Nat.cast_sub (Nat.zero_lt_of_lt m.isLt)]
      norm_num
    rw [hrest, add_div]
    gcongr
    exact (div_le_one (mul_pos hM hν)).2 (by nlinarith only [hν.le])
  have hw (C : Fin M → X) (_ : C ∈ T) : 0 ≤ w C := div_nonneg ((iidDist P M).nonneg C) hx.le
  have hAvgPos : 0 < ∑ C ∈ T, w C * a C := by
    refine Finset.sum_pos' (fun C hC => mul_nonneg (hw C hC) (ha C hC).le) ?_
    obtain ⟨C, hC, hpC⟩ : ∃ C ∈ T, 0 < w C := by
      by_contra! hnot
      have hh := Finset.sum_nonpos hnot
      linarith only [hwmass, hh]
    exact ⟨C, hC, mul_pos hpC (ha C hC)⟩
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := T) (w := w) (p := a) hw hwmass ha
  simp only [smul_eq_mul] at hJ
  change (∑ C ∈ T, w C * log2 (a C)) ≤ log2 (1 + W.trans x y / ((M:ℝ)*ν))
  unfold log2
  simp only [← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right
    (hJ.trans (Real.log_le_log hAvgPos havg)) (Real.log_pos one_lt_two).le

/-- The ensemble-average output divergence for an i.i.d. random codebook and
uniform message index. The reference output law is the channel output of one
random codeword. Distinct codebook labels are averaged even if their words
coincide. The positive input and channel assumptions hold for the interior BSC. -/
theorem iidCodebook_output_kl_le {X Y : Type*} [Fintype X] [Fintype Y]
    {M : ℕ} [Nonempty (Fin M)] (W : DMC X Y) (P : ProbDist X)
    (hP : ∀ x, 0 < P.pmf x) (hW : ∀ x y, 0 < W.trans x y) :
    let Q := (W.joint P).snd
    (∑ C : Fin M → X, (iidDist P M).pmf C *
      klDivergence ((dmcPrecomp W C).joint ProbDist.uniform).snd Q) ≤
    ∑ x, ∑ y, P.pmf x * W.trans x y *
      log2 (1 + W.trans x y / ((M : ℝ) * Q.pmf y)) := by
  classical
  dsimp only
  let Q := (W.joint P).snd
  let μ := iidDist P M
  let v (C : Fin M → X) (y : Y) :=
    log2 ((∑ i : Fin M, W.trans (C i) y) / ((M : ℝ) * Q.pmf y))
  have hM : 0 < (M : ℝ) := by
    exact_mod_cast (Nat.zero_lt_of_lt (Classical.choice (inferInstance : Nonempty (Fin M))).isLt)
  have hmp (C : Fin M → X) (y : Y) :
      (((dmcPrecomp W C).joint ProbDist.uniform).snd).pmf y =
        (∑ m : Fin M, W.trans (C m) y) / (M : ℝ) := by
    change (∑ m : Fin M, (1 / (Fintype.card (Fin M) : ℝ)) * W.trans (C m) y) = _
    rw [← Finset.mul_sum, Fintype.card_fin]
    ring
  have hKL (C : Fin M → X) :
      klDivergence ((dmcPrecomp W C).joint ProbDist.uniform).snd Q =
        (∑ m : Fin M, ∑ y, W.trans (C m) y * v C y) / (M : ℝ) := by
    unfold klDivergence
    calc
      _ = ∑ y, (∑ m : Fin M, W.trans (C m) y * v C y) / (M : ℝ) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hmp, ite_eq_right (not_le.mpr (div_pos (Finset.sum_pos (fun m _ => hW (C m) y)
          Finset.univ_nonempty) hM)), div_div, ← Finset.sum_mul]
        dsimp only [v]
        ring
      _ = _ := by rw [← Finset.sum_div, Finset.sum_comm]
  have hfixed (m : Fin M) (y : Y) :
      (∑ C : Fin M → X, μ.pmf C * (W.trans (C m) y * v C y)) ≤
        ∑ x : X, P.pmf x * W.trans x y *
          log2 (1 + W.trans x y / ((M : ℝ) * Q.pmf y)) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun C : Fin M → X => C m)
      (fun C => μ.pmf C * (W.trans (C m) y * v C y))]
    refine Finset.sum_le_sum fun x _ => ?_
    let T := Finset.univ.filter (fun C : Fin M → X => C m = x)
    calc
      _ = P.pmf x * W.trans x y * (∑ C ∈ T, (μ.pmf C / P.pmf x) * v C y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun C hC => ?_
        rw [(Finset.mem_filter.mp hC).2]
        field_simp [(hP x).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (conditionalCodebook_log_bound W P m x y (hP x) (hW x y))
        (mul_nonneg (P.nonneg x) (W.nonneg x y))
  change (∑ C : Fin M → X, μ.pmf C *
      klDivergence ((dmcPrecomp W C).joint ProbDist.uniform).snd Q) ≤ _
  calc
    _ = (∑ m : Fin M, ∑ y, ∑ C : Fin M → X,
        μ.pmf C * (W.trans (C m) y * v C y)) / (M : ℝ) := by
      simp_rw [hKL, ← mul_div_assoc, Finset.mul_sum]
      rw [← Finset.sum_div, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
    _ ≤ (∑ _ : Fin M, ∑ y, ∑ x, P.pmf x * W.trans x y *
          log2 (1 + W.trans x y / ((M : ℝ) * Q.pmf y))) / (M : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ =>
        Finset.sum_le_sum fun y _ => hfixed m y) hM.le
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hM.ne', Finset.sum_comm]

private theorem binary_hamming_sphere_card {n : ℕ} (x : Fin n → Bool) (i : ℕ) :
    (Finset.univ.filter fun y => hammingDistVec x y = i).card = n.choose i := by
  classical
  let e : (Fin n → Bool) ≃ (Fin n → Fin 2) := Equiv.piCongrRight (fun _ => finTwoEquiv.symm)
  have hd (y : Fin n → Bool) : hammingDistVec (e x) (e y) = hammingDistVec x y := by
    unfold hammingDistVec
    congr 1
    ext j
    simp [e]
  calc
    _ = (hammingSphere (e x) i).card := by
      apply Finset.card_bijective e e.bijective
      intro y
      simp [hammingSphere, hd]
    _ = _ := by rw [card_hammingSphere]; simp

private theorem bsc_block_transition {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {n : ℕ} (x y : Fin n → Bool) :
    ((bsc p hp₀ hp₁).power n).trans x y =
      p ^ hammingDistVec x y * (1-p) ^ (n - hammingDistVec x y) := by
  classical
  change (∏ j : Fin n, if x j = y j then 1-p else p) = _
  have hpowers : (Finset.univ.filter fun j : Fin n => x j = y j).card =
      n - hammingDistVec x y := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun j : Fin n => x j = y j)
    have hfilter : (Finset.univ.filter fun j : Fin n => ¬ x j = y j) =
        (Finset.univ.filter fun j : Fin n => x j ≠ y j) := by
      ext j
      simp
    rw [hfilter, Finset.card_univ, Fintype.card_fin] at h
    unfold hammingDistVec
    omega
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hpowers]
  unfold hammingDistVec
  ring

private theorem bsc_block_uniform_output {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {n : ℕ} :
    (((bsc p hp₀ hp₁).power n).joint ProbDist.uniform).snd =
      (ProbDist.uniform : ProbDist (Fin n → Bool)) := by
  have hcol (y : Bool) : ∑ x : Bool, (bsc p hp₀ hp₁).trans x y = 1 := by
    cases y <;> simp [bsc]
  have hcolN (y : Fin n → Bool) : ∑ x, ((bsc p hp₀ hp₁).power n).trans x y = 1 := by
    change (∑ x : Fin n → Bool, ∏ j : Fin n, (bsc p hp₀ hp₁).trans (x j) (y j)) = 1
    rw [← Fintype.prod_sum (fun j a => (bsc p hp₀ hp₁).trans a (y j))]
    simp_rw [hcol]
    simp
  cases h₁ : (((bsc p hp₀ hp₁).power n).joint ProbDist.uniform).snd with
  | mk pmf nonneg mass =>
    cases h₂ : (ProbDist.uniform : ProbDist (Fin n → Bool)) with
    | mk pmf' nonneg' mass' =>
      suffices pmf = pmf' by subst pmf'; rfl
      funext y
      have he₁ := congrArg (fun R : ProbDist (Fin n → Bool) => R.pmf y) h₁
      have he₂ := congrArg (fun R : ProbDist (Fin n → Bool) => R.pmf y) h₂
      change _ = pmf y at he₁
      change _ = pmf' y at he₂
      rw [← he₁, ← he₂]
      change (∑ x : Fin n → Bool, (1 / (Fintype.card (Fin n → Bool) : ℝ)) *
        ((bsc p hp₀ hp₁).power n).trans x y) = _
      rw [← Finset.mul_sum, hcolN, mul_one]
      rfl

/-- The Hamming weight of the binary symmetric channel noise under a fixed input.
Here `f` can select the true-hit tail, or another event determined by the weight. -/
theorem bsc_block_hamming_weight_expectation {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {n : ℕ} (x : Fin n → Bool) (f : ℕ → ℝ) :
    (∑ y, ((bsc p hp₀ hp₁).power n).trans x y * f (hammingDistVec x y)) =
      ∑ w ∈ Finset.range (n+1), bernoulliWeight p n w * f w := by
  classical
  let g (w : ℕ) := p^w * (1-p)^(n-w) * f w
  have hmaps : ∀ y ∈ (Finset.univ : Finset (Fin n → Bool)),
      hammingDistVec x y ∈ Finset.range (n+1) := by
    intro y _
    apply Finset.mem_range.mpr
    have h := Finset.card_le_card (Finset.filter_subset (fun i => x i ≠ y i) Finset.univ)
    unfold hammingDistVec
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega
  calc
    _ = ∑ y, g (hammingDistVec x y) := by
      simp_rw [bsc_block_transition, g]
    _ = ∑ w ∈ Finset.range (n+1),
        ∑ y ∈ Finset.univ.filter (fun y => hammingDistVec x y = w), g w :=
      (Finset.sum_fiberwise_of_maps_to' hmaps g).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, binary_hamming_sphere_card]
      unfold bernoulliWeight
      dsimp only [g]
      ring

/-- The exact finite-block Term 2 bound from the primitive BSC relay paper.
The expectation is over i.i.d. uniform codewords, and the output of each book
is averaged over a uniform message. The formula holds for every positive
codebook size, including the paper's choice `floor (2^(n*Rc))`. -/
theorem bsc_codebook_resolvability_bound {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1/2)
    (n M : ℕ) [Nonempty (Fin M)] :
    let W := (bsc p hp₀.le (by linarith)).power n
    let Q : ProbDist (Fin n → Bool) := ProbDist.uniform
    (∑ C : Fin M → Fin n → Bool, (iidDist Q M).pmf C *
      klDivergence ((dmcPrecomp W C).joint ProbDist.uniform).snd Q) ≤
      ∑ w ∈ Finset.range (n+1), bernoulliWeight p n w *
        log2 (1 + ((2 : ℝ)^n / M) * p^w * (1-p)^(n-w)) := by
  classical
  dsimp only
  let W := (bsc p hp₀.le (by linarith)).power n
  let Q : ProbDist (Fin n → Bool) := ProbDist.uniform
  have hQ (y : Fin n → Bool) : Q.pmf y = 1 / (2 : ℝ)^n := by
    change (1 / (Fintype.card (Fin n → Bool) : ℝ)) = _
    norm_num [Fintype.card_fun]
  have hpos x y : 0 < W.trans x y := by
    dsimp only [W]
    rw [bsc_block_transition]
    exact mul_pos (pow_pos hp₀ _) (pow_pos (by linarith) _)
  have hbound := iidCodebook_output_kl_le (M := M) W Q (fun x => by rw [hQ]; positivity) hpos
  have hU : (W.joint Q).snd = Q := bsc_block_uniform_output _ _
  simp only [hU] at hbound
  refine hbound.trans_eq ?_
  let f (w : ℕ) := log2 (1 + ((2 : ℝ)^n / M) * p^w * (1-p)^(n-w))
  have hfiber (x : Fin n → Bool) :
      (∑ y, W.trans x y * log2 (1 + W.trans x y / ((M : ℝ) * Q.pmf y))) =
        ∑ w ∈ Finset.range (n+1), bernoulliWeight p n w * f w := by
    calc
      _ = ∑ y, W.trans x y * f (hammingDistVec x y) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hQ]
        dsimp only [W, f]
        rw [bsc_block_transition]
        congr 3
        rw [one_div, div_mul_eq_div_div, div_inv_eq_mul]
        ring
      _ = _ := bsc_block_hamming_weight_expectation hp₀.le (by linarith) x f
  simp_rw [mul_assoc, ← Finset.mul_sum, hfiber]
  rw [← Finset.sum_mul, Q.sum_one, one_mul]
  simp only [f, mul_assoc]

open Classical in
/-- An unnormalized false-alarm bound on a finite i.i.d. codebook fiber. After
fixing the selected label and its word, each competing word still gives the
original mass of the prescribed acceptance set. -/
theorem codebook_false_alarm_on_selected_fiber {X : Type*} [Fintype X]
    (P : ProbDist X) {M : ℕ} (m : Fin M) (x : X) (S : Finset X) :
    let T := by classical exact Finset.univ.filter (fun C : Fin M → X => C m = x)
    (∑ C ∈ T, if ∃ i : Fin M, i ≠ m ∧ C i ∈ S then (iidDist P M).pmf C else 0) ≤
      ((M - 1 : ℕ) : ℝ) * (P.pmf x * ∑ a ∈ S, P.pmf a) := by
  classical
  dsimp only
  let T := Finset.univ.filter (fun C : Fin M → X => C m = x)
  let μ := iidDist P M
  let h (C : Fin M → X) (i : Fin M) : ℝ := if C i ∈ S then 1 else 0
  have hfiber (i : Fin M) (hi : i ≠ m) :
      (∑ C ∈ T, μ.pmf C * h C i) = P.pmf x * ∑ a ∈ S, P.pmf a := by
    have he := iidDist_sum_two_coords P (fun a => if a = x then (1 : ℝ) else 0)
      (fun a => if a ∈ S then (1 : ℝ) else 0) hi.symm
    have hS : (∑ a ∈ S, P.pmf a) = ∑ a : X, if a ∈ S then P.pmf a else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext a
      simp
    dsimp only [T, μ, h]
    rw [Finset.sum_filter, hS]
    calc
      _ = ∑ C : Fin M → X, (iidDist P M).pmf C *
          ((if C m = x then (1 : ℝ) else 0) * if C i ∈ S then 1 else 0) := by
        refine Finset.sum_congr rfl fun C _ => ?_
        split_ifs <;> ring
      _ = _ := by simpa [mul_ite] using he
  calc
    _ ≤ ∑ C ∈ T, μ.pmf C * ∑ i ∈ Finset.univ.erase m, h C i := by
      refine Finset.sum_le_sum fun C _ => ?_
      by_cases hc : ∃ i : Fin M, i ≠ m ∧ C i ∈ S
      · rw [ite_eq_left hc]
        obtain ⟨i, hi, hS⟩ := hc
        have hmem : i ∈ Finset.univ.erase m :=
          Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
        have hle := Finset.single_le_sum
          (f := h C) (fun i _ => by dsimp [h]; split_ifs <;> norm_num) hmem
        have hone : 1 ≤ ∑ j ∈ Finset.univ.erase m, h C j := by
          simpa [h, hS] using hle
        simpa using mul_le_mul_of_nonneg_left hone (μ.nonneg C)
      · rw [ite_eq_right hc]
        apply mul_nonneg (μ.nonneg C)
        apply Finset.sum_nonneg
        intro i _
        dsimp [h]
        split_ifs <;> norm_num
    _ = ∑ i ∈ Finset.univ.erase m, ∑ C ∈ T, μ.pmf C * h C i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_congr rfl fun i hi => hfiber i (Finset.mem_erase.mp hi).1,
        Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ m),
        Finset.card_univ, Fintype.card_fin]

/-- Integrate the false-alarm estimate against a nonnegative likelihood depending
only on the selected word and the observation. The likelihood can include an
indicator for any event involving those variables. -/
theorem codebook_false_alarm_weighted_le {X Z : Type*} [Fintype X] [Fintype Z]
    (P : ProbDist X) {M : ℕ} (m : Fin M) (S : Z → Finset X)
    (L : X → Z → ℝ) (hL : ∀ x z, 0 ≤ L x z) {τ : ℝ}
    (hS : ∀ z, (∑ a ∈ S z, P.pmf a) = τ) :
    let f : (Fin M → X) → Z → ℝ := by
      classical
      exact fun C z => if ∃ i : Fin M, i ≠ m ∧ C i ∈ S z then 1 else 0
    (∑ C : Fin M → X, (iidDist P M).pmf C * ∑ z, L (C m) z * f C z) ≤
      ((M - 1 : ℕ) : ℝ) * τ * ∑ x, P.pmf x * ∑ z, L x z := by
  classical
  let f (C : Fin M → X) (z : Z) : ℝ := if ∃ i : Fin M, i ≠ m ∧ C i ∈ S z then 1 else 0
  let μ := iidDist P M
  let T (x : X) := Finset.univ.filter (fun C : Fin M → X => C m = x)
  let N : ℝ := (M - 1 : ℕ)
  change (∑ C : Fin M → X, μ.pmf C * ∑ z, L (C m) z * f C z) ≤ _
  calc
    _ = ∑ z, ∑ x, L x z * ∑ C ∈ T x, μ.pmf C * f C z := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_fiberwise Finset.univ (fun C : Fin M → X => C m)
        (fun C => μ.pmf C * (L (C m) z * f C z))]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.sum_congr rfl fun C hC => ?_
      rw [(Finset.mem_filter.mp hC).2]
      ring
    _ ≤ ∑ z, ∑ x, L x z * (N * (P.pmf x * τ)) := by
      refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun x _ => ?_
      apply mul_le_mul_of_nonneg_left _ (hL x z)
      have h := codebook_false_alarm_on_selected_fiber P m x (S z)
      dsimp only at h
      rw [hS] at h
      refine le_trans ?_ h
      apply le_of_eq
      refine Finset.sum_congr rfl fun C _ => ?_
      dsimp only [f, μ]
      split_ifs <;> ring
    _ = _ := by
      simp_rw [show ∀ z x, L x z * (N * (P.pmf x * τ)) = (N * τ) * (P.pmf x * L x z)
        from fun _ _ => by ring, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      rfl

private theorem uniform_binary_ball_mass {n : ℕ} (z : Fin n → Bool) (r : ℕ) :
    (∑ a ∈ Finset.univ.filter (fun a => hammingDistVec z a ≤ r),
      (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf a) =
      (∑ i ∈ Finset.range (r+1), (n.choose i : ℝ)) / (2 : ℝ)^n := by
  classical
  let S := Finset.univ.filter (fun a => hammingDistVec z a ≤ r)
  have hmaps : (S : Set (Fin n → Bool)).MapsTo (hammingDistVec z) (Finset.range (r+1)) := by
    intro a ha
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simpa only [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff] using ha
  have hcard : S.card = ∑ i ∈ Finset.range (r+1), n.choose i := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← binary_hamming_sphere_card z i]
    congr 1
    ext a
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hir, h⟩⟩
  change (∑ a ∈ S, (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf a) = _
  simp only [ProbDist.uniform, Finset.sum_const, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, hcard, Nat.cast_sum]
  ring

/-- The random-code false-alarm union bound with an arbitrary nonnegative
weight on the transmitted word's noise. The factor `(M-1)` is exact for the
union over competing indices. Taking the weight to be `1` or the true-hit
indicator gives the unconditional and joint false-alarm estimates. -/
theorem bsc_codebook_false_alarm_le {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {n M : ℕ} (m : Fin M) (r : ℕ) (f : ℕ → ℝ) (hf : ∀ w, 0 ≤ f w) :
    let P : ProbDist (Fin n → Bool) := ProbDist.uniform
    let W := (bsc p hp₀ hp₁).power n
    let F : (Fin M → Fin n → Bool) → (Fin n → Bool) → ℝ := by
      classical
      exact fun C z => if ∃ i : Fin M, i ≠ m ∧ hammingDistVec z (C i) ≤ r then 1 else 0
    (∑ C : Fin M → Fin n → Bool, (iidDist P M).pmf C *
      ∑ z, W.trans (C m) z * f (hammingDistVec (C m) z) * F C z) ≤
      ((M - 1 : ℕ) : ℝ) * ((∑ i ∈ Finset.range (r+1), (n.choose i : ℝ)) / (2 : ℝ)^n) *
        ∑ w ∈ Finset.range (n+1), bernoulliWeight p n w * f w := by
  classical
  let S (z : Fin n → Bool) := Finset.univ.filter (fun a => hammingDistVec z a ≤ r)
  let L (x z : Fin n → Bool) := ((bsc p hp₀ hp₁).power n).trans x z * f (hammingDistVec x z)
  have hL : ∀ x z, 0 ≤ L x z := fun x z =>
    mul_nonneg (((bsc p hp₀ hp₁).power n).nonneg x z) (hf _)
  have h := codebook_false_alarm_weighted_le (ProbDist.uniform : ProbDist (Fin n → Bool))
    m S L hL (fun z => uniform_binary_ball_mass z r)
  dsimp only at h
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
  have hm : (∑ x, (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf x * ∑ z, L x z) =
      ∑ w ∈ Finset.range (n+1), bernoulliWeight p n w * f w := by
    simp_rw [L, bsc_block_hamming_weight_expectation]
    rw [← Finset.sum_mul, ProbDist.sum_one, one_mul]
  rw [hm] at h
  exact h

/-- The exact `2^(-c*K)` false-alarm factor from the rare-event construction,
with the product of the true-hit mass and the expected noise weight. This
includes both the unrestricted and true-hit-weighted estimates used in the
manuscript. -/
theorem bsc_codebook_false_alarm_exponent {p δ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1/2)
    {n M w K : ℕ} (m : Fin M) (hw : w ≤ n) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hM : (M : ℝ) ≤ (2 : ℝ)^((n : ℝ)*(1-binaryEntropy p+δ)))
    (hthreshold : (w : ℝ)+K ≤ n*(p - δ/log2 ((1-p)/p))) :
    let P : ProbDist (Fin n → Bool) := ProbDist.uniform
    let W := (bsc p hp₀.le (by linarith)).power n
    let F : (Fin M → Fin n → Bool) → (Fin n → Bool) → ℝ := by
      classical
      exact fun C z => if ∃ i : Fin M, i ≠ m ∧ hammingDistVec z (C i) ≤ w then 1 else 0
    (∑ C : Fin M → Fin n → Bool, (iidDist P M).pmf C *
      ∑ z, W.trans (C m) z * f (hammingDistVec (C m) z) * F C z) ≤
      ((2 : ℝ)^(-(log2 ((1-p)/p))*(K : ℝ)) *
        ∑ i ∈ Finset.range (w+1), bernoulliWeight p n i) *
        (∑ j ∈ Finset.range (n+1), bernoulliWeight p n j * f j) := by
  dsimp only
  refine (bsc_codebook_false_alarm_le hp₀.le (by linarith) m w f hf).trans ?_
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range (n+1), bernoulliWeight p n j * f j := by
    refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (hf j)
    unfold bernoulliWeight
    have : 0 ≤ 1-p := by linarith
    positivity
  apply mul_le_mul_of_nonneg_right _ hnonneg
  let S : ℝ := ∑ i ∈ Finset.range (w+1), (n.choose i : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  calc
    ((M - 1 : ℕ) : ℝ) * (S / (2 : ℝ)^n) ≤ (M : ℝ) * (S / (2 : ℝ)^n) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M 1) (by positivity)
    _ = ((M : ℝ) / (2 : ℝ)^n) * S := by ring
    _ ≤ _ := false_alarm_weight_comparison hp₀ hp₁ hw hM hthreshold

/-- The probability of a false alarm in the paper's ensemble, averaged over a
uniform transmitted label. This is Eq. `F1` with its printed constant. -/
theorem bsc_codebook_false_alarm_probability_le {p δ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1/2)
    {n M w K : ℕ} [Nonempty (Fin M)] (hw : w ≤ n)
    (hM : (M : ℝ) ≤ (2 : ℝ)^((n : ℝ)*(1-binaryEntropy p+δ)))
    (hthreshold : (w : ℝ)+K ≤ n*(p - δ/log2 ((1-p)/p))) :
    let P : ProbDist (Fin n → Bool) := ProbDist.uniform
    let W := (bsc p hp₀.le (by linarith)).power n
    let F : Fin M → (Fin M → Fin n → Bool) → (Fin n → Bool) → ℝ := by
      classical
      exact fun m C z => if ∃ i : Fin M, i ≠ m ∧ hammingDistVec z (C i) ≤ w then 1 else 0
    (∑ m : Fin M, ProbDist.uniform.pmf m *
      ∑ C : Fin M → Fin n → Bool, (iidDist P M).pmf C * ∑ z, W.trans (C m) z * F m C z) ≤
      (2 : ℝ)^(-(log2 ((1-p)/p))*(K : ℝ)) *
        ∑ i ∈ Finset.range (w+1), bernoulliWeight p n i := by
  classical
  dsimp only
  let x : Fin n → Bool := fun _ => false
  have hmass : (∑ j ∈ Finset.range (n+1), bernoulliWeight p n j) = 1 := by
    have h := bsc_block_hamming_weight_expectation hp₀.le (by linarith : p ≤ 1) x (fun _ => 1)
    simpa only [mul_one, DMC.sum_one] using h.symm
  let B := (2 : ℝ)^(-(log2 ((1-p)/p))*(K : ℝ)) *
    ∑ i ∈ Finset.range (w+1), bernoulliWeight p n i
  calc
    _ ≤ ∑ m : Fin M, ProbDist.uniform.pmf m * B := by
      refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (ProbDist.uniform.nonneg m)
      have h := bsc_codebook_false_alarm_exponent hp₀ hp₁ m hw (fun _ => 1)
        (fun _ => zero_le_one) hM hthreshold
      dsimp only at h
      simpa only [B, mul_one, hmass] using h
    _ = _ := by rw [← Finset.sum_mul, ProbDist.sum_one, one_mul]

end InfoTheory.PaperProofs.PrimitiveBscRelay
