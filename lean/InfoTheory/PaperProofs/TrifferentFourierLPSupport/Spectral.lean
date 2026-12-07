import InfoTheory.PaperProofs.TrifferentFourierLPSupport.Ball
import InfoTheory.PaperProofs.TrifferentFourierLPSupport.Fourier
import Mathlib.Order.Interval.Finset.Fin

open Finset
open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.TrifferentFourierLP

private lemma support_add_single {n : ℕ} (x : Word n) (i : Fin n) (a : ZMod 3) :
    wordSupport (x + Pi.single i a) =
      if x i + a = 0 then (wordSupport x).erase i else insert i (wordSupport x) := by
  classical
  ext j
  by_cases h : j = i
  · subst j
    by_cases hz : x i + a = 0 <;> simp [wordSupport, hz]
  · by_cases hz : x i + a = 0 <;> simp [wordSupport, Pi.single_eq_of_ne h, h, hz]

private lemma adjacency_radial {n : ℕ} (f : ℕ → ℝ) (x : Word n) :
    adjacency (fun y => f (weight y)) x =
      2 * (n - (weight x : ℝ)) * f (weight x + 1) +
        weight x * (f (weight x - 1) + f (weight x)) := by
  classical
  let k := weight x
  have hw (i : Fin n) (a : ZMod 3) : weight (x + Pi.single i a) =
      if x i + a = 0 then if x i = 0 then k else k - 1
      else if x i = 0 then k + 1 else k := by
    unfold weight
    rw [support_add_single]
    by_cases h : i ∈ wordSupport x
    · have hi : x i ≠ 0 := (mem_filter.mp h).2
      split_ifs <;> simp_all [k, weight, card_erase_of_mem, insert_eq_of_mem]
    · have hi : x i = 0 := by simpa [wordSupport] using h
      split_ifs <;> simp_all [k, weight, erase_eq_of_notMem, card_insert_of_notMem]
  have he (i : Fin n) :
      f (weight (x + Pi.single i 1)) + f (weight (x - Pi.single i 1)) =
        if x i = 0 then 2 * f (k + 1) else f (k - 1) + f k := by
    have hz : -(Pi.single i 1 : Word n) = Pi.single i (-1) := by
      ext j
      by_cases hj : j = i
      · subst j; simp
      · simp [Pi.single_eq_of_ne hj]
    rw [sub_eq_add_neg, hz, hw, hw]
    have hf : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = -1 := by decide
    rcases hf (x i) with ha | ha | ha
    · simp [ha, two_mul]
    · simp [ha, show (1 + 1 : ZMod 3) ≠ 0 by decide, add_comm]
    · simp [ha, show (-(1 : ZMod 3) + -1) ≠ 0 by decide, add_comm]
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => x i = 0)
  have hc : ((univ.filter fun i => x i = 0).card : ℝ) = n - (k : ℝ) := by
    have hh : (univ.filter fun i => x i = 0).card + k = n := by
      simpa [k, weight, wordSupport] using hcard
    exact eq_sub_iff_add_eq.mpr (by exact_mod_cast hh)
  unfold adjacency
  simp_rw [he]
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hc]
  change (↑n - ↑k) * (2 * f (k + 1)) + ↑k * (f (k - 1) + f k) = _
  ring

private lemma weight_le_length {n : ℕ} (x : Word n) : weight x ≤ n := by
  simpa [weight, Fintype.card_fin] using card_le_univ (wordSupport x)

private lemma weight_surjective {n j : ℕ} (hj : j ≤ n) : ∃ x : Word n, weight x = j := by
  let e : Fin j ↪ Fin n := Fin.castLEEmb hj
  let S := (univ : Finset (Fin j)).map e
  let x : Word n := fun i => if i ∈ S then 1 else 0
  have he : wordSupport x = S := by ext i; simp [wordSupport, x]
  exact ⟨x, by simp [weight, he, S]⟩

private noncomputable def radialEdge (n j : ℕ) : ℝ :=
  Real.sqrt (2 * ((n : ℝ) - j) * (j + 1))

private noncomputable def radialScale (n j : ℕ) : ℝ :=
  Real.sqrt ((n.choose j : ℝ) * 2 ^ j)

private lemma radialScale_pos {n j : ℕ} (hj : j ≤ n) : 0 < radialScale n j :=
  Real.sqrt_pos.2 (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hj)) (by positivity))

private lemma radialScale_step {n j : ℕ} (hj : j < n) :
    radialScale n (j + 1) * (j + 1 : ℝ) = radialEdge n j * radialScale n j := by
  have hc := Nat.choose_succ_right_eq n j
  have hcast : (n.choose (j + 1) : ℝ) * (j + 1) = (n.choose j : ℝ) * (n - (j : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_sub hj.le, Nat.cast_add, Nat.cast_one] using
      congrArg (fun k : ℕ => (k : ℝ)) hc
  have hj' : (j : ℝ) ≤ n := Nat.cast_le.mpr hj.le
  have hnon : 0 ≤ 2 * ((n : ℝ) - j) * (j + 1) := by positivity
  have hl : 0 ≤ radialScale n (j + 1) * (j + 1 : ℝ) := by unfold radialScale; positivity
  have hr : 0 ≤ radialEdge n j * radialScale n j := by unfold radialEdge radialScale; positivity
  apply (sq_eq_sq₀ hl hr).mp
  unfold radialScale radialEdge
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hnon, Real.sq_sqrt (by positivity)]
  rw [pow_succ]
  linear_combination 2 * 2 ^ j * (j + 1 : ℝ) * hcast

/-- Symmetric tridiagonal representative of the ball adjacency on radial vectors. -/
noncomputable def radialMatrix (n r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  fun i j => if i = j then (i.val : ℝ) else
    if i.val + 1 = j.val then radialEdge n i.val else
    if j.val + 1 = i.val then radialEdge n j.val else 0

private lemma radialMatrix_symm (n r : ℕ) : (radialMatrix n r).IsSymm := by
  ext i j
  change radialMatrix n r j i = radialMatrix n r i j
  by_cases h : i = j
  · simp [h]
  · have h' : j ≠ i := fun e => h e.symm
    simp only [radialMatrix, if_neg h, if_neg h']
    split_ifs <;> try rfl
    exfalso
    omega

/-- Maximum Rayleigh value for the radial restriction, with a witness on the whole
Hamming graph obtained by extension by zero. -/
theorem hamming_ball_rayleigh {n r : ℕ} (hr : r ≤ n) :
    ∃ eigenvalue : ℝ, ∃ h : Word n → ℝ, h ≠ 0 ∧ (∀ x, 0 ≤ h x) ∧
      (∀ x, r < weight x → h x = 0) ∧ (∀ x, eigenvalue * h x ≤ adjacency h x) ∧
      ∀ v : EuclideanSpace ℝ (Fin (r + 1)), ‖v‖ = 1 →
        (∑ i, ∑ j, radialMatrix n r i j * v j * v i) ≤ eigenvalue := by
  classical
  have hn (i j : Fin (r + 1)) : 0 ≤ radialMatrix n r i j := by
    unfold radialMatrix radialEdge
    split_ifs <;> positivity
  obtain ⟨eigenvalue, v, hv, hvp, he, hmax⟩ := nonnegative_rayleigh_maximizer _ (radialMatrix_symm n r) hn
  let f (j : ℕ) : ℝ := if hj : j ≤ r then v ⟨j, by omega⟩ / radialScale n j else 0
  let h (x : Word n) := f (weight x)
  have hpos (j : ℕ) : 0 ≤ f j := by
    unfold f
    split_ifs with hj
    · exact div_nonneg (hvp _) (radialScale_pos (hj.trans hr)).le
    · exact le_rfl
  have hnz : h ≠ 0 := by
    intro hz
    have hvzero : v = 0 := by
      ext j
      obtain ⟨x, hx⟩ := weight_surjective (show j.val ≤ n by omega)
      have hh := congrFun hz x
      change f (weight x) = 0 at hh
      rw [hx] at hh
      simpa [f, show j.val ≤ r by omega, (radialScale_pos (show j.val ≤ n by omega)).ne'] using hh
    simp [hvzero] at hv
  refine ⟨eigenvalue, h, hnz, fun x => hpos _, fun x hx => dif_neg (not_le.mpr hx), ?_, hmax⟩
  intro x
  by_cases hj : weight x ≤ r
  · let i : Fin (r + 1) := ⟨weight x, by omega⟩
    let k := weight x
    have hi : i.val = k := rfl
    have heq := he i
    have hk : 0 < radialScale n k := radialScale_pos (hj.trans hr)
    have hstep (j : ℕ) (hj : j < n) :
        radialEdge n j / radialScale n j * radialScale n (j + 1) = 2 * (n - (j : ℝ)) := by
      have H := radialScale_step hj
      have hz := radialScale_pos hj.le
      have hjs : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hn' : (j : ℝ) ≤ n := Nat.cast_le.mpr hj.le
      have hs := Real.sq_sqrt (x := 2 * ((n : ℝ) - j) * (j + 1)) (by positivity)
      change radialEdge n j ^ 2 = _ at hs
      field_simp
      apply (mul_right_cancel₀ hjs.ne')
      linear_combination radialEdge n j * H + radialScale n j * hs
    have hrow : (radialMatrix n r *ᵥ (fun j => v j)) i =
        (k : ℝ) * v i +
          (if h : k + 1 ≤ r then radialEdge n k * v ⟨k + 1, by omega⟩ else 0) +
          (if h : 0 < k then radialEdge n (k - 1) * v ⟨k - 1, by omega⟩ else 0) := by
      unfold Matrix.mulVec dotProduct
      have hentry (j : Fin (r + 1)) :
          radialMatrix n r i j * v j =
            (if i = j then (k : ℝ) * v j else 0) +
            (if k + 1 = j.val then radialEdge n k * v j else 0) +
            (if j.val + 1 = k then radialEdge n j.val * v j else 0) := by
        simp only [radialMatrix, hi]
        split_ifs <;> try simp_all <;> omega
      simp_rw [hentry, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
      congr 1
      · congr 1
        by_cases hup : k + 1 ≤ r
        · rw [dif_pos hup, sum_eq_single ⟨k + 1, by omega⟩]
          · simp
          · intro j _ hne
            exact if_neg fun h => hne (Fin.ext h.symm)
          · simp
        · rw [dif_neg hup]
          exact sum_eq_zero fun j _ => if_neg (by omega)
      · by_cases hd : 0 < k
        · rw [dif_pos hd, sum_eq_single ⟨k - 1, by omega⟩]
          · simp [show k - 1 + 1 = k by omega]
          · intro j _ hne
            exact if_neg fun h => hne (Fin.ext (show j.val = k - 1 by omega))
          · simp
        · rw [dif_neg hd]
          exact sum_eq_zero fun j _ => if_neg (by omega)
    rw [hrow] at heq
    change eigenvalue * f k ≤ _
    rw [adjacency_radial]
    change eigenvalue * f k ≤ 2 * (n - (k : ℝ)) * f (k + 1) +
      k * (f (k - 1) + f k)
    have hdiag : (k : ℝ) * v i / radialScale n k = k * f k := by
      simp [f, hj, i, k, mul_div_assoc]
    have hup :
        (if h : k + 1 ≤ r then radialEdge n k * v ⟨k + 1, by omega⟩ else 0) / radialScale n k =
          2 * (n - (k : ℝ)) * f (k + 1) := by
      by_cases h : k + 1 ≤ r
      · rw [dif_pos h, show f (k + 1) = _ from dif_pos h, ← hstep k (by omega)]
        field_simp [(radialScale_pos (h.trans hr)).ne']
      · simp [f, h]
    have hdown :
        (if h : 0 < k then radialEdge n (k - 1) * v ⟨k - 1, by omega⟩ else 0) / radialScale n k =
          k * f (k - 1) := by
      by_cases h : 0 < k
      · rw [dif_pos h, show f (k - 1) = _ from dif_pos (by omega)]
        have H := radialScale_step (n := n) (j := k - 1) (by omega)
        have hs : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (show k - 1 + 1 = k by omega)
        rw [show k - 1 + 1 = k by omega, hs] at H
        field_simp [(radialScale_pos (show k - 1 ≤ n by omega)).ne', hk.ne']
        linear_combination -(v ⟨k - 1, by omega⟩) * H
      · have hk0 : k = 0 := by omega
        simp [hk0]
    have H := congrArg (fun a : ℝ => a / radialScale n k) heq
    simp only [add_div, hdiag, hup, hdown, mul_div_assoc, show f k = _ from dif_pos hj] at H ⊢
    linarith
  · have hz : h x = 0 := dif_neg hj
    rw [hz, mul_zero]
    exact sum_nonneg fun _ _ => add_nonneg (hpos _) (hpos _)

set_option maxHeartbeats 1200000 in
private theorem radial_window_bound {n r a : ℕ} (hr : r ≤ n) (ha : a ≤ r)
    {eigenvalue : ℝ} (hmax : ∀ v : EuclideanSpace ℝ (Fin (r + 1)), ‖v‖ = 1 →
      (∑ i, ∑ j, radialMatrix n r i j * v j * v i) ≤ eigenvalue) :
    (a : ℝ) + 2 * (r - a : ℕ) / ((r - a : ℕ) + 1) *
      Real.sqrt (2 * ((n : ℝ) - r) * (a + 1)) ≤ eigenvalue := by
  classical
  let lo : Fin (r + 1) := ⟨a, by omega⟩
  let hi : Fin (r + 1) := ⟨r, by omega⟩
  let I := Ici lo
  let b := Real.sqrt (2 * ((n : ℝ) - r) * (a + 1))
  let N : ℝ := I.card
  let t := (Real.sqrt N)⁻¹
  let v : EuclideanSpace ℝ (Fin (r + 1)) := WithLp.toLp 2 (fun i => if i ∈ I then t else 0)
  have hN : N = ((r - a : ℕ) : ℝ) + 1 := by
    dsimp [N, I]
    rw [Fin.card_Ici]
    exact_mod_cast (show r + 1 - a = r - a + 1 by omega)
  have hNp : 0 < N := by rw [hN]; positivity
  have ht : t ^ 2 = N⁻¹ := by simp [t, inv_pow, Real.sq_sqrt hNp.le]
  have ht' : t * t = N⁻¹ := by simpa [pow_two] using ht
  have hv : ‖v‖ = 1 := by
    have he : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      change (∑ i, (if i ∈ I then t else 0) ^ 2) = 1
      simp only [apply_ite (fun x : ℝ => x ^ 2), zero_pow (by decide : 2 ≠ 0)]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [sum_const, nsmul_eq_mul, ht]
      change N * N⁻¹ = 1
      exact mul_inv_cancel₀ hNp.ne'
    nlinarith [norm_nonneg v]
  have heval : (∑ i, ∑ j, radialMatrix n r i j * v j * v i) =
      (∑ i ∈ I, ∑ j ∈ I, radialMatrix n r i j) / N := by
    change (∑ i, ∑ j, radialMatrix n r i j * (if j ∈ I then t else 0) *
      (if i ∈ I then t else 0)) = _
    have hinner (i : Fin (r + 1)) :
        (∑ j, radialMatrix n r i j * (if j ∈ I then t else 0) *
          (if i ∈ I then t else 0)) =
          if i ∈ I then ∑ j ∈ I, radialMatrix n r i j / N else 0 := by
      by_cases hi : i ∈ I
      · simp only [if_pos hi, mul_ite, mul_zero, ite_mul, zero_mul]
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
        apply sum_congr rfl
        intro j _
        rw [mul_assoc, ht', div_eq_mul_inv]
      · simp [hi]
    simp_rw [hinner]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    simp only [sum_div]
  have hI (i : Fin (r + 1)) : i ∈ I ↔ a ≤ i.val := by
    change i ∈ Ici lo ↔ lo ≤ i
    exact mem_Ici
  have hrow (i : Fin (r + 1)) (hiI : i ∈ I) :
      (a : ℝ) + (if i < hi then b else 0) + (if lo < i then b else 0) ≤
        ∑ j ∈ I, radialMatrix n r i j := by
    have hval : a ≤ i.val := (hI i).mp hiI
    have hentry (j : Fin (r + 1)) (hjI : j ∈ I) :
        (if i = j then (a : ℝ) else 0) +
          (if i.val + 1 = j.val then b else 0) +
          (if j.val + 1 = i.val then b else 0) ≤ radialMatrix n r i j := by
      have hjval : a ≤ j.val := (hI j).mp hjI
      have hl (k : Fin (r + 1)) (hk : a ≤ k.val) : b ≤ radialEdge n k.val := by
        have hk' : (k.val : ℝ) ≤ r := Nat.cast_le.mpr (by omega)
        have ha' : (a : ℝ) ≤ k.val := Nat.cast_le.mpr hk
        have hr' : (r : ℝ) ≤ n := Nat.cast_le.mpr hr
        unfold b radialEdge
        apply Real.sqrt_le_sqrt
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      simp only [radialMatrix]
      split_ifs <;> try simp_all <;> try omega <;> first
        | exact Nat.cast_le.mpr hval
        | exact hl i hval
        | exact hl j hjval
    have hh := sum_le_sum (s := I) (hentry)
    rw [sum_add_distrib, sum_add_distrib] at hh
    have hdiag : (∑ j ∈ I, if i = j then (a : ℝ) else 0) = a := by simp [hiI]
    have hup : (∑ j ∈ I, if i.val + 1 = j.val then b else 0) = if i < hi then b else 0 := by
      by_cases hh : i < hi
      · let j : Fin (r + 1) := ⟨i.val + 1, by exact Nat.succ_lt_succ hh⟩
        rw [if_pos hh, sum_eq_single j]
        · simp [j]
        · intro k _ hne
          exact if_neg fun h => hne (Fin.ext h.symm)
        · intro hk
          exact (hk ((hI j).mpr (show a ≤ j.val by dsimp [j]; omega))).elim
      · rw [if_neg hh]
        exact sum_eq_zero fun j _ => if_neg (by change ¬i.val < r at hh; omega)
    have hdown : (∑ j ∈ I, if j.val + 1 = i.val then b else 0) = if lo < i then b else 0 := by
      by_cases hh : lo < i
      · have h' : a < i.val := hh
        let j : Fin (r + 1) := ⟨i.val - 1, by omega⟩
        rw [if_pos hh, sum_eq_single j]
        · simp [j, show i.val - 1 + 1 = i.val by omega]
        · intro k _ hne
          exact if_neg fun h => hne (Fin.ext (by dsimp [j]; omega))
        · intro hk
          exact (hk ((hI j).mpr (show a ≤ j.val by dsimp [j]; omega))).elim
      · rw [if_neg hh]
        exact sum_eq_zero fun j hj => if_neg (by change ¬a < i.val at hh; have : a ≤ j.val := (hI j).mp hj; omega)
    rwa [hdiag, hup, hdown] at hh
  have htot := sum_le_sum (s := I) hrow
  have hIco : I.filter (fun i => i < hi) = Ico lo hi := by ext; simp [I, and_comm]
  have hIoi : I.filter (fun i => lo < i) = Ioi lo := by
    ext i
    simp only [I, mem_filter, mem_Ici, mem_Ioi, and_iff_right_of_imp le_of_lt]
  simp only [sum_add_distrib] at htot
  rw [← sum_filter, ← sum_filter, hIco, hIoi] at htot
  simp only [sum_const, nsmul_eq_mul, Fin.card_Ico, Fin.card_Ioi] at htot
  have htot' : N * a + ((r - a : ℕ) : ℝ) * b + ((r - a : ℕ) : ℝ) * b ≤
      ∑ i ∈ I, ∑ j ∈ I, radialMatrix n r i j := by simpa [N, lo, hi] using htot
  have H := hmax v hv
  rw [heval] at H
  apply le_trans _ H
  rw [le_div_iff₀ hNp, ← hN]
  refine le_trans ?_ htot'
  change ((a : ℝ) + 2 * (r - a : ℕ) / N * b) * N ≤ _
  field_simp [hNp.ne']
  ring_nf
  exact le_rfl

/-- A finite spectral bound obtained from a constant Rayleigh test vector on a
window of consecutive normalized layers ending at the ball boundary. -/
theorem hamming_ball_eigenvalue_lower_bound {n r a : ℕ} (hr : r ≤ n) (ha : a ≤ r) :
    ∃ eigenvalue : ℝ, ∃ h : Word n → ℝ, h ≠ 0 ∧ (∀ x, 0 ≤ h x) ∧
      (∀ x, r < weight x → h x = 0) ∧ (∀ x, eigenvalue * h x ≤ adjacency h x) ∧
      (a : ℝ) + 2 * (r - a : ℕ) / ((r - a : ℕ) + 1) *
        Real.sqrt (2 * ((n : ℝ) - r) * (a + 1)) ≤ eigenvalue := by
  obtain ⟨eigenvalue, h, hne, hp, hs, he, hmax⟩ := hamming_ball_rayleigh hr
  exact ⟨eigenvalue, h, hne, hp, hs, he, radial_window_bound hr ha hmax⟩

end InfoTheory.PaperProofs.TrifferentFourierLP
