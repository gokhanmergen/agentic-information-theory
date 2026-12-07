import InfoTheory.PaperProofs.CodedCachingAnalyticT1Support.Telescope

/-! Summing the (G_2) certificate by cache count. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.CodedCachingAnalyticT1

variable {N K : ℕ}

noncomputable def beta (u : ℕ) : ℝ := (1/2 : ℝ)^(u-2)

private theorem beta_succ {u : ℕ} (hu : 2 ≤ u) : beta (u+1) = beta u / 2 := by
  unfold beta
  rw [show u+1-2 = u-2+1 by omega, pow_succ]
  ring

private theorem beta_nonneg (u : ℕ) : 0 ≤ beta u := by unfold beta; positivity
private theorem beta_le_one (u : ℕ) : beta u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

noncomputable def access (b u : ℕ) : ℝ :=
  if u = b then 1-beta (u+1) else 1-beta (u+2)

noncomputable def row (x : ℕ → ℕ → ℝ) (b u : ℕ) : ℝ :=
  -x u (u-1) + (1+beta u)*x u u - (1+beta (u+1))*x u (u+1) + access b u*x u (u+2)

private def diagonal (x : ℕ → ℕ → ℝ) (u : ℕ) : ℝ := x u u - x u (u-1)

private noncomputable def geom (x : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  (1-beta j)*(x (j-2) j-x (j-1) j) + beta j*(x j j-x j (j+1))

private theorem row_sum_identity (x : ℕ → ℕ → ℝ) (b : ℕ) (hb : 2 ≤ b) :
    (∑ u ∈ Ico 2 (b+3), diagonal x u) + x 2 2 - x 2 3 +
      beta (b+1)*x (b+1) (b+2) + (1-beta (b+1))*x b (b+2) +
      (∑ j ∈ Ico 3 (b+2), geom x j) =
    x 1 3/2 + (∑ u ∈ Ico 2 (b+1), row x b u) +
      ((1+beta (b+1))*x (b+1) (b+1)-x (b+1) b) + diagonal x (b+2) := by
  let L (u : ℕ) := (1-beta (u+2))*x u (u+2)
  let S (u : ℕ) := (1-beta (u+1))*x u (u+1)
  let Y (u : ℕ) := beta u*(x u u-x u (u+1))
  have hgeom : ∀ n, 2 ≤ n →
      (∑ j ∈ Ico 3 (n+2), geom x j) =
        x 1 3/2 + (∑ u ∈ Ico 2 n, L u) - (∑ u ∈ Ico 2 (n+1), S u) +
        ∑ u ∈ Ico 3 (n+2), Y u := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      norm_num [geom, S, Y, beta, sum_Ico_succ_top]
      ring
    | succ n hn ih =>
      rw [show n+1+2 = n+2+1 by omega]
      simp only [sum_Ico_succ_top (show 3 ≤ n+2 by omega), ih,
        sum_Ico_succ_top (show 2 ≤ n+1 by omega), sum_Ico_succ_top (show 2 ≤ n by omega)]
      simp only [geom, L, S, Y, show n+2-2 = n by omega, show n+2-1 = n+1 by omega]
      ring
  have hrow : (∑ u ∈ Ico 2 (b+1), row x b u) =
      (∑ u ∈ Ico 2 (b+1), (diagonal x u + Y u - S u)) +
        (∑ u ∈ Ico 2 b, L u) + (1-beta (b+1))*x b (b+2) := by
    rw [sum_Ico_succ_top hb, sum_Ico_succ_top hb]
    have e : ∀ u ∈ Ico 2 b, row x b u = (diagonal x u + Y u - S u) + L u := by
      intro u hu
      have hne : u ≠ b := ((mem_Ico.mp hu).2).ne
      simp only [row, diagonal, Y, S, L, access, ite_eq_right hne, beta_succ (mem_Ico.mp hu).1]
      ring
    rw [sum_congr rfl e, sum_add_distrib]
    simp only [row, diagonal, Y, S, access, ite_true, eq_self, beta_succ hb]
    ring
  have hy : (∑ u ∈ Ico 2 (b+1), Y u) =
      Y 2 + ∑ u ∈ Ico 3 (b+1), Y u := by
    rw [sum_eq_sum_Ico_succ_bot (show 2 < b+1 by omega)]
  rw [hgeom b hb, hrow, sum_sub_distrib, sum_add_distrib, hy,
    show b+3 = b+2+1 by omega]
  simp only [sum_Ico_succ_top (show 2 ≤ b+2 by omega),
    sum_Ico_succ_top (show 2 ≤ b+1 by omega), sum_Ico_succ_top (show 3 ≤ b+1 by omega)]
  simp only [Y, diagonal, show b+1-1 = b by omega]
  norm_num [beta]
  ring

theorem Centered.rows {b : ℕ} (H : Centered N (b+2)) (hb : 2 ≤ b) (hN : b+2 ≤ N) :
    H.x 1 3/2 + (∑ u ∈ Ico 2 (b+1), row H.x b u) +
      ((1+beta (b+1))*H.x (b+1) (b+1)-H.x (b+1) b) + diagonal H.x (b+2)
      ≤ 2 * (H.g 0 0 0 + H.x 1 0) := by
  have hB := H.B₁ hN
  have hG := H.G hN false (d := 2) (k := 2) (r := 0) (by omega) (by omega) (by omega) (by omega)
  have hroot := H.izx 0 0 0 le_rfl (by omega) (by omega)
  have hx0 := H.xzero 0 (by omega)
  have hx1 := H.xzero 1 (by omega)
  have hdiag : H.x (b+2) (b+2) + ∑ j ∈ range (b+2), (H.x j j-H.x (j+1) j) =
      H.x 1 1 - H.x 1 0 + ∑ u ∈ Ico 2 (b+3), diagonal H.x u := by
    rw [sum_sub_distrib]
    have h₁ : (∑ j ∈ range (b+2), H.x (j+1) (j+1)) =
        (∑ j ∈ range (b+2), H.x j j) + H.x (b+2) (b+2) := by
      have h := sum_range_succ' (fun j => H.x j j) (b+2)
      rw [sum_range_succ, hx0, add_zero] at h
      linarith
    have hsum : (∑ u ∈ Ico 2 (b+3), diagonal H.x u) =
        ∑ j ∈ Ico 1 (b+2), (H.x (j+1) (j+1)-H.x (j+1) j) := by
      simpa [diagonal, Nat.add_comm 1, show b+2+1 = b+3 by omega] using (sum_Ico_add (diagonal H.x) 1 (b+2) 1).symm
    have hsplit := sum_eq_sum_Ico_succ_bot (f := fun j => H.x (j+1) (j+1)-H.x (j+1) j)
      (show 0 < b+2 by omega)
    rw [Nat.Ico_zero_eq_range, sum_sub_distrib] at hsplit
    rw [hsum]
    calc
      _ = (∑ j ∈ range (b+2), H.x (j+1) (j+1)) -
          ∑ j ∈ range (b+2), H.x (j+1) j := by linarith only [h₁]
      _ = _ := by simpa only [zero_add] using hsplit
  rw [hdiag] at hB
  change _ at hG
  have hg' : -H.x 1 1 + (H.x 2 2-H.x 2 3) +
      (beta (b+1)*H.x (b+1) (b+2)+(1-beta (b+1))*H.x b (b+2)) +
      ∑ j ∈ Ico 3 (b+2), geom H.x j ≤ H.g 1 1 0 := by
    norm_num [beta, geom, sum_Ico_succ_top] at hG ⊢
    have esum : ∀ j ∈ Ico 3 (b+2), j-2+1 = j-1 := by
      intro j hj
      have := (mem_Ico.mp hj).1
      omega
    rw [hx1, zero_sub] at hG
    convert hG using 2
    apply sum_congr rfl
    intro j hj
    rw [esum j hj]
  rw [← row_sum_identity H.x b hb]
  simp only [zero_add] at hroot
  linarith

/-- Normalize the centered entropy by the number of files outside the conditioning set. -/
private noncomputable def normalized (H : Centered N K) (u f : ℕ) : ℝ :=
  H.x u f / ((N : ℝ)-f)

private theorem denorm (H : Centered N K) (u : ℕ) {f : ℕ} (hf : f < N) :
    ((N : ℝ)-f)*normalized H u f = H.x u f := by
  unfold normalized
  have h : (f : ℝ) < N := by exact_mod_cast hf
  field_simp [sub_ne_zero.mpr h.ne']

private theorem normalized_file (H : Centered N K) {u f : ℕ} (hu : u ≤ K) (hf : f+1 < N) :
    normalized H u f ≤ normalized H u (f+1) := by
  have hsec := secant_last (fun i => H.x u (N-i)) 0 (N-f) (by omega)
    (fun i hi => by
      have h := H.xww u (N-i-2) hu (by omega)
      simpa [show N-(i+2) = N-i-2 by omega, show N-i-2+2 = N-i by omega,
        show N-i-2+1 = N-(0+i+1) by omega, add_comm] using h)
  simp only [zero_add, Nat.sub_zero, H.xfull _ hu, zero_add,
    show N-(N-f) = f by omega, show N-(N-f-1) = f+1 by omega,
    Nat.cast_sub (show f ≤ N by omega)] at hsec
  have h₀ : (f : ℝ) < N := by exact_mod_cast (show f < N by omega)
  have h₁ : ((f+1 : ℕ) : ℝ) < N := by exact_mod_cast hf
  unfold normalized
  apply (div_le_div_iff₀ (sub_pos.mpr h₀) (sub_pos.mpr h₁)).2
  push_cast
  linarith

private theorem normalized_cache (H : Centered N K) {u f : ℕ} (hu : 1 ≤ u) (hk : u ≤ K)
    (hf : f < N) :
    ((u : ℝ)-1)/u * normalized H u f ≤ normalized H (u-1) f := by
  have h := secant_last (fun i => H.x i f) 0 u hu
    (fun i hi => by simpa using H.xzz i f (by omega) hf.le)
  simp only [zero_add, H.xzero f hf.le] at h
  have hd : 0 < (N : ℝ)-f := sub_pos.mpr (by exact_mod_cast hf)
  have hp : 0 < (u : ℝ) := by positivity
  unfold normalized
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hd.le
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hp).2
  linarith

noncomputable def rawCredit (N u : ℕ) : ℝ :=
  2*(N : ℝ)+1-(u : ℝ)*(u+1)+((u : ℝ)^2-2-(N : ℝ)*(u+2))*(1/2 : ℝ)^u

noncomputable def edge (N b : ℕ) : ℝ := beta (b+1)*((N : ℝ)-b-1)-1

noncomputable def delta (N b : ℕ) : ℝ :=
  2*(N : ℝ)-(b+2 : ℝ)*b-(b+2 : ℝ)*beta (b+1)

noncomputable def totalCredit (N b u : ℕ) : ℝ :=
  if u = b then rawCredit N (b-1)+(b : ℝ)*(-2+3*beta (b+1)) else rawCredit N u

noncomputable def credit (N b u : ℕ) : ℝ := (totalCredit N b u-delta N b)/u

noncomputable def negativeWeight (N b u : ℕ) : ℝ :=
  ((u : ℝ)-1)/u * credit N b (u-1)
    - (1-beta u)*((N : ℝ)-u) - beta (u+1)*((N : ℝ)-u-1)

theorem rawCredit_one (N : ℕ) : rawCredit N 1 = ((N : ℝ)-3)/2 := by
  norm_num [rawCredit]; ring

theorem totalCredit_end (N b : ℕ) (hb : 2 ≤ b) :
    totalCredit N b b + (b+1 : ℝ)*edge N b = delta N b := by
  simp only [totalCredit, ite_true, eq_self, rawCredit, edge, delta, beta,
    show b+1-2 = b-1 by omega, Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_one]
  ring

private theorem totalCredit_step (N b u : ℕ) (hu : 2 ≤ u) (hub : u ≤ b) :
    totalCredit N b u = totalCredit N b (u-1) + (u : ℝ) *
      (access b u*((N : ℝ)-u-2)-(1-beta u)*((N : ℝ)-u)-beta (u+1)*((N : ℝ)-u-1)) := by
  have hprev : u-1 ≠ b := by omega
  simp only [totalCredit, ite_eq_right hprev]
  rcases hub.eq_or_lt with rfl | hl
  · simp only [ite_true, eq_self, access, beta_succ hu]
    ring
  · simp only [ite_eq_right hl.ne, access, beta_succ hu, beta_succ (show 2 ≤ u+1 by omega)]
    simp only [rawCredit, beta, Nat.cast_sub (show 1 ≤ u by omega), Nat.cast_one]
    have e₃ : u-1 = u-2+1 := by omega
    have ep₁ : (1/2 : ℝ)^(u-1) = (1/2)^(u-2)*(1/2) := by rw [e₃, pow_succ]
    have ep₂ : (1/2 : ℝ)^u = (1/2)^(u-2)*(1/2)^2 := by
      calc
        _ = (1/2 : ℝ) ^ (u-2+2) := by congr 1; omega
        _ = _ := pow_add ..
    rw [ep₁, ep₂]
    ring

private theorem credit_step (N b u : ℕ) (hu : 2 ≤ u) (hub : u ≤ b) :
    credit N b u = access b u*((N : ℝ)-u-2) + negativeWeight N b u := by
  simp only [credit, negativeWeight, totalCredit_step N b u hu hub,
    Nat.cast_sub (show 1 ≤ u by omega), Nat.cast_one]
  have h₁ : (u : ℝ) ≠ 0 := by positivity
  have h₂ : (u : ℝ)-1 ≠ 0 := by
    have h : (2 : ℝ) ≤ u := by exact_mod_cast hu
    linarith
  field_simp
  ring

private theorem credit_end (N b : ℕ) (hb : 2 ≤ b) :
    (b : ℝ)/(b+1) * credit N b b + edge N b = 0 := by
  have h := totalCredit_end N b hb
  unfold credit
  have hb₀ : (b : ℝ) ≠ 0 := by positivity
  have hb₁ : (b : ℝ)+1 ≠ 0 := by positivity
  field_simp
  linarith

/-- Sign conditions for the explicit Shannon dual, isolated from the entropy argument. -/
structure CreditSigns (N b : ℕ) : Prop where
  delta_nonneg : 0 ≤ delta N b
  edge_nonpos : edge N b ≤ 0
  credit_nonneg : ∀ u, 1 ≤ u → u ≤ b → 0 ≤ credit N b u
  weight_nonpos : ∀ u, 2 ≤ u → u ≤ b → negativeWeight N b u ≤ 0

private theorem row_credit {b : ℕ} (H : Centered N (b+2)) (hN : b+2 < N)
    (S : CreditSigns N b) {u : ℕ} (hu : 2 ≤ u) (hub : u ≤ b) :
    credit N b u * normalized H u (u+2) ≤ row H.x b u +
      credit N b (u-1)*normalized H (u-1) (u+1) := by
  have hc := mul_le_mul_of_nonneg_left (normalized_cache H (u := u) (f := u+1)
    (by omega) (by omega) (by omega)) (S.credit_nonneg (u-1) (by omega) (by omega))
  have hm := mul_le_mul_of_nonneg_left (normalized_file H (u := u) (f := u)
    (by omega) (by omega)) (mul_nonneg (sub_nonneg.mpr (beta_le_one u))
      (show 0 ≤ (N : ℝ)-u from sub_nonneg.mpr (by exact_mod_cast (show u ≤ N by omega))))
  have hm' := mul_le_mul_of_nonneg_left (normalized_file H (u := u) (f := u+1)
    (by omega) (by omega)) (neg_nonneg.mpr (S.weight_nonpos u hu hub))
  have hw := H.xww u (u-1) (by omega) (by omega)
  rw [show u-1+2 = u+1 by omega, show u-1+1 = u by omega] at hw
  rw [row, ← denorm H u (show u < N by omega),
    ← denorm H u (show u+1 < N by omega), ← denorm H u (show u+2 < N by omega)] at *
  rw [credit_step N b u hu hub]
  simp only [negativeWeight, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at *
  nlinarith only [hc, hm, hm', hw]

theorem Centered.closedForm {b : ℕ} (H : Centered N (b+2)) (hb : 2 ≤ b)
    (hN : b+2 < N) (S : CreditSigns N b) :
    0 ≤ H.g 0 0 0 + ((b+2 : ℝ)*b+(b+2 : ℝ)*beta (b+1))/(2*N)*H.x 1 0 := by
  let y := normalized H
  have hrows := H.rows hb hN.le
  have hstart : delta N b*y 1 0 + credit N b 1*y 1 3 ≤ H.x 1 3/2 := by
    have h := (normalized_file H (u := 1) (f := 0) (by omega) (by omega)).trans
      ((normalized_file H (u := 1) (f := 1) (by omega) (by omega)).trans
        (normalized_file H (u := 1) (f := 2) (by omega) (by omega)))
    have hc := mul_le_mul_of_nonneg_left h S.delta_nonneg
    have hx := denorm H 1 (show 3 < N by omega)
    have hc' : credit N b 1 = ((N : ℝ)-3)/2-delta N b := by
      simp [credit, totalCredit, show 1 ≠ b by omega, rawCredit_one]
    rw [hc']
    change _ + _ ≤ _
    norm_num at hx
    change _ ≤ delta N b * normalized H 1 3 at hc
    dsimp [y]
    linarith only [hc, hx]
  have hwalk : ∀ t, 1 ≤ t → t ≤ b →
      delta N b*y 1 0 + credit N b t*y t (t+2) ≤
        H.x 1 3/2 + ∑ u ∈ Ico 2 (t+1), row H.x b u := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; simpa using hstart
    | succ t ht ih =>
      intro htb
      have h := ih (by omega)
      have step := row_credit H hN S (show 2 ≤ t+1 by omega) htb
      rw [show t+1-1 = t by omega] at step
      rw [sum_Ico_succ_top (show 2 ≤ t+1 by omega)]
      change _ + credit N b (t+1)*normalized H (t+1) (t+1+2) ≤ _
      dsimp [y] at h
      linarith
  have htop : 0 ≤ diagonal H.x (b+2) := by
    have hm := normalized_file H (u := b+2) (f := b+1) le_rfl (by omega)
    have hs : normalized H (b+2) (b+1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (H.xall _ (by omega))
        (sub_nonneg.mpr (by exact_mod_cast (show b+1 ≤ N by omega)))
    have hd₁ := denorm H (b+2) hN
    have hd₂ := denorm H (b+2) (show b+1 < N by omega)
    have hn : 0 ≤ (N : ℝ)-(b+2) := sub_nonneg.mpr (by exact_mod_cast hN.le)
    have h := mul_le_mul_of_nonneg_left hm hn
    unfold diagonal
    rw [show b+2-1 = b+1 by omega]
    push_cast at hd₁ hd₂ h
    linarith only [h, hs, hd₁, hd₂]
  have hlast : 0 ≤ ((1+beta (b+1))*H.x (b+1) (b+1)-H.x (b+1) b) +
      credit N b b*y b (b+2) := by
    have hc := mul_le_mul_of_nonneg_left
      (normalized_cache H (u := b+1) (f := b+2) (by omega) (by omega) hN)
      (S.credit_nonneg b (by omega) le_rfl)
    have hm := normalized_file H (u := b+1) (f := b) (by omega) (by omega)
    have hm' := mul_le_mul_of_nonneg_left
      (normalized_file H (u := b+1) (f := b+1) (by omega) (by omega))
      (neg_nonneg.mpr S.edge_nonpos)
    have hd₁ := denorm H (b+1) (show b+1 < N by omega)
    have hd₂ := denorm H (b+1) (show b < N by omega)
    have he := credit_end N b hb
    have h := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ (N : ℝ)-b from sub_nonneg.mpr (by exact_mod_cast (show b ≤ N by omega)))
    have hsub : ((b+1 : ℕ) : ℝ)-1 = b := by push_cast; ring
    rw [hsub, show b+1-1 = b by omega] at hc
    push_cast at hc hm' hd₁
    dsimp [y]
    rw [← hd₁, ← hd₂]
    have he' : ((b : ℝ)/(b+1)*credit N b b)*normalized H (b+1) (b+2) =
        (-edge N b)*normalized H (b+1) (b+2) := by rw [show (b : ℝ)/(b+1)*credit N b b = -edge N b by linarith]
    rw [← mul_assoc, mul_comm (credit N b b) _, he'] at hc
    simp only [show b+1+1 = b+2 by omega] at hm'
    unfold edge at *
    nlinarith only [hc, h, hm']
  have h := hwalk b (by omega) le_rfl
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h₁ : delta N b*y 1 0 ≤ 2*(H.g 0 0 0 + H.x 1 0) := by linarith
  apply nonneg_of_mul_nonneg_left _ (show 0 < 2*(N : ℝ) by positivity)
  unfold y normalized at h₁
  simp only [Nat.cast_zero, sub_zero] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ hN₀.le
  field_simp [hN₀.ne'] at h₂ ⊢
  unfold delta at h₂
  linarith only [h₂]

end InfoTheory.PaperProofs.CodedCachingAnalyticT1
