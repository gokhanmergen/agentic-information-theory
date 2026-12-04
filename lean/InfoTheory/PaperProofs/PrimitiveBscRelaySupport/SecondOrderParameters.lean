import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.SecondOrderBounds
import InfoTheory.Known.Certificates.OrbitalCodesCapacity

/-! A single explicit cutoff for the changing relay radius and block length. -/

open InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Known.Certificates.OrbitalCodesCapacity (one_sub_binaryEntropy_pos)

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

private theorem primitiveCodeSize_bounds_of_one_le {n : ℕ} {R : ℝ}
    (hnR : (1:ℝ) ≤ (n:ℝ)*R) :
    (2:ℝ)^((n:ℝ)*R)/2 ≤ primitiveCodeSize n R ∧
      (primitiveCodeSize n R:ℝ) ≤ (2:ℝ)^((n:ℝ)*R) := by
  let v := (2:ℝ)^((n:ℝ)*R)
  have hv : 2 ≤ v := by
    simpa [v] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hnR
  have hvf : (1:ℕ) ≤ ⌊v⌋₊ := Nat.le_floor (by simp only [Nat.cast_one]; linarith)
  change v/2 ≤ ((max 1 ⌊v⌋₊ : ℕ):ℝ) ∧ ((max 1 ⌊v⌋₊ : ℕ):ℝ) ≤ v
  rw [max_eq_right hvf]
  exact ⟨by linarith [Nat.lt_floor_add_one v], Nat.floor_le (by linarith)⟩

private noncomputable def coefficientMax (cs : List ℝ) : ℝ :=
  cs.foldr max 4

private theorem four_le_coefficientMax (cs : List ℝ) : 4 ≤ coefficientMax cs := by
  induction cs with
  | nil => exact le_rfl
  | cons x cs ih => exact ih.trans (le_max_right x _)

private theorem le_coefficientMax_of_mem {cs : List ℝ} {d : ℝ} (hd : d ∈ cs) :
    d ≤ coefficientMax cs := by
  induction cs with
  | nil => simp at hd
  | cons x cs ih =>
    rcases List.mem_cons.mp hd with h | h
    · exact h ▸ le_max_left x (coefficientMax cs)
    · exact (ih h).trans (le_max_right x _)

private theorem log2_le_log2_of_pos {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_pos one_lt_two).le

private theorem log2_reciprocal_le {ε : ℝ} (hε : 0 < ε) :
    log2 (1/ε) ≤ (Real.log 2)⁻¹/ε := by
  unfold log2
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hε)
  calc
    _ ≤ (1/ε)/Real.log 2 := div_le_div_of_nonneg_right (by linarith) (Real.log_pos one_lt_two).le
    _ = _ := by ring

private theorem log2_div_pow_le {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) (k : ℕ) :
    log2 (A/ε^k) ≤ log2 A + (k:ℝ)*((Real.log 2)⁻¹/ε) := by
  have h : log2 (A/ε^k) = log2 A + (k:ℝ)*log2 (1/ε) := by
    unfold log2
    rw [Real.log_div hA.ne' (pow_ne_zero _ hε.ne'),Real.log_pow,
      Real.log_div one_ne_zero hε.ne',Real.log_one]
    ring
  rw [h]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (log2_reciprocal_le hε) (Nat.cast_nonneg k))

private theorem natCeil_bounds {x : ℝ} (hx : 0 ≤ x) :
    x ≤ (⌈x⌉₊:ℝ) ∧ (⌈x⌉₊:ℝ) ≤ x+1 :=
  ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one hx).le⟩

private theorem binaryEntropy_positive_interior {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    0 < binaryEntropy p := by
  rw [binaryEntropy_eq_binEntropy_div hp.le hp'.le]
  exact div_pos (Real.binEntropy_pos hp hp') (Real.log_pos one_lt_two)

set_option maxHeartbeats 3000000 in
/-- Theorem 3. A finite block with an explicitly chosen radius gives the
quantitative small-budget operational capacity lower bound. -/
theorem primitiveBscRelay_second_order {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (kim : BscBlockKimBound hp hp') :
    ∃ A > 0, ∃ r₀ ∈ Set.Ioo (0:ℝ) 1, ∀ r ∈ Set.Ioo (0:ℝ) r₀,
      1-binaryEntropy p+r-A*r/Real.sqrt (log2 (1/r)) ≤
        primitiveBscRelayCapacity p p hp.le (by linarith) hp.le (by linarith) r := by
  let q := 1-p
  let l := Real.log 2
  let c := log2 (q/p)
  let R := 1-binaryEntropy p
  let j := p^2/(p^2+q^2)
  let m := (p+j)/2
  let ρ₀ := (1-m)*p^2/(m*q^2)
  let ρ := (1+ρ₀)/2
  let G := ρ*m*q^2-(1-m)*p^2
  let D := 4/(p*q*l*c^2)
  let N := max 1 (2*secondOrderResolvabilityCoefficient p ρ)
  let B := 4/(c*l)
  let L := D+1+13
  let F := l⁻¹+log2 (3*N)+8*l⁻¹+c*(B+1)
  let F' := log2 (3*L*N)+10*l⁻¹
  let coeffs := [2/(c*(p-m)),2*(B+2)/(p-m),c*(B+2),4*(B+1)/(c*p*q),
    p^2/G,R⁻¹,(binaryEntropy p)⁻¹,L,F,F']
  let M₀ := coefficientMax coeffs
  let ε₀ := M₀⁻¹
  let δ₀ := ε₀^2
  let C₄ := (2*N)*D+1
  let C := primitiveBscRelayCapacity p p hp.le (by linarith) hp.le (by linarith)
  have hq : 0 < q := by dsimp [q]; linarith
  have hp₁ : p < 1 := by linarith
  have hl : 0 < l := Real.log_pos one_lt_two
  have hc : 0 < c := positive_log_odds hp hp'
  have hR : 0 < R := one_sub_binaryEntropy_pos hp hp'
  have hhp : 0 < binaryEntropy p := binaryEntropy_positive_interior hp hp₁
  have hj : 0 < j := by unfold j; positivity
  have hj' : j < p := by
    apply (div_lt_iff₀ (by positivity : 0 < p^2+q^2)).mpr
    have hh : 0 < p*q*(1-2*p) := by
      exact mul_pos (mul_pos hp hq) (by linarith)
    unfold q at hh ⊢
    nlinarith only [hh]
  have hm : 0 < m := by unfold m; positivity
  have hm' : m < p := by unfold m; linarith only [hj']
  have hρ₀ : 0 ≤ ρ₀ := by
    unfold ρ₀
    exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg p)) (by positivity)
  have hρ₀' : ρ₀ < 1 := by
    apply (div_lt_one (by positivity : 0 < m*q^2)).mpr
    have hmj : j < m := by unfold m; linarith only [hj']
    have hh := (div_lt_iff₀ (by positivity : 0 < p^2+q^2)).mp hmj
    nlinarith only [hh]
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hρ' : ρ < 1 := by unfold ρ; linarith only [hρ₀']
  have hG : 0 < G := by
    have hh : ρ₀ < ρ := by unfold ρ; linarith only [hρ₀']
    have hh' := (div_lt_iff₀ (by positivity : 0 < m*q^2)).mp hh
    unfold G
    nlinarith only [hh']
  have hD : 0 < D := by unfold D; positivity
  have hN : 1 ≤ N := le_max_left _ _
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hB : 0 < B := by unfold B; positivity
  have hL : 0 < L := by unfold L; positivity
  have hC₄ : 0 < C₄ := by unfold C₄; positivity
  have hM₀ : 4 ≤ M₀ := four_le_coefficientMax _
  have hMpos : 0 < M₀ := (by norm_num : (0:ℝ) < 4).trans_le hM₀
  have hε₀ : 0 < ε₀ := inv_pos.mpr hMpos
  have hδ₀ : 0 < δ₀ := sq_pos_of_pos hε₀
  have rate_line (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ δ₀) (r : ℝ) (hr : 0 < r)
      (hr' : r ≤ (2:ℝ)^(-C₄/δ^2)) : R+(1-L*δ)*r ≤ C r := by
    let ε := Real.sqrt δ
    let n := ⌈N/ε^8⌉₊
    let K := ⌈B/ε⌉₊
    let t := p-δ/c
    let w₀ := ⌊(n:ℝ)*t⌋₊
    let w := w₀-K
    let M := primitiveCodeSize n (R+δ)
    have hε : 0 < ε := Real.sqrt_pos.mpr hδ
    have hsq : ε^2 = δ := Real.sq_sqrt hδ.le
    have hε' : ε ≤ ε₀ := by
      exact (Real.sqrt_le_iff).mpr ⟨hε₀.le,hδ'⟩
    have hMe : M₀*ε ≤ 1 := by
      exact (mul_le_mul_of_nonneg_left hε' hMpos.le).trans_eq (mul_inv_cancel₀ hMpos.ne')
    have hε₄ : ε ≤ 1/4 := by
      have := (mul_le_mul_of_nonneg_right hM₀ hε.le).trans hMe
      linarith
    have hε1 : ε ≤ 1 := hε₄.trans (by norm_num)
    have hpow {k m : ℕ} (hk : k ≤ m) : ε^m ≤ ε^k :=
      pow_le_pow_of_le_one hε.le hε1 hk
    have hδe : δ ≤ ε := by
      rw [← hsq]
      simpa using hpow (show 1 ≤ 2 by norm_num)
    have hδ₄ : δ ≤ 1/4 := hδe.trans hε₄
    have hcoeff {x : ℝ} (hx : x ∈ coeffs) : x*ε ≤ 1 :=
      (mul_le_mul_of_nonneg_right (le_coefficientMax_of_mem hx) hε.le).trans hMe
    have hcoefδ : L*δ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hδe hL.le).trans (hcoeff (by simp [coeffs]))
    have ht0 : δ/c ≤ (p-m)/2 := by
      have h := hcoeff (x := 2/(c*(p-m))) (by simp [coeffs])
      rw [div_mul_eq_mul_div] at h
      have hh := (div_le_one (by positivity : 0 < c*(p-m))).mp h
      apply (div_le_iff₀ hc).mpr
      nlinarith only [hh,hδe]
    have htm : m ≤ t := by dsimp [t]; linarith only [ht0,hm']
    have ht : 0 < t := hm.trans_le htm
    have ht' : t < p := by dsimp [t]; linarith only [div_pos hδ hc]
    have htδ : δ = c*(p-t) := by unfold t; field_simp [hc.ne']; ring
    obtain ⟨hnlo,hnhi⟩ := natCeil_bounds (show 0 ≤ N/ε^8 by positivity)
    obtain ⟨hKlo,hKhi⟩ := natCeil_bounds (show 0 ≤ B/ε by positivity)
    have hn : 0 < n := Nat.cast_pos.mp ((div_pos hN₀ (by positivity)).trans_le hnlo)
    have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have hnE : N ≤ (n:ℝ)*ε^8 := (div_le_iff₀ (by positivity)).mp hnlo
    have hε8 : ε^8 ≤ 1 := by simpa using hpow (show 0 ≤ 8 by norm_num)
    have hinv : (n:ℝ)⁻¹ ≤ ε^8 := by
      rw [← one_div]
      exact (div_le_iff₀ hn₀).mpr (by rw [mul_comm]; exact hN.trans hnE)
    have hne : (n:ℝ)⁻¹ ≤ ε := hinv.trans (by simpa using hpow (show 1 ≤ 8 by norm_num))
    have hnd : (n:ℝ)⁻¹ ≤ δ^2 := by
      rw [← hsq,← pow_mul]
      exact hinv.trans (hpow (show 4 ≤ 8 by norm_num))
    have hnplus : (n:ℝ)+1 ≤ (3*N)/ε^8 := by
      have hh : 1 ≤ N/ε^8 := (le_div_iff₀ (by positivity)).mpr (by simpa using hε8.trans hN)
      rw [mul_div_assoc]
      linarith only [hnhi,hh]
    have hnup : (n:ℝ)*δ^4 ≤ 2*N := by
      rw [← hsq,← pow_mul]
      have hh : (n:ℝ) ≤ 2*(N/ε^8) := by
        have hk : 1 ≤ N/ε^8 := (le_div_iff₀ (by positivity)).mpr (by simpa using hε8.trans hN)
        linarith only [hnhi,hk]
      convert (le_div_iff₀ (by positivity : 0 < ε^8)).mp (by simpa [mul_div_assoc] using hh :
        (n:ℝ) ≤ 2*N/ε^8) using 1
    have hKε : (K:ℝ)+1 ≤ (B+2)/ε := by
      rw [add_div]
      have hh : (2:ℝ) ≤ 2/ε := (le_div_iff₀ hε).mpr (by linarith only [hε1])
      linarith only [hKhi,hh]
    have hKε' : (K:ℝ) ≤ (B+1)/ε := by
      rw [add_div]
      have hh : (1:ℝ) ≤ 1/ε := (le_div_iff₀ hε).mpr (by simpa using hε1)
      linarith only [hKhi,hh]
    have hKover : ((K:ℝ)+1)/(n:ℝ) ≤ (B+2)*ε^7 := by
      have hpos : 0 ≤ (B+2)/ε := by positivity
      calc
        _ ≤ ((B+2)/ε)*ε^8 := by
          rw [div_eq_mul_inv]
          exact mul_le_mul hKε hinv (inv_nonneg.mpr hn₀.le) hpos
        _ = _ := by field_simp [hε.ne']
    have hgrade : ((K:ℝ)+1)/(n:ℝ) ≤ δ/c := by
      have hh := hcoeff (x := c*(B+2)) (by simp [coeffs])
      have hm' := mul_le_mul_of_nonneg_right hh (sq_nonneg ε)
      have he : (B+2)*ε^7 ≤ (B+2)*ε^3 :=
        mul_le_mul_of_nonneg_left (hpow (show 3 ≤ 7 by norm_num)) (by positivity)
      apply (le_div_iff₀ hc).mpr
      have hel := mul_le_mul_of_nonneg_right (hKover.trans he) hc.le
      nlinarith only [hm',hel,hsq]
    have hgrade' : ((K:ℝ)+1)/(n:ℝ) ≤ (p-m)/2 := by
      have hh := hcoeff (x := 2*(B+2)/(p-m)) (by simp [coeffs])
      rw [div_mul_eq_mul_div] at hh
      have hl := (div_le_one (sub_pos.mpr hm')).mp hh
      have he : (B+2)*ε^7 ≤ (B+2)*ε :=
        mul_le_mul_of_nonneg_left (by simpa using hpow (show 1 ≤ 7 by norm_num)) (by positivity)
      linarith only [hKover.trans he,hl]
    have hw₀ : (w₀:ℝ) ≤ (n:ℝ)*t := Nat.floor_le (mul_nonneg hn₀.le ht.le)
    have hw₁ : (n:ℝ)*t < (w₀:ℝ)+1 := Nat.lt_floor_add_one _
    have hshiftSize : (K:ℝ)+1 ≤ (n:ℝ)*t := by
      have hh := (div_le_iff₀ hn₀).mp hgrade'
      have hinner : (p-m)/2 ≤ t := by
        change (p-m)/2 ≤ p-δ/c
        linarith only [ht0,hm.le]
      exact hh.trans ((mul_le_mul_of_nonneg_right hinner hn₀.le).trans_eq (mul_comm _ _))
    have hKle : K+1 ≤ w₀ := Nat.le_floor (by exact_mod_cast hshiftSize)
    have hw : 0 < w := by dsimp [w]; omega
    have hw' : w < n := by
      have hh : (w₀:ℝ) < n := hw₀.trans_lt (by simpa using (mul_lt_mul_of_pos_left (ht'.trans hp₁) hn₀))
      exact (Nat.sub_le _ _).trans_lt (Nat.cast_lt.mp hh)
    have hwa : (w:ℝ)+K ≤ (n:ℝ)*(p-δ/c) := by
      unfold w
      rw [Nat.cast_sub (by omega)]
      linarith only [hw₀]
    have hwq : p-(w:ℝ)/n ≤ 2*δ/c := by
      have hh := (div_le_iff₀ hn₀).mp hgrade
      have hcast : (w:ℝ) = (w₀:ℝ)-K := Nat.cast_sub (by omega)
      have ht' : (n:ℝ)*t = (n:ℝ)*p-(n:ℝ)*(δ/c) := by unfold t; ring
      rw [mul_div_assoc]
      apply (sub_le_iff_le_add).mpr
      have haux : p-2*(δ/c) ≤ (w:ℝ)/n := (le_div_iff₀ hn₀).mpr (by
        nlinarith only [hh,hw₁,hcast,ht'])
      linarith only [haux]
    have hwle : (w:ℝ)/n ≤ p := by
      apply (div_le_iff₀ hn₀).mpr
      exact (le_of_add_le_of_nonneg_left hwa (Nat.cast_nonneg K)).trans
        ((mul_le_mul_of_nonneg_left (by linarith only [div_pos hδ hc]) hn₀.le).trans_eq (mul_comm _ _))
    have hdiv : binaryRelativeEntropy ((w:ℝ)/n) p ≤ D*δ^2 := by
      refine (binaryRelativeEntropy_le_quadratic hp hp₁
        (div_pos (Nat.cast_pos.mpr hw) hn₀) (hwle.trans_lt hp₁)).trans ?_
      have hsq' := pow_le_pow_left₀ (sub_nonneg.mpr hwle) hwq 2
      refine (div_le_div_of_nonneg_right hsq' (by positivity : 0 ≤ p*(1-p)*Real.log 2)).trans_eq ?_
      unfold D q l
      field_simp [hc.ne',hp.ne',show 1-p ≠ 0 from hq.ne',show Real.log 2 ≠ 0 from hl.ne']
      ring
    have hRδ : R+δ ≤ 1 := by
      have h := hcoeff (x := (binaryEntropy p)⁻¹) (by simp [coeffs])
      have h' := (div_le_one hhp).mp (by simpa only [div_eq_inv_mul] using h)
      dsimp only [R]
      linarith only [hδe,h']
    have hM : (2:ℝ)^((n:ℝ)*(R+δ))/2 ≤ M ∧ (M:ℝ) ≤ (2:ℝ)^((n:ℝ)*(R+δ)) := by
      apply primitiveCodeSize_bounds_of_one_le
      have h := hcoeff (x := R⁻¹) (by simp [coeffs])
      have h' := (div_le_one hR).mp (by simpa only [div_eq_inv_mul] using h)
      have h'' := (div_le_iff₀ hn₀).mp (show 1/(n:ℝ) ≤ R by simpa [one_div] using hne.trans h')
      linarith only [h'',mul_nonneg hn₀.le hδ.le]
    have hratio : ((n:ℝ)-w₀)*p^2 ≤ ρ*((w₀:ℝ)+1)*(1-p)^2 := by
      have hh := hcoeff (x := p^2/G) (by simp [coeffs])
      rw [div_mul_eq_mul_div] at hh
      have hh' := (div_le_iff₀ hG).mp hh
      have hg : p^2 ≤ (n:ℝ)*G := by
        have hl := mul_le_mul_of_nonneg_left hne (sq_nonneg p)
        have hr := (div_le_iff₀ hn₀).mp
          (show p^2/(n:ℝ) ≤ G by simpa only [div_eq_mul_inv,one_mul] using hl.trans hh')
        simpa [mul_comm] using hr
      calc
        _ ≤ ((n:ℝ)*(1-m)+1)*p^2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          linarith only [hw₁,mul_le_mul_of_nonneg_left htm hn₀.le]
        _ ≤ (n:ℝ)*ρ*m*q^2 := by
          change p^2 ≤ (n:ℝ)*(ρ*m*q^2-(1-m)*p^2) at hg
          nlinarith only [hg]
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left htm hn₀.le).trans hw₁.le) (mul_nonneg hρ (sq_nonneg q))
          convert h using 1 <;> ring
    have hshift : (K:ℝ)*(2*δ/(c*p*q)) ≤ 1/2 := by
      have hh := hcoeff (x := 4*(B+1)/(c*p*q)) (by simp [coeffs])
      have hb : 0 < c*p*q := by positivity
      rw [div_mul_eq_mul_div] at hh
      have hh' := (div_le_iff₀ hb).mp hh
      have he : (B+1)/ε*(2*δ/(c*p*q)) = 2*(B+1)*ε/(c*p*q) := by
        rw [← hsq]
        field_simp [hε.ne',hc.ne',hp.ne',hq.ne']
      refine (mul_le_mul_of_nonneg_right hKε' (div_nonneg (by positivity) hb.le)).trans ?_
      rw [he]
      exact (div_le_iff₀ hb).mpr (by linarith only [hh'])
    have hhalf : bernoulliWeight p n w₀/2 ≤ bscHitMass p n w :=
      bscHitMass_ge_half_threshold_weight hp hp' ht' htδ hn (by omega) hw₀ hw₁ hgrade hshift
    have hKL : bscCodebookMeanOutputKL hp hp' n M / ((n:ℝ)*bscHitMass p n w) ≤ δ^2 := by
      apply bscCodebookMeanOutputKL_le_second_order hp hp' ht.le ht' htδ
        (hδ₄.trans (by norm_num)) hρ hρ' hn hM.1 hw₀ hw₁ hratio hhalf
      rw [← hsq,← pow_mul]
      exact (le_max_right _ _).trans hnE
    have hη : (2:ℝ)^(-c*(K:ℝ)) ≤ δ^2 := by
      have hlead : 4*log2 (1/ε) ≤ c*(K:ℝ) := by
        refine (mul_le_mul_of_nonneg_left (log2_reciprocal_le hε) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
        have hh := mul_le_mul_of_nonneg_left hKlo hc.le
        have he : c*(B/ε) = 4*(l⁻¹/ε) := by
          dsimp only [B]
          field_simp [hc.ne',hε.ne',hl.ne']
        rwa [he] at hh
      apply (Real.log_le_log_iff (by positivity) (sq_pos_of_pos hδ)).mp
      rw [← hsq,Real.log_rpow (by norm_num),Real.log_pow,Real.log_pow]
      unfold log2 at hlead
      rw [Real.log_div one_ne_zero hε.ne',Real.log_one,zero_sub] at hlead
      have hh := (div_le_iff₀ hl).mp (show 4*(-Real.log ε)/l ≤ c*(K:ℝ) by
        simpa only [mul_div_assoc] using hlead)
      dsimp only [l] at hh
      norm_num at ⊢
      linarith only [hh]
    have hnUpper : (n:ℝ)+1 ≤ 3*N/ε^8 := by
      have he : (1:ℝ) ≤ N/ε^8 := (le_div_iff₀ (by positivity)).mpr (by simpa using hε8.trans hN)
      rw [mul_div_assoc]
      linarith only [he,hnhi]
    have hlogN : log2 ((n:ℝ)+1) ≤ log2 (3*N)+8*(l⁻¹/ε) :=
      (log2_le_log2_of_pos (by positivity) hnUpper).trans (by
        simpa using log2_div_pow_le hε (show 0 < 3*N by positivity) 8)
    have hlogN₀ : 0 ≤ log2 (3*N) :=
      div_nonneg (Real.log_nonneg (by linarith only [hN])) hl.le
    have hF : 0 ≤ F := by unfold F; positivity
    have hlogSize : (l⁻¹+log2 ((n:ℝ)+1)+c*(K:ℝ))/(n:ℝ) ≤ δ^2 := by
      have hleft : l⁻¹+log2 ((n:ℝ)+1)+c*(K:ℝ) ≤ F/ε := by
        have hK' := mul_le_mul_of_nonneg_left hKε' hc.le
        have hl' : l⁻¹+log2 (3*N) ≤ (l⁻¹+log2 (3*N))/ε :=
          (le_div_iff₀ hε).mpr (mul_le_of_le_one_right (by positivity) hε1)
        unfold F
        have he : (l⁻¹ + log2 (3*N) + 8*l⁻¹ + c*(B+1))/ε =
          (l⁻¹+log2 (3*N))/ε + 8*(l⁻¹/ε) + c*((B+1)/ε) := by ring
        rw [he]
        linarith only [hK',hl',hlogN]
      have hh := hcoeff (x := F) (by simp [coeffs])
      calc
        _ ≤ (F/ε)*ε^8 := by
          rw [div_eq_mul_inv]
          exact mul_le_mul hleft hinv (inv_nonneg.mpr hn₀.le) (div_nonneg hF hε.le)
        _ = (F*ε)*ε^6 := by field_simp [hε.ne']
        _ ≤ δ^2 := by
          rw [← hsq,← pow_mul]
          exact (mul_le_of_le_one_left (pow_nonneg hε.le _) hh).trans
            (hpow (show 4 ≤ 6 by norm_num))
    have hlogPipe : log2 (L*((n:ℝ)+1)/δ) ≤ 1/δ^2 := by
      have hleft : L*((n:ℝ)+1)/δ ≤ (3*L*N)/ε^10 := by
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnUpper hL.le) hδ.le).trans_eq ?_
        rw [← hsq]
        field_simp [hε.ne']
      have hlp : 0 ≤ log2 (3*L*N) :=
        div_nonneg (Real.log_nonneg (by
          have hh : 1 ≤ L := by unfold L; linarith only [hD]
          have hg := mul_le_mul hh hN (by norm_num) (by positivity)
          linarith only [hg])) hl.le
      have hh := hcoeff (x := F') (by simp [coeffs])
      calc
        _ ≤ log2 (3*L*N)+10*(l⁻¹/ε) := (log2_le_log2_of_pos (by positivity) hleft).trans
          (by simpa using log2_div_pow_le hε (show 0 < 3*L*N by positivity) 10)
        _ ≤ F'/ε := by
          unfold F'
          rw [add_div,mul_div_assoc]
          exact add_le_add ((le_div_iff₀ hε).mpr (mul_le_of_le_one_right hlp hε1)) le_rfl
        _ ≤ 1/δ^2 := by
          have hm : (F'*ε)/ε^2 ≤ 1/ε^2 :=
            div_le_div_of_nonneg_right hh (sq_nonneg ε)
          have he : F'/ε = (F'*ε)/ε^2 := by field_simp [hε.ne']
          rw [he]
          exact hm.trans (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hδ) (by
            rw [← hsq,← pow_mul]
            exact hpow (show 2 ≤ 4 by norm_num)))
    have hDδ : D*δ^2 ≤ 1 := by
      have ha : δ^2 ≤ δ := by
        have hδ₁ : δ ≤ 1 := hδ₄.trans (by norm_num)
        nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hδ₁)]
      have hb : D*δ ≤ L*δ := by unfold L; nlinarith only [hδ]
      exact ((mul_le_mul_of_nonneg_left ha hD.le).trans hb).trans hcoefδ
    have hflags := bscHitMass_second_order_flags hp hp' hδ hδ₄ hDδ hw hw' hdiv hlogSize hη
    have hnInv : (n:ℝ)⁻¹ ≤ δ^2 := by
      rw [← hsq,← pow_mul]
      exact hinv.trans (hpow (show 4 ≤ 8 by norm_num))
    have hscore := bsc_ensemble_quantitative_score hp hp' hδ hδ₄ (show 0 ≤ D+1 by positivity)
      hcoefδ hn hw' hwa hRδ hM.1 hM.2 hnInv hη hflags.1 hflags.2 hKL
    have hsl : 1-L*δ < 1 := by linarith only [mul_pos hL hδ]
    have hE : 0 < bscHitMass p n w*δ^2 := mul_pos (bscHitMass_pos hp hp₁ n w) (sq_pos_of_pos hδ)
    have hline := second_order_line_of_ensemble hp hp' kim hn hsl hE hscore
    have hfloor := secondOrder_pipe_floor hp hp' hδ hL hD.le hw hw' hdiv hnup hlogPipe
    have heq : bscHitMass p n w*δ^2/(1-(1-L*δ)) = bscHitMass p n w*δ/L := by
      rw [show 1-(1-L*δ) = L*δ by ring]
      field_simp [hδ.ne',hL.ne']
    apply hline r
    exact ⟨hr.le, (hr'.trans hfloor).trans_eq heq.symm⟩
  obtain ⟨hK,hr,hh⟩ := logarithmic_second_order_of_lines C R L C₄ δ₀ hL hC₄ hδ₀ rate_line
  exact ⟨L*Real.sqrt C₄,hK,(2:ℝ)^(-C₄/δ₀^2),hr,hh⟩

end InfoTheory.PaperProofs.PrimitiveBscRelay
