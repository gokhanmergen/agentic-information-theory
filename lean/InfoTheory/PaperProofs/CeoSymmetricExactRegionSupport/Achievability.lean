import InfoTheory.Known.Channels
import InfoTheory.PaperProofs.CeoSymmetricExactRegionSupport.BlockLaws

namespace InfoTheory.PaperProofs.CeoSymmetricExactRegion

open Finset Bridge Known.Operational
open InfoTheory.Problems.CeoProblemGeneral
open Known.Certificates.CeoProblemGeneral (ceoJoint uniform_bool_pmf)

noncomputable section

private def ceoBinary (p q : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hq : 0 ≤ q) (hq₁ : q ≤ 1) :
    ProbDist (Bool × Bool × Bool) :=
  ceoJoint ProbDist.uniform (bsc p hp hp₁) (bsc q hq hq₁)

private def noisyHamming (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) : Distortion Bool Bool where
  dist x y := p + (1 - 2 * p) * ceoBinHamming.dist x y
  nonneg x y := add_nonneg hp (mul_nonneg (by linarith) (ceoBinHamming.nonneg x y))

private theorem noisyHamming_expected (p r : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    expectedDist ((bsc r hr hr₁).joint ProbDist.uniform) (noisyHamming p hp hp') =
      p + (1 - 2 * p) * r := by
  unfold expectedDist
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, DMC.joint, uniform_bool_pmf, noisyHamming, bsc,
    ceoBinHamming, ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true]
  ring

private theorem mi_uniform_bsc (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    mutualInfo ((bsc r hr hr₁).joint ProbDist.uniform) = 1 - binaryEntropy r := by
  change (bsc r hr hr₁).mutualInfo ProbDist.uniform = _
  rw [Known.bsc_mutualInfo]
  have he : ((bsc r hr hr₁).joint ProbDist.uniform).snd = ProbDist.uniform :=
    probDist_eq_of_pmf fun x => (Known.bsc_joint_uniform_snd_pmf hr hr₁ x).trans (uniform_bool_pmf x).symm
  rw [he, Known.shannonEntropy_uniform, Fintype.card_bool]
  norm_num [log2, (Real.log_pos one_lt_two).ne']

private theorem pointToPoint_remote {p D R δ : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
    (hD : p ≤ D) (hD' : D ≤ 1 / 2) (hR : singleAgentRate p D < R) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N,
      let m := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
      ∃ (enc : (Fin n → Bool) → Fin m) (dec : Fin m → Fin n → Bool),
        ∑ y, (iidDist ProbDist.uniform n).pmf y *
          blockDist (noisyHamming p hp.le hp'.le) y (dec (enc y)) ≤ D + δ := by
  let r := (D - p) / (1 - 2 * p)
  have hd : 0 < 1 - 2 * p := by linarith
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hD) hd.le
  have hr₁ : r ≤ 1 := (div_le_one hd).mpr (by linarith)
  let Q := (bsc r hr hr₁).joint ProbDist.uniform
  have hf : Q.fst = ProbDist.uniform := by
    apply probDist_eq_of_pmf
    intro b
    change ∑ y, (ProbDist.uniform : ProbDist Bool).pmf b * (bsc r hr hr₁).trans b y = _
    rw [← mul_sum, (bsc r hr hr₁).sum_one, mul_one]
  have hI : mutualInfo Q < R := by
    unfold Q
    rw [mi_uniform_bsc]
    exact hR
  have hE : expectedDist Q (noisyHamming p hp.le hp'.le) = D := by
    unfold Q
    rw [noisyHamming_expected]
    dsimp only [r]
    rw [mul_div_cancel₀ _ hd.ne']
    ring
  obtain ⟨N, hN⟩ := rateDistortion_achievability_of_dist ProbDist.uniform
    (noisyHamming p hp.le hp'.le) Q hf hI hδ
  exact ⟨N, fun n hn => by simpa only [hE] using hN n hn⟩

private def reindexTriples (n : ℕ) :
    ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool × Bool) where
  toFun z i := (z.2.1 i, z.1 i, z.2.2 i)
  invFun z := (fun i => (z i).2.1, fun i => (z i).1, fun i => (z i).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem sensorLaw_map_coord {n : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (y : Fin n → Bool) (i : Fin n) :
    (sensorLaw p hp hp₁ y).map (fun x => x i) = bscRow p hp hp₁ (y i) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have h := congrArg ProbDist.fst
      (product_coord_joint (fun j => bscRow p hp hp₁ (y j)) (fun _ => ()) i)
    rw [fst_map_eq, joinLaw_fst] at h
    exact h

private theorem remoteDist_eq {n : ℕ} (p q : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (g : (Fin n → Bool) → Fin n → Bool) :
    (∑ z, (iidDist (ceoBinary p q hp (by linarith) hq hq₁) n).pmf z *
      blockDist ceoBinHamming (fun i => (z i).1) (g (fun i => (z i).2.1))) =
      ∑ y, (iidDist ProbDist.uniform n).pmf y * blockDist (noisyHamming p hp hp') y (g y) := by
  classical
  rw [← Fintype.sum_equiv (reindexTriples n) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  rw [Fintype.sum_prod_type]
  have hprod (x v : Fin n → Bool) :
      (iidDist (ceoBinary p q hp (by linarith) hq hq₁) n).pmf (reindexTriples n (y,x,v)) =
        (iidDist ProbDist.uniform n).pmf y *
        (sensorLaw p hp (by linarith) y).pmf x * (sensorLaw q hq hq₁ x).pmf v := by
    unfold iidDist ceoBinary ceoJoint reindexTriples sensorLaw piProdDist
    simp only [Equiv.coe_fn_mk, bscRow, prod_mul_distrib]
    congr 2
    apply prod_congr rfl
    intro i _
    simp [bsc, eq_comm]
  simp only [hprod]
  change (∑ x : Fin n → Bool, ∑ v : Fin n → Bool,
      (iidDist ProbDist.uniform n).pmf y * (sensorLaw p hp _ y).pmf x *
        (sensorLaw q hq hq₁ x).pmf v * blockDist ceoBinHamming x (g y)) = _
  have hv (x : Fin n → Bool) :
      (∑ v : Fin n → Bool, (sensorLaw q hq hq₁ x).pmf v * blockDist ceoBinHamming x (g y)) =
        blockDist ceoBinHamming x (g y) := by
    rw [← sum_mul, (sensorLaw q hq hq₁ x).sum_one, one_mul]
  have hfactor : (∑ x : Fin n → Bool, ∑ v : Fin n → Bool,
      (iidDist ProbDist.uniform n).pmf y * (sensorLaw p hp (by linarith) y).pmf x *
        (sensorLaw q hq hq₁ x).pmf v * blockDist ceoBinHamming x (g y)) =
      (iidDist ProbDist.uniform n).pmf y *
        (∑ x, (sensorLaw p hp (by linarith) y).pmf x *
          (∑ v, (sensorLaw q hq hq₁ x).pmf v * blockDist ceoBinHamming x (g y))) := by
    simp_rw [mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun v _ => by ring
  rw [hfactor]
  simp only [hv]
  congr 1
  unfold blockDist
  simp_rw [mul_left_comm _ (1 / (n : ℝ)), ← mul_sum]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_map_apply (sensorLaw p hp (by linarith) y) (fun x => x i)
    (fun b => ceoBinHamming.dist b (g y i)), sensorLaw_map_coord]
  rcases Bool.eq_false_or_eq_true (y i) with hy | hy <;>
    rcases Bool.eq_false_or_eq_true (g y i) with hg | hg <;>
    simp [hy,hg, bscRow, bsc, noisyHamming, ceoBinHamming] <;> ring

private theorem raw_swap (p q : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    {n : ℕ} (g : (Fin n → Bool) → Fin n → Bool) :
    (∑ z, (iidDist (ceoBinary p q hp hp₁ hq hq₁) n).pmf z *
      blockDist ceoBinHamming (fun i => (z i).1) (g (fun i => (z i).2.2))) =
    ∑ z, (iidDist (ceoBinary q p hq hq₁ hp hp₁) n).pmf z *
      blockDist ceoBinHamming (fun i => (z i).1) (g (fun i => (z i).2.1)) := by
  let swapWord (z : Fin n → Bool × Bool × Bool) (i : Fin n) := ((z i).1,(z i).2.2,(z i).2.1)
  let e : (Fin n → Bool × Bool × Bool) ≃ (Fin n → Bool × Bool × Bool) :=
    ⟨swapWord, swapWord, fun _ => rfl, fun _ => rfl⟩
  apply Fintype.sum_equiv e
  intro z
  simp only [e, swapWord, Equiv.coe_fn_mk, iidDist, ceoBinary, ceoJoint]
  congr 1
  apply prod_congr rfl
  intro i _
  ring

private theorem append_distortion_le {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist A) (d : Distortion A B) (π : A → A)
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (g₁ : (Fin k → A) → Fin k → B) (g₂ : (Fin l → A) → Fin l → B)
    {D : ℝ} (h₁ : (∑ x, (iidDist P k).pmf x * blockDist d (π ∘ x) (g₁ x)) ≤ D)
    (h₂ : (∑ y, (iidDist P l).pmf y * blockDist d (π ∘ y) (g₂ y)) ≤ D) :
    (∑ z, (iidDist P (k + l)).pmf z * blockDist d (π ∘ z)
      (Fin.append (g₁ (fun i => z (Fin.castAdd l i))) (g₂ (fun j => z (Fin.natAdd k j))))) ≤ D := by
  rw [← Fintype.sum_equiv (Fin.appendEquiv k l) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hlR : 0 < (l : ℝ) := by exact_mod_cast hl
  have hkl : 0 < ((k+l : ℕ) : ℝ) := by positivity
  let a := (k : ℝ) / ((k+l : ℕ) : ℝ)
  let b := (l : ℝ) / ((k+l : ℕ) : ℝ)
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hab : a + b = 1 := by
    dsimp [a,b]
    rw [← add_div, ← Nat.cast_add, div_self hkl.ne']
  have hprod (x : Fin k → A) (y : Fin l → A) :
      (iidDist P (k + l)).pmf (Fin.append x y) = (iidDist P k).pmf x * (iidDist P l).pmf y := by
    simp [iidDist, Fin.prod_univ_add]
  have hdist (x : Fin k → A) (y : Fin l → A) :
      blockDist d (π ∘ Fin.append x y) (Fin.append (g₁ x) (g₂ y)) =
        a * blockDist d (π ∘ x) (g₁ x) + b * blockDist d (π ∘ y) (g₂ y) := by
    unfold blockDist
    rw [Fin.sum_univ_add]
    simp only [Function.comp_apply, Fin.append_left, Fin.append_right]
    dsimp only [a,b]
    field_simp
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right, hprod, hdist]
  have hsum : (∑ x, ∑ y, (iidDist P k).pmf x * (iidDist P l).pmf y *
      (a * blockDist d (π ∘ x) (g₁ x) + b * blockDist d (π ∘ y) (g₂ y))) =
      a * (∑ x, (iidDist P k).pmf x * blockDist d (π ∘ x) (g₁ x)) +
        b * (∑ y, (iidDist P l).pmf y * blockDist d (π ∘ y) (g₂ y)) := by
    let f x := blockDist d (π ∘ x) (g₁ x)
    let h y := blockDist d (π ∘ y) (g₂ y)
    let Q := iidDist P k
    let R := iidDist P l
    change (∑ x, ∑ y, Q.pmf x * R.pmf y * (a * f x + b * h y)) = _
    calc
      _ = ∑ x, (a * (Q.pmf x * f x) * (∑ y, R.pmf y) +
          Q.pmf x * (b * ∑ y, R.pmf y * h y)) := by
        apply sum_congr rfl
        intro x _
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun y _ => by ring
      _ = _ := by
        rw [sum_add_distrib]
        simp only [R.sum_one, mul_one, ← mul_sum, ← sum_mul, Q.sum_one, one_mul]
        rfl
  rw [hsum]
  calc
    _ ≤ a * D + b * D := add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
    _ = D := by rw [← add_mul, hab, one_mul]

private def messageSize (n : ℕ) (r : ℝ) : ℕ :=
  Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r)))

private theorem messageSize_le {k n : ℕ} {r s : ℝ} (h : (k : ℝ) * r ≤ n * s) :
    messageSize k r ≤ messageSize n s :=
  max_le_max le_rfl (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num) h))

private theorem embedMessages {a b : ℕ} (h : a ≤ b) (ha : 0 < a) :
    ∃ e : Fin a → Fin b, ∃ p : Fin b → Fin a, Function.LeftInverse p e := by
  have : Nonempty (Fin a) := Fin.pos_iff_nonempty.1 ha
  exact ⟨Fin.castLE h, Function.invFun (Fin.castLE h),
    Function.leftInverse_invFun (Fin.castLE_injective h)⟩

private theorem split_operational (p : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    {n k l : ℕ} (hn : k + l = n) (hk : 0 < k) (hl : 0 < l)
    {m₁ m₂ M₁ M₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (he₁ : m₁ ≤ M₁) (he₂ : m₂ ≤ M₂)
    (e₁ : (Fin k → Bool) → Fin m₁) (e₂ : (Fin l → Bool) → Fin m₂)
    (g₁ : Fin m₁ → Fin k → Bool) (g₂ : Fin m₂ → Fin l → Bool) {D : ℝ}
    (h₁ : (∑ z, (iidDist (ceoBinary p p hp hp₁ hp hp₁) k).pmf z *
      blockDist ceoBinHamming (fun i => (z i).1) (g₁ (e₁ fun i => (z i).2.1))) ≤ D)
    (h₂ : (∑ z, (iidDist (ceoBinary p p hp hp₁ hp hp₁) l).pmf z *
      blockDist ceoBinHamming (fun i => (z i).1) (g₂ (e₂ fun i => (z i).2.2))) ≤ D) :
    ∃ (f₁ : (Fin n → Bool) → Fin M₁) (f₂ : (Fin n → Bool) → Fin M₂)
      (dec : Fin M₁ × Fin M₂ → Fin n → Bool),
      ∑ z : Fin n → Bool × Bool × Bool, (iidDist (ceoBinary p p hp hp₁ hp hp₁) n).pmf z *
        blockDist ceoBinHamming (fun i => (z i).1)
          (dec (f₁ (fun i => (z i).2.1), f₂ (fun i => (z i).2.2))) ≤ D := by
  subst n
  obtain ⟨f₁, p₁, hf₁⟩ := embedMessages he₁ hm₁
  obtain ⟨f₂, p₂, hf₂⟩ := embedMessages he₂ hm₂
  refine ⟨fun x => f₁ (e₁ fun i => x (Fin.castAdd l i)),
    fun y => f₂ (e₂ fun i => y (Fin.natAdd k i)),
    fun m => Fin.append (g₁ (p₁ m.1)) (g₂ (p₂ m.2)), ?_⟩
  simp only [Function.LeftInverse] at hf₁ hf₂
  simp only [hf₁, hf₂]
  let d : Distortion (Bool × Bool × Bool) Bool :=
    ⟨fun a b => ceoBinHamming.dist a.1 b, fun a b => ceoBinHamming.nonneg a.1 b⟩
  exact append_distortion_le (ceoBinary p p hp hp₁ hp hp₁) d id hk hl
    (fun x => g₁ (e₁ fun i => (x i).2.1)) (fun y => g₂ (e₂ fun i => (y i).2.2)) h₁ h₂

set_option maxHeartbeats 1500000 in
/-- Time-sharing the two point-to-point noisy source codes fills the symmetric
operational region above the single-sensor sum rate. -/
theorem symmetric_operational_achievable {p D R₁ R₂ : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
    (hD : p ≤ D) (hD' : D ≤ 1 / 2) (h₁ : 0 ≤ R₁) (h₂ : 0 ≤ R₂)
    (hR : singleAgentRate p D ≤ R₁ + R₂) :
    IsCEOAchievable ProbDist.uniform (bsc p hp.le (by linarith)) (bsc p hp.le (by linarith))
      ceoBinHamming R₁ R₂ D := by
  refine ⟨h₁,h₂, fun ε hε => ?_⟩
  let p₁ : p ≤ 1 := by linarith
  let R := singleAgentRate p D
  have hR₀ : 0 ≤ R := by
    have hρ : 0 < 1 - 2 * p := by linarith
    have hr₀ : 0 ≤ (D - p) / (1 - 2 * p) := div_nonneg (sub_nonneg.mpr hD) hρ.le
    have hr₁ : (D - p) / (1 - 2 * p) ≤ 1 := (div_le_one hρ).mpr (by linarith)
    exact sub_nonneg.mpr (Known.binaryEntropy_le_one hr₀ hr₁)
  let r := R + ε / 2
  have hr : 0 < r := by dsimp [r]; linarith
  obtain ⟨N, hN⟩ := pointToPoint_remote hp hp' hD hD' (R := r) (δ := ε)
    (by dsimp [r]; linarith) hε
  let total := R₁ + R₂ + ε / 2
  let a := (R₁ + ε / 4) / total
  have hT : 0 < total := by dsimp [total]; linarith
  have ha : 0 < a := div_pos (by linarith) hT
  have ha₁ : a < 1 := (div_lt_one hT).mpr (by dsimp [total]; linarith)
  have haR : a * r ≤ R₁ + ε / 4 := by
    have he : a * total = R₁ + ε / 4 := div_mul_cancel₀ _ hT.ne'
    rw [← he]
    exact mul_le_mul_of_nonneg_left (by dsimp [r,total,R] at *; linarith only [hR]) ha.le
  have hbR : (1 - a) * r ≤ R₂ + ε / 4 := by
    have he : (1 - a) * total = R₂ + ε / 4 := by
      rw [sub_mul, one_mul, show a * total = R₁ + ε / 4 from div_mul_cancel₀ _ hT.ne']
      dsimp [total]
      ring
    rw [← he]
    exact mul_le_mul_of_nonneg_left (by dsimp [r,total,R] at *; linarith only [hR])
      (sub_nonneg.mpr ha₁.le)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (((N : ℝ) + 2) / a)
    (max (((N : ℝ) + 2) / (1 - a)) (4 * r / ε)))
  refine ⟨N₀, fun n hn => ?_⟩
  have hb : 0 < 1 - a := sub_pos.mpr ha₁
  let k := Nat.floor ((n : ℝ) * a)
  let l := n - k
  have hkU : (k : ℝ) ≤ (n : ℝ) * a := Nat.floor_le (by positivity)
  have hkL : (n : ℝ) * a < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkn : k ≤ n := by
    exact_mod_cast hkU.trans (mul_le_of_le_one_right (Nat.cast_nonneg n) ha₁.le)
  have hlen : k + l = n := Nat.add_sub_of_le hkn
  have hlform : (l : ℝ) = (n : ℝ) - k := by exact_mod_cast Nat.sub_eq_iff_eq_add hkn |>.mpr (by omega)
  have hcut : max (((N : ℝ) + 2) / a)
    (max (((N : ℝ) + 2) / (1 - a)) (4 * r / ε)) < (n : ℝ) :=
    hN₀.trans_le (by exact_mod_cast hn)
  have hka := (div_lt_iff₀ ha).mp ((le_max_left _ _).trans_lt hcut)
  have hlb := (div_lt_iff₀ hb).mp ((le_max_left _ _).trans (le_max_right _ _) |>.trans_lt hcut)
  have hrate := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans (le_max_right _ _) |>.trans_lt hcut)
  have hkN : N + 1 ≤ k := by
    have : (N : ℝ) + 1 ≤ k := by nlinarith only [hka,hkL]
    exact_mod_cast this
  have hlN : N + 1 ≤ l := by
    have : (N : ℝ) + 1 ≤ l := by nlinarith only [hlb,hkU,hlform]
    exact_mod_cast this
  have hm₁ : messageSize k r ≤ messageSize n (R₁ + ε) := by
    apply messageSize_le
    calc
      _ ≤ ((n : ℝ) * a) * r := mul_le_mul_of_nonneg_right hkU hr.le
      _ ≤ (n : ℝ) * (R₁ + ε / 4) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left haR (Nat.cast_nonneg _)
      _ ≤ _ := by gcongr; linarith
  have hm₂ : messageSize l r ≤ messageSize n (R₂ + ε) := by
    apply messageSize_le
    have hlU : (l : ℝ) ≤ (n : ℝ) * (1 - a) + 1 := by nlinarith only [hkL,hlform]
    calc
      _ ≤ ((n : ℝ) * (1 - a) + 1) * r := mul_le_mul_of_nonneg_right hlU hr.le
      _ ≤ (n : ℝ) * (R₂ + ε / 4) + r := by
        rw [add_mul, mul_assoc, one_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hbR (Nat.cast_nonneg _)) le_rfl
      _ ≤ _ := by nlinarith only [hrate, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hε.le]
  obtain ⟨e₁,g₁,hd₁⟩ := hN k (Nat.le_succ N |>.trans hkN)
  obtain ⟨e₂,g₂,hd₂⟩ := hN l (Nat.le_succ N |>.trans hlN)
  have hleft := remoteDist_eq p p hp.le hp'.le hp.le p₁ (fun y => g₁ (e₁ y))
  have hright := (raw_swap p p hp.le p₁ hp.le p₁ (fun y => g₂ (e₂ y))).trans
    (remoteDist_eq p p hp.le hp'.le hp.le p₁ (fun y => g₂ (e₂ y)))
  have hs := split_operational p hp.le p₁ hlen (Nat.zero_lt_succ _ |>.trans_le hkN)
    (Nat.zero_lt_succ _ |>.trans_le hlN)
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hm₁ hm₂ e₁ e₂ g₁ g₂
    (hleft.trans_le hd₁) (hright.trans_le hd₂)
  exact hs

end

end InfoTheory.PaperProofs.CeoSymmetricExactRegion
