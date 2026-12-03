import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.CubicSpectrum
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.EulerCapacity

open InfoTheory InfoTheory.Known InfoTheory.Problems.GraphEntropySubadditivity
open scoped BigOperators

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {V W : Type*} [Fintype V] [Fintype W]

private theorem log2_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log2 (a / b) = log2 a - log2 b := by
  unfold log2
  rw [Real.log_div ha.ne' hb.ne', sub_div]

private theorem indepNumber_one (G : SimpleGraph V) :
    indepNumber (strongPower G 1) = indepNumber G := by
  apply le_antisymm ?_ (indepNumber_le_indepNumber_strongPower_one G)
  apply indepNumber_le_of_injective (fun x : Fin 1 → V => x 0)
  · intro x y h
    funext i
    rwa [show i = 0 from Subsingleton.elim _ _]
  · intro x y h
    exact ⟨fun he => h.ne (congrFun he 0), fun i => Or.inr (by rwa [show i = 0 from Subsingleton.elim _ _])⟩

theorem fractionalBlockRate_comap_snd (v : V) (G : SimpleGraph W) (k : ℕ) :
    fractionalBlockRate (G.comap (Prod.snd : V × W → W)) k = fractionalBlockRate G k := by
  let p : G.comap (Prod.snd : V × W → W) →g G := ⟨Prod.snd, fun h => h⟩
  let s : G →g G.comap (Prod.snd : V × W → W) := ⟨fun y => (v, y), fun h => h⟩
  unfold fractionalBlockRate
  rw [le_antisymm (fractionalChromatic_mono_hom (strongPower_hom p k))
    (fractionalChromatic_mono_hom (strongPower_hom s k))]

private noncomputable def caterpillarA : Fin 3 → ℝ := ![0, 0, 1]
private noncomputable def caterpillarB : Fin 2 → ℝ := ![1/3, 2/3]

theorem caterpillar_euler_rate :
    witsenhausenRate (orProd cubicF pentagon) ≤
      fractionalBlockRate cubicF 3 + (2/3) * fractionalBlockRate pentagon 2 +
        (1/3) * fractionalBlockRate pentagon 1 := by
  let F := indepBlowup cubicF Pentagon
  let G := pentagon.comap (Prod.snd : ZMod 13 × Pentagon → Pentagon)
  have hF (k : ℕ) : fractionalBlockRate F k = fractionalBlockRate cubicF k := by
    unfold F fractionalBlockRate
    rw [strongPower_blowup_fractional_eq cubicF (0 : Pentagon)]
  have hG (k : ℕ) : fractionalBlockRate G k = fractionalBlockRate pentagon k :=
    fractionalBlockRate_comap_snd (0 : ZMod 13) pentagon k
  have ha : ∀ i, 0 ≤ caterpillarA i := by
    intro i; fin_cases i <;> norm_num [caterpillarA]
  have hb : ∀ i, 0 ≤ caterpillarB i := by
    intro i; fin_cases i <;> norm_num [caterpillarB]
  have has : ∑ i, caterpillarA i = 1 := by norm_num [Fin.sum_univ_three, caterpillarA]
  have hbs : ∑ i, caterpillarB i = 1 := by norm_num [Fin.sum_univ_two, caterpillarB]
  have hEuler : 1 ≤ (∑ i, caterpillarA i / (i.val+1 : ℕ)) + ∑ i, caterpillarB i / (i.val+1 : ℕ) := by
    norm_num [Fin.sum_univ_three, Fin.sum_univ_two, caterpillarA, caterpillarB]
  have h := theorem2a_euler_rate F G caterpillarA caterpillarB ha has hb hbs hEuler
  change witsenhausenRate (orProd cubicF pentagon) ≤ _ at h
  simp [Fin.sum_univ_three, Fin.sum_univ_two, caterpillarA, caterpillarB, hF, hG] at h
  linarith [h]

private theorem cubic_rate1 :
    fractionalBlockRate cubicF 1 = log2 (13 / 2) := by
  rw [fractionalBlockRate, fractionalChromatic_eq_card_div_indepNumber
    (strongPower_vertexTransitive cubicF_vertexTransitive _), indepNumber_one,
    indepNumber_cubicF, Fintype.card_fun, Fintype.card_fin]
  norm_num [ZMod.card]

private theorem cubic_rate2 :
    fractionalBlockRate cubicF 2 = log2 (169 / 5) / 2 := by
  rw [fractionalBlockRate, fractionalChromatic_eq_card_div_indepNumber
    (strongPower_vertexTransitive cubicF_vertexTransitive _), indepNumber_cubicF_sq,
    Fintype.card_fun, Fintype.card_fin]
  norm_num [ZMod.card]

private theorem cubic_rate3 :
    fractionalBlockRate cubicF 3 ≤ log2 169 / 3 := by
  rw [fractionalBlockRate, fractionalChromatic_eq_card_div_indepNumber
    (strongPower_vertexTransitive cubicF_vertexTransitive _), Fintype.card_fun, Fintype.card_fin]
  norm_num [ZMod.card]
  have h : (13 : ℝ) ≤ indepNumber (strongPower cubicF 3) := by
    exact_mod_cast thirteen_le_indepNumber_cubicF_cube
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply log₂_le_log₂ (by positivity)
  exact (div_le_iff₀ (by linarith : (0 : ℝ) < indepNumber (strongPower cubicF 3))).mpr
    (by linarith)

def CubicCaterpillarArithmetic : Prop :=
  log2 (4225 / 2) / 3 ≤ 3.681579 ∧
    log2 (4225 / 2) / 3 < log2 (845 / 4) / 2 ∧
    log2 (4225 / 2) / 3 < log2 13 ∧
    ∀ a, IsLeast {x : ℝ | Polynomial.IsRoot cubicPeriodPolynomial x} a →
      log2 (4225 / 2) / 3 < log2 (65 / (2 * (1 - 4 / a)))

theorem theorem3_caterpillar_separation
    (hcharpoly : CubicComplementCharpoly) (hnumeric : CubicCaterpillarArithmetic)
    (htransitive : LovaszTransitive (ZMod 13)) (hspectral : LovaszRegularSpectral (ZMod 13))
    (hPent : LovaszTransitive Pentagon) :
    let mixed := fractionalBlockRate cubicF 3 + (2/3) * fractionalBlockRate pentagon 2 +
        (1/3) * fractionalBlockRate pentagon 1
    witsenhausenRate (orProd cubicF pentagon) ≤ mixed ∧ mixed ≤ 3.681579 ∧
      mixed < fractionalBlockRate cubicF 1 + witsenhausenRate pentagon ∧
      mixed < witsenhausenRate cubicF + fractionalBlockRate pentagon 1 ∧
      mixed < fractionalBlockRate cubicF 2 + fractionalBlockRate pentagon 2 := by
  obtain ⟨a, -, ha, ha2, htheta⟩ := cubic_theta_eq hcharpoly htransitive hspectral
  have htheta_pos : 0 < lovaszTheta cubicF := by
    rw [htheta]
    have hneg := div_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 4) (by linarith : a < 0)
    linarith
  have hPentTrans : VertexTransitive pentagon := by
    intro x y
    let c := y - x
    let e : pentagon ≃g pentagon :=
      ⟨Equiv.addRight c, by
        intro a b
        change pentagon.Adj (a + c) (b + c) ↔ pentagon.Adj a b
        simp [cycleGraph]⟩
    exact ⟨e, by change x + (y-x) = y; ring⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hDouble : ∀ x y : Pentagon, pentagonᶜ.Adj (2*x) (2*y) ↔ pentagon.Adj x y := by decide
  let e : pentagon ≃g pentagonᶜ := ⟨Equiv.mulLeft₀ (2 : Pentagon) (by decide), by intro x y; exact hDouble x y⟩
  have hp1 : fractionalBlockRate pentagon 1 = log2 (5 / 2) := by
    rw [fractionalBlockRate, fractionalChromatic_eq_card_div_indepNumber
      (strongPower_vertexTransitive hPentTrans _), indepNumber_one,
      indepNumber_cycle5, Fintype.card_fun, Fintype.card_fin]
    norm_num [ZMod.card]
  have hp2 : fractionalBlockRate pentagon 2 = log2 5 / 2 := by
    have h := fractionalChromatic_even_self_complementary hPent hPentTrans e 1
    norm_num [ZMod.card] at h
    rw [fractionalBlockRate, h]
    norm_num
  have hpR : witsenhausenRate pentagon = log2 5 / 2 := by
    have h := transitiveRateIdentity_proved pentagon hPentTrans
    rw [(self_complementary_transitive_powers hPent hPentTrans e).2.1] at h
    norm_num [ZMod.card] at h
    have hs : 0 < Real.sqrt 5 := Real.sqrt_pos_of_pos (by norm_num)
    have he : asymptoticChromatic pentagon = Real.sqrt 5 := by
      apply (mul_left_inj' hs.ne').mp
      rw [h, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    have hl := congrArg (Real.logb 2) he
    change Real.logb 2 ((2 : ℝ) ^ witsenhausenRate pentagon) =
      Real.logb 2 (Real.sqrt 5) at hl
    rw [Real.logb_rpow (by norm_num) (by norm_num), Real.sqrt_eq_rpow,
      Real.logb_rpow_eq_mul_logb_of_pos (by norm_num : (0 : ℝ) < 5)] at hl
    change witsenhausenRate pentagon = (1/2) * log2 5 at hl
    linarith
  have hcap : log2 169 / 3 + (2/3) * (log2 5 / 2) + (1/3) * log2 (5/2) =
      log2 (4225 / 2) / 3 := by
    rw [show (4225 : ℝ) / 2 = 169 * 5 * (5 / 2) by norm_num,
      log₂_mul (by norm_num) (by norm_num), log₂_mul (by norm_num) (by norm_num)]
    ring
  have hfirst : log2 (13/2) + log2 5 / 2 = log2 (845/4) / 2 := by
    rw [show (845 : ℝ) / 4 = (13/2)*(13/2)*5 by norm_num,
      log₂_mul (by norm_num) (by norm_num), log₂_mul (by norm_num) (by norm_num)]
    ring
  have hsquare : log2 (169/5) / 2 + log2 5 / 2 = log2 13 := by
    rw [log2_div (by norm_num) (by norm_num), show (169 : ℝ) = 13*13 by norm_num,
      log₂_mul (by norm_num) (by norm_num)]
    ring
  have hsecond : log2 (65 / (2 * lovaszTheta cubicF)) ≤
      witsenhausenRate cubicF + fractionalBlockRate pentagon 1 := by
    rw [show (65 : ℝ) / (2 * lovaszTheta cubicF) =
      (13 / lovaszTheta cubicF) * (5 / 2) by ring, log₂_mul (by positivity) (by norm_num), ← hp1]
    exact add_le_add_left cubic_log_card_div_theta_le_rate _
  have hN := hnumeric.2.2.2 a ha
  rw [← htheta] at hN
  have hmix : fractionalBlockRate cubicF 3 + (2/3) * fractionalBlockRate pentagon 2 +
      (1/3) * fractionalBlockRate pentagon 1 ≤ log2 (4225 / 2) / 3 := by
    rw [hp2, hp1, ← hcap]
    linarith [cubic_rate3]
  refine ⟨caterpillar_euler_rate, hmix.trans hnumeric.1, ?_,
    hmix.trans_lt (hN.trans_le hsecond), ?_⟩
  · rw [cubic_rate1, hpR, hfirst]
    exact hmix.trans_lt hnumeric.2.1
  · rw [cubic_rate2, hp2, hsquare]
    simpa only [hp2] using hmix.trans_lt hnumeric.2.2.1

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
