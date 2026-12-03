import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.TransitiveRatio

open InfoTheory InfoTheory.Known InfoTheory.Problems.GraphEntropySubadditivity
open Filter Set
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {V : Type*} [Fintype V] [Nonempty V]

/-- Specialized integral ratios for every finite-field Paley graph. -/
theorem theorem5_paley_integral_ratio {K : Type*} [Fintype K] [Field K]
    (hq : Fintype.card K % 4 = 1) (lovasz : LovaszTransitive K) {m : ℕ} (hm : 0 < m) :
    let G := paleyGraph K hq
    let F := indepBlowup G K
    let J := G.comap (Prod.snd : K × K → K)
    (strongPower F (2*m)).chromaticNumber.toNat = Fintype.card K ^ m ∧
      (strongPower J (2*m)).chromaticNumber.toNat = Fintype.card K ^ m ∧
      (Fintype.card K : ℝ) / (indepNumber G : ℝ)^2 ≤
        ((strongPower (graphUnion F J) (2*m)).chromaticNumber.toNat : ℝ) /
          (((strongPower F (2*m)).chromaticNumber.toNat : ℝ) *
            ((strongPower J (2*m)).chromaticNumber.toNat : ℝ)) := by
  obtain ⟨π, hπ⟩ := paleyGraph_additive_complement hq
  exact theorem5_integral_ratio (paleyGraph K hq) (paleyGraph_vertexTransitive hq)
    {x | x ≠ 0 ∧ IsSquare x} (fun x y => by simp [paleyGraph, sub_ne_zero])
    π hπ lovasz hm

/-- B. Hanson and G. Petridis, "Refined estimates concerning sumsets contained
in the roots of unity," Proc. Lond. Math. Soc. (3) 122(3), 2021, Corollary 1.5,
the Paley clique bound over a prime field (author version arXiv:1905.09134v3, pp. 4–5). -/
def HansonPetridisPaleyCliqueBound : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : p % 4 = 1),
    ((paleyGraph (ZMod p) (by simpa [ZMod.card] using hp)).cliqueNum : ℝ) ≤
      (Real.sqrt (2*(p : ℝ) - 1) + 1)/2

omit [Nonempty V] in
private theorem indepNumber_le_cliqueNum_of_compl_iso {G : SimpleGraph V} (e : G ≃g Gᶜ) :
    indepNumber G ≤ G.cliqueNum := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_indepSet_card_eq_indepNumber G
  rw [← hcard, ← Finset.card_map (f := e.toEquiv.toEmbedding)]
  apply SimpleGraph.IsClique.card_le_cliqueNum
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
  change G.Adj (e x) (e y)
  by_contra hn
  have hn' : Gᶜ.Adj (e x) (e y) := (G.compl_adj _ _).mpr ⟨hab, hn⟩
  exact hS x hx y hy (e.map_adj_iff.mp hn')

/-- The common lower bound for the Paley ratios tends to two along the primes. -/
theorem theorem5_paley_prime_asymptotic (hp_bound : HansonPetridisPaleyCliqueBound)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p ≥ N, ∀ (hp : p % 4 = 1) [Fact (Nat.Prime p)],
      2 - ε ≤ (p : ℝ) / (indepNumber (paleyGraph (ZMod p) (by simpa [ZMod.card] using hp)) : ℝ)^2 := by
  let f (p : ℕ) : ℝ := 2 / (1 + (Real.sqrt ((p : ℝ) / 2))⁻¹)^2
  have hnat : Tendsto (fun p : ℕ => (p : ℝ) / 2) atTop atTop := by
    simpa [div_eq_inv_mul] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : 0 < (2 : ℝ)⁻¹)
  have hinv := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hnat)
  have hsum : Tendsto (fun p : ℕ => 1 + (Real.sqrt ((p : ℝ) / 2))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  have hlim : Tendsto f atTop (𝓝 2) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).div (hsum.pow 2) (by norm_num)
    change Tendsto f atTop (𝓝 ((2 : ℝ) / (1 : ℝ)^2)) at h
    simpa only [one_pow, div_one] using h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds (by linarith : 2-ε < 2)))
  refine ⟨N, fun p hpN hp => ?_⟩
  intro hprime
  let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp)
  obtain ⟨e⟩ := paleyGraph_self_complementary (K := ZMod p) (by simpa [ZMod.card] using hp)
  have hα : (indepNumber G : ℝ) ≤ G.cliqueNum := by
    exact_mod_cast (indepNumber_le_cliqueNum_of_compl_iso e)
  have hpub := hp_bound p hp
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hrad : Real.sqrt (2*(p : ℝ) - 1) ≤ 2 * Real.sqrt ((p : ℝ) / 2) := by
    calc
      _ ≤ Real.sqrt (2*(p : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by
        have hs4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [show 2*(p : ℝ) = 4*((p : ℝ)/2) by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hs4]
  have ha' : (indepNumber G : ℝ) ≤ Real.sqrt ((p : ℝ)/2)+1 := by linarith
  have hαpos : (0 : ℝ) < indepNumber G := by exact_mod_cast (one_le_indepNumber G)
  have hs : 0 < Real.sqrt ((p : ℝ)/2) := Real.sqrt_pos_of_pos (by positivity)
  have he : f p = (p : ℝ)/(Real.sqrt ((p : ℝ)/2)+1)^2 := by
    dsimp [f]
    have ht : 1 + (Real.sqrt ((p : ℝ)/2))⁻¹ =
        (Real.sqrt ((p : ℝ)/2)+1) / Real.sqrt ((p : ℝ)/2) := by
      field_simp [hs.ne']
    rw [ht, div_pow, div_div_eq_mul_div, Real.sq_sqrt (by positivity)]
    ring
  refine (hN p hpN).le.trans ?_
  rw [he]
  exact div_le_div_of_nonneg_left hpos.le (sq_pos_of_pos hαpos) (pow_le_pow_left₀ hαpos.le ha' 2)


/-- Both even-block ratios obey the prime-field asymptotic lower
bound, uniformly over the positive half-block length. -/
theorem theorem5_paley_asymptotic_ratios (hp_bound : HansonPetridisPaleyCliqueBound)
    (lovasz : ∀ (p : ℕ) [Fact (Nat.Prime p)], LovaszTransitive (ZMod p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p ≥ N, ∀ (hp : p % 4 = 1) [Fact (Nat.Prime p)], ∀ m : ℕ, 0 < m →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp)
      let F := indepBlowup G (ZMod p)
      let J := G.comap (Prod.snd : ZMod p × ZMod p → ZMod p)
      2 - ε ≤ fractionalChromatic (strongPower (graphUnion F J) (2*m)) /
        (fractionalChromatic (strongPower F (2*m)) * fractionalChromatic (strongPower J (2*m))) ∧
      2 - ε ≤ ((strongPower (graphUnion F J) (2*m)).chromaticNumber.toNat : ℝ) /
        (((strongPower F (2*m)).chromaticNumber.toNat : ℝ) *
          ((strongPower J (2*m)).chromaticNumber.toNat : ℝ)) := by
  obtain ⟨N, hN⟩ := theorem5_paley_prime_asymptotic hp_bound hε
  refine ⟨N, ?_⟩
  intro p hpN hp hprime m hm
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp
  obtain ⟨e⟩ := paleyGraph_self_complementary hq
  have hm₁ := (theorem5_fractional_ratio (paleyGraph (ZMod p) hq)
    (paleyGraph_vertexTransitive hq) e (lovasz p) hm).2.2
  have hm₂ := (theorem5_paley_integral_ratio hq (lovasz p) hm).2.2
  have hqα := hN p hpN hp
  norm_num [ZMod.card] at hm₁ hm₂
  exact ⟨hqα.trans hm₁, hqα.trans hm₂⟩

theorem paleyGraph_fractional_over_asymptotic {K : Type*} [Fintype K] [Field K]
    (hq : Fintype.card K % 4 = 1) (lovasz : LovaszTransitive K) :
    fractionalChromatic (paleyGraph K hq) / asymptoticChromatic (paleyGraph K hq) =
      Real.sqrt (Fintype.card K : ℝ) / (indepNumber (paleyGraph K hq) : ℝ) := by
  let G := paleyGraph K hq
  have hG := paleyGraph_vertexTransitive hq
  obtain ⟨e⟩ := paleyGraph_self_complementary hq
  have hc := (self_complementary_transitive_powers lovasz hG e).2.1
  have ht := transitiveRateIdentity_proved G hG
  rw [hc] at ht
  have hq' : 0 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hs := Real.sqrt_pos_of_pos hq'
  have has : asymptoticChromatic G = Real.sqrt (Fintype.card K : ℝ) := by
    apply (mul_left_inj' hs.ne').mp
    rw [ht, ← pow_two, Real.sq_sqrt hq'.le]
  change fractionalChromatic G / asymptoticChromatic G =
    Real.sqrt (Fintype.card K : ℝ) / (indepNumber G : ℝ)
  rw [has, fractionalChromatic_eq_card_div_indepNumber hG]
  have hi : 0 < (indepNumber G : ℝ) := by exact_mod_cast (one_le_indepNumber G)
  calc
    _ = (Real.sqrt (Fintype.card K : ℝ) * Real.sqrt (Fintype.card K : ℝ)) /
        (indepNumber G : ℝ) / Real.sqrt (Fintype.card K : ℝ) :=
      congrArg (fun q : ℝ => q / (indepNumber G : ℝ) / Real.sqrt (Fintype.card K : ℝ))
        (Real.mul_self_sqrt hq'.le).symm
    _ = _ := by field_simp [hs.ne', hi.ne']

section Paley101

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

def Paley101Arithmetic : Prop :=
  indepNumber (paleyGraph (ZMod 101) (by decide)) = 5

/-- The (101/25) lower bound with the finite independence certificate. -/
theorem theorem5_paley101 (hcert : Paley101Arithmetic) (lovasz : LovaszTransitive (ZMod 101))
    {m : ℕ} (hm : 0 < m) :
    let G := paleyGraph (ZMod 101) (by decide)
    let F := indepBlowup G (ZMod 101)
    let J := G.comap (Prod.snd : ZMod 101 × ZMod 101 → ZMod 101)
    (4.04 : ℝ) ≤ fractionalChromatic (strongPower (graphUnion F J) (2*m)) /
        (fractionalChromatic (strongPower F (2*m)) * fractionalChromatic (strongPower J (2*m))) ∧
      (4.04 : ℝ) ≤ ((strongPower (graphUnion F J) (2*m)).chromaticNumber.toNat : ℝ) /
        (((strongPower F (2*m)).chromaticNumber.toNat : ℝ) *
          ((strongPower J (2*m)).chromaticNumber.toNat : ℝ)) := by
  have hq : Fintype.card (ZMod 101) % 4 = 1 := by decide
  obtain ⟨e⟩ := paleyGraph_self_complementary hq
  have hF := (theorem5_fractional_ratio (paleyGraph (ZMod 101) hq)
    (paleyGraph_vertexTransitive hq) e lovasz hm).2.2
  have hI := (theorem5_paley_integral_ratio hq lovasz hm).2.2
  unfold Paley101Arithmetic at hcert
  rw [hcert] at hF hI
  norm_num [ZMod.card] at hF hI ⊢
  exact ⟨hF, hI⟩

end Paley101

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
