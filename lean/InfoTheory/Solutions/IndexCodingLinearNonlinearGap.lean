import InfoTheory.Known.Certificates.IndexCodingLinearNonlinearGap
import InfoTheory.Solutions.LinearNetworkCodingGapSupport.ModularMixedFeatures
import InfoTheory.Solutions.LinearNetworkCodingGapSupport.Growth

/-! Mixed-characteristic modular-intersection graphs with a near-linear gap
between unrestricted and field-independent vector-linear index coding rates. -/

namespace InfoTheory.Solutions.IndexCodingLinearNonlinearGap

open InfoTheory.Known.Certificates.IndexCodingLinearNonlinearGap
open InfoTheory.Problems.IndexCodingLinearNonlinearGap
open InfoTheory.Solutions.LinearNetworkCodingGapSupport
open ModularIntersection

private def instanceOfSide {n : ℕ} (side : Fin n → Fin n → Bool)
    (hirr : ∀ i, side i i = false) : IndexCodingInstance n where
  sideInfo i j := side i j = true
  irrefl i := by simp [hirr]

private theorem binary_rate_upper {n L : ℕ} (side : Fin n → Fin n → Bool)
    (hirr : ∀ i, side i i = false) (e : (Fin n → Fin 2) → Fin (2 ^ L)) (he : Decodes side e) :
    indexCodingBroadcastRate (instanceOfSide side hirr) ≤ L := by
  classical
  let enc (x : Fin n → Fin 1 → Bool) := e (fun i => finTwoEquiv.symm (x i 0))
  let known (i : Fin n) (x : Fin n → Fin 1 → Bool) (j : Fin n) :=
    if side i j = true then x j else fun _ => false
  let pick (i : Fin n) (c : Fin (2 ^ L)) (z : Fin n → Fin 1 → Bool) :=
    if h : ∃ y, enc y = c ∧ known i y = z then Classical.choose h i else fun _ => false
  have collide (i : Fin n) (x y : Fin n → Fin 1 → Bool) (hc : enc x = enc y)
      (hs : ∀ j, side i j = true → x j = y j) : x i = y i := by
    funext j
    rw [Subsingleton.elim j 0]
    apply finTwoEquiv.symm.injective
    exact he i _ _ hc (fun l hl => congrArg (fun z : Fin 1 → Bool => finTwoEquiv.symm (z 0))
      (hs l hl))
  have hrate := beta_le_of_code (instanceOfSide side hirr) 1 one_pos (Fin (2 ^ L)) enc
    (fun i c x => pick i c (known i x)) (by
      intro i c x y hside
      apply congrArg (pick i c)
      funext j
      by_cases hj : side i j = true
      · simpa only [known, ite_eq_left hj] using hside j hj
      · simp only [known, ite_eq_right hj]) (by
      intro x i
      have hex : ∃ y, enc y = enc x ∧ known i y = known i x := ⟨x, rfl, rfl⟩
      dsimp only [pick]
      rw [dite_eq_left hex]
      apply collide i (Classical.choose hex) x (Classical.choose_spec hex).1
      intro j hj
      simpa only [known, ite_eq_left hj] using congrFun (Classical.choose_spec hex).2 j)
  simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, log2_two_pow, Nat.cast_one,
    div_one] using hrate

private theorem linear_component_lower {I F : Type*} [Fintype I] [Field F] [Fintype F]
    {N R t m : ℕ} (hcard : Fintype.card I = N) (hR : 0 < R) (ht : 0 < t)
    (side : I → I → Bool) (fit : FitsWithZeros (F := F) R (fun i j => side i j = true))
    (e : (I → Fin t → F) →ₗ[F] (Fin m → F)) (he : DecodesOn side e) :
    (N : ℝ) / (R : ℝ) ≤ (m : ℝ) / (t : ℝ) := by
  obtain ⟨u, v, hd, hz⟩ := fit
  have hc := vector_lower_bound_on side e he u v hd hz
  rw [hcard, Fintype.card_fin] at hc
  apply (div_le_div_iff₀ (by exact_mod_cast hR) (by exact_mod_cast ht)).mpr
  rw [mul_comm (m : ℝ) (R : ℝ)]
  exact_mod_cast hc

private theorem mixed_index_bounds {I J : Type} [Fintype I] [Fintype J] {n R N : ℕ}
    (index : Fin n ≃ I ⊕ J) (left : I → I → Bool) (right : J → J → Bool)
    (hirr : ∀ i, mixedSide index left right i i = false)
    (hI : Fintype.card I = N) (hJ : Fintype.card J = N) (hR : 0 < R)
    (fit₂ : FitsWithZeros (F := ZMod 2) R (fun a b => a ≠ b ∧ left a b = false))
    (fit₃ : FitsWithZeros (F := ZMod 3) R (fun a b => a ≠ b ∧ right a b = false))
    (wrong : ∀ (F : Type) [Field F] [Fintype F],
      FitsWithZeros (F := F) R (fun a b => left a b = true) ∨
      FitsWithZeros (F := F) R (fun a b => right a b = true)) :
    let inst := instanceOfSide (mixedSide index left right) hirr
    indexCodingBroadcastRate inst ≤ 3 * (R : ℝ) ∧
      (N : ℝ) / (R : ℝ) ≤ fieldLinearIndexCodingRate inst := by
  dsimp only
  constructor
  · obtain ⟨u₂, v₂, hd₂, hz₂⟩ := fit₂
    obtain ⟨u₃, v₃, hd₃, hz₃⟩ := fit₃
    obtain ⟨e, he⟩ := mixed_binary_encoder index left right u₂ v₂ u₃ v₃ hd₂
      (fun a b hn hb => hz₂ a b ⟨hn, hb⟩) hd₃ (fun a b hn hb => hz₃ a b ⟨hn, hb⟩)
    have heq : R + 2 * R = 3 * R := by omega
    simpa only [heq, Nat.cast_mul, Nat.cast_ofNat] using binary_rate_upper _ hirr e he
  · refine le_csInf (betaLinSet_nonempty _) ?_
    rintro _ ⟨F, hF, hFin, t, m, ht, enc, dec, hside, hdec, rfl⟩
    let _ : Field F := hF
    let _ : Fintype F := hFin
    have he : Decodes (mixedSide index left right) enc := by
      intro i x y hxy hknown
      calc
        x i = dec i (enc x) x := (hdec x i).symm
        _ = dec i (enc x) y := hside i (enc x) x y hknown
        _ = dec i (enc y) y := by rw [hxy]
        _ = y i := hdec y i
    rcases wrong F with fit | fit
    · obtain ⟨e', he'⟩ := mixed_linear_restrict_left index left right enc he
      exact linear_component_lower hI hR ht left fit e' he'
    · obtain ⟨e', he'⟩ := mixed_linear_restrict_right index left right enc he
      exact linear_component_lower hJ hR ht right fit e' he'

private theorem scale_rank_bounds {E : ℝ} {N R : ℕ} (hN : 0 < N) (hR : 0 < R)
    (h : E * ((R : ℝ) / (N : ℝ)) ≤ 1 / (3 * (R : ℝ))) :
    E * (3 * (R : ℝ)) ≤ (N : ℝ) / (R : ℝ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  have h' := mul_le_mul_of_nonneg_right h
    (show 0 ≤ (N : ℝ) * (3 * (R : ℝ)) by positivity)
  have hleft : E * ((R : ℝ) / (N : ℝ)) * ((N : ℝ) * (3 * (R : ℝ))) =
      E * (3 * (R : ℝ)) * (R : ℝ) := by
    field_simp
  have hright : 1 / (3 * (R : ℝ)) * ((N : ℝ) * (3 * (R : ℝ))) = N := by
    field_simp
  rw [hleft, hright] at h'
  exact (le_div_iff₀ hr).mpr h'

/-- Undirected unicast instances achieve separation of exponent arbitrarily close to one,
against all finite fields and vector lengths. -/
theorem proof : Statement := by
  classical
  intro ε hε N₀
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  obtain ⟨a, ha, hgrow⟩ := growth δ hδ (2 * N₀ + 2)
  let k := a ^ 2
  let m := k ^ 2
  let D := 3 * a
  let N := m.choose k
  let R := Fintype.card (Feature m D)
  let n := 2 * N
  let V := 4 * N + 2
  change 2 * N₀ + 2 ≤ V ∧ 0 < V ∧ _ at hgrow
  obtain ⟨hVsize, _, hgap⟩ := hgrow
  have hsize : N₀ ≤ n := by
    dsimp [V] at hVsize
    dsimp [n]
    omega
  have ha' : 0 < a := by omega
  have hm : 0 < m := by dsimp [m, k]; positivity
  have hN : 0 < N := by
    apply Nat.choose_pos
    simpa only [m, pow_two] using Nat.le_mul_self k
  have hn : 0 < n := by dsimp [n]; omega
  have hR : 0 < R := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨⟨⟨0, by omega⟩, ⟨∅, by simp⟩⟩⟩
  let index : Fin n ≃ Vertex m k ⊕ Vertex m k :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_sum, card_vertex]
      dsimp [n, N]
      omega)).symm
  obtain ⟨P₂, P₃, hfit₂, hfit₃, hwrong⟩ := square_mixed_features (m := m) ha'
  let side := mixedSide index (modularSide P₂) (modularSide P₃)
  have hirr : ∀ i, side i i = false := by
    intro i
    change sideSum (modularSide P₂) (modularSide P₃) (index i) (index i) = false
    cases index i <;> apply modularSide_irrefl
  let inst := instanceOfSide side hirr
  have hcard : Fintype.card (Vertex m k) = N := card_vertex m k
  obtain ⟨hnl, hlin⟩ := mixed_index_bounds index (modularSide P₂) (modularSide P₃) hirr
    hcard hcard hR hfit₂ hfit₃ hwrong
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnV : (n : ℝ) ≤ (V : ℝ) := by
    exact_mod_cast (show n ≤ V by dsimp [n, V]; omega)
  have hpower : (n : ℝ) ^ (1 - ε) ≤ (V : ℝ) ^ (1 - δ) := calc
    _ ≤ (n : ℝ) ^ (1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le hn₁ (sub_le_sub_left (min_le_left ε 1) 1)
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hnV (sub_nonneg.mpr (min_le_right ε 1))
  refine ⟨n, inst, hsize, hn, ?_⟩
  calc
    _ ≤ (n : ℝ) ^ (1 - ε) * (3 * (R : ℝ)) := mul_le_mul_of_nonneg_left hnl (by positivity)
    _ ≤ (V : ℝ) ^ (1 - δ) * (3 * (R : ℝ)) := mul_le_mul_of_nonneg_right hpower (by positivity)
    _ ≤ (N : ℝ) / (R : ℝ) := scale_rank_bounds hN hR (hgap R hR (card_feature_le hm))
    _ ≤ _ := hlin

end InfoTheory.Solutions.IndexCodingLinearNonlinearGap
