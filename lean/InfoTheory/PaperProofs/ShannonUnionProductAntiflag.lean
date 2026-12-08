import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.AntiflagTheta
import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.BalancedUnion
import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.ExplicitBounds
import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.UnionSingleton
import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.UnionUpper
import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.WaterFilling

/-! Projective antiflag capacity and theta, general water-filling bounds, and finite witnesses. -/

namespace InfoTheory.PaperProofs.ShannonUnionProductAntiflag

open InfoTheory.Known
open InfoTheory.Known.Certificates.ShannonCapacityComplementProduct

private def shuffled_orthogonal :
    disjointUnionGraph orthogonalPadded orthogonalComplement ≃g
      disjointUnionGraph (⊤ : SimpleGraph Unit)
        (disjointUnionGraph orthogonalComplementᶜ orthogonalComplement) := by
  let e : ((Fin 36 ⊕ Unit) ⊕ Fin 36) ≃ (Unit ⊕ (Fin 36 ⊕ Fin 36)) :=
    ⟨(fun x => match x with
      | .inl (.inl u) => .inr (.inl u)
      | .inl (.inr u) => .inl u
      | .inr u => .inr (.inr u)),
    (fun x => match x with
      | .inl u => .inl (.inr u)
      | .inr (.inl u) => .inl (.inl u)
      | .inr (.inr u) => .inr u),
    (fun x => by rcases x with (x | x) | x <;> rfl),
    (fun x => by rcases x with x | (x | x) <;> rfl)⟩
  refine ⟨e, ?_⟩
  intro x y
  rcases x with (x | x) | x <;> rcases y with (y | y) | y <;> rfl

theorem threshold_six_union :
    13 ≤ shannonCapacity (disjointUnionGraph orthogonalPadded orthogonalComplement) := by
  let G := orthogonalComplementᶜ
  let H := orthogonalComplement
  have hind : 36 ≤ indepNumber (strongProd G H) := by
    simpa only [G, H, Fintype.card_fin] using
      diagonal_product_indep_ge H
  have h := four_mul_indep_le_union_sq G H
  have hq : (36 : ℝ) ≤ indepNumber (strongProd G H) := Nat.cast_le.mpr hind
  have hU := shannonCapacity_nonneg (disjointUnionGraph G H)
  have h12 : 12 ≤ shannonCapacity (disjointUnionGraph G H) := by
    apply le_of_sq_le_sq _ hU
    nlinarith
  have hadd := union_capacity_ge_indep_add (⊤ : SimpleGraph Unit) (disjointUnionGraph G H)
  have hone : (1 : ℝ) ≤ indepNumber (⊤ : SimpleGraph Unit) := by
    exact_mod_cast one_le_indepNumber (⊤ : SimpleGraph Unit)
  rw [capacity_relabel shuffled_orthogonal]
  change 13 ≤ shannonCapacity (disjointUnionGraph (⊤ : SimpleGraph Unit) (disjointUnionGraph G H))
  linarith

theorem threshold_seven_union :
    6 * Real.sqrt 7 ≤ shannonCapacity (disjointUnionGraph symplecticComplementᶜ symplecticComplement) := by
  have h := four_mul_indep_le_union_sq symplecticComplementᶜ symplecticComplement
  have h63 : (63 : ℝ) ≤ indepNumber (strongProd symplecticComplementᶜ symplecticComplement) :=
    Nat.cast_le.mpr symplectic_product_indep_ge
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  have hU := shannonCapacity_nonneg (disjointUnionGraph symplecticComplementᶜ symplecticComplement)
  apply le_of_sq_le_sq _ hU
  nlinarith

end InfoTheory.PaperProofs.ShannonUnionProductAntiflag

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let namespaceName : Name := `InfoTheory.PaperProofs.ShannonUnionProductAntiflag
  let required := [
    namespaceName ++ `exists_water_level,
    namespaceName ++ `water_level_minimizes_sum,
    namespaceName ++ `union_product_water_filling,
    namespaceName ++ `water_filling_union_lower,
    namespaceName ++ `product_capacity_ge_union_bound,
    namespaceName ++ `twice_sqrt_product_le_union,
    namespaceName ++ `four_mul_indep_le_union_sq,
    namespaceName ++ `capacity_union_le_twice_product,
    namespaceName ++ `uniform_boundedness_equiv,
    namespaceName ++ `uniform_boundedness_equiv_at,
    namespaceName ++ `antiflag_universal,
    namespaceName ++ `antiflag_exact_parameters,
    namespaceName ++ `theta_ge_of_regular_psd,
    namespaceName ++ `crossGram_posSemidef,
    namespaceName ++ `theta_mono_nonadj,
    namespaceName ++ `antiflag_theta_exact,
    namespaceName ++ `theta_le_antiflag_of_minrank_le,
    namespaceName ++ `theta_le_of_minrank_le,
    namespaceName ++ `theta_le_of_two_walks,
    namespaceName ++ `threshold_six_product,
    namespaceName ++ `threshold_six_union,
    namespaceName ++ `threshold_seven_product,
    namespaceName ++ `threshold_seven_union]
  let mut checked : NameSet := {}
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name then
      if let .thmInfo _ := info then
        checked := checked.insert name
        for dependency in ← collectAxioms name do
          unless allowed.contains dependency do
            throwError "{name} depends on nonstandard axiom {dependency}"
  for name in required do
    unless checked.contains name do
      throwError "Antiflag axiom guard did not check {name}"
  logInfo m!"Antiflag axiom guard checked {checked.toList.length} public theorems"
