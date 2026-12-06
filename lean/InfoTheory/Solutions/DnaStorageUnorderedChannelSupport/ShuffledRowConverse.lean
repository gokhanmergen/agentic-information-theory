import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.CoupledRestriction
import InfoTheory.Bridge.ChannelCoding

/-!
# The finite shuffled decoding bound for prefix and suffix restrictions
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

/-- Independent single-strand deletion rows for a tuple of input words. -/
noncomputable def deletionRows (d : ℝ) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) {M n : ℕ}
    (x : Fin M → Fin n → Bool) : ProbDist (Fin M → Trace n) :=
  Bridge.piProdDist (fun i => ⟨(deletionDMC d hd₀ hd₁ n).trans (x i),
    (deletionDMC d hd₀ hd₁ n).nonneg _, (deletionDMC d hd₀ hd₁ n).sum_one _⟩)

/-- The shuffled prefix marginal, represented as a uniformly permuted tuple. -/
noncomputable def shuffledDeletionRows (d : ℝ) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) {M n : ℕ}
    (x : Fin M → Fin n → Bool) : ProbDist (Fin M → Trace n) :=
  mixRows (ProbDist.uniform : ProbDist (Equiv.Perm (Fin M)))
    (fun σ => deletionRows d hd₀ hd₁ (x ∘ σ))

theorem shuffledDeletionRows_pmf (d : ℝ) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) {M n : ℕ}
    (x : Fin M → Fin n → Bool) (y : Fin M → Trace n) :
    (shuffledDeletionRows d hd₀ hd₁ x).pmf y = (M.factorial : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin M), ∏ i, (deletionDMC d hd₀ hd₁ n).trans (x (σ i)) (y i) := by
  simp only [shuffledDeletionRows, mixRows, ProbDist.uniform, Fintype.card_perm, Fintype.card_fin,
    one_div, ← Finset.mul_sum, deletionRows, Bridge.piProdDist, Function.comp_apply]

private theorem tagged_perm_eq {M n m : ℕ} (d : ℝ) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    (x : Fin M → Fin (n + m) → Bool) (a : Fin M → Trace n) (v : Fin M → Trace m)
    (σ : Equiv.Perm (Fin M)) :
    taggedRow d x ((fun i => (a i, v i)) ∘ σ.symm) =
      (deletionRows d hd₀ hd₁ (fun i j => x (σ i) (Fin.castAdd m j))).pmf a *
      (deletionRows d hd₀ hd₁ (fun i j => x (σ i) (Fin.natAdd n j))).pmf v := by
  unfold taggedRow deletionRows Bridge.piProdDist deletionDMC
  simp only [Function.comp_apply, ← Finset.prod_mul_distrib]
  have he := Equiv.prod_comp σ (fun j =>
    deletionProb d (List.ofFn fun k => x j (Fin.castAdd m k)) (traceList (a (σ.symm j))) *
      deletionProb d (List.ofFn fun k => x j (Fin.natAdd n k)) (traceList (v (σ.symm j))))
  have ha (j : Fin M) : traceList (a (σ.symm (σ j))) = traceList (a j) :=
    congrArg (traceList ∘ a) (σ.symm_apply_apply j)
  have hv (j : Fin M) : traceList (v (σ.symm (σ j))) = traceList (v j) :=
    congrArg (traceList ∘ v) (σ.symm_apply_apply j)
  simp only [ha, hv] at he
  simpa only [traceList] using he.symm

/-- Bound the success of the exact frozen decoder using a shared prefix
reference and a shared suffix reference. -/
theorem shuffledSuccess_le_prefix_suffix {M n m K : ℕ} (hK : 0 < K)
    {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    (enc : Fin K → Fin M → Fin (n + m) → Bool) (dec : (Fin M → Trace (n + m)) → Fin K)
    (hdec : ∀ (σ : Equiv.Perm (Fin M)) y, dec (y ∘ σ) = dec y)
    (Q : ProbDist (Fin M → Trace n)) (V : ProbDist (Fin M → Trace m))
    {A B δ ε : ℝ}
    (hp : ∀ x : Fin M → Fin n → Bool, ∃ G : (Fin M → Trace n) → ℝ,
      (∀ y, 0 ≤ G y ∧ G y ≤ (shuffledDeletionRows d hd₀ hd₁ x).pmf y ∧ G y ≤ A * Q.pmf y) ∧
      (∑ y, ((shuffledDeletionRows d hd₀ hd₁ x).pmf y - G y)) ≤ δ)
    (hs : ∀ x : Fin M → Fin m → Bool, ∃ G : (Fin M → Trace m) → ℝ,
      (∀ y, 0 ≤ G y ∧ G y ≤ (deletionRows d hd₀ hd₁ x).pmf y ∧ G y ≤ B * V.pmf y) ∧
      (∑ y, ((deletionRows d hd₀ hd₁ x).pmf y - G y)) ≤ ε) :
    shuffledSuccess d enc dec ≤ δ + ε + (A * B) / K := by
  classical
  let Y := Fin M → Trace n
  let Z := Fin M → Trace m
  let P : ProbDist (Equiv.Perm (Fin M)) := ProbDist.uniform
  let pre (i : Fin K) (σ : Equiv.Perm (Fin M)) : ProbDist Y :=
    deletionRows d hd₀ hd₁ (fun j k => enc i (σ j) (Fin.castAdd m k))
  let suf (i : Fin K) (σ : Equiv.Perm (Fin M)) : ProbDist Z :=
    deletionRows d hd₀ hd₁ (fun j k => enc i (σ j) (Fin.natAdd n k))
  let W (i : Fin K) (yz : Y × Z) := ∑ σ, P.pmf σ * (pre i σ).pmf yz.1 * (suf i σ).pmf yz.2
  let observable (yz : Y × Z) (j : Fin M) := appendTrace (yz.1 j, yz.2 j)
  have hrest (i : Fin K) : ∃ G : Y × Z → ℝ, (∀ yz, G yz ≤ W i yz) ∧
      (∀ yz, G yz ≤ (A * B) * (Q.prod V).pmf yz) ∧ (∑ yz, (W i yz - G yz)) ≤ δ + ε := by
    obtain ⟨G, hG, hGmass⟩ := hp (fun j k => enc i j (Fin.castAdd m k))
    have hpart (σ : Equiv.Perm (Fin M)) := hs (fun j k => enc i (σ j) (Fin.natAdd n k))
    choose H hH hHmass using hpart
    exact shared_mixture_restriction P (pre i) (suf i) Q V G H hG hH hGmass hHmass
  choose G hG hGdom hGmass using hrest
  apply shuffledSuccess_le_of_augmented_restriction hK d enc dec W G (Q.prod V) observable
    _ hG hGmass hGdom
  rw [shuffledSuccess_eq_permutedTagged d enc dec hdec]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  let e : Y × Z ≃ (Fin M → Trace n × Trace m) :=
    ⟨fun yz j => (yz.1 j,yz.2 j), fun z => (fun j => (z j).1, fun j => (z j).2),
      fun _ => rfl, fun _ => rfl⟩
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun yz _ => ?_
  have hrow : (M.factorial : ℝ)⁻¹ *
      (∑ σ : Equiv.Perm (Fin M), taggedRow d (enc i) ((e yz) ∘ σ)) = W i yz := by
    let inv : Equiv.Perm (Fin M) ≃ Equiv.Perm (Fin M) := ⟨Equiv.symm, Equiv.symm,
      Equiv.symm_symm, Equiv.symm_symm⟩
    rw [← inv.sum_comp]
    unfold W
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [show inv σ = σ.symm from rfl]
    rw [show taggedRow d (enc i) (e yz ∘ ⇑σ.symm) =
      (pre i σ).pmf yz.1 * (suf i σ).pmf yz.2 from tagged_perm_eq d hd₀ hd₁ (enc i) yz.1 yz.2 σ]
    simp [P, ProbDist.uniform, Fintype.card_perm, mul_assoc]
  have hobs : (fun j => appendTrace (e yz j)) = observable yz := rfl
  rw [hobs, hrow]

/-- Transport the finite bound to a definitionally unrelated strand length. -/
theorem shuffledSuccess_le_prefix_suffix_atLength {M L n m K : ℕ} (hlen : n + m = L) (hK : 0 < K)
    {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    (enc : Fin K → Fin M → Fin L → Bool) (dec : (Fin M → Trace L) → Fin K)
    (hdec : ∀ (σ : Equiv.Perm (Fin M)) y, dec (y ∘ σ) = dec y)
    (Q : ProbDist (Fin M → Trace n)) (V : ProbDist (Fin M → Trace m))
    {A B δ ε : ℝ}
    (hp : ∀ x : Fin M → Fin n → Bool, ∃ G : (Fin M → Trace n) → ℝ,
      (∀ y, 0 ≤ G y ∧ G y ≤ (shuffledDeletionRows d hd₀ hd₁ x).pmf y ∧ G y ≤ A * Q.pmf y) ∧
      (∑ y, ((shuffledDeletionRows d hd₀ hd₁ x).pmf y - G y)) ≤ δ)
    (hs : ∀ x : Fin M → Fin m → Bool, ∃ G : (Fin M → Trace m) → ℝ,
      (∀ y, 0 ≤ G y ∧ G y ≤ (deletionRows d hd₀ hd₁ x).pmf y ∧ G y ≤ B * V.pmf y) ∧
      (∑ y, ((deletionRows d hd₀ hd₁ x).pmf y - G y)) ≤ ε) :
    shuffledSuccess d enc dec ≤ δ + ε + (A * B) / K := by
  subst L
  exact shuffledSuccess_le_prefix_suffix hK hd₀ hd₁ enc dec hdec Q V hp hs

run_cmd do
  for decl in [``deletionRows, ``shuffledDeletionRows_pmf, ``shuffledSuccess_le_prefix_suffix,
      ``shuffledSuccess_le_prefix_suffix_atLength] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
