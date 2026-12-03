import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.StrongSquare
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.CliqueIteration

open InfoTheory InfoTheory.Known InfoTheory.Problems.GraphEntropySubadditivity
open scoped BigOperators

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {V : Type*} [Fintype V] [Nonempty V]

private def complOrSquareIso {G : SimpleGraph V} (e : G ≃g Gᶜ) :
    (orProd G G)ᶜ ≃g strongPower G 2 :=
  let t := (Equiv.prodCongr e.symm.toEquiv e.symm.toEquiv).trans (finTwoArrowEquiv V).symm
  ⟨t, by
    intro x y
    rw [SimpleGraph.compl_adj]
    change (t x ≠ t y ∧ ∀ i : Fin 2, t x i = t y i ∨ G.Adj (t x i) (t y i)) ↔
      x ≠ y ∧ ¬(G.Adj x.1 y.1 ∨ G.Adj x.2 y.2)
    rw [t.injective.ne_iff, Fin.forall_fin_two, not_or]
    change (x ≠ y ∧
      ((e.symm x.1 = e.symm y.1 ∨ G.Adj (e.symm x.1) (e.symm y.1)) ∧
        (e.symm x.2 = e.symm y.2 ∨ G.Adj (e.symm x.2) (e.symm y.2)))) ↔ _
    simp only [e.symm.injective.eq_iff, e.symm.map_adj_iff, SimpleGraph.compl_adj]
    have hp (a b : V) : (a = b ∨ a ≠ b ∧ ¬G.Adj a b) ↔ ¬G.Adj a b := by
      by_cases he : a = b
      · subst b; simp
      · simp [he]
    rw [hp, hp]⟩

/-- The fractional assertion of Theorem 5, with both quotient
denominators defined on the common product alphabet. -/
theorem theorem5_fractional_ratio (G : SimpleGraph V) (hG : VertexTransitive G) (e : G ≃g Gᶜ)
    (lovasz : LovaszTransitive V) {m : ℕ} (hm : 0 < m) :
    let F := indepBlowup G V
    let J := G.comap (Prod.snd : V × V → V)
    fractionalChromatic (strongPower F (2*m)) = (Fintype.card V : ℝ)^m ∧
      fractionalChromatic (strongPower J (2*m)) = (Fintype.card V : ℝ)^m ∧
      (Fintype.card V : ℝ) / (indepNumber G : ℝ)^2 ≤
        fractionalChromatic (strongPower (graphUnion F J) (2*m)) /
          (fractionalChromatic (strongPower F (2*m)) * fractionalChromatic (strongPower J (2*m))) := by
  let v : V := Classical.choice ‹Nonempty V›
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast (Fintype.card_pos (α := V))
  have ha : 0 < (indepNumber G : ℝ) := by exact_mod_cast (one_le_indepNumber G)
  let F := indepBlowup G V
  let J := G.comap (Prod.snd : V × V → V)
  have hf : fractionalChromatic (strongPower F (2*m)) = n^m := by
    rw [strongPower_blowup_fractional_eq G v]
    exact fractionalChromatic_even_self_complementary lovasz hG e m
  have hj : fractionalChromatic (strongPower J (2*m)) = n^m := by
    let p : J →g G := ⟨Prod.snd, fun h => h⟩
    let s : G →g J := ⟨fun y => (v, y), fun h => h⟩
    rw [le_antisymm (fractionalChromatic_mono_hom (strongPower_hom p _))
      (fractionalChromatic_mono_hom (strongPower_hom s _))]
    exact fractionalChromatic_even_self_complementary lovasz hG e m
  have cθ : fractionalChromatic (orProd G G)ᶜ = n := by
    let E := complOrSquareIso e
    rw [le_antisymm (fractionalChromatic_mono_hom E.toHom) (fractionalChromatic_mono_hom E.symm.toHom)]
    simpa [n] using fractionalChromatic_even_self_complementary lovasz hG e 1
  have hu : graphUnion F J = orProd G G := by ext; rfl
  change fractionalChromatic (strongPower F (2*m)) = n^m ∧
    fractionalChromatic (strongPower J (2*m)) = n^m ∧ _ ≤ _
  refine ⟨hf, hj, ?_⟩
  rw [hf, hj, hu]
  let k := 2*m-1
  have hk : k+1 = 2*m := by dsimp [k]; omega
  have hl := orSquare_fractional_lower G k
  rw [cθ] at hl
  change (n^2)^(k+1) / (n^k * (indepNumber G : ℝ)^2) ≤ _ at hl
  have hpower : (n^2)^(k+1) = n^k * (n * (n^m * n^m)) := by
    calc
      (n^2)^(k+1) = n^(2*(k+1)) := (pow_mul _ _ _).symm
      _ = n^(k+(1+(m+m))) := by congr 1; omega
      _ = _ := by rw [pow_add, pow_add n 1, pow_one, pow_add n m]
  rw [hpower, mul_div_mul_left _ _ (pow_ne_zero _ hn.ne'), hk] at hl
  refine (le_div_iff₀ (mul_pos (pow_pos hn m) (pow_pos hn m))).mpr ?_
  convert hl using 1
  ring

omit [Nonempty V] in
private theorem fractionalChromatic_le_chromaticNat (G : SimpleGraph V) :
    fractionalChromatic G ≤ G.chromaticNumber.toNat := by
  obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
  have h := fractionalChromatic_le_cost (FractionalCover.ofColoring c fun _ _ h => c.valid h)
  simpa [FractionalCover.cost, FractionalCover.ofColoring] using h

def cayley_strongSquare_coloring {K : Type*} [AddCommGroup K] (G : SimpleGraph K)
    (S : Set K) (hadj : ∀ x y, G.Adj x y ↔ x-y ∈ S)
    (π : K ≃+ K) (hπ : ∀ x y, Gᶜ.Adj (π x) (π y) ↔ G.Adj x y) :
    (strongPower G 2).Coloring K := by
  refine SimpleGraph.Coloring.mk (fun x => x 1 - π (x 0)) ?_
  intro x y hxy he
  have hd : x 1 - y 1 = π (x 0) - π (y 0) := by
    rw [sub_eq_sub_iff_add_eq_add] at he ⊢
    simpa [add_comm] using he
  rcases hxy.2 0 with h0 | h0
  · have h1 : x 1 = y 1 := sub_eq_zero.mp (by simp [hd, h0])
    exact hxy.1 (funext (by intro i; fin_cases i; exact h0; exact h1))
  · have h0' := (G.compl_adj _ _).mp ((hπ _ _).mpr h0)
    rcases hxy.2 1 with h1 | h1
    · exact h0'.1 (sub_eq_zero.mp (by simp [← hd, h1]))
    · apply h0'.2
      rw [hadj, ← hd]
      exact (hadj _ _).mp h1

private theorem strongPower_even_colorable {K : Type*} [Fintype K]
    {G : SimpleGraph K} (c : (strongPower G 2).Coloring K) (m : ℕ) :
    (strongPower G (2*m)).Colorable (Fintype.card K ^ m) := by
  let b (i : Fin m) (x : Fin (2*m) → K) (j : Fin 2) : K :=
    x ⟨2*i.val+j.val, by omega⟩
  let C : (strongPower G (2*m)).Coloring (Fin m → K) := .mk (fun x i => c (b i x)) (by
    intro x y h hc
    have heb : ∀ i, b i x = b i y := by
      intro i
      by_contra hne
      exact c.valid (show (strongPower G 2).Adj (b i x) (b i y) from
        ⟨hne, fun j => h.2 _⟩) (congrFun hc i)
    apply h.1
    funext t
    let i : Fin m := ⟨t.val / 2, by omega⟩
    let j : Fin 2 := ⟨t.val % 2, by omega⟩
    have ht : (⟨2*i.val+j.val, by omega⟩ : Fin (2*m)) = t := by
      apply Fin.ext
      dsimp [i, j]; omega
    simpa only [b, ht] using congrFun (heb i) j)
  simpa only [Fintype.card_fun, Fintype.card_fin] using C.colorable

theorem theorem5_integral_ratio {K : Type*} [Fintype K] [AddCommGroup K]
    (G : SimpleGraph K) (hG : VertexTransitive G)
    (S : Set K) (hadj : ∀ x y, G.Adj x y ↔ x-y ∈ S)
    (π : K ≃+ K) (hπ : ∀ x y, Gᶜ.Adj (π x) (π y) ↔ G.Adj x y)
    (lovasz : LovaszTransitive K) {m : ℕ} (hm : 0 < m) :
    let F := indepBlowup G K
    let J := G.comap (Prod.snd : K × K → K)
    (strongPower F (2*m)).chromaticNumber.toNat = Fintype.card K^m ∧
      (strongPower J (2*m)).chromaticNumber.toNat = Fintype.card K^m ∧
      (Fintype.card K : ℝ) / (indepNumber G : ℝ)^2 ≤
        ((strongPower (graphUnion F J) (2*m)).chromaticNumber.toNat : ℝ) /
          (((strongPower F (2*m)).chromaticNumber.toNat : ℝ) *
            ((strongPower J (2*m)).chromaticNumber.toNat : ℝ)) := by
  let F := indepBlowup G K
  let J := G.comap (Prod.snd : K × K → K)
  let e : G ≃g Gᶜ := ⟨π.toEquiv, fun {x y} => hπ x y⟩
  obtain ⟨hf, hj, hratio⟩ := theorem5_fractional_ratio G hG e lovasz hm
  have hup := (strongPower_even_colorable (cayley_strongSquare_coloring G S hadj π hπ) m).chromaticNumber_le
  have hfup : (strongPower F (2*m)).chromaticNumber ≤ (Fintype.card K^m : ℕ) := by
    rwa [strongPower_blowup_chromatic_eq G (0 : K)]
  have hjup : (strongPower J (2*m)).chromaticNumber ≤ (Fintype.card K^m : ℕ) :=
    (SimpleGraph.chromaticNumber_mono_of_hom (strongPower_hom (⟨Prod.snd, fun h => h⟩ : J →g G) _)).trans hup
  have eqF : (strongPower F (2*m)).chromaticNumber.toNat = Fintype.card K^m := by
    apply le_antisymm ((ENat.toNat_le_toNat hfup (ENat.natCast_ne_top _) ).trans_eq (ENat.toNat_natCast _))
    have h := fractionalChromatic_le_chromaticNat (strongPower F (2*m))
    rw [hf, ← Nat.cast_pow] at h
    exact_mod_cast h
  have eqJ : (strongPower J (2*m)).chromaticNumber.toNat = Fintype.card K^m := by
    apply le_antisymm ((ENat.toNat_le_toNat hjup (ENat.natCast_ne_top _) ).trans_eq (ENat.toNat_natCast _))
    have h := fractionalChromatic_le_chromaticNat (strongPower J (2*m))
    rw [hj, ← Nat.cast_pow] at h
    exact_mod_cast h
  refine ⟨eqF, eqJ, ?_⟩
  rw [eqF, eqJ, Nat.cast_pow]
  rw [hf, hj] at hratio
  exact hratio.trans (div_le_div_of_nonneg_right
    (fractionalChromatic_le_chromaticNat _) (by positivity))

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
