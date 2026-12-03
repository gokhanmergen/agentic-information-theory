import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.FractionalRate
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Pentagon

open InfoTheory InfoTheory.Known

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {V : Type*} [Fintype V]

/-- The one-coordinate fractional clique-slice bound, including when the
remaining suffix has length zero. -/
theorem strongPower_cliqueSlice_one_step (G : SimpleGraph V) (k : ℕ) :
    (indepNumber (strongPower G (k + 1)) : ℝ) ≤
      fractionalChromatic Gᶜ * indepNumber (strongPower G k) := by
  let cut (x : Fin (k + 1) → V) := (x 0, Fin.tail x)
  have hc : indepNumber (strongPower G (k + 1)) ≤ indepNumber (strongProd G (strongPower G k)) := by
    apply indepNumber_le_of_injective cut
    · intro x y h
      exact funext (Fin.cases (congrArg Prod.fst h) (congrFun (congrArg Prod.snd h)))
    · intro x y h
      refine ⟨fun he => h.1 (congrArg cut he), Fin.cases h.2.1 ?_⟩
      intro i
      exact h.2.2.elim (fun he => Or.inl (congrFun he i)) (fun ha => ha.2 i)
  exact (show (indepNumber (strongPower G (k + 1)) : ℝ) ≤
    indepNumber (strongProd G (strongPower G k)) by exact_mod_cast hc).trans
      (indepNumber_strongProd_le_fractional G (strongPower G k))

/-- Iterated clique slicing stops at block length one, retaining the exact
one-letter independence number. -/
theorem strongPower_cliqueSlice_iterate (G : SimpleGraph V) (k : ℕ) :
    (indepNumber (strongPower G (k + 1)) : ℝ) ≤ fractionalChromatic Gᶜ ^ k * indepNumber G := by
  induction k with
  | zero =>
      simp only [pow_zero, one_mul, Nat.cast_le]
      apply indepNumber_le_of_injective (fun x : Fin 1 → V => x 0)
      · intro x y h
        funext i
        rwa [show i = 0 from Subsingleton.elim _ _]
      · intro x y h
        exact ⟨fun he => h.ne (congrFun he 0), fun i =>
          Or.inr (by rwa [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _])⟩
  | succ k ih =>
      refine (strongPower_cliqueSlice_one_step G (k + 1)).trans ?_
      calc
        _ ≤ fractionalChromatic Gᶜ * (fractionalChromatic Gᶜ ^ k * indepNumber G) :=
          mul_le_mul_of_nonneg_left ih (fractionalChromatic_nonneg _)
        _ = _ := by rw [← mul_assoc, mul_comm (fractionalChromatic Gᶜ), ← pow_succ]

/-- The fractional clique-slice estimate on the diagonal independent set
of the strong product of a graph and its complement. -/
theorem card_le_fractionalChromatic_mul_indepNumber (G : SimpleGraph V) :
    (Fintype.card V : ℝ) ≤ fractionalChromatic G * indepNumber G := by
  classical
  let diagonal (v : V) := (v, v)
  let S := Finset.univ.image diagonal
  have hS : IsIndepSet (strongProd Gᶜ G) S := by
    intro a ha b hb hab
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
    have hxy : x ≠ y := fun he => hab.1 (congrArg diagonal he)
    have h := (G.compl_adj x y).mp (hab.2.1.resolve_left hxy)
    exact h.2 (hab.2.2.resolve_left hxy)
  have hcard : S.card = Fintype.card V := by
    unfold S
    exact (Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)).trans
      Finset.card_univ
  have h := indepNumber_strongProd_le_fractional Gᶜ G
  rw [compl_compl] at h
  exact (show (Fintype.card V : ℝ) ≤ indepNumber (strongProd Gᶜ G) by
    rw [← hcard]
    exact_mod_cast card_le_indepNumber hS).trans h

/-- Fractional chromatic lower bound on strong powers from the iterated
clique-slice bound. -/
theorem strongPower_fractional_mass_bound (G : SimpleGraph V) (k : ℕ) :
    (Fintype.card V : ℝ) ^ (k + 1) ≤
      fractionalChromatic (strongPower G (k + 1)) *
        (fractionalChromatic Gᶜ ^ k * indepNumber G) := by
  have h := card_le_fractionalChromatic_mul_indepNumber (strongPower G (k + 1))
  have ht := mul_le_mul_of_nonneg_left (strongPower_cliqueSlice_iterate G k)
    (fractionalChromatic_nonneg (strongPower G (k + 1)))
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using h.trans ht

/-- The lower bound for the fractional chromatic numerator in Theorem 5 before
specializing the complement's fractional chromatic number. -/
theorem orSquare_fractional_lower [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    ((Fintype.card V : ℝ) ^ 2) ^ (k + 1) /
        (fractionalChromatic (orProd G G)ᶜ ^ k * (indepNumber G : ℝ) ^ 2) ≤
      fractionalChromatic (strongPower (orProd G G) (k + 1)) := by
  have hf := zero_lt_one.trans_le (one_le_fractionalChromatic (orProd G G)ᶜ)
  have hi : (0 : ℝ) < indepNumber G := by
    exact_mod_cast (show 0 < indepNumber G from one_le_indepNumber G)
  refine (div_le_iff₀ (mul_pos (pow_pos hf k) (pow_pos hi 2))).mpr ?_
  simpa only [Fintype.card_prod, Nat.cast_mul, orProd_indepNumber, pow_two] using
    strongPower_fractional_mass_bound (orProd G G) k

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
