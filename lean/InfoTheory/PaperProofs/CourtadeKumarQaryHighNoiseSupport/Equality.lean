import InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Spectrum

open scoped BigOperators

namespace InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

private theorem additivity_one_coordinate {q n : ℕ} [Nonempty (Fin q)] (i₀ : Fin n)
    {F : (Fin n → Fin q) → ℝ} (hF : ∀ x, F x = 0 ∨ F x = 1)
    (p : ℝ) (b : Fin n → Fin q → ℝ) (hadd : ∀ x, F x = p + ∑ i, b i (x i)) :
    ∃ (i : Fin n) (g : Fin q → ℝ), ∀ x, F x = g (x i) := by
  classical
  let x₀ : Fin n → Fin q := fun _ => Classical.choice inferInstance
  have hupdate (x : Fin n → Fin q) (i : Fin n) (a : Fin q) :
      F (Function.update x i a) = F x + (b i a - b i (x i)) := by
    rw [hadd, hadd x, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add (Finset.univ : Finset (Fin n)) (fun j => b j (x j)) (Finset.mem_univ i)]
    simp only [Function.update_self]
    have h := Finset.sum_congr rfl (fun j (hj : j ∈ Finset.univ.erase i) =>
      congrArg (b j) (Function.update_of_ne (Finset.ne_of_mem_erase hj) a x))
    rw [h]
    ring
  have hpair (i j : Fin n) (hij : i ≠ j) (a a' c c' : Fin q) :
      ¬ (b i a < b i a' ∧ b j c < b j c') := by
    rintro ⟨ha, hc⟩
    let x := Function.update (Function.update x₀ i a) j c
    let y := Function.update x i a'
    let z := Function.update y j c'
    have hxi : x i = a := by simp [x, Function.update_of_ne hij]
    have hyj : y j = c := by simp [y, x, Function.update_of_ne hij.symm]
    have hxy : F x < F y := by
      rw [show F y = _ from hupdate x i a', hxi]
      linarith
    have hyz : F y < F z := by
      rw [show F z = _ from hupdate y j c', hyj]
      linarith
    rcases hF x with hx | hx <;> rcases hF y with hy | hy <;>
      rcases hF z with hz | hz <;> linarith
  by_cases hsome : ∃ i a a', b i a < b i a'
  · obtain ⟨i, a, a', hi⟩ := hsome
    have hconst (j : Fin n) (hj : j ≠ i) (u v : Fin q) : b j u = b j v := by
      rcases lt_trichotomy (b j u) (b j v) with h | h | h
      · exact False.elim (hpair i j hj.symm a a' u v ⟨hi, h⟩)
      · exact h
      · exact False.elim (hpair i j hj.symm a a' v u ⟨hi, h⟩)
    refine ⟨i, fun u => F (Function.update x₀ i u), fun x => ?_⟩
    change F x = F (Function.update x₀ i (x i))
    rw [hadd x, hadd (Function.update x₀ i (x i))]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i
    · subst j; simp
    · exact hconst j h _ _
  · refine ⟨i₀, fun _ => F x₀, fun x => ?_⟩
    rw [hadd x, hadd x₀]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy (b j (x j)) (b j (x₀ j)) with h | h | h
    · exact False.elim (hsome ⟨j, x j, x₀ j, h⟩)
    · exact h
    · exact False.elim (hsome ⟨j, x₀ j, x j, h⟩)

/-- If every fiber is nonempty and supported in degrees zero and one,
the quantizer is a coordinate projection followed by a permutation. -/
theorem projection_of_zero_highEnergy {q n : ℕ} (hq : 2 ≤ q) (i₀ : Fin n)
    (f : (Fin n → Fin q) → Fin q) (hp : ∀ z, 0 < avg (fiber f z))
    (hE : ∀ z, highEnergy (fiber f z) = 0) :
    ∃ (i : Fin n) (π : Equiv.Perm (Fin q)), ∀ x, f x = π (x i) := by
  classical
  letI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hadd (z : Fin q) (x : Fin n → Fin q) : fiber f z x =
      avg (fiber f z) + ∑ i, firstPart (fiber f z) i (x i) := by
    have hh : residual (fiber f z) x ^ 2 = 0 :=
      eq_zero_of_avg_eq_zero (fun _ => sq_nonneg _) ((residual_second_moment _).trans (hE z)) x
    have hz : residual (fiber f z) x = 0 := by
      exact (sq_eq_zero_iff.mp hh)
    rw [residual_formula] at hz
    linarith
  have hbit (z : Fin q) (x : Fin n → Fin q) : fiber f z x = 0 ∨ fiber f z x = 1 := by
    by_cases h : f x = z <;> simp [fiber, h]
  have hdep (z : Fin q) := additivity_one_coordinate i₀ (hbit z) _ _ (hadd z)
  choose i g hg using hdep
  have hne (z : Fin q) : ∃ x, f x = z := by
    by_contra! h
    have hz : fiber f z = fun _ => 0 := funext fun x => by simp [fiber, h x]
    simpa [hz, avg_const] using hp z
  let z₀ : Fin q := ⟨0, by omega⟩
  have hi (z : Fin q) : i z = i z₀ := by
    by_contra h
    have hz : z ≠ z₀ := fun hz => h (congrArg i hz)
    obtain ⟨x, hx⟩ := hne z
    obtain ⟨y, hy⟩ := hne z₀
    let w := Function.update x (i z₀) (y (i z₀))
    have h₁ : fiber f z w = 1 := by
      rw [hg, show w (i z) = x (i z) by simp [w, Function.update_of_ne h], ← hg]
      simp [fiber, hx]
    have h₂ : fiber f z₀ w = 1 := by
      rw [hg, show w (i z₀) = y (i z₀) by simp [w], ← hg]
      simp [fiber, hy]
    have hf {z : Fin q} (hh : fiber f z w = 1) : f w = z := by
      by_contra hn
      simp [fiber, hn] at hh
    exact hz ((hf h₁).symm.trans (hf h₂))
  let x₀ : Fin n → Fin q := fun _ => z₀
  let k := i z₀
  let p := fun a => f (Function.update x₀ k a)
  have heq (x : Fin n → Fin q) : f x = p (x k) := by
    have hh := hg (f x) (Function.update x₀ k (x k))
    rw [hi (f x)] at hh
    change fiber f (f x) (Function.update x₀ k (x k)) =
      g (f x) (Function.update x₀ k (x k) k) at hh
    rw [Function.update_self, ← show fiber f (f x) x = g (f x) (x k) by
      rw [hg, hi (f x)]] at hh
    by_contra ht
    have hf : f (Function.update x₀ k (x k)) ≠ f x := Ne.symm ht
    simp [fiber, hf] at hh
  have hsur : Function.Surjective p := by
    intro z
    obtain ⟨x, hx⟩ := hne z
    exact ⟨x k, (heq x).symm.trans hx⟩
  have hbij := (Fintype.bijective_iff_surjective_and_card p).mpr ⟨hsur, rfl⟩
  exact ⟨k, Equiv.ofBijective p hbij, heq⟩

end InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise
