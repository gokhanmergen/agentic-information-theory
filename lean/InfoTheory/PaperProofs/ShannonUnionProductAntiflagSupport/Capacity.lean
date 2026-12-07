import InfoTheory.Known.ZeroError
import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.Powers

/-! Elementary inequalities for the independence numbers and capacities of graph products. -/

namespace InfoTheory.PaperProofs.ShannonUnionProductAntiflag

open InfoTheory.Known
open HaemersQuantumFunctionalBarrier
open WitsenhausenForestSubadditivity (MatrixFits haemersMinrank)
open Filter
open scoped Topology

variable {V W : Type*} [Fintype V] [Fintype W]

theorem indep_power_le_capacity_pow (G : SimpleGraph V) (k : ℕ) :
    (indepNumber (strongPower G k) : ℝ) ≤ shannonCapacity G ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [indepNumber_strongPower_zero]
  have h := pow_le_pow_left₀ (by positivity)
    (indepNumber_strongPower_rpow_le_shannonCapacity G hk) k
  rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hk.ne'] at h
  exact h

theorem capacity_le_of_power_bound (G : SimpleGraph V) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ k : ℕ, 0 < k → (indepNumber (strongPower G k) : ℝ) ≤ b ^ k) :
    shannonCapacity G ≤ b := by
  apply (shannonCapacity_le_iff G).2
  intro k hk
  rw [one_div]
  exact (Real.rpow_le_rpow (by positivity) (h k hk) (by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast hb hk.ne')

/-- A map preserving distinct nonadjacent pairs is monotone for Shannon capacity. -/
theorem capacity_mono_nonadj {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (hf : ∀ v w, v ≠ w → ¬ G.Adj v w → f v ≠ f w ∧ ¬ H.Adj (f v) (f w)) :
    shannonCapacity G ≤ shannonCapacity H := by
  classical
  apply (shannonCapacity_le_iff G).2
  intro k hk
  refine le_trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr ?_) (by positivity))
    (indepNumber_strongPower_rpow_le_shannonCapacity H hk)
  obtain ⟨S, hS, hSc⟩ := exists_indepSet_card_eq_indepNumber (strongPower G k)
  let F (x : Fin k → V) : Fin k → W := fun i => f (x i)
  have sep {x y : Fin k → V} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
      ∃ i, f (x i) ≠ f (y i) ∧ ¬ H.Adj (f (x i)) (f (y i)) := by
    by_contra! h
    refine hS x hx y hy ⟨hne, fun i => ?_⟩
    by_contra! hc
    exact (hf _ _ hc.1 hc.2).2 (h i (hf _ _ hc.1 hc.2).1)
  have hinj : Set.InjOn F (S : Set (Fin k → V)) := by
    intro x hx y hy he
    by_contra hne
    obtain ⟨i, hi, _⟩ := sep hx hy hne
    exact hi (congrFun he i)
  have hI : IsIndepSet (strongPower H k) (S.image F) := by
    intro x hx y hy ha
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i, hi, hij⟩ := sep hx' hy' (fun he => ha.1 (congrArg F he))
    exact (ha.2 i).elim hi hij
  rw [← hSc, ← Finset.card_image_of_injOn hinj]
  exact card_le_indepNumber hI

theorem capacity_relabel {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    shannonCapacity G = shannonCapacity H := by
  refine le_antisymm (capacity_mono_nonadj e fun v w hne ha => ⟨e.injective.ne hne, ?_⟩)
    (capacity_mono_nonadj e.symm fun v w hne ha => ⟨e.symm.injective.ne hne, ?_⟩)
  · exact fun h => ha (e.map_rel_iff.mp h)
  · exact fun h => ha (e.symm.map_rel_iff.mp h)

theorem indep_le_haemers (F : Type*) [Field F] (G : SimpleGraph V) :
    indepNumber G ≤ haemersMinrank F G := by
  classical
  obtain ⟨M, hm, hr⟩ := matrixFits_minrank (F := F) G
  obtain ⟨S, hS, hcard⟩ := exists_indepSet_card_eq_indepNumber G
  let d : S → F := fun u => M u u
  have hd : M.submatrix (fun u : S => (u : V)) (fun u : S => (u : V)) =
      Matrix.diagonal d := by
    ext u v
    by_cases h : u = v
    · subst v
      simp [d]
    · simp [h, hm.2 _ _ (Subtype.val_injective.ne h) (hS _ u.2 _ v.2)]
  have hD : (Matrix.diagonal d).rank = S.card := by
    rw [Matrix.rank_diagonal, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv (fun u => hm.1 u))
  rw [← hr, ← hcard, ← hD, ← hd]
  exact M.rank_submatrix_le _ _

/-- Haemers's fitting-matrix bound for the supremum defining Shannon capacity. -/
theorem capacity_le_haemers (F : Type*) [Field F] (G : SimpleGraph V) :
    shannonCapacity G ≤ haemersMinrank F G := by
  apply capacity_le_of_power_bound G (Nat.cast_nonneg _)
  intro t ht
  have h₁ : haemersMinrank F (strongPower G 1) = haemersMinrank F G :=
    minrank_reindex_eq (F := F) (G := strongPower G 1) (H := G)
      (Equiv.funUnique (Fin 1) V) (by
        intro x y
        change G.Adj (x 0) (y 0) ↔ _
        constructor
        · exact fun h => ⟨fun he => h.ne (congrFun he 0),
            fun i => by simpa only [Fin.fin_one_eq_zero i] using Or.inr h⟩
        · intro h
          exact (h.2 0).resolve_left (fun he => h.1 (funext fun i => by
            simpa only [Fin.fin_one_eq_zero i] using he)))
  have hpow (n : ℕ) (hn : 0 < n) :
      haemersMinrank F (strongPower G n) ≤ haemersMinrank F G ^ n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : n = 0
      · subst n
        change haemersMinrank F (strongPower G 1) ≤ haemersMinrank F G ^ 1
        rw [pow_one, h₁]
      · rw [pow_succ]
        exact (minrank_strongPower_add_le (F := F) G n 1).trans
          (Nat.mul_le_mul (ih (Nat.pos_of_ne_zero h)) h₁.le)
  exact_mod_cast (indep_le_haemers F (strongPower G t)).trans (hpow t ht)

theorem capacity_le_of_fitting_factor {F K : Type*} [Field F] [Fintype K]
    {G : SimpleGraph V} {L : Matrix V K F} {R : Matrix K V F} (h : MatrixFits G (L * R)) :
    shannonCapacity G ≤ Fintype.card K := by
  exact (capacity_le_haemers F G).trans (Nat.cast_le.mpr <|
    (minrank_le_matrixRank h).trans <|
      (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L))

end InfoTheory.PaperProofs.ShannonUnionProductAntiflag
