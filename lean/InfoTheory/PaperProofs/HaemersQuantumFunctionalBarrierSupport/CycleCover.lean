import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.Asymptotic
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.FractionalRate

/-! Clique covers of strong powers of cycles, including the exact modular construction. -/

namespace InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier

open WitsenhausenForestSubadditivity (MatrixFits haemersMinrank FractionalCover)
open InfoTheory Filter
open scoped BigOperators Topology

theorem minrank_le_cliqueCover {V I F : Type*} [Fintype V] [Fintype I] [Field F]
    {G : SimpleGraph V} (c : V → I)
    (hc : ∀ v w, c v = c w → v ≠ w → G.Adj v w) :
    haemersMinrank F G ≤ Fintype.card I := by
  classical
  let L : Matrix V I F := fun v i => if c v = i then 1 else 0
  let R : Matrix I V F := fun i w => if i = c w then 1 else 0
  have he (v w : V) : (L * R) v w = (if c v = c w then 1 else 0) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (c w)]
    · simp [L, R]
    · exact fun j _ hj => by simp [L, R, hj]
    · simp
  have hf : MatrixFits G (L * R) := by
    refine ⟨fun v => by simp [he], fun v w hne hn => ?_⟩
    simp [he, show c v ≠ c w from fun h => hn (hc v w h hne)]
  exact (minrank_le_matrixRank hf).trans
    ((Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L))

/-- A translate of the binary cube inside the discrete torus. -/
def TwoCube {n k : ℕ} (start : Fin k → ZMod n) (x : Fin k → ZMod n) : Prop :=
  ∀ i, x i = start i ∨ x i = start i + 1

theorem cubeAdj {n k : ℕ} {a x y : Fin k → ZMod n}
    (hx : TwoCube a x) (hy : TwoCube a y) (hne : x ≠ y) :
    (strongPower (cycleGraph n) k).Adj x y := by
  refine ⟨hne, fun i => ?_⟩
  by_cases hi : x i = y i
  · exact Or.inl hi
  · refine Or.inr ⟨hi, ?_⟩
    rcases hx i with hx' | hx' <;> rcases hy i with hy' | hy'
    · exact (hi (hx'.trans hy'.symm)).elim
    · exact Or.inr (by rw [hx', hy']; ring)
    · exact Or.inl (by rw [hx', hy']; ring)
    · exact (hi (hx'.trans hy'.symm)).elim

theorem minrank_le_cubeCover {F I : Type*} [Field F] [Fintype I]
    {n k : ℕ} [NeZero n] (a : I → Fin k → ZMod n)
    (ha : ∀ x, ∃ j, TwoCube (a j) x) :
    haemersMinrank F (strongPower (cycleGraph n) k) ≤ Fintype.card I := by
  classical
  let c x := Classical.choose (ha x)
  apply minrank_le_cliqueCover c
  intro x y he hne
  have hx : TwoCube (a (c x)) x := Classical.choose_spec (ha x)
  have hy : TwoCube (a (c y)) y := Classical.choose_spec (ha y)
  rw [← he] at hy
  exact cubeAdj hx hy hne

private theorem binary_expansion (k t : ℕ) (ht : t < 2 ^ k) :
    ∃ bits : Fin k → ℕ, (∀ i, bits i ≤ 1) ∧ t = ∑ i, 2 ^ i.val * bits i := by
  induction k generalizing t with
  | zero =>
    refine ⟨fun i => i.elim0, (fun i => i.elim0), ?_⟩
    simp at ht
    simp [show t = 0 by omega]
  | succ k IH =>
    have hdiv : t / 2 < 2 ^ k := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      simpa [pow_succ] using ht
    obtain ⟨rest, hrest, he⟩ := IH (t / 2) hdiv
    refine ⟨Fin.cons (t % 2) rest, fun i => ?_, ?_⟩
    · cases i using Fin.cases with
      | zero => simpa using (show t % 2 ≤ 1 by omega)
      | succ i => exact hrest i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, Fin.val_succ, Fin.cons_succ,
        pow_succ, mul_right_comm (2 ^ _ : ℕ) 2, ← Finset.sum_mul, ← he]
      omega

private def weightedPrefix {n k : ℕ} (a : Fin k → ZMod n) : ZMod n :=
  ∑ i, 2 ^ i.val * a i

/-- The distinguished coordinate is put first. The remaining coordinates are
arbitrary and the distinguished start is shifted by their weighted prefix. -/
def modularCubeStart {n k L : ℕ}
    (s : (Fin k → ZMod n) × Fin L) : Fin (k + 1) → ZMod n :=
  Fin.cons (2 * (s.2.val : ZMod n) - (2 * (L : ZMod n)) * weightedPrefix s.1) s.1

theorem modularCubeCover {n k L : ℕ} [NeZero n]
    (h : n + 1 = 2 ^ (k + 1) * L) :
    ∀ x : Fin (k + 1) → ZMod n, ∃ s : (Fin k → ZMod n) × Fin L,
      TwoCube (modularCubeStart s) x := by
  intro x
  let tail : Fin k → ZMod n := fun i => x i.succ
  let t := (x 0 + (2 * (L : ZMod n)) * weightedPrefix tail).val
  have ht : t < n := ZMod.val_lt _
  have hL : 0 < L := by
    by_contra! hn
    simp [show L = 0 by omega] at h
  have hu : t / 2 / L < 2 ^ k := by
    apply (Nat.div_lt_iff_lt_mul hL).mpr
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
    rw [pow_succ, mul_right_comm] at h
    omega
  obtain ⟨bits, hbits, hbin⟩ := binary_expansion k (t / 2 / L) hu
  let a : Fin k → ZMod n := fun i => tail i - (bits i : ZMod n)
  let j : Fin L := ⟨t / 2 % L, Nat.mod_lt _ hL⟩
  refine ⟨(a, j), fun i => ?_⟩
  cases i using Fin.cases with
  | succ i =>
    change tail i = a i ∨ tail i = a i + 1
    rcases (show bits i = 0 ∨ bits i = 1 by have := hbits i; omega) with hi | hi
    · exact Or.inl (by simp [a, hi])
    · exact Or.inr (by simp [a, hi])
  | zero =>
    have htcast : (t : ZMod n) = x 0 + (2 * (L : ZMod n)) * weightedPrefix tail :=
      ZMod.natCast_zmod_val _
    have hprefix : weightedPrefix a = weightedPrefix tail - (↑(t / 2 / L) : ZMod n) := by
      conv_rhs => rw [hbin]
      simp [weightedPrefix, a, Finset.sum_sub_distrib, mul_sub]
    have hsplit : t = 2 * (j.val + L * (t / 2 / L)) + t % 2 := by
      have h₁ := Nat.mod_add_div (t / 2) L
      change t / 2 % L + L * (t / 2 / L) = t / 2 at h₁
      rw [show j.val = t / 2 % L from rfl, h₁]
      omega
    have he : x 0 = modularCubeStart (a, j) 0 + (↑(t % 2) : ZMod n) := by
      have hcast := congrArg (fun r : ℕ => (r : ZMod n)) hsplit
      push_cast at hcast
      rw [htcast] at hcast
      simp only [modularCubeStart, Fin.cons_zero, hprefix]
      linear_combination hcast
    rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with hs | hs
    · exact Or.inl (by simpa [hs] using he)
    · exact Or.inr (by simpa [hs] using he)

theorem minrank_cyclePower_le_modular {F : Type*} [Field F] {n k L : ℕ} [NeZero n]
    (h : n + 1 = 2 ^ (k + 1) * L) :
    haemersMinrank F (strongPower (cycleGraph n) (k + 1)) ≤ L * n ^ k := by
  simpa [mul_comm] using
    (minrank_le_cubeCover (F := F) modularCubeStart (modularCubeCover h))

end InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier
