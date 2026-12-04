import InfoTheory.PaperProofs.CascadeRateDistortionSupport.OperationalEntropy
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.LosslessCompression
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.ReblockedCode

/-!
# Operational achievability from the multi-letter entropy bounds

The two verified compression stages give a deterministic expected-distortion
code at every sufficiently large original blocklength, including lengths that
are not exact multiples of the witness blocklength.
-/

open scoped BigOperators Classical
open InfoTheory.Bridge InfoTheory.Problems.CascadeRateDistortionSideInfo

namespace InfoTheory.PaperProofs.CascadeRateDistortion

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- The deterministic multi-letter entropy witnesses of Theorem 1(2). -/
def CascadeEntropyWitness (P : ProbDist (X × Y)) (d : Distortion X Z) (R₁ R₂ D : ℝ) : Prop :=
  ∀ ε > 0, ∃ (n : ℕ), 0 < n ∧ ∃ (m : ℕ) (f₁ : (Fin n → X) → Fin m)
      (f₂ : Fin m → (Fin n → Y) → (Fin n → Z)),
      let Pn : ProbDist (Fin n → X × Y) := piProdDist fun _ => P
      let xf := fun xy : Fin n → X × Y => fun i => (xy i).1
      let yf := fun xy : Fin n → X × Y => fun i => (xy i).2
      let g := fun xy => f₂ (f₁ (xf xy)) (yf xy)
      (∑ xy, Pn.pmf xy * ((1 / (n : ℝ)) * ∑ i, d.dist (xf xy i) (g xy i))) ≤ D + ε ∧
      condEntropy (Pn.map fun xy => (f₁ (xf xy), yf xy)) / n ≤ R₁ + ε ∧
      shannonEntropy (Pn.map g) / n ≤ R₂ + ε

private theorem cascade_average_eq (P : ProbDist (X × Y)) (d : Distortion X Z)
    (n : ℕ) (g : (Fin n → X × Y) → (Fin n → Z)) :
    (∑ w, (iidDist P n).pmf w * ((1/(n : ℝ)) * ∑ i, d.dist (w i).1 (g w i))) =
      cascadeExpectation (iidDist P n) (fun w => cascadeBlockLoss d (fun i => (w i).1) (g w)) / n := by
  simp only [cascadeExpectation, div_eq_mul_inv, Finset.sum_mul, one_mul]
  exact Finset.sum_congr rfl fun w _ => by simp only [cascadeBlockLoss, one_div]; ring

private theorem cascade_embed_message {a b : ℕ} (h : a ≤ b) (ha : 0 < a) :
    ∃ j : Fin a → Fin b, ∃ p : Fin b → Fin a, Function.LeftInverse p j := by
  letI : Nonempty (Fin a) := Fin.pos_iff_nonempty.1 ha
  exact ⟨Fin.castLE h, Function.invFun (Fin.castLE h),
    Function.leftInverse_invFun (Fin.castLE_injective h)⟩

set_option maxHeartbeats 1500000 in
/-- The reverse implication of the exact operational characterization.
The decoder retains the same reproduction alphabet for the padded suffix. -/
theorem cascade_achievable_of_entropy_witness [Nonempty Z]
    (P : ProbDist (X × Y)) (d : Distortion X Z) {R₁ R₂ D : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hD : 0 ≤ D)
    (h : CascadeEntropyWitness P d R₁ R₂ D) : IsCascadeAchievable P d R₁ R₂ D := by
  classical
  refine ⟨hR₁, hR₂, fun ε hε => ?_⟩
  obtain ⟨n, hn, m, f, g, hdist, h₁, h₂⟩ := h (ε / 4) (by positivity)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  let Q := iidDist P n
  let A : (Fin n → X × Y) → Fin m := fun w => f (fun i => (w i).1)
  let B : (Fin n → X × Y) → (Fin n → Y) := fun w i => (w i).2
  let J := cascadeBlockReconstruction f g
  let T₁ := (n : ℝ) * (R₁ + ε/2)
  let T₂ := (n : ℝ) * (R₂ + ε/2)
  have hTH₁ : condEntropy (Q.map fun w => (A w,B w)) < T₁ := by
    have hh := (div_le_iff₀ hnR).1 h₁
    change condEntropy (Q.map fun w => (A w,B w)) ≤ (R₁ + ε / 4) * (n : ℝ) at hh
    dsimp [T₁]
    nlinarith [mul_pos hnR hε]
  have hTH₂ : shannonEntropy (Q.map J) < T₂ := by
    have hh := (div_le_iff₀ hnR).1 h₂
    change shannonEntropy (Q.map J) ≤ (R₂ + ε / 4) * (n : ℝ) at hh
    dsimp [T₂]
    nlinarith [mul_pos hnR hε]
  have hBase : cascadeExpectation Q (fun w => cascadeBlockLoss d (fun i => (w i).1) (J w))
      ≤ (n : ℝ) * (D + ε / 4) := by
    change (∑ w, (iidDist P n).pmf w * ((1 / (n : ℝ)) * ∑ i, d.dist (w i).1 (J w i))) ≤
      D + ε / 4 at hdist
    rw [cascade_average_eq] at hdist
    simpa only [mul_comm] using (div_le_iff₀ hnR).1 hdist
  obtain ⟨C₀, hC₀⟩ : BddAbove (Set.range fun p : X × Z => d.dist p.1 p.2) :=
    (Set.finite_range _).bddAbove
  let C := max 0 C₀
  have hC : ∀ x z, d.dist x z ≤ C := fun x z =>
    (hC₀ ⟨(x,z), rfl⟩).trans (le_max_right _ _)
  have hCn : 0 ≤ C := le_max_left _ _
  let δ := ε / (8 * (C + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hError : C * (δ + δ) ≤ ε / 4 := by
    have hident : (C + 1) * (δ + δ) = ε / 4 := by
      dsimp only [δ]
      field_simp
      <;> ring
    calc
      _ ≤ (C + 1) * (δ + δ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := hident
  obtain ⟨K₁, hK₁⟩ := cascade_compress_with_side_information Q A B hTH₁ hδ
  obtain ⟨K₂, hK₂⟩ := cascade_compress_without_side_information Q J hTH₂ hδ
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (4 * ((n : ℝ) * C + 1) / ε)
  refine ⟨max 1 (max L₀ (max K₁ K₂ * n)), by positivity, fun l hl => ?_⟩
  have hlpos : 0 < l :=
    lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 _).trans hl)
  have hlblock : max K₁ K₂ * n ≤ l := le_trans (le_max_right L₀ _) ((le_max_right 1 _).trans hl)
  have hlpad : L₀ ≤ l := (le_max_left L₀ _).trans ((le_max_right 1 _).trans hl)
  let k := l / n
  let r := l % n
  have hk : max K₁ K₂ ≤ k := (Nat.le_div_iff_mul_le hn).2 hlblock
  have hr : r < n := Nat.mod_lt _ hn
  have hlen : k * n + r = l := by
    dsimp only [k,r]
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hklen : (k : ℝ) * n ≤ (l : ℝ) := by
    exact_mod_cast (show k * n ≤ l by omega)
  have hPad : (r : ℝ) * C ≤ (l : ℝ) * (ε / 4) := by
    have hcut : 4 * ((n : ℝ) * C + 1) / ε < (l : ℝ) :=
      hL₀.trans_le (by exact_mod_cast hlpad)
    have hcut' := (div_lt_iff₀ hε).1 hcut
    have hrR : (r : ℝ) ≤ n := Nat.cast_le.2 hr.le
    have := mul_le_mul_of_nonneg_right hrR hCn
    nlinarith
  obtain ⟨e₁, udec, herr₁⟩ := hK₁ k ((le_max_left _ _).trans hk)
  obtain ⟨e₂, zdec, herr₂⟩ := hK₂ k ((le_max_right _ _).trans hk)
  obtain ⟨F, G, H, hcode⟩ := cascade_reblocked_code (r := r) P d
    (Classical.choice ‹Nonempty Z›) hCn hC f g e₁ udec e₂ zdec hBase herr₁ herr₂
  have hRate (R : ℝ) (hR : 0 ≤ R) :
      (k : ℝ) * ((n : ℝ) * (R + ε / 2)) ≤ (l : ℝ) * (R + ε) := by
    calc
      _ = ((k : ℝ) * n) * (R + ε/2) := by ring
      _ ≤ (l : ℝ) * (R + ε/2) := mul_le_mul_of_nonneg_right hklen (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨j₁, p₁, hp₁⟩ := cascade_embed_message (cascadeMessageCount_le (hRate R₁ hR₁))
    (cascadeMessageCount_pos k T₁)
  obtain ⟨j₂, p₂, hp₂⟩ := cascade_embed_message (cascadeMessageCount_le (hRate R₂ hR₂))
    (cascadeMessageCount_pos k T₂)
  let e := finCongr hlen
  refine ⟨(fun x => j₁ (F (fun i => x (e i)))),
    (fun m y => j₂ (G (p₁ m) (fun i => y (e i)))),
    (fun m i => H (p₂ m) (e.symm i)), ?_⟩
  simp only [hp₁ _, hp₂ _]
  let zhat : (Fin (k*n+r) → X × Y) → (Fin (k*n+r) → Z) := fun w =>
    H (G (F (fun i => (w i).1)) (fun i => (w i).2))
  have hraw : cascadeExpectation (iidDist P (k*n+r)) (fun w => cascadeBlockLoss d
      (fun i => (w i).1) (zhat w)) ≤ (l : ℝ) * (D + ε) := by
    refine hcode.trans ?_
    calc
      _ = ((k : ℝ) * n) * (D + ε / 4 + C * (δ + δ)) + (r : ℝ) * C := by ring
      _ ≤ ((k : ℝ) * n) * (D + ε / 2) + (l : ℝ) * (ε / 4) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hPad
      _ ≤ (l : ℝ) * (D + ε / 2) + (l : ℝ) * (ε / 4) :=
        add_le_add (mul_le_mul_of_nonneg_right hklen (by positivity)) le_rfl
      _ ≤ _ := by nlinarith [(Nat.cast_nonneg l : 0 ≤ (l : ℝ))]
  have hfin : (∑ w : Fin l → X × Y, (iidDist P l).pmf w *
      ((1/(l : ℝ)) * ∑ i, d.dist (w i).1 (zhat (fun j => w (e j)) (e.symm i)))) =
      cascadeExpectation (iidDist P (k*n+r)) (fun w => cascadeBlockLoss d
        (fun i => (w i).1) (zhat w)) / l := by
    rw [cascade_average_eq]
    simp only [cascadeExpectation]
    congr 1
    let ew : (Fin l → X × Y) ≃ (Fin (k*n+r) → X × Y) :=
      ⟨fun w j => w (e j), fun w i => w (e.symm i),
        fun w => by funext i; simp, fun w => by funext j; simp⟩
    apply Fintype.sum_equiv ew
    intro w
    have hw : (iidDist P l).pmf w =
        (iidDist P (k*n+r)).pmf (fun i => w (e i)) := by
      exact (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
    rw [hw]
    congr 1
    apply Fintype.sum_equiv e.symm
    intro i
    simp [cascadeBlockLoss, ew]
  change (∑ w : Fin l → X × Y, (iidDist P l).pmf w *
      ((1/(l : ℝ)) * ∑ i, d.dist (w i).1 (zhat (fun j => w (e j)) (e.symm i)))) ≤ _
  rw [hfin]
  exact (div_le_iff₀ (Nat.cast_pos.2 hlpos)).2 (by simpa only [mul_comm] using hraw)

/-- Theorem 1(2): exact multi-letter characterization of the operational region. -/
theorem cascade_operational_iff_entropy_witness [Nonempty Z]
    (P : ProbDist (X × Y)) (d : Distortion X Z) {R₁ R₂ D : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hD : 0 ≤ D) :
    IsCascadeAchievable P d R₁ R₂ D ↔ CascadeEntropyWitness P d R₁ R₂ D :=
  ⟨fun h ε hε => cascade_achievable_entropy_witness P d h ε hε,
    cascade_achievable_of_entropy_witness P d hR₁ hR₂ hD⟩

end InfoTheory.PaperProofs.CascadeRateDistortion
