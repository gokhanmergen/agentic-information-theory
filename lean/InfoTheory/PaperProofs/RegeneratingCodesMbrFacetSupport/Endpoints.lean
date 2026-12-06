import InfoTheory.PaperProofs.RegeneratingCodesMbrFacetSupport.Elimination

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.RegeneratingCodesMbrFacet

noncomputable def storageSlope (k t : ℝ) := k * (k + 1 + 3 * t)
noncomputable def bandwidthSlope (k t : ℝ) :=
  k * (k * (k + 1) / 2 + 2 * (k + 1) * t + 3 * t ^ 2)
noncomputable def fileSlope (k t : ℝ) := 3 * (k + 2 * t)

noncomputable def mbrFile (k t : ℝ) := k * (k + 2 * t + 1) / 2
noncomputable def modeTwoStorage (k t : ℝ) := k * (k - 1) / 2 + (k + t) * t
noncomputable def modeTwoFile (k t : ℝ) := k * (k ^ 2 - 1) / 3 + k * (k + t) * t

theorem mbr_raw_equality (k t : ℝ) :
    fileSlope k t * mbrFile k t - storageSlope k t * (k + t) - bandwidthSlope k t = 0 := by
  unfold fileSlope mbrFile storageSlope bandwidthSlope
  ring

theorem modeTwo_raw_equality (k t : ℝ) :
    fileSlope k t * modeTwoFile k t - storageSlope k t * modeTwoStorage k t -
      bandwidthSlope k t * (k + t - 1) = 0 := by
  unfold fileSlope modeTwoFile storageSlope modeTwoStorage bandwidthSlope
  ring

noncomputable def mbrPoint (k t : ℝ) : ℝ × ℝ :=
  ((k + t) / mbrFile k t, 1 / mbrFile k t)

/-- The adjacent interior point, mode `μ = 2` in Elyasi–Mohajer's indexing. -/
noncomputable def cascadeModeTwoPoint (k t : ℝ) : ℝ × ℝ :=
  (modeTwoStorage k t / modeTwoFile k t, (k + t - 1) / modeTwoFile k t)

theorem mbr_endpoint_equality {k t : ℝ} (hk : 3 ≤ k) (ht : 0 ≤ t) :
    storageSlope k t * (mbrPoint k t).1 + bandwidthSlope k t * (mbrPoint k t).2 =
      fileSlope k t := by
  have hk0 : 0 < k := by linarith
  have hd : mbrFile k t ≠ 0 := by unfold mbrFile; positivity
  unfold mbrPoint
  dsimp
  field_simp
  linarith [mbr_raw_equality k t]

theorem cascade_mode_two_endpoint_equality {k t : ℝ} (hk : 3 ≤ k) (ht : 0 ≤ t) :
    storageSlope k t * (cascadeModeTwoPoint k t).1 +
      bandwidthSlope k t * (cascadeModeTwoPoint k t).2 = fileSlope k t := by
  have hk0 : 0 < k := by linarith
  have hk2 : 0 < k ^ 2 - 1 := by nlinarith
  have hd : modeTwoFile k t ≠ 0 := by unfold modeTwoFile; positivity
  unfold cascadeModeTwoPoint
  dsimp
  field_simp
  linarith [modeTwo_raw_equality k t]

private noncomputable def mbrPrefix (d : ℝ) (m : ℕ) : ℝ :=
  m * d - (m : ℝ) * (m - 1) / 2

private noncomputable def modeTwoPrefix (k t : ℝ) (m : ℕ) : ℝ :=
  m * modeTwoStorage k t - (m : ℝ) * (m - 1) * (m - 2) / 6

private noncomputable def modeTwoOutgoing (d : ℝ) (r : ℕ) : ℝ :=
  r * d - (r : ℝ) * (r + 1) / 2

private theorem sum_choose_two {s : ℕ} (hs : 1 ≤ s) :
    (∑ r ∈ Ico 1 s, (r : ℝ)) = (s : ℝ) * (s - 1) / 2 := by
  let F (r : ℕ) := (r : ℝ) * (r - 1) / 2
  have he (r : ℕ) : (r : ℝ) = F (r + 1) - F r := by
    simp [F]
    ring
  simp_rw [sum_congr rfl (fun r _ => he r), sum_Ico_diff _ hs]
  simp [F]

private theorem sum_modeTwoOutgoing (d : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    (∑ r ∈ Ico 1 s, modeTwoOutgoing d r) =
      d * (s : ℝ) * (s - 1) / 2 - (s + 1 : ℝ) * s * (s - 1) / 6 := by
  let F (r : ℕ) := d * (r : ℝ) * (r - 1) / 2 - (r + 1 : ℝ) * r * (r - 1) / 6
  have he (r : ℕ) : modeTwoOutgoing d r = F (r + 1) - F r := by
    simp [modeTwoOutgoing, F]
    ring
  rw [sum_congr rfl (fun r _ => he r), sum_Ico_diff _ hs]
  simp [F]

private theorem mbr_certificate_equality {k : ℕ} {t : ℝ} (hk : 3 ≤ k)
    (W : DualCertificate k t) :
    W.fileCoeff * mbrFile k t - W.storageCoeff * ((k : ℝ) + t) -
      W.bandwidthCoeff ((k : ℝ) + t) = 0 := by
  let d : ℝ := k + t
  let a := mbrPrefix d
  let o : ℕ → ℝ := fun i => i
  let e : ℕ → ℝ := fun _ => 0
  have h := W.eliminate hk d a o e (by simp [a, mbrPrefix])
  have h₁ (i : ℕ) : outgoingResidual a o e i = 0 := by
    simp [outgoingResidual, a, o, e, mbrPrefix]
    ring
  have h₂ (j : ℕ) : orderedResidual k d a o e j = 0 := by
    simp [orderedResidual, a, o, e, mbrPrefix]
    ring
  have h₃ (m : ℕ) (hm : m ∈ Ico 1 k) : triangularResidual k t a o m = 0 := by
    have hmk := (mem_Ico.mp hm).2
    unfold triangularResidual
    change a k - a m - ((t + 1) * ((k - m : ℕ) : ℝ) + ∑ r ∈ Ico 1 (k - m), (r : ℝ)) = 0
    rw [sum_choose_two (by omega), Nat.cast_sub hmk.le]
    unfold a mbrPrefix d
    ring
  have ha : a k = mbrFile k t := by unfold a mbrPrefix mbrFile d; ring
  have ha1 : a 1 = d := by simp [a, mbrPrefix]
  rw [sum_eq_zero (fun i _ => by rw [h₁ i, mul_zero]),
    sum_eq_zero (fun j _ => by rw [h₂ j, mul_zero]),
    sum_eq_zero (fun m hm => by rw [h₃ m hm, mul_zero]), ha, ha1] at h
  simpa [o, d] using h.symm

private theorem modeTwo_certificate_equality {k : ℕ} {t : ℝ} (hk : 3 ≤ k)
    (W : DualCertificate k t) :
    W.fileCoeff * modeTwoFile k t - W.storageCoeff * modeTwoStorage k t -
      W.bandwidthCoeff ((k : ℝ) + t) * ((k : ℝ) + t - 1) = 0 := by
  let d : ℝ := k + t
  let a := modeTwoPrefix k t
  let o := modeTwoOutgoing d
  let e : ℕ → ℝ := fun i => d - (i : ℝ)
  have h := W.eliminate hk d a o e (by simp [a, modeTwoPrefix])
  have h₁ (i : ℕ) : outgoingResidual a o e i = 0 := by
    simp [outgoingResidual, a, o, e, modeTwoPrefix, modeTwoOutgoing]
    ring
  have h₂ (j : ℕ) (hj : j ∈ Ico 0 k) : orderedResidual k d a o e j = 0 := by
    have hjk := (mem_Ico.mp hj).2
    unfold orderedResidual
    change a (j + 1) - a j + (∑ i ∈ Ico (j + 1) k, (d - (i : ℝ))) - _ = 0
    rw [sum_linear_Ico _ (by omega)]
    simp [a, o, d, modeTwoPrefix, modeTwoOutgoing, modeTwoStorage]
    ring
  have h₃ (m : ℕ) (hm : m ∈ Ico 1 k) : triangularResidual k t a o m = 0 := by
    have hmk := (mem_Ico.mp hm).2
    unfold triangularResidual
    change a k - a m - ((t + 1) * modeTwoOutgoing d (k - m) +
      ∑ r ∈ Ico 1 (k - m), modeTwoOutgoing d r) = 0
    rw [sum_modeTwoOutgoing _ (by omega)]
    unfold a modeTwoPrefix modeTwoOutgoing modeTwoStorage d
    rw [Nat.cast_sub hmk.le]
    ring
  have ha : a k = modeTwoFile k t := by
    unfold a modeTwoPrefix modeTwoStorage modeTwoFile
    ring
  have ha1 : a 1 = modeTwoStorage k t := by simp [a, modeTwoPrefix]
  have ho1 : o 1 = d - 1 := by norm_num [o, modeTwoOutgoing]
  rw [sum_eq_zero (fun i _ => by rw [h₁ i, mul_zero]),
    sum_eq_zero (fun j hj => by rw [h₂ j hj, mul_zero]),
    sum_eq_zero (fun m hm => by rw [h₃ m hm, mul_zero]), ha, ha1, ho1] at h
  simpa [d] using h.symm

theorem DualCertificate.coefficients {k : ℕ} {t : ℝ} (W : DualCertificate k t)
    (hk : 3 ≤ k) (ht : 0 ≤ t) :
    fileSlope k t * W.storageCoeff = W.fileCoeff * storageSlope k t ∧
    fileSlope k t * W.bandwidthCoeff ((k : ℝ) + t) = W.fileCoeff * bandwidthSlope k t := by
  let d : ℝ := k + t
  let A := modeTwoStorage k t
  let Δ := d * (d - 1) - A
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 0 < Δ := by
    have he : Δ = ((k : ℝ) - 1) * ((k : ℝ) + 2 * t) / 2 := by
      unfold Δ d A modeTwoStorage
      ring
    rw [he]
    have hk1 : 0 < (k : ℝ) - 1 := by linarith
    positivity
  have hM := mbr_certificate_equality hk W
  have hC := modeTwo_certificate_equality hk W
  have hM' := mbr_raw_equality (k : ℝ) t
  have hC' := modeTwo_raw_equality (k : ℝ) t
  have hstorage :
      Δ * (fileSlope k t * W.storageCoeff - W.fileCoeff * storageSlope k t) = 0 := by
    dsimp [Δ, d, A]
    linear_combination -fileSlope k t * ((k : ℝ) + t - 1) * hM +
      fileSlope k t * hC + W.fileCoeff * ((k : ℝ) + t - 1) * hM' - W.fileCoeff * hC'
  have hstorage' := sub_eq_zero.mp ((mul_eq_zero.mp hstorage).resolve_left hd.ne')
  refine ⟨hstorage', ?_⟩
  linear_combination -(fileSlope k t) * hM + W.fileCoeff * hM' - d * hstorage'

end InfoTheory.PaperProofs.RegeneratingCodesMbrFacet
