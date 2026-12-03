import InfoTheory.Problems.SicPovmZauner
import SICLean.Statement

open scoped BigOperators
open OpenQuantumProblem23

namespace SicPovmZaunerAudit

private theorem normalized_iff {d : ℕ} (v : StateVector d) :
    IsNormalized v ↔ ∑ i : Fin d, ‖v i‖ ^ 2 = 1 := by
  change ‖v‖ = 1 ↔ _
  have hnorm := EuclideanSpace.norm_sq_eq v
  constructor
  · intro h
    rw [← hnorm, h, one_pow]
  · intro h
    rw [← hnorm] at h
    nlinarith [norm_nonneg v]

theorem existence_iff :
    ZaunerExistence ↔ InfoTheory.Problems.SicPovmZauner.Statement := by
  constructor
  · intro h d hd
    obtain ⟨Φ, hnorm, hoverlap⟩ := h d (by omega)
    let e : Fin (d * d) ≃ Fin (d ^ 2) := finCongr (pow_two d).symm
    refine ⟨fun j i => Φ (e j) i, fun j => (normalized_iff (Φ (e j))).mp (hnorm (e j)), ?_⟩
    intro j k hjk
    rw [Complex.sq_norm]
    simpa only [overlapSq, sicOverlapSq, one_div]
      using hoverlap (fun heq => hjk (e.injective heq))
  · intro h d hd
    by_cases hsmall : d = 1
    · subst d
      refine ⟨fun _ => mkStateVector (fun _ => 1), ?_, ?_⟩
      · intro j
        apply (normalized_iff _).mpr
        simp
      · intro j k hjk
        have hsub : Subsingleton (Fin (1 ^ 2)) := by
          change Subsingleton (Fin 1)
          infer_instance
        exact (hjk (hsub.elim j k)).elim
    · obtain ⟨ψ, hnorm, hoverlap⟩ := h d (by omega)
      let e : Fin (d ^ 2) ≃ Fin (d * d) := finCongr (pow_two d)
      refine ⟨fun j => mkStateVector (ψ (e j)), ?_, ?_⟩
      · intro j
        exact (normalized_iff _).mpr (hnorm (e j))
      · intro j k hjk
        simpa only [overlapSq, sicOverlapSq, ← Complex.sq_norm, one_div]
          using hoverlap (e j) (e k) (fun heq => hjk (e.injective heq))

end SicPovmZaunerAudit
