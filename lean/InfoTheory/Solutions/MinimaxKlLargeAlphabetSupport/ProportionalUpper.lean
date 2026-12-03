import InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.ScalarEnvelope

open scoped Topology
open Filter

namespace InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport

open InfoTheory.Solutions.MinimaxKlLargeAlphabet
open InfoTheory

/-- At alphabet size 2n, the unrestricted expected minimax risk has
limit superior at most 551/1000 nats. The frozen risk is measured in bits. -/
theorem eventually_minimaxKLRisk_two_le_551 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, minimaxKLRisk (2*n) n ≤ (551/1000+ε)/Real.log 2 := by
  have h := eventually_minimaxKLRisk_two_le_of_poisson_affine certifiedAction_positive
    (fun _ hj => certifiedAction_tail hj) (by norm_num : (0:ℝ) ≤ 0.173)
    (by norm_num : (0:ℝ) ≤ 0.205) hε (fun _ hx => certifiedAction_poisson_upper hx)
  convert h using 2
  ring

end InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport
