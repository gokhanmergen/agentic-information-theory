import HLL40.Assembly
import HLL40.Models

/-! Shared preamble of the generated certificate batches (`HLL40/Cert/`). -/

namespace InfoTheory.HLL40

theorem tauD_pos : (0 : Int) < tauD := by decide

/-- One chunk: `chk c` proves `CoveredAt M tauN tauD r q` (with `M`, `r`, `q` from the expected
    type) by a kernel check of the certificate `c` at path `q`, in its own auxiliary lemma. -/
macro "chk " c:term:max : term => `(coveredAt_of_chunk tauD_pos (c := $c) (by decide +kernel))

/-- Combine the two children of a split (`coveredAt_split`, path from the expected type). -/
macro "sp " a:term:max b:term:max : term => `(coveredAt_split _ $a $b)

end InfoTheory.HLL40
