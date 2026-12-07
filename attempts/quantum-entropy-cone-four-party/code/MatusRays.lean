import Mathlib.Data.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace MatusRaysCheck

def subsetIdx (S : Finset (Fin 4)) : ℕ :=
  (if (0 : Fin 4) ∈ S then 1 else 0) + (if (1 : Fin 4) ∈ S then 2 else 0) +
    (if (2 : Fin 4) ∈ S then 4 else 0) + (if (3 : Fin 4) ∈ S then 8 else 0)

def rayIZ (S : Finset (Fin 4)) : ℤ :=
  [0, 3, 3, 4, 2, 3, 3, 4, 2, 3, 3, 4, 4, 3, 3, 2].getD (subsetIdx S) 0

def rayIIZ (S : Finset (Fin 4)) : ℤ :=
  [0, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 6, 5, 5, 2].getD (subsetIdx S) 0

/-- For h ∈ {ray I, ray II} (parties 0,1,2,3 = A,B,C,D):
  constant part Ing(A,B;C,D) + I(C:A|B) = -2, and I(A:B|C) = 0, I(C:B|A) + I(C:A|B) = 0,
  so every relabelled Matúš inequality (KR form, index k) takes value -2 on both rays. -/
theorem matus_parts_rays :
    ∀ h ∈ [rayIZ, rayIIZ],
      ((h {0, 2} + h {1, 2} - h {0, 1, 2} - h {2}) + (h {0, 3} + h {1, 3} - h {0, 1, 3} - h {3}) +
        (h {2} + h {3} - h {2, 3}) - (h {0} + h {1} - h {0, 1})) +
        (h {1, 2} + h {0, 1} - h {1} - h {0, 1, 2}) = -2 ∧
      h {0, 2} + h {1, 2} - h {0, 1, 2} - h {2} = 0 ∧
      (h {0, 2} + h {0, 1} - h {0} - h {0, 1, 2}) + (h {1, 2} + h {0, 1} - h {1} - h {0, 1, 2}) = 0 := by
  decide

theorem matus_value_rays (h : Finset (Fin 4) → ℤ) (hh : h ∈ [rayIZ, rayIIZ]) (k : ℝ) :
    (((h {0, 2} + h {1, 2} - h {0, 1, 2} - h {2}) + (h {0, 3} + h {1, 3} - h {0, 1, 3} - h {3}) +
        (h {2} + h {3} - h {2, 3}) - (h {0} + h {1} - h {0, 1})) +
        (h {1, 2} + h {0, 1} - h {1} - h {0, 1, 2}) : ℤ) +
      (1 / k) * ((h {0, 2} + h {1, 2} - h {0, 1, 2} - h {2} : ℤ) : ℝ) +
      ((k - 1) / 2) * (((h {0, 2} + h {0, 1} - h {0} - h {0, 1, 2}) +
        (h {1, 2} + h {0, 1} - h {1} - h {0, 1, 2}) : ℤ) : ℝ) = -2 := by
  obtain ⟨h1, h2, h3⟩ := matus_parts_rays h hh
  rw [h1, h2, h3]; push_cast; ring

/-- The Linden–Winter deficit identity, for every real set function. -/
theorem lw_deficit_identity (h : Finset (Fin 4) → ℝ) :
    (h {2} + h {3} - h {2, 3}) - (h {2} + h {0, 1} - h {0, 1, 2}) =
      ((h {0, 2} + h {1, 2} - h {0, 1, 2} - h {2}) + (h {0, 3} + h {1, 3} - h {0, 1, 3} - h {3}) +
        (h {2} + h {3} - h {2, 3}) - (h {0} + h {1} - h {0, 1}))
      - (h {0, 3} + h {1, 3} - h {0, 1, 3} - h {3})
      - (h {0, 1} + h {1, 2} - h {0, 1, 2} - h {1})
      - (h {0, 1} + h {0, 2} - h {0, 1, 2} - h {0}) := by
  ring

end MatusRaysCheck

open Lean MatusRaysCheck in
run_cmd do
  for result in [``matus_parts_rays, ``matus_value_rays, ``lw_deficit_identity] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
