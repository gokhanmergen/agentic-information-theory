import InfoTheory.Known.ZeroError
import Mathlib.Data.Nat.Bitwise

/-! Exact arithmetic certificates for the orthogonal and symplectic graphs. -/

namespace InfoTheory.PaperProofs.ShannonUnionProductAntiflag

-- Base-three digits, starting with the first coordinate, encode the norm-two
-- projective representatives whose first nonzero coordinate is one.
private def orthogonalPoints : Array ℕ := #[
  108, 189, 90, 171, 36, 63,
  84, 165, 30, 57, 12, 21,
  82, 163, 28, 55, 10, 19,
  4, 121, 202, 148, 229, 130,
  211, 157, 238, 7, 124, 205,
  151, 232, 133, 214, 160, 241]

def point36 (u : Fin 36) (i : Fin 5) : ZMod 3 :=
  ((orthogonalPoints[u.val]! / 3 ^ i.val % 3 : ℕ) : ZMod 3)

def dot36 (u v : Fin 36) : ZMod 3 := ∑ i : Fin 5, point36 u i * point36 v i

def point63 (u : Fin 63) (i : Fin 6) : ZMod 2 :=
  if (u.val + 1).testBit i.val then 1 else 0

def pairedIndex (i : Fin 6) : Fin 6 :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by
    have hi := i.isLt
    split <;> omega⟩

def symplectic63 (u v : Fin 63) : ZMod 2 :=
  ∑ i : Fin 6, point63 u i * point63 v (pairedIndex i)

-- Each bit records an adjacency in the complementary graph.
private def rows36 : Array ℕ := #[
  27568573442, 41285520385, 24340906760, 44512887556, 16272077024, 52581642448,
  22906388656, 45678837872, 13797372428, 54787780876, 4152424451, 64432436227,
  45723168560, 22861586224, 54867823820, 13716966604, 64550470595, 4034462659,
  68585259071, 34774100650, 17872624229, 9836325273, 6647077206, 6627632790,
  9874544217, 17928644005, 34817004906, 133955647, 5973648746, 11040888229,
  19615082073, 35983349398, 26051193174, 39210817945, 39763405413, 27985271466]

private def rows63 : Array ℕ := #[
  7378697629483820646, 6148914691236517205, 3689348814741910323, 9187483429707480960, 1866207571659332070, 3086420214667356885,
  5526845500683406515, 8680820740569200760, 2170205185142300190, 3255307777713450285, 5425512962855750475, 574217714356717560,
  7034167000869790110, 5957508786450944685, 3804192357613253835, 9223372034707292160, 1844674408659445350, 3074457346334086485,
  5534023221683368755, 35888609278066560, 7357164463916980710, 6136951821477161685, 3696526536597523635, 542551298180413560,
  7053166850575572510, 5968064258509712685, 3797859074377993035, 8649154320617965560, 2189205037113041310, 3265863251030528685,
  5419179678865503435, 9223231301513871360, 1844758848575497830, 3074504257398560085, 5533995075044684595, 36028247271538560,
  7357080681120897510, 6136905275479337685, 3696554464196218035, 542675474527549560, 7053092344767290910, 5968022866394000685,
  3797883909647420235, 8649031110623725560, 2189278963109585310, 3265904321028608685, 5419155036866655435, 140737488322560,
  7378613186990827110, 6148867778740409685, 3689376962239574835, 9187343787452530560, 1866291357012302310, 3086466762085673685,
  5526817572232416435, 8680696560432445560, 2170279693224353310, 3255349171092368685, 5425488126828399435, 574340928111085560,
  7034093072617169310, 5957467715199488685, 3804217000364127435]

def adj36 (u v : Fin 36) : Bool := rows36[u.val]!.testBit v.val
def adj63 (u v : Fin 63) : Bool := rows63[u.val]!.testBit v.val

def adjacencyValue (b : Bool) : ℕ := if b then 1 else 0

set_option maxHeartbeats 4000000 in
theorem orthogonal_adjacency : ∀ u v, adj36 u v = decide (dot36 u v = 0) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem symplectic_adjacency : ∀ u v, adj63 u v = decide (symplectic63 u v = 1) := by
  decide +kernel

theorem orthogonal_diagonal : ∀ u, dot36 u u = 2 := by
  decide +kernel

theorem symplectic_diagonal : ∀ u, symplectic63 u u = 0 := by
  decide +kernel

theorem orthogonal_symmetric : ∀ u v, adj36 u v = adj36 v u := by
  decide +kernel

theorem symplectic_symmetric : ∀ u v, adj63 u v = adj63 v u := by
  decide +kernel

theorem orthogonal_rows : ∀ u, ∑ v : Fin 36, adjacencyValue (adj36 u v) = 15 := by
  decide +kernel

theorem symplectic_rows : ∀ u, ∑ v : Fin 63, adjacencyValue (adj63 u v) = 32 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem orthogonal_two_walks : ∀ u v,
    ∑ z : Fin 36, adjacencyValue (adj36 u z) * adjacencyValue (adj36 v z) = (if u = v then 9 else 0) + 6 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem symplectic_two_walks : ∀ u v,
    ∑ z : Fin 63, adjacencyValue (adj63 u z) * adjacencyValue (adj63 v z) = (if u = v then 16 else 0) + 16 := by
  decide +kernel

def independentOrthogonalPoints : Finset (Fin 36) := {18, 16, 14, 12, 19}

theorem independentOrthogonalPoints_card : independentOrthogonalPoints.card = 5 := by decide

theorem independentOrthogonalPoints_nonadj :
    ∀ u ∈ independentOrthogonalPoints, ∀ v ∈ independentOrthogonalPoints,
      adj36 u v = false := by
  decide +kernel

end InfoTheory.PaperProofs.ShannonUnionProductAntiflag
