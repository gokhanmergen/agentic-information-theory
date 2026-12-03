import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Caterpillar
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.TransitiveFractional
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

open InfoTheory InfoTheory.Known Matrix Polynomial Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

noncomputable section

/-- The real adjacency matrix with the exact graph adjacency. -/
def realAdjacency {V : Type*} (G : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact G.adjMatrix ℝ

theorem realAdjacency_hermitian {V : Type*} (G : SimpleGraph V) :
    (realAdjacency G).IsHermitian := by
  classical
  rw [Matrix.isHermitian_iff_isSymm]
  unfold realAdjacency
  exact SimpleGraph.isSymm_adjMatrix G

/-- The real spectrum of the adjacency matrix, viewed as a set. -/
def adjacencyEigenvalues {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Set ℝ :=
  Set.range (realAdjacency_hermitian G).eigenvalues

/-- The exact cubic satisfied by the nontrivial Gaussian periods. -/
def cubicPeriodPolynomial : ℝ[X] := X^3 + X^2 - 4*X + 1

/-- This equality is finite integer arithmetic over the thirteen vertices. -/
def CubicComplementCharpoly : Prop :=
  (realAdjacency cubicFᶜ).charpoly = (X - C 4) * cubicPeriodPolynomial^4

private theorem cubic_eigenvalue_iff (hcert : CubicComplementCharpoly) (x : ℝ) :
    x ∈ adjacencyEigenvalues cubicFᶜ ↔ x = 4 ∨ IsRoot cubicPeriodPolynomial x := by
  let A := realAdjacency cubicFᶜ
  have hmap : x ∈ A.charpoly.roots ↔ x ∈ adjacencyEigenvalues cubicFᶜ := by
    rw [(realAdjacency_hermitian cubicFᶜ).roots_charpoly_eq_eigenvalues]
    simp [adjacencyEigenvalues]
  rw [← hmap, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
  change IsRoot (realAdjacency cubicFᶜ).charpoly x ↔ _
  rw [hcert]
  simp [Polynomial.IsRoot, sub_eq_zero]

private theorem cubic_period_root_exists :
    ∃ x ∈ Icc (-3 : ℝ) (-2), IsRoot cubicPeriodPolynomial x := by
  have h := intermediate_value_Icc (by norm_num : (-3 : ℝ) ≤ -2)
    cubicPeriodPolynomial.continuous.continuousOn
  have hz : (0 : ℝ) ∈ Icc (cubicPeriodPolynomial.eval (-3)) (cubicPeriodPolynomial.eval (-2)) := by
    constructor <;> norm_num [cubicPeriodPolynomial]
  exact h hz

/-- The least actual adjacency eigenvalue is the smallest real root of the
Gaussian-period polynomial. The only input is the finite characteristic
polynomial equality. The negative root rules out the exceptional root 4. -/
theorem cubic_least_adjacency_eigenvalue (hcert : CubicComplementCharpoly) :
    ∃ lmin, IsLeast (adjacencyEigenvalues cubicFᶜ) lmin ∧
      IsLeast {x : ℝ | IsRoot cubicPeriodPolynomial x} lmin ∧ lmin ≤ -2 := by
  classical
  obtain ⟨x, hxinterval, hxroot⟩ := cubic_period_root_exists
  have hx := (cubic_eigenvalue_iff hcert x).mpr (.inr hxroot)
  have hf : IsCompact (adjacencyEigenvalues cubicFᶜ) :=
    (Set.finite_range _).isCompact
  obtain ⟨lmin, hl⟩ := hf.exists_isLeast ⟨x, hx⟩
  have hle : lmin ≤ -2 := (hl.2 hx).trans hxinterval.2
  have hlroot : IsRoot cubicPeriodPolynomial lmin :=
    ((cubic_eigenvalue_iff hcert lmin).mp hl.1).resolve_left (by linarith)
  exact ⟨lmin, hl, ⟨hlroot, fun y hy => hl.2 ((cubic_eigenvalue_iff hcert y).mpr (.inr hy))⟩, hle⟩

/-- The largest adjacency eigenvalue is the valency four. The arithmetic
polynomial equality leaves only the cubic roots and four as candidates. -/
theorem cubic_greatest_adjacency_eigenvalue (hcert : CubicComplementCharpoly) :
    IsGreatest (adjacencyEigenvalues cubicFᶜ) 4 := by
  refine ⟨(cubic_eigenvalue_iff hcert 4).mpr (.inl rfl), ?_⟩
  intro x hx
  have h := (cubic_eigenvalue_iff hcert x).mp hx
  rcases h with rfl | h
  · exact le_rfl
  by_contra! h4
  have hpol : x^3 + x^2 - 4*x + 1 = 0 := by
    simpa [Polynomial.IsRoot, cubicPeriodPolynomial] using h
  have hp : 0 < (x - 4) * (x + 4) :=
    mul_pos (by linarith) (by linarith)
  have hp' : 0 < x ^ 2 - 4 := by nlinarith
  have hm := mul_pos (show 0 < x by linarith) hp'
  nlinarith [sq_nonneg x]

open scoped Classical in
/-- Exact Lovász regular-graph upper bound and edge-transitive equality,
"On the Shannon capacity of a graph," IEEE Trans. Inf. Theory 25(1), 1979,
p. 5, Theorem 9. The nonzero-denominator condition spells out the domain
of the published quotient. Edges are unordered. -/
def LovaszRegularSpectral (V : Type*) [Fintype V] [Nonempty V] : Prop :=
  ∀ (G : SimpleGraph V) (d : ℕ), (∀ v, (G.neighborSet v).ncard = d) →
    ∀ (a b : ℝ), IsLeast (adjacencyEigenvalues G) a →
      IsGreatest (adjacencyEigenvalues G) b → a < b →
      lovaszTheta G ≤ -(Fintype.card V : ℝ) * a / (b - a) ∧
        ((∀ x y : G.edgeSet, ∃ e : G ≃g G, e.mapEdgeSet x = y) →
          lovaszTheta G = -(Fintype.card V : ℝ) * a / (b - a))

theorem cubicF_compl_adj_iff (x y : ZMod 13) : cubicFᶜ.Adj x y ↔ x - y ∈ cubicResidues := by
  rw [cubicF.compl_adj, cubicF_adj_iff]
  have hzero : (0 : ZMod 13) ∉ cubicResidues := by decide
  constructor
  · rintro ⟨hxy, h⟩
    by_contra hn
    exact h ⟨hxy, hn⟩
  · intro h
    refine ⟨?_, fun hv => hv.2 h⟩
    intro he
    exact hzero (by simpa [he] using h)

open scoped Classical in
theorem cubicF_compl_regular (x : ZMod 13) : (cubicFᶜ.neighborSet x).ncard = 4 := by
  classical
  have hcard : ∀ x : ZMod 13, (Finset.univ.filter fun y => x - y ∈ cubicResidues).card = 4 := by
    decide
  rw [SimpleGraph.ncard_neighborSet, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, ← hcard x]
  congr 1
  ext y
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using cubicF_compl_adj_iff x y

theorem cubicF_vertexTransitive : VertexTransitive cubicF := by
  intro x y
  let e := Equiv.addRight (y - x)
  let E : cubicF ≃g cubicF := ⟨e, by
    intro u v
    rw [cubicF_adj_iff, cubicF_adj_iff]
    have hd : e u - e v = u - v := by change u + (y - x) - (v + (y - x)) = _; ring
    rw [hd, e.injective.ne_iff]⟩
  refine ⟨E, ?_⟩
  change x + (y - x) = y
  ring

private theorem cubic_compl_map_pair {x y u v : ZMod 13} (hxy : cubicFᶜ.Adj x y)
    (huv : cubicFᶜ.Adj u v) : ∃ e : cubicFᶜ ≃g cubicFᶜ, e x = u ∧ e y = v := by
  have hmul : ∀ a b : ZMod 13, a ∈ cubicResidues → b ∈ cubicResidues →
      ∃ d : ZMod 13, d ≠ 0 ∧ d * a = b ∧
        ∀ t : ZMod 13, d * t ∈ cubicResidues ↔ t ∈ cubicResidues := by
    decide
  obtain ⟨d, hd0, hd, hdmem⟩ := hmul _ _
    ((cubicF_compl_adj_iff _ _).mp hxy) ((cubicF_compl_adj_iff _ _).mp huv)
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let e := (Equiv.mulLeft₀ d hd0).trans (Equiv.addRight (u - d * x))
  let E : cubicFᶜ ≃g cubicFᶜ := ⟨e, by
    intro a b
    rw [cubicF_compl_adj_iff, cubicF_compl_adj_iff]
    have hdiff : e a - e b = d * (a - b) := by
      change d * a + (u - d * x) - (d * b + (u - d * x)) = _
      ring
    rw [hdiff, hdmem]⟩
  refine ⟨E, ?_, ?_⟩
  · change d * x + (u - d * x) = u
    ring
  · change d * y + (u - d * x) = v
    linear_combination -hd

theorem cubicF_compl_edgeTransitive :
    ∀ x y : cubicFᶜ.edgeSet, ∃ e : cubicFᶜ ≃g cubicFᶜ, e.mapEdgeSet x = y := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  revert ha hb
  refine Sym2.inductionOn₂ a b fun x y u v hxy huv => ?_
  obtain ⟨e, he₁, he₂⟩ := cubic_compl_map_pair hxy huv
  refine ⟨e, Subtype.ext ?_⟩
  change s(e x, e y) = s(u, v)
  rw [he₁, he₂]

open scoped Classical in
/-- The exact spectral identity from Theorem 3(b). The finite
characteristic-polynomial identity is certified by integer arithmetic. -/
theorem cubic_theta_eq (hcert : CubicComplementCharpoly)
    (hc : LovaszTransitive (ZMod 13)) (hs : LovaszRegularSpectral (ZMod 13)) :
    ∃ a, IsLeast (adjacencyEigenvalues cubicFᶜ) a ∧
      IsLeast {x : ℝ | IsRoot cubicPeriodPolynomial x} a ∧ a ≤ -2 ∧
      lovaszTheta cubicF = 1 - 4 / a := by
  obtain ⟨a, ha, hap, ha2⟩ := cubic_least_adjacency_eigenvalue hcert
  have han : a ≠ 0 := by linarith
  have hden : (4 : ℝ) - a ≠ 0 := by linarith
  have hl : a < 4 := by linarith
  have ht := (hs cubicFᶜ 4 cubicF_compl_regular a 4 ha
    (cubic_greatest_adjacency_eigenvalue hcert) hl).2 cubicF_compl_edgeTransitive
  have hp := hc cubicF cubicF_vertexTransitive
  norm_num [ZMod.card] at ht hp
  rw [ht] at hp
  field_simp [hden] at hp
  refine ⟨a, ha, hap, ha2, ?_⟩
  field_simp [han]
  nlinarith [hp]

/-- The rate comparison used for the second one-sided bound in Theorem 3(c). -/
theorem cubic_log_card_div_theta_le_rate :
    log2 (13 / lovaszTheta cubicF) ≤ witsenhausenRate cubicF := by
  have hc : 0 < shannonCapacity cubicF := by
    have h := indepNumber_strongPower_rpow_le_shannonCapacity cubicF (k := 2) (by decide)
    rw [indepNumber_cubicF_sq] at h
    exact (Real.rpow_pos_of_pos (by norm_num) _).trans_le h
  have ht := shannonCapacity_le_lovaszTheta cubicF
  have hpos := hc.trans_le ht
  have hr := transitiveRateIdentity_proved cubicF cubicF_vertexTransitive
  norm_num [ZMod.card] at hr
  have hq : 13 / lovaszTheta cubicF ≤ asymptoticChromatic cubicF := by
    apply (div_le_iff₀ hpos).mpr
    rw [← hr]
    exact mul_le_mul_of_nonneg_left ht (by unfold asymptoticChromatic; positivity)
  have h := log₂_le_log₂ (div_pos (by norm_num) hpos) hq
  change log2 (13 / lovaszTheta cubicF) ≤ Real.logb 2 ((2 : ℝ) ^ witsenhausenRate cubicF) at h
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h

end

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
