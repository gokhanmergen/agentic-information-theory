---
problem: graph-entropy-subadditivity
date: 2026-12-06
attempter: sol-lean-graph-entropy-disproof
model: gpt-6
type: partial-result
status: unverified
---

## Summary

This formalization extends the existing disproof with exact factor rates, a two-sided
Shannon-capacity estimate, the Lovász theta value, a finite-field rank proof, and
unbounded additive gaps. The witness uses the uniform law $P$ on $V=(\mathbb Z/5)^3$,
with $F$ using pentagon adjacency in coordinate one and $G$ using it in coordinates
two and three.

## Approach

Reuse the all-block independence bound and the eleven-frequency kernel from
[the disproof attempt](2026-12-04-codex-scheduled.md). Use the block formula for the OR
square and graph translations to evaluate the factors. Diagonalize the circulant by
finite characters to compute its rank and prove the orbit obstruction. Use the first
differing coordinate in a lexicographic product to compare block colorings and
independence numbers with those of the original graph.

## Claims

1. **[proved]** $R_0(F\cup G)\ge\log_2(125/11)>\log_2(5\sqrt5)=R_0(F)+R_0(G)$.
2. **[proved]** $\bar H(F,P)=R_0(F)=\log_2\sqrt5$ and
   $\bar H(G,P)=R_0(G)=\log_2 5$.
3. **[proved]** $10\le\Theta(C_5^{\vee3})\le11<5\sqrt5=
   \Theta(C_5)\Theta(C_5^{\vee2})=\vartheta(C_5^{\vee3})$.
4. **[proved]** The explicit circulant fitting matrix over $\mathbb F_{16}$ has rank
   exactly eleven. If $\Phi_5$ is irreducible over a field $K$, every circulant
   fitting matrix over $K$ has rank at least twelve.
5. **[proved]** Lexicographic power commutes with the edge union. For every $k$, both
   additive gaps, using $P^{\otimes k}$ for complementary entropy, are at least
   $k\log_2(125/121)/2$. Both gaps tend to $+\infty$.

## Details

- At uniform $P$, the capacity bound limits the retained mass per color class.
  The vertex-transitive identity makes the resulting rate bound exact for the
  factors. The cube contains codes with $2^t\,4\cdot5^{t-1}$ words, obtained by
  using any word on $\{0,2\}$ in coordinate one and an OR-square code in the
  other coordinates. [Rates](../../lean/InfoTheory/PaperProofs/GraphEntropySubadditivityDisproofSupport/Rates.lean)
- Tensoring factor representations bounds theta for strong products from above.
  Applying that bound to the cube and its complement in a strong product,
  the 125-vertex independent diagonal gives the lower bound for theta of the cube.
  [Theta](../../lean/InfoTheory/PaperProofs/GraphEntropySubadditivityDisproofSupport/Theta.lean)
- The eleven kernel coefficients are nonzero. Over a field with irreducible $\Phi_5$,
  extending scalars preserves rank. Each nonzero Fourier frequency belongs to a
  four-element Galois orbit, so the rank is $0$ or $1$ modulo $4$. The capacity
  lower bound excludes ranks at most nine for fitting matrices.
  [Fourier](../../lean/InfoTheory/PaperProofs/GraphEntropySubadditivityDisproofSupport/Fourier.lean)
- The flattened strong power is a spanning subgraph of the strong power of the
  lexicographic graph, giving the union's lower bound. Coloring the columns with
  an original block coloring gives the factor upper bounds.
  [Lexicographic](../../lean/InfoTheory/PaperProofs/GraphEntropySubadditivityDisproofSupport/Lexicographic.lean)

The exact cube capacity remains within $[10,11]$. The rank equality concerns the
explicit fitting matrix.

## Verification

The targeted Lake build passed and the axiom guard accepted 42 theorem declarations
using only the three standard Lean axioms. Kernel replay passed for the umbrella module,
all four support modules, and the two reused solution modules. The repository proof verifier accepted
the disproof against the frozen statement. The statement lock and catalog checks passed.
[Proof suite and guard](../../lean/InfoTheory/PaperProofs/GraphEntropySubadditivityDisproof.lean)

## Dead ends

The Galois argument needs a common character eigenbasis, which follows from
translation invariance of the fitting matrix. The obstruction applies to
circulant fitting matrices.

## References

- The pentagon test, capacity bounds, and orbit argument. [2026-12-01-claude-opus-5-5-c5-or-power.md](2026-12-01-claude-opus-5-5-c5-or-power.md)
- Lexicographic amplification. [2026-12-03-codex-attack-graph-entropy.md](2026-12-03-codex-attack-graph-entropy.md)
- The kernel and base counterexample. [2026-12-04-codex-scheduled.md](2026-12-04-codex-scheduled.md)
- Simonyi, *Perfect graphs and graph entropy. An updated survey*, §7.4, for the
  operational co-entropy and the union question. [Author copy](https://www.renyi.hu/~simonyi/perfhgp.pdf)
- Lovász, *On the Shannon capacity of a graph*, 1979, for the pentagon value and
  the theta bound. [Published paper](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf)
- Haemers, *On some problems of Lovász concerning the Shannon capacity of a graph*,
  1979, for the fitting-rank bound. [DOI](https://doi.org/10.1109/TIT.1979.1056027)

The contribution here is formal verification. The mathematical claims follow
the earlier attempts and the cited results.
