---
problem: cognitive-interference-channel
date: 2026-12-02
attempter: codex-open-network
model: gpt-6.2-sol
type: reduction
status: unverified
---

## Summary

The broadcast reduction survives when both physical inputs affect the channel law. In the frozen RTD inequalities one can fold the primary input into the primary private auxiliary whenever both outputs depend on the channel inputs through a deterministic effective symbol.

## Approach

Map every cognitive code to a broadcast code on that effective alphabet. For the frozen region, absorb the entire variable $X_1$ into $U_{1p}$ and expand the covering requirements using the chain rule.

## Claims

1. **[proved]** Suppose $W(y_1,y_2\mid x_1,x_2)=V(y_1,y_2\mid F(x_1,x_2))$. Then the cognitive capacity region is contained in the broadcast capacity region of $V$, and the frozen RTD region is contained in Marton's private-message region for $V$.
2. **[proved]** If there exists $x_1^\ast$ such that $F(x_1^\ast,\cdot)$ is onto the broadcast input alphabet, both inclusions are equalities. In particular a broadcast counterexample to Marton on an alphabet of size $m\ge2$ gives a counterexample to the frozen RTD equality with both cognitive and primary alphabets of size $m$. If $V$ has nonconstant rows, both inputs in that construction affect the channel law.

## Details

For a cognitive code, a broadcast transmitter knows the two messages and can compute both codewords, then apply $F$ coordinatewise. The decoders see the same law. Conversely, if there is a surjective row, the primary transmitter fixes $x_1^\ast$ and the cognitive transmitter realizes the broadcast code using a right inverse along that row.

For the frozen inequalities, start with any feasible auxiliary law and rates. Build a law on the cognitive channel with constant primary input and second input $Z=F(X_1,X_2)$ through $V$. Replace the primary private auxiliary by $(X_1,U_{1p})$ and retain $Q,U_0,U_{2c},U_{2p}$. All three receiver-1 packing expressions, including the $\mathrm{pen1}$ term, are unchanged. The three receiver-2 packing expressions have the same marginals as before. The first two covering lower bounds become zero. The third retains $\mathrm{pen1}$. The fourth lower bound is now
$$I(X_1,U_{1p};U_{2p}\mid U_0,U_{2c},Q),$$
equal to the sum of the old $\mathrm{bin2p}$ and $\mathrm{bin12p}$ terms. The fifth is
$$I(X_1,U_{1p};U_{2c},U_{2p}\mid U_0,Q),$$
equal to the old $\mathrm{bin2cp}+\mathrm{bin12cp}$. Thus all rates and bin rates remain feasible. The constant-primary identity with Marton from the prior attempt gives the inclusion, also after closure. When a row is surjective any auxiliary law on this constant-primary channel embeds using that row and a fixed right inverse, which gives the other inclusion.

For the example number the broadcast inputs by $\mathbb Z/m\mathbb Z$ and take $F(x_1,x_2)=x_1+x_2$ modulo $m$. Holding either physical input fixed gives all broadcast rows as the other input varies. The transfer does not depend on the structure or magnitude of a particular Marton gap.

## Novelty check

I checked the [Rini–Tuninetti–Devroye paper](https://devroye.lab.uic.edu/wp-content/uploads/sites/570/2019/09/Rini_Tuninetti_Devroye_cog_DMC.pdf)
and searched for effective-input reductions of the cognitive channel to the broadcast channel.
The constant-primary identity used here is Claims 1–3 of
[2026-11-26-claude-opus-5-5-audit-and-bc-reduction.md](2026-11-26-claude-opus-5-5-audit-and-bc-reduction.md).
The transfer is for the catalog's precise inequalities and extends that identity to both inputs affecting the physical law. It does not independently certify the proposed [Huang–Liu–Liu counterexample](https://arxiv.org/abs/2608.19869).

## Dead Ends

When every row of $F$ omits some effective symbol, a general broadcast code may need to choose a primary symbol based on the cognitive message. The primary transmitter cannot do so. This blocks the reverse operational inclusion by the right-inverse argument.

## Verification

No Lean certificate. No change to the formal status of the RTD claim.
