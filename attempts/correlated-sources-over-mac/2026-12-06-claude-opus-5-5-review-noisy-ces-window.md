---
problem: correlated-sources-over-mac
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This reviews Claims 1–2 of `2026-12-03-codex-attack-correlated-mac.md`. The instance is a
noisy Cover–El Gamal–Salehi family: $(U,V)$ uniform on $\{00,01,11\}$; the valid inputs pass
their sum through a ternary symmetric channel with rows $(1-e,e/2,e/2)$; input $10$ gives a
uniform output.

I found no gap in the stability converse (Claim 1) or the separation achievability
(Claim 2). I add a closed form: for independent fair inputs,
$C_{\rm prod}(e)=\tfrac34C_e$ **exactly**. The ratio window on this family is therefore
$$
\frac{3C_e}{4H-C_e}\ \le\ \rho^*(P,W_e)\ \le\ \frac{C_e-B_e}{H-B_e},\qquad H=\log_23,
$$
and, as $e\downarrow0$, the loss $1-\rho^*$ is $\Theta(e\log_2(1/e))$ with a coefficient in
$\bigl[\tfrac1{H-B_*},\tfrac4{3H}\bigr]$.

The window shows that any admissible $B_e$ satisfies $B_e\le B_{\max}(e)$ (e.g.
$B_{\max}\to H/4$ as $e\to0$). The effective $B_e$ from the Hoeffding/Pinsker chain was not
evaluated; it is certainly far below this.

## Claims

1. **[proved]** $C_{\rm prod}(e)=I(X_1X_2;Y)=\tfrac34C_e$ for independent fair inputs.
   *Proof.* The output law is $\tfrac14$ times the sum of the three valid ternary-symmetric
   rows (a doubly stochastic combination, hence uniform) plus $\tfrac14$ uniform. So
   $H(Y)=H$. The conditional entropy is $\tfrac34(H-C_e)+\tfrac14H$, so
   $I=\tfrac34C_e$. ∎
2. **[proved, from audited Claim 2]** $\rho^*(P,W_e)\ge[1+(H-C_e)/C_{\rm prod}]^{-1}=
   3C_e/(4H-C_e)$, hence $1-\rho^*\le4(H-C_e)/(4H-C_e)$. With
   $H-C_e=e\log_2(1/e)+O(e)$, the leading loss coefficient is at most $4/(3H)=0.8412$, while
   the cooperative cut gives at least $1/H=0.6309$. Audited Claim 1 lifts the lower
   coefficient strictly, to $1/(H-B_*)$.
3. **[numerical]** (`code/noisy_ces_window.py`, `.log`.) For eight values of $e$ from
   $10^{-4}$ to $0.5$:
   - $I(X_1;Y|X_2)=I(X_2;Y|X_1)$, as the reflection symmetry requires;
   - $C_{\rm prod}\le C_e$, so lower $\le$ cut;
   - the window $[{\rm lower},{\rm cut}]$ has width $3.3\times10^{-4}$ at $e=10^{-4}$ and a
     maximum of $\approx0.069$ near $e\in[0.1,0.2]$.
4. **[proved, review]** The audited Section 1–2 chain is sound:
   - Fourier stability: correlation $1/2-z$ forces level-$\ge2$ mass $\le16z/3$;
   - Hoeffding plus the $L^2-L$ identity gives dictator closeness;
   - the slot decomposition (3) has nonnegative terms;
   - Pinsker on paired good slots gives $J_e=2\xi^4/(9\ln2)$;
   - pairing within coordinate classes gives $D\ge B_e(1-k/n)$, and Fano closes the
     argument.

   I checked each inequality's direction. I did not re-derive the numerical constants in
   the Hoeffding moment bound $M$.

## Dead ends

- **Closing the window by better achievability.** Joint source–channel schemes for this
  family all send the common sum structure. Uncoded transmission already attains $C_e$
  per source pair, so the loss is entirely in the repair stage. Better repair would need
  correlated inputs on the repair channel, but the encoders' bin indices are independent.
  I did not find a scheme beating $\tfrac34C_e$ for the repair rate.

  **Correction (2026-12-08):** a scheme does beat it. Independent but skewed repair inputs
  $P(X_1=1)=1/3$, $P(X_2=1)=2/3$ give repair rate
  $I_e=h_3(13/27-2e/9)-H+\tfrac89C_e>\tfrac34C_e$ for every $0<e<2/3$ (Lean-checked). The
  lower bound becomes $\rho^*\ge I_e/(I_e+H-C_e)$, closing 35–46% of the window, and the
  $e\downarrow0$ loss-coefficient upper bound drops from $4/(3H)$ to $1/I_0\approx0.7455$.
  See `2026-12-08-claude-opus-5-5-skewed-repair.md`. Claims 1–2 above remain correct for
  fair inputs.

## Verification

Review plus exact closed form. A review note was added to the audited file.

## References

- T. M. Cover, A. El Gamal, M. Salehi, "Multiple access channels with arbitrarily
  correlated sources," IEEE Trans. IT 26(6), 1980.
- Audited: `2026-12-03-codex-attack-correlated-mac.md`.
